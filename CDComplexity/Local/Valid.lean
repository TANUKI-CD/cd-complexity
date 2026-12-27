import CDComplexity.Local.Step

/-!
# Endomorphisms retained by a step

Both orientations are needed because each new history exchanges the
endpoints. The older positions use a single list of pairs of letters
per position, independently of the length of the history.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
universe u
variable {L a b d p : ℕ} {P H T : Type} {A : Type*} [CommRing A]

theorem link_close (κ : Code L a b) (X Y : Slice a b) (i j : Fin L)
    (w : X.Sub × Y.Full → X.Full × Y.Sub → A) :
    link (close κ X Y (i,j)) w =
      ∑ s, ∑ t, w (s,Y.emb κ j t) (X.emb κ i s,t) := by
  let e := (Function.Embedding.refl X.Sub).prodMap (Y.emb κ j)
  let f := (X.emb κ i).prodMap (Function.Embedding.refl Y.Sub)
  have h : close κ X Y (i,j) = transfer e f := by
    funext x y
    apply propext
    constructor
    · rintro ⟨h,g⟩
      exact ⟨(x.1,y.2),Prod.ext rfl g,Prod.ext h rfl⟩
    · rintro ⟨⟨s,t⟩,rfl,rfl⟩;exact ⟨rfl,rfl⟩
  rw [h,link_transfer,Fintype.sum_prod_type]
  rfl

namespace State
variable {E : State L a b P H} (κ : Code L a b) [Fintype P]

def Valid (E : State L a b P H) (p : ℕ) : Prop :=
  Fast.{u} (b^2) p (Fintype.card P) E.old ∧
  Fast.{u} (b^2) p (Fintype.card P) (fun h j i => E.old h i j)

theorem Valid.next (h : E.Valid.{u} p) (d : ℕ) (m : Mask a) :
    (E.next κ d m).Valid.{u} (p+a) := by
  have hl := fast_slide.{u} κ E.X
  unfold Valid
  rw [Fintype.card_prod]
  constructor
  · exact (h.2.rekey Prod.snd).prod (hl.rekey (fun jh : Fin L × H => (E.q jh.2,jh.1)))
  · refine ((h.1.rekey Prod.snd).prod (hl.rekey (fun jh : Fin L × H => (jh.1,E.q jh.2)))).congr ?_
    intro jh x y
    change _ ∧ (∃ t, _ ∧ _) ↔ _ ∧ (∃ t, _ ∧ _)
    exact and_congr_right fun _ => exists_congr fun _ => and_comm

def width (E : State L a b P H) (d : ℕ) :=
  Fintype.card P * (Fintype.card E.X.Full * upWidth E.Y d)

theorem Valid.left (h : E.Valid.{u} p) (d : ℕ) :
    Fast.{u} (b^2) (p+(a+a)) (E.width d) (E.leftMaps κ d) :=
  (h.1.rekey Prod.snd).prod (((fast_slide κ E.X).rekey (fun jh : Fin L × H => (jh.1,E.q jh.2))).prod
    ((fast_up κ E.Y d).rekey (fun jh : Fin L × H => (E.p jh.2,jh.1))))

theorem fast_right (E : State L a b P H) (d : ℕ) :
    Fast.{u} (b^2) a (E.width d) (E.rightMaps κ d) := by
  have h := (Fast.same.{u} (b^2) (Fin L) P).prod
    ((Fast.same (b^2) (Fin L) E.X.Full).prod ((fast_up κ E.Y d).rekey (fun i => (i,i))))
  rwa [zero_add,zero_add] at h

theorem Valid.last (h : E.Valid.{u} p) :
    Fast.{u} (b^2) (p+a) (Fintype.card P * endWidth E.X E.Y) (E.lastMaps κ) :=
  h.1.prod ((fast_close κ E.X E.Y).rekey (fun u => (E.q u,E.p u)))

variable [Fintype H] [Fintype T]

theorem terminal (E : State L a b P H) (c : Coefs A L H)
    (x y : Arrays A L T E.Space) :
    E.value κ c x y = ∑ v, ∑ i, dot (parallel (E.lastMaps κ) (c v i)
      (E.restrictLeft κ i (x v))) (E.restrictRight κ i (y (CDComplexity.toggle v i))) := by
  simp only [value,entry,dot_eq,pairing_eq,lastMaps,link_prod,link_close,
    restrictLeft,restrictRight]

end State
end CDComplexity.Local
