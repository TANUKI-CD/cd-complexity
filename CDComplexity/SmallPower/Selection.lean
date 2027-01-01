import CDComplexity.SmallPower.State

/-!
# Selection on one new block

In a pairing with the right map, a matching direction produces an
identity, and two different directions force the new positions in
the mismatch set to pass through the smaller monomial spaces.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.SmallPower
open Local (State Slice Block meet timesRel meet_prod meet_id Sparse link link_prod link_transfer link_id link_sum link_swap pairing op pairing_meet)
open MachineProofs.LoopAlgebras
variable {L a b d : ℕ} {P H T : Type} {A : Type*} [CommRing A]

def overlap (κ : Code L a b) (d : ℕ) (i j : Fin L) (x y : Block a b d) : Prop :=
  raise κ d j x = raise κ d i y

theorem overlap_diag (κ : Code L a b) (d : ℕ) (i : Fin L) : overlap κ d i i = Eq :=
  funext fun _ => funext fun _ => propext (raise κ d i).injective.eq_iff

theorem overlap_off {κ : Code L a b} {i j : Fin L} {m : Mask a} (h : κ.matches i j m) :
    overlap κ d i j = slide κ (mark b d m) (i,j) :=
  funext fun _ => funext fun _ => propext (raise_equal h _ _)

theorem meet_up (κ : Code L a b) (Y : Slice a b) (d : ℕ) (i j p : Fin L) :
    meet (up κ Y d (p,j)) (up κ Y d (i,i)) =
      timesRel (slide κ Y (p,i)) (overlap κ d i j) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z,⟨h,g⟩,h',g'⟩
    exact ⟨⟨z.1,h,h'⟩,g.trans g'.symm⟩
  · rintro ⟨⟨z,h,h'⟩,e⟩
    exact ⟨(z,raise κ d i y.2),⟨h,e⟩,h',rfl⟩

namespace Code
variable (κ : Code L a b) (E : State L a b P H)

theorem right_sparse (d : ℕ) (i : Fin L) :
    Sparse (fun j k => κ.rightMaps E d i k j) := by
  rintro _ _ _ ⟨h₁,h₂,h₃,h₄⟩ ⟨h₁',h₂',h₃',h₄'⟩
  exact Prod.ext (h₁.symm.trans h₁') (Prod.ext (h₂.symm.trans h₂')
    (Prod.ext ((κ.emb E.Y i).injective (h₃.trans h₃'.symm)) (h₄.symm.trans h₄')))

variable [Fintype P]

def freshEntry (i j : Fin L) (h : H) (f g : E.Fresh d → A) : A :=
  link (E.old h) fun u v =>
    ∑ s, ∑ t, link (overlap κ d i j) fun x y =>
      f (u,κ.emb E.X j s,κ.emb E.Y (E.p h) t,x) *
      g (v,κ.emb E.X (E.q h) s,κ.emb E.Y i t,y)

theorem main_pairing (i j : Fin L) (h : H) (f g : E.Fresh d → A) :
    pairing (κ.leftMaps E d (j,h)) f (op A (κ.rightMaps E d i) g) =
      κ.freshEntry E i j h f g := by
  rw [pairing_meet _ _ (κ.right_sparse E d i)]
  unfold leftMaps rightMaps
  rw [meet_prod,meet_id,meet_prod,meet_id,meet_up]
  simp only [link_prod,slide,link_transfer,freshEntry]

theorem fresh_diag (i : Fin L) (h : H) (f g : E.Fresh d → A) :
    κ.freshEntry E i i h f g = ∑ z : Block a b d,
      κ.entry E i h (fun p => f (p.1,p.2.1,p.2.2,z)) (fun p => g (p.1,p.2.1,p.2.2,z)) := by
  simp only [freshEntry,overlap_diag,link_id,entry]
  rw [link_sum]
  congr 1
  funext u v
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem fresh_off {i j : Fin L} (h : H) (f g : E.Fresh d → A)
    {m : Mask a} (hm : κ.matches i j m) :
    κ.freshEntry E i j h f g =
      κ.entry (κ.next E d m) i (j,h)
        (fun z => g (z.1.1,z.1.2,z.2.1,z.2.2))
        (fun z => f (z.1.1,z.1.2,z.2.1,z.2.2)) := by
  unfold freshEntry entry
  rw [overlap_off hm]
  simp only [next,link_prod,slide,link_transfer,link_swap]
  congr 1
  funext u v
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  erw [link_transfer]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

end Code
end CDComplexity.SmallPower
