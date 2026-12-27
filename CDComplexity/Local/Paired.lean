import CDComplexity.Local.Width

/-!
# Local algorithms for the paired indices

A pair of letters specifies each map in a list, so b² Clifford
directions suffice regardless of the number of positions.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
universe u

variable {I J T : Type} {L a b d : ℕ}

/-- The partial map from the image of e to the image of f. -/
def transfer (e : T ↪ I) (f : T ↪ J) (x : I) (y : J) : Prop :=
  ∃ t, e t = x ∧ f t = y

theorem transfer_sparse (e : T ↪ I) (f : T ↪ J) : Sparse (transfer e f) := by
  rintro _ _ _ ⟨v,rfl,rfl⟩ ⟨w,rfl,h⟩
  rw [f.injective h]

def slide (κ : Code L a b) (X : Slice a b) :
    Family (Fin L × Fin L) X.Full X.Full :=
  fun ij => transfer (X.emb κ ij.1) (X.emb κ ij.2)

def up (κ : Code L a b) (Y : Slice a b) (d : ℕ) :
    Family (Fin L × Fin L) (Y.Full × Block a b d) (Y.Sub × Block a b (d+1)) :=
  fun ij x y => Y.emb κ ij.1 y.1 = x.1 ∧ raise κ d ij.2 x.2 = y.2

def close (κ : Code L a b) (X Y : Slice a b) :
    Family (Fin L × Fin L) (X.Sub × Y.Full) (X.Full × Y.Sub) :=
  fun ij x y => X.emb κ ij.1 x.1 = y.1 ∧ Y.emb κ ij.2 y.2 = x.2

theorem pair_count (b : ℕ) : Fintype.card (Fin b × Fin b) = b^2 := by
  rw [Fintype.card_prod,Fintype.card_fin,sq]

theorem fast_slide (κ : Code L a b) (X : Slice a b) :
    Fast.{u} (b^2) a (Fintype.card X.Full) (slide κ X) := by
  let M (s : Fin a) (ij : Fin b × Fin b) :=
    transfer ((X.part s).pick ij.1) ((X.part s).pick ij.2)
  let k (s : Fin a) (ij : Fin L × Fin L) := (κ.letter ij.1 s,κ.letter ij.2 s)
  have h := Fast.axes.{u} (fun s ij => M s (k s ij)) (fun _ => Fintype.card X.X)
    (fun s => Fast.list (M s) (fun _ => transfer_sparse _ _) (k s)
      (pair_count b).le le_rfl le_rfl)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Fintype.card_pi_const] at h
  refine h.congr fun ij x y => ?_
  constructor
  · intro g
    choose t ht ht' using g
    exact ⟨t,funext ht,funext ht'⟩
  · rintro ⟨t,rfl,rfl⟩ s;exact ⟨t s,rfl,rfl⟩

theorem fast_up (κ : Code L a b) (Y : Slice a b) (d : ℕ) :
    Fast.{u} (b^2) a (upWidth Y d) (up κ Y d) := by
  let M (s : Fin a) : Family (Fin b × Fin b) (Y.X × Mon b (d+1))
      ((Y.part s).Y × Mon b (d+1+1)) := fun ij x y =>
    (Y.part s).pick ij.1 y.1 = x.1 ∧ Mon.put (d+1) ij.2 x.2 = y.2
  let k (s : Fin a) (ij : Fin L × Fin L) := (κ.letter ij.1 s,κ.letter ij.2 s)
  have hm (s) (ij) : Sparse (M s ij) := by
    rintro _ _ _ ⟨h,g⟩ ⟨h',g'⟩
    exact Prod.ext (h.symm.trans h') ((Mon.put _ _).injective (g.trans g'.symm))
  have h := Fast.axes.{u} (fun s ij => M s (k s ij))
    (fun s => max (Fintype.card Y.X * Fintype.card (Mon b (d+1)))
      (Fintype.card (Y.part s).Y * Fintype.card (Mon b (d+1+1))))
    (fun s => Fast.list (M s) (hm s) (k s) (pair_count b).le
      ((Fintype.card_prod _ _).trans_le (le_max_left ..))
      ((Fintype.card_prod _ _).trans_le (le_max_right ..)))
  refine (h.relabel (zip _ _) (zip _ _)).congr fun ij x y => ?_
  exact forall_and.trans (and_congr funext_iff.symm funext_iff.symm)

theorem fast_close (κ : Code L a b) (X Y : Slice a b) :
    Fast.{u} (b^2) a (endWidth X Y) (close κ X Y) := by
  let M (s : Fin a) : Family (Fin b × Fin b) ((X.part s).Y × Y.X) (X.X × (Y.part s).Y) :=
    fun ij x y => (X.part s).pick ij.1 x.1 = y.1 ∧ (Y.part s).pick ij.2 y.2 = x.2
  let k (s : Fin a) (ij : Fin L × Fin L) := (κ.letter ij.1 s,κ.letter ij.2 s)
  have hm (s) (ij) : Sparse (M s ij) := by
    rintro _ _ _ ⟨h,g⟩ ⟨h',g'⟩
    exact Prod.ext (((X.part s).pick _).injective (h.trans h'.symm)) (g.symm.trans g')
  have h := Fast.axes.{u} (fun s ij => M s (k s ij))
    (fun s => max (Fintype.card (X.part s).Y * Fintype.card Y.X)
      (Fintype.card X.X * Fintype.card (Y.part s).Y))
    (fun s => Fast.list (M s) (hm s) (k s) (pair_count b).le
      ((Fintype.card_prod _ _).trans_le (le_max_left ..))
      ((Fintype.card_prod _ _).trans_le (le_max_right ..)))
  refine (h.relabel (zip _ _) (zip _ _)).congr fun ij x y => ?_
  exact forall_and.trans (and_congr funext_iff.symm funext_iff.symm)

end CDComplexity.Local
