import CDComplexity.Walsh.Letters
import Mathlib.Algebra.Ring.Parity

/-! # Routing on the rectangles with orthogonal directions -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh.Rectangles
open Finset
open Classical

abbrev Keys (L h r : ℕ) := Fin L → Tag h r
abbrev Words (L h r : ℕ) := Labels L (Letter h r)

variable {L h r : ℕ} [NeZero r] {R : Type*} [CommRing R]
  {v w : Words L h r} {t : Keys L h r}

def keys (v w : Words L h r) : Keys L h r := fun i => tag (v i) (w i)

def same (t : Keys L h r) : ℕ := (univ.filter fun i => (t i).2=none).card

theorem same_keys (v w : Words L h r) : same (keys v w) = (equalSites v w).card := by
  simp [same,keys,tag_equal,equalSites]

def free (L h r : ℕ) [NeZero r] (p : ℕ → R) : Rectangles R (Words L h r) (Keys L h r) where
  left t := univ.filter fun v => Even (same t) ∧ ∃ y, keys v y=t
  right t := univ.filter fun w => ∃ x, keys x w=t
  cost t := -p (same t)

theorem through (p : ℕ → R) :
    v ∈ (free L h r p).left t ∧ w ∈ (free L h r p).right t ↔
      Even (same t) ∧ keys v w = t := by
  simp only [free,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨he,⟨y,hy⟩⟩,⟨x,hx⟩⟩
    exact ⟨he,funext fun i => tag_cross (congrFun hy i) (congrFun hx i)⟩
  · rintro ⟨he,rfl⟩
    exact ⟨⟨he,⟨w,rfl⟩⟩,⟨v,rfl⟩⟩

theorem free_entry (p : ℕ → R) (v w : Words L h r) :
    (free L h r p).entry v w =
      if Even (equalSites v w).card then -p (equalSites v w).card else 0 := by
  rw [entry,Fintype.sum_eq_single (keys v w)]
  · simp only [through]
    simp [free,same_keys]
  · intro t ht
    simp only [through]
    simp [Ne.symm ht]

omit [NeZero r] in
theorem possible (S : Finset (Keys L h r)) (f : Fin L → Choice h r → Tag h r)
    (hs : ∀ t ∈ S, ∀ i, ∃ s, f i s = t i) :
    S.card ≤ (h*r+1)^L := by
  let mk := fun (a : Fin L → Choice h r) i => f i (a i)
  have h : S ⊆ univ.image mk := by
    intro t ht
    choose u hu using hs t ht
    exact mem_image.mpr ⟨u,mem_univ _,funext hu⟩
  exact ((card_le_card h).trans card_image_le).trans_eq (by simp [Choice])

theorem free_size (L h r : ℕ) [NeZero r] (p : ℕ → R) :
    (free L h r p).incidences ≤ 2*(h*r+1)^L * Fintype.card (Words L h r) := by
  apply incidence_bound
  · intro v
    apply possible _ (fun i => leftCode (v i))
    intro t ht i
    obtain ⟨y,rfl⟩ := (mem_filter.mp (mem_filter.mp ht).2).2.2
    exact (local_codes (v i) (y i)).1
  · intro w
    apply possible _ (fun i => rightCode (w i))
    intro t ht i
    obtain ⟨x,rfl⟩ := (mem_filter.mp (mem_filter.mp ht).2).2
    exact (local_codes (x i) (w i)).2

end CDComplexity.Walsh.Rectangles
