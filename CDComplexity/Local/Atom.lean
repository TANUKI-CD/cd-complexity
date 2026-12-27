import CDComplexity.Local.Sparse

/-!
# A single list of partial permutations

The diagonal factors in the four terms have coefficients in R.
In particular the table for a weighted sum costs one scalar
multiplication and one addition per coefficient and copy.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open Classical MachineProofs.LoopAlgebras Clifford
universe u

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {H I J K : Type} {r W : ℕ}

def coefficients (a : R) (i : Fin r) (s : Index r) : R := a * bitSign R (s i)

theorem sign_term [Fintype J] (F : Maps A (Index r) I J) (G : Maps A (Index r) J K)
    (a : R) (i : Fin r) (x : Index r × I) (y : Index r × K) :
    (term F G (coefficients a)).value i x y = algebraMap R A a *
      G (Z A (J → A) i (F (delta A x))) y.1 y.2 := by
  rw [term_value]
  have he (z : Index r → J → A) :
      (fun s => algebraMap R A (coefficients a i s) • z s) =
        algebraMap R A a • Z A (J → A) i z := by
    funext s
    rw [coefficients,map_mul,map_bit,mul_smul,Pi.smul_apply,Z_apply]
  rw [he,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul]

variable [Fintype I] [Fintype J]

def four (a : R) (M : Family (Fin r) I J) : Bool × Bool → Term R A (Index r) (Fin r) I J
  | (false,false) => term LinearMap.id
      ((U (fun i => op A (M i))).comp (Q (algebraMap R A a) _ r)) (coefficients a)
  | (false,true) => term (Q (algebraMap R A a) _ r)
      (U (fun i => op A (M i))) (coefficients (-a))
  | (true,false) => term (U (fun i => op A (M i)))
      (Q (algebraMap R A a) _ r) (coefficients a)
  | (true,true) => term ((Q (algebraMap R A a) _ r).comp (U (fun i => op A (M i))))
      LinearMap.id (coefficients (-a))

theorem four_ok (a : R) (M : Family (Fin r) I J) (hm : ∀ i, Sparse (M i))
    (hi : Fintype.card I ≤ W) (hj : Fintype.card J ≤ W) (b : Bool × Bool) :
    (four (A := A) a M b).Ok (rate 1 r) W := by
  have hq := cost_Q (A := A) a r hi
  have hq' := cost_Q (A := A) a r hj
  have hu := cost_U (R := R) (A := A) M hm hj
  have hn : 2*r*(Fintype.card (Index r)*W) + 2*r*(Fintype.card (Index r)*W)
      ≤ rate 1 r * (Fintype.card (Index r)*W) := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold rate;omega)
  have hs := (Nat.le_add_right _ _).trans hn
  rcases b with ⟨_ | _,_ | _⟩
  · exact term_ok (Cost.id.mono (Nat.zero_le _)) ((hu.comp hq).mono hn) _ hi
  · exact term_ok (hq.mono hs) (hu.mono hs) _ hi
  · exact term_ok (hu.mono hs) (hq'.mono hs) _ hj
  · exact term_ok ((hq'.comp hu).mono hn) (Cost.id.mono (Nat.zero_le _)) _ hj

theorem four_value (A : Type*) [CommRing A] [Algebra R A] (a : R) (ha : a*2 = 1)
    (M : Family (Fin r) I J) (l : Fin r) (s t : Index r) (i : I) (j : J) :
    (∑ b, (four (A := A) a M b).value l (s,i) (t,j)) = flag A (s=t ∧ M l i j) := by
  have he := four_terms (algebraMap R A a) (map_half _ ha)
    (fun z => op A (M z)) l (delta A (s,i))
  rw [← op_delta (M l) s t i j]
  change _ = lift r (op A (M l)) (delta A (s,i)) t j
  rw [he]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,four,sign_term,
    map_neg,LinearMap.comp_apply,LinearMap.id_apply,Pi.smul_apply,Pi.add_apply,
    Pi.sub_apply,smul_eq_mul]
  ring

theorem Fast.single (M : Family (Fin r) I J) (hm : ∀ l, Sparse (M l))
    (hi : Fintype.card I ≤ W) (hj : Fintype.card J ≤ W) :
    Fast.{u} r 1 W M := by
  refine ⟨hi,hj,?_⟩
  intro R A _ _ _ h2
  obtain ⟨a,ha⟩ := exists_half h2
  exact ⟨Index r,Bool × Bool,inferInstance,inferInstance,four a M,
    by simp [Index],by simp, four_ok a M hm hi hj, four_value A a ha M⟩

/-- Short lists can be padded with zero maps and then selected by a key. -/
theorem Fast.list [Fintype K] (N : Family K I J) (hn : ∀ l, Sparse (N l))
    (k : H → K) (hr : Fintype.card K ≤ r)
    (hi : Fintype.card I ≤ W) (hj : Fintype.card J ≤ W) :
    Fast.{u} r 1 W (fun h => N (k h)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card K ≤ Fintype.card (Fin r) by simpa using hr)
  let M : Family (Fin r) I J := fun l i j => ∃ z, e z = l ∧ N z i j
  have hm : ∀ l, Sparse (M l) := by
    rintro _ j i i' ⟨z,rfl,h⟩ ⟨w,hw,g⟩
    obtain rfl := e.injective hw
    exact hn _ _ _ _ h g
  refine ((Fast.single M hm hi hj).rekey (fun h => e (k h))).congr ?_
  intro h i j
  simp [M,e.injective.eq_iff]

end CDComplexity.Local
