import CDComplexity.Arithmetic.Reduction

/-! # Total arithmetic cost of the loop decomposition -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Set MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
open MachineProofs.LoopAlgebras.Proofs

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ} {S : Set A}

theorem Steps.quotient_transform (h2 : IsUnit (2:R)) (x : LoopCoordinates A n)
    (hx : ∀ i, x i ∈ S) :
    Steps R S (2^n*1 + walshCost n) (range (hadamard n (quotientCoordinates x))) :=
  (Steps.onWords (quotientCoordinates x) (fun i => .add (hx (false,i)) (hx (true,i)))).thenDo (walsh_steps h2 _)

theorem Steps.hadamard_product (h2 : IsUnit (2:R)) (half : R) (x y : LoopCoordinates A n)
    (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) :
    Steps R S (4*2^n + 3*walshCost n)
      (range (hadamardProduct (algebraMap R A half) n (quotientCoordinates x) (quotientCoordinates y))) := by
  let a := hadamard n (quotientCoordinates x)
  let b := hadamard n (quotientCoordinates y)
  have h := (Steps.quotient_transform h2 x hx).join (Steps.quotient_transform h2 y hy)
  have hc := h.thenDo (Steps.onWords (coordinateProduct n a b)
    (fun i => .mul (Or.inl (mem_range_self i)) (Or.inr (mem_range_self i))))
  exact (hc.thenDo (inverse_walsh_steps h2 half _)).mono (by omega)

theorem Steps.evaluation_product (R : Type*) [CommRing R] [Algebra R A]
    (x y : LoopCoordinates A n) (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) :
    Steps R S (2*2^n + cdArith R n)
      (range (product n (evaluationCoordinates x) (evaluationCoordinates y))) := by
  have ha := Steps.onWords (R := R) (evaluationCoordinates x) (fun i => .sub (hx (false,i)) (hx (true,i)))
  have hb := Steps.onWords (R := R) (evaluationCoordinates y) (fun i => .sub (hy (false,i)) (hy (true,i)))
  exact ((ha.join hb).thenDo (cd_apply R _ _)).mono (by omega)

theorem Steps.loop_join (half : R) (x y : Coordinates A n) :
    Steps R (range x ∪ range y) (4*2^n) (range (joinCoordinates (algebraMap R A half) x y)) := by
  refine (Steps.tabulate _ (c := 2) (fun i => ?_)).mono ?_
  · have hx : x i.2 ∈ range x ∪ range y := Or.inl (mem_range_self _)
    have hy : y i.2 ∈ range x ∪ range y := Or.inr (mem_range_self _)
    rw [joinCoordinates]
    split
    · exact (Steps.sub hx hy).scale half
    · exact (Steps.add hx hy).scale half
  · simp only [SignedIndex, Index, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool]
    exact le_of_eq (by ring)

/-- Three Walsh transforms and ten operations per unsigned index
suffice in addition to the one call to multiplication at level n. -/
theorem loop_arith_upper (h2 : IsUnit (2:R)) (n : ℕ) :
    loopArith R n ≤ cdArith R n + 3*walshCost n + 10*2^n := by
  obtain ⟨half,hh⟩ := exists_half h2
  apply loop_upper
  intro x y
  have hx (i) : x i ∈ range x ∪ range y := Or.inl (mem_range_self i)
  have hy (i) : y i ∈ range x ∪ range y := Or.inr (mem_range_self i)
  have h := (Steps.hadamard_product h2 half x y hx hy).join
    (Steps.evaluation_product R x y hx hy)
  rw [← loop_algorithm_correct _ (map_half (algebraMap R (Formal R (2*2^n))) hh) n
    (product n) (by intros; rfl)]
  exact (h.thenDo (Steps.loop_join half _ _)).mono (by omega)

end CDComplexity
