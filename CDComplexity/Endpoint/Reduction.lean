import CDComplexity.Arithmetic.Loop

/-!
# Using a transform available over one coefficient ring

Specialize the two forward arithmetic reductions to an arbitrary
budget for a Walsh circuit. In particular this allows circuit
coefficients from a larger ring than the dyadic rationals.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint
open Set MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
open MachineProofs.LoopAlgebras.Proofs

universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {S : Set A} {n c : ℕ} {ι : A}

def WalshAt (R : Type u) [CommRing R] (n c : ℕ) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (x : Coordinates A n),
    Steps R (range x) c (range (hadamard n x))

theorem forward (hw : WalshAt R n c) (hi : ι^2 = -1) (hι : ι ∈ S)
    (x : Coordinates A n) (hx : ∀ i, x i ∈ S) :
    Steps R S (2^n*3 + c) (range (psi ι x)) := by
  have h : Steps R S 1 {-ι} := .neg hι
  have h' : (-ι)^2 = -1 := by rwa [neg_sq]
  exact (Steps.onWords (fun p => phase (-ι) p * x p)
    (fun p => (Steps.phase_value h' h p).times (.use (hx p)))).thenDo (hw _ _)

theorem alternating (h2 : IsUnit (2:R)) (hw : WalshAt R n c) (hi : ι^2 = -1) (hι : ι ∈ S)
    (x y z : Coordinates A n) (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) (hz : ∀ i, z i ∈ S) :
    Steps R S (3*omegaArith R n + 3*c + 24*2^n + 3) {remainderForm x y z} := by
  obtain ⟨half,hh⟩ := exists_half h2
  have h4 : half^2 * 4 = 1 := by
    rw [show (4:R) = 2^2 by norm_num, ← mul_pow, hh, one_pow]
  have hp := ((forward hw hi hι x hx).join
    (forward hw hi hι y hy)).join (forward hw hi hι z hz)
  have ht := hp.thenDo (Steps.tree R (psi ι x) (psi ι y) (psi ι z)
    (fun i => Or.inl (Or.inl (mem_range_self i)))
    (fun i => Or.inl (Or.inr (mem_range_self i))) (fun i => Or.inr (mem_range_self i)))
  have ha := ht.scale (-((half^2)^n))
  rw [map_neg,neg_mul,← mul_neg,← tree_identity ι hi,← mul_assoc,map_pow,← mul_pow,
    ← map_ofNat (algebraMap R A) 4, ← map_mul,h4,map_one,one_pow,one_mul] at ha
  exact ha.mono (by omega)

/-- Forward arithmetic reduction. -/
theorem arith_forward (h2 : IsUnit (2:R)) (hw : WalshAt R n c) :
    cdArith R n ≤ 90*omegaArith R n + 90*c + 900*2^n := by
  let A := Poly3 R (2^n) (2^n)
  let φ := algebraMap A (Quad A)
  refine le_trans (cd_of_triple (c := 18*omegaArith R n + 18*c + 180*2^n) ?_) (by omega)
  intro x y z
  let S := range x ∪ range y ∪ range z
  have ha := alternating (S := liftInputs S) h2 hw root_sq (Or.inr rfl)
    (φ ∘ x) (φ ∘ y) (φ ∘ z)
    (fun i => Or.inl ⟨x i, Or.inl (Or.inl (mem_range_self i)),rfl⟩)
    (fun i => Or.inl ⟨y i, Or.inl (Or.inr (mem_range_self i)),rfl⟩)
    (fun i => Or.inl ⟨z i, Or.inr (mem_range_self i),rfl⟩)
  rw [← map_remainder, ← image_singleton] at ha
  have hs := Steps.scalar (S := S) R x y z
    (fun i => Or.inl (Or.inl (mem_range_self i)))
    (fun i => Or.inl (Or.inr (mem_range_self i))) (fun i => Or.inr (mem_range_self i))
  have hg := ha.project.plus hs
  rw [remainderForm,sub_add_cancel] at hg
  exact hg.mono (by have hp : 0 < 2^n := by positivity
                    omega)

theorem inverse_walsh_steps (hw : WalshAt R n c) (half : R) (x : Coordinates A n) :
    Steps R (range x) (c + 2^n) (range ((algebraMap R A half)^n • hadamard n x)) := by
  rw [← map_pow]
  refine (hw _ x).thenDo ?_
  rw [← Nat.mul_one (2^n)]
  exact Steps.onWords _ (fun i => (Steps.use (mem_range_self i)).scale (half^n))

theorem quotient_transform (hw : WalshAt R n c) (x : LoopCoordinates A n)
    (hx : ∀ i, x i ∈ S) :
    Steps R S (2^n*1 + c) (range (hadamard n (quotientCoordinates x))) :=
  (Steps.onWords (quotientCoordinates x) (fun i => .add (hx (false,i)) (hx (true,i)))).thenDo (hw _ _)

theorem hadamard_product (hw : WalshAt R n c) (half : R) (x y : LoopCoordinates A n)
    (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) :
    Steps R S (4*2^n + 3*c)
      (range (hadamardProduct (algebraMap R A half) n (quotientCoordinates x) (quotientCoordinates y))) := by
  let a := hadamard n (quotientCoordinates x)
  let b := hadamard n (quotientCoordinates y)
  have h := (quotient_transform hw x hx).join (quotient_transform hw y hy)
  have hc := h.thenDo (Steps.onWords (coordinateProduct n a b)
    (fun i => .mul (Or.inl (mem_range_self i)) (Or.inr (mem_range_self i))))
  exact (hc.thenDo (inverse_walsh_steps hw half _)).mono (by omega)

/-- Three Walsh transforms and ten operations per unsigned index
suffice in addition to the one call to multiplication at level n. -/
theorem loop_arith_upper (h2 : IsUnit (2:R)) (hw : WalshAt R n c) :
    loopArith R n ≤ cdArith R n + 3*c + 10*2^n := by
  obtain ⟨half,hh⟩ := exists_half h2
  apply loop_upper
  intro x y
  have hx (i) : x i ∈ range x ∪ range y := Or.inl (mem_range_self i)
  have hy (i) : y i ∈ range x ∪ range y := Or.inr (mem_range_self i)
  have h := (hadamard_product hw half x y hx hy).join
    (Steps.evaluation_product R x y hx hy)
  rw [← loop_algorithm_correct _ (map_half (algebraMap R (Formal R (2*2^n))) hh) n
    (product n) (by intros; rfl)]
  exact (h.thenDo (Steps.loop_join half _ _)).mono (by omega)

end CDComplexity.Endpoint
