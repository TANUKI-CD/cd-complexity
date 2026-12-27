import CDComplexity.Arithmetic.Readout
import CDComplexity.Arithmetic.Transforms

/-!
# Proposition 4.8, arithmetic reductions in both directions

The costs are explicit in the level and the cost of one Walsh transform.
The identities use three calls in the forward direction, one tagged
call in the reverse direction, and a bounded number of linear passes.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Set MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {S : Set A} {n : ℕ} {ι : A} {half : R}

namespace Steps

theorem scalar_product (R : Type*) [CommRing R] [Algebra R A]
    (x y z : Coordinates A n) (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) (hz : ∀ i, z i ∈ S) :
    Steps R S (2^n*2+1) {realPart x * form y z} := by
  rw [form_sum]
  have hg := Steps.sumOf (R := R) (fun i => y i * z i) (fun i => Steps.mul (hy i) (hz i))
  rw [show Fintype.card (Index n) = 2^n by simp [Index]] at hg
  exact (Steps.use (hx _)).times hg |>.mono (by omega)

theorem scalar (R : Type*) [CommRing R] [Algebra R A] (x y z : Coordinates A n)
    (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) (hz : ∀ i, z i ∈ S) :
    Steps R S (6*2^n+5) {scalarTerms x y z} :=
  (((scalar_product R x y z hx hy hz).plus (scalar_product R y x z hy hx hz)).minus
    (scalar_product R z x y hz hx hy)).mono (by omega)

theorem weighted_omega (R : Type*) [CommRing R] [Algebra R A] (x y z : Coordinates A n)
    (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) (hz : ∀ i, z i ∈ S) :
    Steps R S (omegaArith R n + 5*2^n) {omegaForm (haarWeight z) x y} := by
  have h := (omega_apply R x y).weaken
    (union_subset (range_subset_iff.mpr hx) (range_subset_iff.mpr hy))
  have hg := h.join (Steps.haar z hz)
  have ht := hg.thenDo (Steps.sumOf (fun p => haarWeight z p * omegaAt p x y)
    (fun p => Steps.mul (Or.inr (mem_range_self p)) (Or.inl (mem_range_self p))))
  exact ht.mono (by have := Node.card_add_one n; omega)

theorem tree (R : Type*) [CommRing R] [Algebra R A] (x y z : Coordinates A n)
    (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) (hz : ∀ i, z i ∈ S) :
    Steps R S (3 * (omegaArith R n + 5*2^n) + 2) {treeSum x y z} := by
  rw [tree_as_omega]
  exact (((weighted_omega R x y z hx hy hz).plus (weighted_omega R y z x hy hz hx)).plus
    (weighted_omega R z x y hz hx hy)).mono (by omega)

theorem alternating (h2 : IsUnit (2:R)) (hi : ι^2 = -1) (hι : ι ∈ S)
    (x y z : Coordinates A n) (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) (hz : ∀ i, z i ∈ S) :
    Steps R S (3*omegaArith R n + 3*walshCost n + 24*2^n + 3) {remainderForm x y z} := by
  obtain ⟨half,hh⟩ := exists_half h2
  have h4 : half^2 * 4 = 1 := by
    rw [show (4:R) = 2^2 by norm_num, ← mul_pow, hh, one_pow]
  have hp := ((Steps.forward h2 hi hι x hx).join
    (Steps.forward h2 hi hι y hy)).join (Steps.forward h2 hi hι z hz)
  have ht := hp.thenDo (tree R (psi ι x) (psi ι y) (psi ι z)
    (fun i => Or.inl (Or.inl (mem_range_self i)))
    (fun i => Or.inl (Or.inr (mem_range_self i))) (fun i => Or.inr (mem_range_self i)))
  have ha := ht.scale (-((half^2)^n))
  rw [map_neg,neg_mul,← mul_neg,← tree_identity ι hi,← mul_assoc,map_pow,← mul_pow,
    ← map_ofNat (algebraMap R A) 4, ← map_mul,h4,map_one,one_pow,one_mul] at ha
  exact ha.mono (by omega)

theorem readProductSteps (h2 : IsUnit (2:R)) (hi : ι^2 = -1) (hι : ι ∈ S) (half : R)
    (x y : Coordinates A n) (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) :
    Steps R S (cdArith R (n+2) + 3*walshCost (n+2) + 49*2^n)
      (range (readProduct ι (algebraMap R A half) x y)) := by
  let a := taggedInput ι (algebraMap R A half) t0 x
  let b := taggedInput ι (algebraMap R A half) t3 y
  let u := product (n+2) a b
  let v := inverseTranspose ι (algebraMap R A half) u
  have ht := (tagged h2 hi hι half t0 x hx).join (tagged h2 hi hι half t3 y hy)
  have hp := ht.thenDo (cd_apply R a b)
  have hv := hp.chain (Steps.transpose h2 hi (Or.inl hι) half u (fun i => Or.inr (mem_range_self i)))
  have hg := hv.thenDo (Steps.onWords (readProduct ι (algebraMap R A half) x y)
    (c := 1) fun i => by
      simpa only [readProduct, map_pow, map_ofNat] using
        (Steps.use (mem_range_self (f := v) (tag i t1))).scale ((4:R)^(n+2)))
  exact hg.mono (by rw [pow_add]; norm_num; omega)

theorem mirrors (h2 : IsUnit (2:R)) (hi : ι^2 = -1) (hι : ι ∈ S)
    (x y : Coordinates A n) (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) :
    Steps R S (cdArith R (n+2) + 3*walshCost (n+2) + 56*2^n) (range (omegaMap x y)) := by
  obtain ⟨half,hh⟩ := exists_half h2
  let v := readProduct ι (algebraMap R A half) x y
  have hv := (Steps.readProductSteps h2 hi hι half x y hx hy).thenDo
    (Steps.contrasts v (fun i => mem_range_self i))
  have hp := (Steps.onWords (R := R) (x*y) (fun i => Steps.mul (hx i) (hy i))).thenDo
    (Steps.contrasts (x*y) (fun i => mem_range_self i))
  refine ((hv.join hp).thenDo (onNodes (omegaMap x y) (c := 2) ?_)).mono (by omega)
  intro p
  rw [omegaMap,recover ι _ hi (map_half (algebraMap R A) hh),← map_pow,← map_neg]
  let T := range (fun q => delta q v) ∪ range (fun q => delta q (x*y))
  have hu : delta p v ∈ T := Or.inl (mem_range_self p)
  have hw : delta p (x*y) ∈ T := Or.inr (mem_range_self p)
  exact ((Steps.use hu).scale _).minus (Steps.use hw)

end Steps

/-- Forward arithmetic reduction. -/
theorem arith_forward (h2 : IsUnit (2:R)) (n : ℕ) :
    cdArith R n ≤ 90*omegaArith R n + 90*walshCost n + 900*2^n := by
  let A := Poly3 R (2^n) (2^n)
  let φ := algebraMap A (Quad A)
  refine le_trans (cd_of_triple (c := 18*omegaArith R n + 18*walshCost n + 180*2^n) ?_) (by omega)
  intro x y z
  let S := range x ∪ range y ∪ range z
  have ha := Steps.alternating (S := liftInputs S) h2 root_sq (Or.inr rfl)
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

/-- Reverse arithmetic reduction. -/
theorem arith_backward (h2 : IsUnit (2:R)) (n : ℕ) :
    omegaArith R n ≤ 6*cdArith R (n+2) + 18*walshCost (n+2) + 336*2^n := by
  let A := Formal R (2^n)
  let φ := algebraMap A (Quad A)
  apply omega_upper
  intro x y
  have h := Steps.mirrors (S := liftInputs (range x ∪ range y)) h2 root_sq (Or.inr rfl)
    (φ ∘ x) (φ ∘ y) (fun i => Or.inl ⟨x i,Or.inl (mem_range_self i),rfl⟩)
    (fun i => Or.inl ⟨y i,Or.inr (mem_range_self i),rfl⟩)
  have he : omegaMap (φ ∘ x) (φ ∘ y) = φ ∘ omegaMap x y :=
    funext fun p => (map_omega φ p x y).symm
  rw [he,range_comp] at h
  exact h.project.mono (by omega)

end CDComplexity
