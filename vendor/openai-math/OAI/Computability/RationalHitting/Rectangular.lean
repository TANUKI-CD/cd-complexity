-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.RationalHitting.Wronskian

-- OAI/Computability/RationalHitting/LaurentReduction.lean
section

namespace OAI

namespace RationalHitting.LaurentReduction
open Module
open scoped BigOperators LaurentSeries PowerSeries
noncomputable section

variable {K : Type*} [Field K]
abbrev F (K : Type*) [Field K] := LaurentSeries K

/-- Membership in K[[t]], inside K((t)). -/
def Integral (x : F K) : Prop := ∃ p : PowerSeries K, HahnSeries.ofPowerSeries ℤ K p = x

def reduction (x : F K) : K := x.coeff 0

def reduce {ι : Type*} (x : ι → F K) : ι → K := fun i => reduction (x i)

lemma integral_iff (x : F K) : Integral x ↔ Valued.v x ≤ 1 :=
  (LaurentSeries.val_le_one_iff_eq_coe K x).symm

lemma integral_zero : Integral (0 : F K) := ⟨0, map_zero _⟩
lemma integral_one : Integral (1 : F K) := ⟨1, map_one _⟩
lemma Integral.add {x y : F K} (hx : Integral x) (hy : Integral y) : Integral (x + y) := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  exact ⟨p + q, map_add _ _ _⟩
lemma Integral.neg {x : F K} (hx : Integral x) : Integral (-x) := by
  obtain ⟨p, rfl⟩ := hx
  exact ⟨-p, map_neg _ _⟩
lemma Integral.sub {x y : F K} (hx : Integral x) (hy : Integral y) : Integral (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg
lemma Integral.mul {x y : F K} (hx : Integral x) (hy : Integral y) : Integral (x * y) := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  exact ⟨p * q, map_mul _ _ _⟩

@[simp] lemma reduction_zero : reduction (0 : F K) = 0 := by simp [reduction]
@[simp] lemma reduction_one : reduction (1 : F K) = 1 := by simp [reduction]
lemma reduction_add (x y : F K) : reduction (x + y) = reduction x + reduction y := by
  simp [reduction]
lemma reduction_mul {x y : F K} (hx : Integral x) (hy : Integral y) :
    reduction (x * y) = reduction x * reduction y := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  rw [← map_mul]
  have hc : ∀ s : PowerSeries K, reduction (HahnSeries.ofPowerSeries ℤ K s) =
      PowerSeries.constantCoeff s := by
    intro s
    simpa only [reduction, Int.natCast_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      (LaurentSeries.coeff_coe_powerSeries s 0)
  rw [hc, hc, hc, map_mul]

lemma normalize_vector {ι : Type*} [Fintype ι] (x : ι → F K) (hx : x ≠ 0) :
    ∃ (c : ι) (u : F K), u ≠ 0 ∧ (∀ i, Integral (u * x i)) ∧ u * x c = 1 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ (fun i => Valued.v (x i))
    ⟨j, Finset.mem_univ _⟩
  have hxc : x c ≠ 0 := by
    intro hz
    have hh := hc j (Finset.mem_univ _)
    rw [hz, map_zero] at hh
    exact hj ((Valuation.zero_iff _).mp (le_antisymm hh zero_le))
  refine ⟨c, (x c)⁻¹, inv_ne_zero hxc, ?_, inv_mul_cancel₀ hxc⟩
  intro i
  rw [integral_iff, mul_comm, ← div_eq_mul_inv, Valuation.map_div]
  apply (div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hxc))).mpr
  exact hc i (Finset.mem_univ _)

/-- Coefficientwise integrality, not an arbitrary sublattice. -/
def IntegralVector {ι : Type*} (x : ι → F K) : Prop := ∀ i, Integral (x i)

lemma IntegralVector.zero {ι : Type*} : IntegralVector (0 : ι → F K) := fun _ => integral_zero
lemma IntegralVector.add {ι : Type*} {x y : ι → F K}
    (hx : IntegralVector x) (hy : IntegralVector y) : IntegralVector (x + y) :=
  fun i => (hx i).add (hy i)
lemma IntegralVector.sub {ι : Type*} {x y : ι → F K}
    (hx : IntegralVector x) (hy : IntegralVector y) : IntegralVector (x - y) :=
  fun i => (hx i).sub (hy i)
lemma IntegralVector.smul {ι : Type*} {x : ι → F K} {a : F K}
    (ha : Integral a) (hx : IntegralVector x) : IntegralVector (a • x) :=
  fun i => ha.mul (hx i)

/-- A coordinate functional which is defined integrally on the full ambient
integral lattice. -/
def IntegralFunctional {ι : Type*} (f : (ι → F K) →ₗ[F K] F K) : Prop :=
  ∀ x, IntegralVector x → Integral (f x)

structure IntegralFrame {ι : Type*} (U : Submodule (F K) (ι → F K)) where
  length : ℕ
  vector : Fin length → (ι → F K)
  coordinate : Fin length → ((ι → F K) →ₗ[F K] F K)
  span_eq : Submodule.span (F K) (Set.range vector) = U
  vector_integral : ∀ j, IntegralVector (vector j)
  coordinate_integral : ∀ j, IntegralFunctional (coordinate j)
  pairing : ∀ i j, coordinate i (vector j) = if i = j then 1 else 0
  reduced_independent : LinearIndependent K (fun j => reduce (vector j))


/-- Valuation-adapted Gaussian elimination constructs an integral frame for
any Laurent-series subspace. The coordinate functionals guarantee saturation. -/
theorem exists_integralFrame {ι : Type*} [Fintype ι]
    (U : Submodule (F K) (ι → F K)) : Nonempty (IntegralFrame U) := by
  classical
  suffices ∀ k, ∀ U : Submodule (F K) (ι → F K),
      Module.finrank (F K) U = k → Nonempty (IntegralFrame U) from
    this _ U rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U hdim
    by_cases hU : U = ⊥
    · subst U
      exact ⟨{ length := 0
               vector := Fin.elim0
               coordinate := Fin.elim0
               span_eq := by simp
               vector_integral := fun j => Fin.elim0 j
               coordinate_integral := fun j => Fin.elim0 j
               pairing := fun i => Fin.elim0 i
               reduced_independent := linearIndependent_empty_type }⟩
    obtain ⟨v, hvU, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    obtain ⟨c, u, hu, hxint, hxc⟩ := normalize_vector v hv
    let x : ι → F K := u • v
    have hxU : x ∈ U := U.smul_mem u hvU
    have hxI : IntegralVector x := hxint
    have hxc' : x c = 1 := hxc
    let π : (ι → F K) →ₗ[F K] F K := LinearMap.proj c
    let W := U ⊓ LinearMap.ker π
    have hWU : W < U := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro he
      have hxW : x ∈ W := he.symm ▸ hxU
      have hh : x c = 0 := hxW.2
      exact one_ne_zero (hxc'.symm.trans hh)
    have hdimW : Module.finrank (F K) W < k := by
      rw [← hdim]
      exact Submodule.finrank_lt_finrank_of_lt hWU
    obtain ⟨b⟩ := ih _ hdimW W rfl
    have hbW : ∀ j, b.vector j ∈ W := by
      intro j
      exact b.span_eq.le (Submodule.subset_span ⟨j, rfl⟩)
    have hbc : ∀ j, b.vector j c = 0 := fun j => (hbW j).2
    let φ : Fin b.length → ((ι → F K) →ₗ[F K] F K) := fun j =>
      b.coordinate j - b.coordinate j x • π
    refine ⟨{ length := b.length + 1
              vector := Fin.cons x b.vector
              coordinate := Fin.cons π φ
              span_eq := ?_
              vector_integral := ?_
              coordinate_integral := ?_
              pairing := ?_
              reduced_independent := ?_ }⟩
    · apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        exact Fin.cases hxU (fun i => (hbW i).1) j
      · intro y hy
        have hr : y - y c • x ∈ W := by
          refine ⟨U.sub_mem hy (U.smul_mem _ hxU), ?_⟩
          change y c - y c * x c = 0
          simp [hxc']
        have hsub : W ≤ Submodule.span (F K) (Set.range (Fin.cons x b.vector)) := by
          apply le_trans b.span_eq.ge
          apply Submodule.span_mono
          rw [Fin.range_cons]
          exact Set.subset_insert x _
        have hxspan : x ∈ Submodule.span (F K) (Set.range (Fin.cons x b.vector)) :=
          Submodule.subset_span ⟨0, by simp⟩
        have hh := (Submodule.span (F K) (Set.range (Fin.cons x b.vector))).add_mem
          (hsub hr) ((Submodule.span (F K) (Set.range (Fin.cons x b.vector))).smul_mem (y c) hxspan)
        simpa only [sub_add_cancel] using hh
    · intro j
      exact Fin.cases hxI b.vector_integral j
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact fun y hy => hy c
      · intro y hy
        change Integral (b.coordinate i y - b.coordinate i x * y c)
        exact (b.coordinate_integral i y hy).sub
          ((b.coordinate_integral i x hxI).mul (hy c))
    · intro i j
      refine Fin.cases ?_ (fun a => ?_) i <;>
        refine Fin.cases ?_ (fun z => ?_) j
      · simp [π, hxc']
      · simp [π, hbc, Ne.symm (Fin.succ_ne_zero _)]
      · simp [φ, π, hxc']
      · simp [φ, π, hbc, b.pairing]
    · have he : (fun j : Fin (b.length + 1) => reduce ((Fin.cons x b.vector : Fin (b.length + 1) → (ι → F K)) j)) =
          Fin.cons (reduce x) (fun j => reduce (b.vector j)) := by
        funext j
        exact Fin.cases rfl (fun _ => rfl) j
      rw [he, linearIndependent_finCons]
      refine ⟨b.reduced_independent, ?_⟩
      have hsp : Submodule.span K (Set.range (fun j => reduce (b.vector j))) ≤
          LinearMap.ker (LinearMap.proj c : (ι → K) →ₗ[K] K) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        change reduction (b.vector j c) = 0
        rw [hbc, reduction_zero]
      intro hx
      have hh : reduction (x c) = 0 := hsp hx
      rw [hxc', reduction_one] at hh
      exact one_ne_zero hh

namespace IntegralFrame

variable {ι : Type*} {U : Submodule (F K) (ι → F K)} (b : IntegralFrame U)

lemma linearIndependent : LinearIndependent (F K) b.vector := by
  classical
  rw [linearIndependent_iff']
  intro s c hc j hj
  have hh := congrArg (b.coordinate j) hc
  simpa only [map_sum, map_smul, b.pairing, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, hj, ite_true, map_zero] using hh

lemma vector_mem (j : Fin b.length) : b.vector j ∈ U := by
  exact b.span_eq.le (Submodule.subset_span ⟨j, rfl⟩)

/-- Full integral-lattice saturation: every integral member has integral
basis coordinates, explicitly given by the constructed functionals. -/
lemma integral_coordinates (x : ι → F K) (hx : IntegralVector x) :
    ∀ j, Integral (b.coordinate j x) := fun j => b.coordinate_integral j x hx

lemma sum_coordinates (x : ι → F K) (hx : x ∈ U) :
    ∑ j, b.coordinate j x • b.vector j = x := by
  classical
  have hx := b.span_eq.ge hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (F K)).mp hx
  congr 1
  funext j
  simp only [map_sum, map_smul, b.pairing, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma length_eq_finrank : b.length = finrank (F K) U := by
  have hh := finrank_span_eq_card b.linearIndependent
  rw [b.span_eq] at hh
  simpa using hh.symm

end IntegralFrame

lemma integral_C (a : K) : Integral (HahnSeries.C a : F K) :=
  ⟨PowerSeries.C a, PowerSeries.coe_C a⟩

@[simp] lemma reduction_C (a : K) : reduction (HahnSeries.C a : F K) = a := by
  simp [reduction, HahnSeries.C_apply]

lemma reduce_sum {ι τ : Type*} (s : Finset τ) (v : τ → (ι → F K)) :
    reduce (∑ j ∈ s, v j) = ∑ j ∈ s, reduce (v j) := by
  ext i
  simp [reduce, reduction]

lemma reduce_smul {ι : Type*} {a : F K} {v : ι → F K}
    (ha : Integral a) (hv : IntegralVector v) :
    reduce (a • v) = reduction a • reduce v := by
  ext i
  exact reduction_mul ha (hv i)

lemma reduce_C_smul {ι : Type*} (a : K) (v : ι → F K) :
    reduce ((HahnSeries.C a : F K) • v) = a • reduce v := by
  ext i
  change reduction (HahnSeries.C a * v i) = a * reduction (v i)
  rw [HahnSeries.C_mul_eq_smul]
  rfl

/-- The reduction uses every integral member of U. -/
def ReducedSet {ι : Type*} (U : Submodule (F K) (ι → F K)) : Set (ι → K) :=
  { y | ∃ x ∈ U, IntegralVector x ∧ reduce x = y }

def reducedSubspace {ι : Type*} (U : Submodule (F K) (ι → F K)) : Submodule K (ι → K) :=
  Submodule.span K (ReducedSet U)

lemma reducedSet_eq_span {ι : Type*} {U : Submodule (F K) (ι → F K)}
    (b : IntegralFrame U) :
    ReducedSet U = (Submodule.span K (Set.range (fun j => reduce (b.vector j))) : Set (ι → K)) := by
  classical
  ext y
  constructor
  · rintro ⟨x, hxU, hxI, rfl⟩
    have he := congrArg reduce (b.sum_coordinates x hxU)
    rw [reduce_sum] at he
    simp_rw [reduce_smul (b.integral_coordinates x hxI _) (b.vector_integral _)] at he
    rw [← he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩)
  · intro hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hy
    refine ⟨∑ j, (HahnSeries.C (c j) : F K) • b.vector j, ?_, ?_, ?_⟩
    · exact U.sum_mem fun j _ => U.smul_mem _ (b.vector_mem j)
    · intro i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_induction _ _ (fun _ _ => Integral.add) integral_zero
      intro j _
      exact (integral_C _).mul (b.vector_integral j i)
    · rw [reduce_sum]
      simp_rw [reduce_C_smul]

lemma reducedSubspace_eq_span {ι : Type*} {U : Submodule (F K) (ι → F K)}
    (b : IntegralFrame U) :
    reducedSubspace U = Submodule.span K (Set.range (fun j => reduce (b.vector j))) := by
  rw [reducedSubspace, reducedSet_eq_span b, Submodule.span_eq]

/-- Full integral reduction preserves dimension. -/
theorem finrank_reducedSubspace {ι : Type*} [Fintype ι]
    (U : Submodule (F K) (ι → F K)) :
    finrank K (reducedSubspace U) = finrank (F K) U := by
  obtain ⟨b⟩ := exists_integralFrame U
  rw [reducedSubspace_eq_span b, finrank_span_eq_card b.reduced_independent,
    Fintype.card_fin, b.length_eq_finrank]


lemma Integral.order_nonneg {x : F K} (hx : Integral x) : 0 ≤ x.order := by
  by_cases hz : x = 0
  · simp [hz]
  apply (HahnSeries.le_order_iff_forall hz).mpr
  have hv := (integral_iff x).mp hx
  have hh : Valued.v x ≤ WithZero.exp (-(0 : ℤ)) := by simpa using hv
  exact (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).mp hh

lemma Integral.order_eq_zero {x : F K} (hx : Integral x) (hr : reduction x ≠ 0) :
    x.order = 0 :=
  le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hr) hx.order_nonneg

/-- Multiplication by t^a, written as its identical Laurent monomial. -/
def weightMap {ι : Type*} (w : ι → ℕ) : (ι → F K) →ₗ[F K] (ι → F K) where
  toFun x i := HahnSeries.single (w i : ℤ) 1 * x i
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

lemma weightMap_injective {ι : Type*} (w : ι → ℕ) :
    Function.Injective (weightMap (K := K) w) := by
  intro x y h
  funext i
  have he := congrFun h i
  change HahnSeries.single (w i : ℤ) (1 : K) * x i =
    HahnSeries.single (w i : ℤ) 1 * y i at he
  exact mul_left_cancel₀ (HahnSeries.single_ne_zero one_ne_zero) he

/-- The key valuation step of order reversal: an integral normalized input
having a nonzero low reduction cannot give a high leading output coefficient. -/
lemma weighted_high_reduction_zero {ι : Type*} (w : ι → ℕ) (A : ℕ)
    (x : ι → F K) (hx : IntegralVector x)
    (hlow : ∃ j, w j ≤ A ∧ reduction (x j) ≠ 0)
    (c : F K) (hc : c ≠ 0)
    (hy : IntegralVector (c • weightMap w x)) :
    ∀ i, A < w i → reduction ((c • weightMap w x) i) = 0 := by
  obtain ⟨j, hjA, hj⟩ := hlow
  have hxj : x j ≠ 0 := by intro he; simp [he] at hj
  have ht (i : ι) : (HahnSeries.single (w i : ℤ) (1 : K) : F K) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  have hj0 := (hy j).order_nonneg
  change 0 ≤ (c * (HahnSeries.single (w j : ℤ) 1 * x j)).order at hj0
  rw [HahnSeries.order_mul hc (mul_ne_zero (ht j) hxj),
    HahnSeries.order_mul (ht j) hxj, HahnSeries.order_single one_ne_zero,
    (hx j).order_eq_zero hj, add_zero] at hj0
  intro i hi
  by_cases hxi : x i = 0
  · simp [weightMap, hxi, reduction]
  change (c * (HahnSeries.single (w i : ℤ) 1 * x i)).coeff 0 = 0
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hc (mul_ne_zero (ht i) hxi),
    HahnSeries.order_mul (ht i) hxi, HahnSeries.order_single one_ne_zero]
  have hxi0 := (hx i).order_nonneg
  omega

/-- Low coordinates detect reduction throughout U. This controls its full
integral image lattice, not only the images of an arbitrary integral basis. -/
theorem reduction_weighted_supported {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (A : ℕ) (U : Submodule (F K) (ι → F K))
    (hdetect : ∀ x ∈ U, IntegralVector x →
      (∀ i, w i ≤ A → reduction (x i) = 0) → reduce x = 0)
    (y : ι → F K) (hyU : y ∈ U.map (weightMap w)) (hyI : IntegralVector y) :
    ∀ i, A < w i → reduction (y i) = 0 := by
  classical
  obtain ⟨x, hxU, rfl⟩ := hyU
  by_cases hx : x = 0
  · subst x
    simp [weightMap, reduction]
  obtain ⟨c, u, hu, hnI, hnc⟩ := normalize_vector x hx
  have hnU : u • x ∈ U := U.smul_mem u hxU
  have hnI' : IntegralVector (u • x) := hnI
  have hr : reduce (u • x) ≠ 0 := by
    intro he
    have hh := congrFun he c
    change reduction (u * x c) = 0 at hh
    rw [hnc, reduction_one] at hh
    exact one_ne_zero hh
  have hd : ∃ j, w j ≤ A ∧ reduction ((u • x) j) ≠ 0 := by
    by_contra! hh
    exact hr (hdetect _ hnU hnI' hh)
  have he : u⁻¹ • weightMap w (u • x) = weightMap w x := by
    rw [map_smul, smul_smul, inv_mul_cancel₀ hu, one_smul]
  exact he ▸ weighted_high_reduction_zero w A (u • x) hnI' hd u⁻¹
    (inv_ne_zero hu) (he.symm ▸ hyI)


lemma exists_independent_subfamily {V : Type*} [AddCommGroup V] [Module K V]
    {h : ℕ} (v : Fin h → V) :
    ∃ (k : ℕ) (a : Fin k → Fin h), Function.Injective a ∧
      Submodule.span K (Set.range (v ∘ a)) = Submodule.span K (Set.range v) ∧
      LinearIndependent K (v ∘ a) := by
  classical
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' K v
  let : Fintype κ := Fintype.ofInjective a ha
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, a ∘ e, ha.comp e.injective, ?_, hi.comp e e.injective⟩
  have he : Set.range (v ∘ a ∘ e) = Set.range (v ∘ a) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨e j, rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨r, rfl⟩ := e.surjective j
      exact ⟨r, rfl⟩
  change Submodule.span K (Set.range (v ∘ a ∘ e)) = _
  rw [he, hs]

def IntegralFrame.subframe {ι : Type*} {U : Submodule (F K) (ι → F K)}
    (b : IntegralFrame U) {k : ℕ} (a : Fin k → Fin b.length)
    (ha : Function.Injective a) :
    IntegralFrame (Submodule.span (F K) (Set.range (b.vector ∘ a))) where
  length := k
  vector := b.vector ∘ a
  coordinate := b.coordinate ∘ a
  span_eq := rfl
  vector_integral := fun j => b.vector_integral (a j)
  coordinate_integral := fun j => b.coordinate_integral (a j)
  pairing := by
    intro i j
    simp only [Function.comp_apply, b.pairing, ha.eq_iff]
  reduced_independent := b.reduced_independent.comp a ha

lemma reducedSubspace_mono {ι : Type*} {U V : Submodule (F K) (ι → F K)}
    (h : U ≤ V) : reducedSubspace U ≤ reducedSubspace V := by
  apply Submodule.span_mono
  rintro y ⟨x, hx, hI, rfl⟩
  exact ⟨x, h hx, hI, rfl⟩

/-- Choose an integral-lattice subspace on whose reduction a specified
projection is injective, of dimension equal to that projection's rank. -/
theorem exists_projection_subspace {ι : Type*} [Fintype ι]
    {V : Type*} [AddCommGroup V] [Module K V]
    (U : Submodule (F K) (ι → F K)) (P : (ι → K) →ₗ[K] V) :
    ∃ U' : Submodule (F K) (ι → F K), U' ≤ U ∧
      finrank (F K) U' = finrank K ((reducedSubspace U).map P) ∧
      ∀ x ∈ U', IntegralVector x → P (reduce x) = 0 → reduce x = 0 := by
  classical
  obtain ⟨b⟩ := exists_integralFrame U
  obtain ⟨k, a, ha, hs, hi⟩ := exists_independent_subfamily (K := K)
    (fun j => P (reduce (b.vector j)))
  let b' := b.subframe a ha
  let U' := Submodule.span (F K) (Set.range (b.vector ∘ a))
  refine ⟨U', ?_, ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact b.vector_mem (a j)
  · rw [reducedSubspace_eq_span b, Submodule.map_span, ← Set.range_comp]
    change finrank (F K) U' = finrank K (Submodule.span K
      (Set.range (fun j => P (reduce (b.vector j)))))
    rw [← hs, finrank_span_eq_card hi, Fintype.card_fin]
    exact b'.length_eq_finrank.symm
  · intro x hxU hxI hxP
    have hx : reduce x ∈ Submodule.span K (Set.range (fun j => reduce (b'.vector j))) := by
      change reduce x ∈ (Submodule.span K (Set.range (fun j => reduce (b'.vector j))) : Set (ι → K))
      rw [← reducedSet_eq_span b']
      exact ⟨x, hxU, hxI, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    have hh : ∑ j, c j • (P (reduce (b.vector (a j)))) = 0 := by
      rw [← hxP, ← hc, map_sum]
      simp only [map_smul]
      rfl
    have hz := (Fintype.linearIndependent_iff.mp hi) c hh
    rw [← hc]
    apply Finset.sum_eq_zero
    intro i _
    have hci : c i = 0 := hz i
    rw [hci, zero_smul]

/-- Low coordinate projection and its complementary support subspace. -/
def lowProjection {ι : Type*} (w : ι → ℕ) (A : ℕ) :
    (ι → K) →ₗ[K] ({i : ι // w i ≤ A} → K) where
  toFun x i := x i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def lowSupported {ι : Type*} (w : ι → ℕ) (A : ℕ) : Submodule K (ι → K) where
  carrier := {x | ∀ i, A < w i → x i = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; simp [hx i hi, hy i hi]
  smul_mem' := by intro c x hx i hi; simp [hx i hi]

lemma finrank_map_injective {L : Type*} [Field L] {V W : Type*}
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (f : V →ₗ[L] W) (hf : Function.Injective f) (U : Submodule L V) :
    finrank L (U.map f) = finrank L U := by
  have he : (f.domRestrict U).range = U.map f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  rw [← he]
  exact LinearMap.finrank_range_of_inj (hf.comp Subtype.val_injective)

/-- Filtration version of order reversal, before a constant coordinate change.
This uses the whole integral lattice on both sides. -/
theorem weighted_filtration_rank {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (A : ℕ) (U : Submodule (F K) (ι → F K))
    (W : Submodule (F K) (ι → F K)) (hW : U.map (weightMap w) ≤ W) :
    finrank K ((reducedSubspace U).map (lowProjection w A)) ≤
      finrank K ↥(reducedSubspace W ⊓ lowSupported w A) := by
  obtain ⟨U', hU, hdim, hdetect⟩ := exists_projection_subspace U (lowProjection w A)
  have hs : reducedSubspace (U'.map (weightMap w)) ≤ lowSupported w A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hyU, hyI, rfl⟩
    apply reduction_weighted_supported w A U' ?_ y hyU hyI
    intro x hx hxI hh
    apply hdetect x hx hxI
    funext i
    exact hh i i.property
  have hw : reducedSubspace (U'.map (weightMap w)) ≤ reducedSubspace W :=
    reducedSubspace_mono ((Submodule.map_mono hU).trans hW)
  have hh := Submodule.finrank_mono (le_inf hw hs)
  rw [finrank_reducedSubspace, finrank_map_injective _ (weightMap_injective w), hdim] at hh
  exact hh


section ConstantChanges
variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

def liftMap (P : (ι → K) →ₗ[K] (κ → K)) : (ι → F K) →ₗ[F K] (κ → F K) :=
  Matrix.toLin' ((LinearMap.toMatrix' P).map HahnSeries.C)

lemma liftMap_apply.{v_1, v_2, v_3} {K : Type v_1} [Field K]
  {ι : Type v_2} {κ : Type v_3} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (P : (ι → K) →ₗ[K] κ → K) (x : ι → RationalHitting.LaurentReduction.F K) (j : κ) :
  (RationalHitting.LaurentReduction.liftMap P) x j =
    ∑ i, HahnSeries.C (LinearMap.toMatrix' P j i) * x i := rfl

lemma liftMap_comp.{v_1, v_2, v_3, v_4} {K : Type v_1} [Field K]
  {ι : Type v_2} {κ : Type v_3} {τ : Type v_4} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Fintype τ] [DecidableEq τ] (P : (κ → K) →ₗ[K] τ → K)
  (Q : (ι → K) →ₗ[K] κ → K) :
  RationalHitting.LaurentReduction.liftMap (P ∘ₗ Q) =
    RationalHitting.LaurentReduction.liftMap P ∘ₗ RationalHitting.LaurentReduction.liftMap Q := by
  simp only [liftMap, LinearMap.toMatrix'_comp, Matrix.map_mul, Matrix.toLin'_mul]

lemma liftMap_id : liftMap (LinearMap.id : (ι → K) →ₗ[K] (ι → K)) = LinearMap.id := by
  simp only [liftMap, LinearMap.toMatrix'_id, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.toLin'_one]

lemma liftMap_integral (P : (ι → K) →ₗ[K] (κ → K)) {x : ι → F K}
    (hx : IntegralVector x) : IntegralVector (liftMap P x) := by
  intro j
  rw [liftMap_apply]
  apply Finset.sum_induction _ _ (fun _ _ => Integral.add) integral_zero
  intro i _
  exact (integral_C _).mul (hx i)

lemma reduction_liftMap.{v_1, v_2, v_3} {K : Type v_1} [Field K]
  {ι : Type v_2} {κ : Type v_3} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (P : (ι → K) →ₗ[K] κ → K) (x : ι → RationalHitting.LaurentReduction.F K) :
  RationalHitting.LaurentReduction.reduce ((RationalHitting.LaurentReduction.liftMap P) x) =
    P (RationalHitting.LaurentReduction.reduce x) := by
  have hc (a : K) (z : F K) : reduction (HahnSeries.C a * z) = a * reduction z := by
    rw [HahnSeries.C_mul_eq_smul]; rfl
  funext j
  conv_rhs => rw [← Matrix.toLin'_toMatrix' P]
  change reduction (∑ i, HahnSeries.C (LinearMap.toMatrix' P j i) * x i) = _
  simp only [reduction, HahnSeries.coeff_sum] -- constant multiplication commutes with reduction
  change (∑ i, reduction (HahnSeries.C (LinearMap.toMatrix' P j i) * x i)) = _
  simp only [hc]
  rfl

def liftEquiv (E : (ι → K) ≃ₗ[K] (κ → K)) : (ι → F K) ≃ₗ[F K] (κ → F K) :=
  { liftMap E.toLinearMap with
    invFun := liftMap E.symm.toLinearMap
    left_inv := by
      intro x
      have he := liftMap_comp E.symm.toLinearMap E.toLinearMap
      have hh : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id := by ext x; simp
      rw [hh, liftMap_id] at he
      exact (LinearMap.congr_fun he x).symm
    right_inv := by
      intro x
      have he := liftMap_comp E.toLinearMap E.symm.toLinearMap
      have hh : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [hh, liftMap_id] at he
      exact (LinearMap.congr_fun he x).symm }

@[simp] lemma liftEquiv_toLinearMap (E : (ι → K) ≃ₗ[K] (κ → K)) :
    (liftEquiv E).toLinearMap = liftMap E.toLinearMap := rfl

lemma liftEquiv_symm (E : (ι → K) ≃ₗ[K] (κ → K)) :
    (liftEquiv E).symm = liftEquiv E.symm := by
  ext x j
  rfl

lemma integral_liftEquiv_iff (E : (ι → K) ≃ₗ[K] (κ → K)) (x : ι → F K) :
    IntegralVector (liftEquiv E x) ↔ IntegralVector x := by
  constructor
  · intro h
    have hh := liftMap_integral E.symm.toLinearMap h
    change IntegralVector ((liftEquiv E).symm (liftEquiv E x)) at hh
    simpa using hh
  · exact liftMap_integral E.toLinearMap

lemma reducedSubspace_liftEquiv (E : (ι → K) ≃ₗ[K] (κ → K))
    (U : Submodule (F K) (ι → F K)) :
    reducedSubspace (U.map (liftEquiv E).toLinearMap) =
      (reducedSubspace U).map E.toLinearMap := by
  rw [reducedSubspace, reducedSubspace, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨z, ⟨x, hxU, rfl⟩, hzI, rfl⟩
    have hxI := (integral_liftEquiv_iff E x).mp hzI
    exact ⟨reduce x, ⟨x, hxU, hxI, rfl⟩, (reduction_liftMap E.toLinearMap x).symm⟩
  · rintro ⟨z, ⟨x, hxU, hxI, rfl⟩, rfl⟩
    exact ⟨liftEquiv E x, ⟨x, hxU, rfl⟩, liftMap_integral E.toLinearMap hxI,
      reduction_liftMap E.toLinearMap x⟩

end ConstantChanges


/-- Constant coordinates on the input and output may differ (Taylor on the
input, reverse Taylor on the output in the application). -/
def conjugatedWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ein Eout : (ι → K) ≃ₗ[K] (ι → K)) (w : ι → ℕ) :
    (ι → F K) →ₗ[F K] (ι → F K) :=
  (liftEquiv Eout).symm.toLinearMap.comp
    ((weightMap w).comp (liftEquiv Ein).toLinearMap)

lemma conjugatedWeight_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ein Eout : (ι → K) ≃ₗ[K] (ι → K)) (w : ι → ℕ) :
    Function.Injective (conjugatedWeight Ein Eout w) :=
  (liftEquiv Eout).symm.injective.comp ((weightMap_injective w).comp (liftEquiv Ein).injective)

theorem conjugated_filtration_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ein Eout : (ι → K) ≃ₗ[K] (ι → K)) (w : ι → ℕ) (A : ℕ)
    (U W : Submodule (F K) (ι → F K))
    (hW : U.map (conjugatedWeight Ein Eout w) ≤ W) :
    finrank K (((reducedSubspace U).map Ein.toLinearMap).map (lowProjection w A)) ≤
      finrank K ↥((reducedSubspace W).map Eout.toLinearMap ⊓ lowSupported w A) := by
  have hh : (U.map (liftEquiv Ein).toLinearMap).map (weightMap w) ≤
      W.map (liftEquiv Eout).toLinearMap := by
    rintro y ⟨z, ⟨x, hxU, rfl⟩, rfl⟩
    refine ⟨conjugatedWeight Ein Eout w x, hW ⟨x, hxU, rfl⟩, ?_⟩
    exact (liftEquiv Eout).apply_symm_apply _
  have h := weighted_filtration_rank w A (U.map (liftEquiv Ein).toLinearMap)
    (W.map (liftEquiv Eout).toLinearMap) hh
  rwa [reducedSubspace_liftEquiv, reducedSubspace_liftEquiv] at h

lemma finrank_map_add_finrank_inf_ker {L : Type*} [Field L] {V W : Type*}
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (f : V →ₗ[L] W) (U : Submodule L V) [FiniteDimensional L U] :
    finrank L (U.map f) + finrank L ↥(U ⊓ f.ker) = finrank L U := by
  have hr : (f.domRestrict U).range = U.map f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hk : ((f.domRestrict U).ker).map U.subtype = U ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
    · rintro ⟨hx, hf⟩; exact ⟨⟨x, hx⟩, hf, rfl⟩
  have hd := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [hr, ← finrank_map_injective U.subtype Subtype.val_injective, hk] at hd
  exact hd

end
end RationalHitting.LaurentReduction

end OAI

end

-- OAI/Computability/RationalHitting/SmallExpansion.lean
section

namespace OAI

namespace RationalHitting.SmallExpansion
open Module Polynomial
open scoped BigOperators
open LaurentReduction Expansion
noncomputable section
variable {K : Type*} [Field K]

/-- The coefficient realization of P_M(K), with its exact degree bound. -/
def polynomialMap (M : ℕ) : (Fin M → K) →ₗ[K] K[X] :=
  (Polynomial.degreeLT K M).subtype.comp (Polynomial.degreeLTEquiv K M).symm.toLinearMap

lemma polynomialMap_injective (M : ℕ) : Function.Injective (polynomialMap (K := K) M) :=
  Subtype.val_injective.comp (Polynomial.degreeLTEquiv K M).symm.injective

@[simp] lemma polynomialMap_coeff (M : ℕ) (x : Fin M → K) (j : Fin M) :
    (polynomialMap M x).coeff j = x j := by
  exact congrFun ((Polynomial.degreeLTEquiv K M).apply_symm_apply x) j

lemma polynomialMap_mem (M : ℕ) (x : Fin M → K) :
    polynomialMap M x ∈ Polynomial.degreeLT K M :=
  ((Polynomial.degreeLTEquiv K M).symm x).property

lemma polynomialMap_coeff_high (M : ℕ) (x : Fin M → K) (j : ℕ) (hj : M ≤ j) :
    (polynomialMap M x).coeff j = 0 := by
  apply coeff_eq_zero_of_degree_lt
  exact (Polynomial.mem_degreeLT.mp (polynomialMap_mem M x)).trans_le (by exact_mod_cast hj)

def polynomialSpace {M : ℕ} (V : Submodule K (Fin M → K)) : Submodule K K[X] :=
  V.map (polynomialMap M)

lemma finrank_polynomialSpace {M : ℕ} (V : Submodule K (Fin M → K)) :
    finrank K (polynomialSpace V) = finrank K V :=
  finrank_map_injective _ (polynomialMap_injective M) V

lemma polynomialSpace_bound {M : ℕ} (V : Submodule K (Fin M → K)) :
    ∀ f ∈ polynomialSpace V, f ≠ 0 → f.natDegree < M := by
  rintro f ⟨x, hx, rfl⟩ hn
  exact (natDegree_lt_iff_degree_lt hn).mpr (Polynomial.mem_degreeLT.mp (polynomialMap_mem M x))

def taylorCoordinates (M : ℕ) (a : K) : (Fin M → K) ≃ₗ[K] (Fin M → K) :=
  (Polynomial.degreeLTEquiv K M).symm.trans
    ((Polynomial.taylorLinearEquiv a M).trans (Polynomial.degreeLTEquiv K M))

lemma taylorCoordinates_apply (M : ℕ) (a : K) (x : Fin M → K) (j : Fin M) :
    taylorCoordinates M a x j = (taylor a (polynomialMap M x)).coeff j := rfl

def reverseCoordinates (M : ℕ) : (Fin M → K) ≃ₗ[K] (Fin M → K) where
  toFun x j := x j.rev
  invFun x j := x j.rev
  left_inv := by intro x; funext j; simp
  right_inv := by intro x; funext j; simp
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def reverseTaylorCoordinates (M : ℕ) (a : K) : (Fin M → K) ≃ₗ[K] (Fin M → K) :=
  (taylorCoordinates M a).trans (reverseCoordinates M)

/-- The reverse-Taylor test on bounded-degree polynomials multiplies each
Taylor coefficient by t^a and places it in output degree M-1-a. -/
def testMap (M : ℕ) (a : K) : (Fin M → F K) →ₗ[F K] (Fin M → F K) :=
  conjugatedWeight (taylorCoordinates M a) (reverseTaylorCoordinates M a) Fin.val

lemma testMap_injective (M : ℕ) (a : K) : Function.Injective (testMap M a) :=
  conjugatedWeight_injective _ _ _

/-- Kernel of the low Taylor projection is precisely the vanishing filtration. -/
lemma map_taylor_projection_kernel (M : ℕ) (a : K) (A : ℕ)
    (V : Submodule K (Fin M → K)) :
    (V ⊓ ((lowProjection Fin.val A).comp (taylorCoordinates M a).toLinearMap).ker).map
      (polynomialMap M) = vanishingFiltration (polynomialSpace V) a (A+1) := by
  ext f
  constructor
  · rintro ⟨x, ⟨hxV, hx⟩, rfl⟩
    refine ⟨⟨x, hxV, rfl⟩, ?_⟩
    intro j hj
    by_cases hjM : j < M
    · have he := congrFun hx (⟨⟨j, hjM⟩, by change j ≤ A; omega⟩ : {i : Fin M // i.val ≤ A})
      exact he
    · apply coeff_eq_zero_of_degree_lt
      have hdeg := Polynomial.mem_degreeLT.mp (polynomialMap_mem M x)
      rw [degree_taylor]
      exact hdeg.trans_le (by exact_mod_cast (Nat.le_of_not_gt hjM))
  · rintro ⟨⟨x, hxV, rfl⟩, hx⟩
    refine ⟨x, ⟨hxV, ?_⟩, rfl⟩
    change (lowProjection Fin.val A) (taylorCoordinates M a x) = 0
    funext j
    exact hx j.val.val (by have := j.property; omega)

/-- The output-side low reverse coordinates mean high ordinary Taylor order. -/
lemma map_reverseTaylor_lowSupported (M : ℕ) (a : K) (A : ℕ)
    (V : Submodule K (Fin M → K)) :
    ((V.map (reverseTaylorCoordinates M a).toLinearMap) ⊓ lowSupported Fin.val A).map
      ((polynomialMap M).comp (reverseTaylorCoordinates M a).symm.toLinearMap) =
      vanishingFiltration (polynomialSpace V) a (M-1-A) := by
  ext f
  constructor
  · rintro ⟨y, ⟨⟨x, hxV, rfl⟩, hy⟩, rfl⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    refine ⟨⟨x, hxV, rfl⟩, ?_⟩
    intro j hj
    have hjM : j < M := by omega
    have hh := hy (Fin.rev ⟨j, hjM⟩) (by simp only [Fin.val_rev]; omega)
    change taylorCoordinates M a x ((Fin.rev ⟨j, hjM⟩).rev) = 0 at hh
    simpa only [Fin.rev_rev, taylorCoordinates_apply] using hh
  · rintro ⟨⟨x, hxV, rfl⟩, hx⟩
    refine ⟨reverseTaylorCoordinates M a x, ⟨⟨x, hxV, rfl⟩, ?_⟩, ?_⟩
    · intro j hj
      change taylorCoordinates M a x j.rev = 0
      exact hx j.rev.val (by simp only [Fin.val_rev]; omega)
    · simp


lemma finrank_lowTaylor (M : ℕ) (a : K) (A : ℕ)
    (V : Submodule K (Fin M → K)) {h : ℕ}
    (b : Basis (Fin h) K (polynomialSpace V))
    (hb : Function.Injective (fun j => (b j : K[X]).rootMultiplicity a)) :
    finrank K ((V.map (taylorCoordinates M a).toLinearMap).map (lowProjection Fin.val A)) =
      Fintype.card {j : Fin h // (b j : K[X]).rootMultiplicity a ≤ A} := by
  classical
  have hd := finrank_map_add_finrank_inf_ker
    ((lowProjection Fin.val A).comp (taylorCoordinates M a).toLinearMap) V
  have hk := finrank_map_injective (polynomialMap M) (polynomialMap_injective M)
    (V ⊓ ((lowProjection Fin.val A).comp (taylorCoordinates M a).toLinearMap).ker)
  rw [map_taylor_projection_kernel, finrank_vanishingFiltration b a hb] at hk
  have hdim : finrank K V = h := by
    rw [← finrank_polynomialSpace, Module.finrank_eq_card_basis b, Fintype.card_fin]
  rw [Submodule.map_comp, ← hk, hdim] at hd
  have hc : Fintype.card {j : Fin h // (b j : K[X]).rootMultiplicity a ≤ A} +
      Fintype.card {j : Fin h // A+1 ≤ (b j : K[X]).rootMultiplicity a} = h := by
    simp only [Fintype.card_subtype, Nat.add_one_le_iff, ← not_le]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin h => (b j : K[X]).rootMultiplicity a ≤ A)
  omega

lemma finrank_reverseTaylor (M : ℕ) (a : K) (A : ℕ)
    (V : Submodule K (Fin M → K)) {h : ℕ}
    (b : Basis (Fin h) K (polynomialSpace V))
    (hb : Function.Injective (fun j => (b j : K[X]).rootMultiplicity a)) :
    finrank K ↥((V.map (reverseTaylorCoordinates M a).toLinearMap) ⊓ lowSupported Fin.val A) =
      Fintype.card {j : Fin h // M-1-A ≤ (b j : K[X]).rootMultiplicity a} := by
  rw [← finrank_map_injective ((polynomialMap M).comp (reverseTaylorCoordinates M a).symm.toLinearMap)
    ((polynomialMap_injective M).comp (reverseTaylorCoordinates M a).symm.injective),
    map_reverseTaylor_lowSupported, finrank_vanishingFiltration b a hb]

/-- The rank form of order reversal, at every threshold. -/
theorem order_reversal_counts (M : ℕ) (a : K) (A : ℕ)
    (U W : Submodule (F K) (Fin M → F K)) (hW : U.map (testMap M a) ≤ W)
    {k l : ℕ} (b : Basis (Fin k) K (polynomialSpace (reducedSubspace U)))
    (c : Basis (Fin l) K (polynomialSpace (reducedSubspace W)))
    (hb : Function.Injective (fun j => (b j : K[X]).rootMultiplicity a))
    (hc : Function.Injective (fun j => (c j : K[X]).rootMultiplicity a)) :
    Fintype.card {j : Fin k // (b j : K[X]).rootMultiplicity a ≤ A} ≤
      Fintype.card {j : Fin l // M-1-A ≤ (c j : K[X]).rootMultiplicity a} := by
  have hh := conjugated_filtration_rank (taylorCoordinates M a) (reverseTaylorCoordinates M a)
    Fin.val A U W hW
  rwa [finrank_lowTaylor M a A _ b hb, finrank_reverseTaylor M a A _ c hc] at hh

/-- Counting all thresholds counts each order with its exact multiplicity. -/
lemma sum_threshold_counts {h : ℕ} (d : Fin h → ℕ) (L : ℕ) :
    (∑ A ∈ Finset.range L, Fintype.card {j : Fin h // d j ≤ A}) =
      ∑ j, (L - d j) := by
  classical
  simp only [Fintype.card_subtype]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have he : (Finset.range L).filter (fun A => d j ≤ A) = Finset.Ico (d j) L := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  rw [← Finset.card_filter, he, Nat.card_Ico]

lemma sum_reversed_counts {h : ℕ} (d : Fin h → ℕ) (L : ℕ) (hd : ∀ j, d j ≤ L) :
    (∑ A ∈ Finset.range L, Fintype.card {j : Fin h // L-A ≤ d j}) = ∑ j, d j := by
  have he : ∀ A, (fun j : Fin h => L-A ≤ d j) = (fun j : Fin h => L-d j ≤ A) := by
    intro A
    funext j
    exact propext (by omega)
  simp_rw [he]
  rw [sum_threshold_counts]
  apply Finset.sum_congr rfl
  intro j _
  have := hd j
  omega

/-- Summation of order reversal, without selecting incompatible auxiliary
subspaces: all inequalities concern the fixed filtration of the same W. -/
theorem order_reversal_sum (M : ℕ) (a : K)
    (U W : Submodule (F K) (Fin M → F K)) (hW : U.map (testMap M a) ≤ W)
    {k l : ℕ} (b : Basis (Fin k) K (polynomialSpace (reducedSubspace U)))
    (c : Basis (Fin l) K (polynomialSpace (reducedSubspace W)))
    (hb : Function.Injective (fun j => (b j : K[X]).rootMultiplicity a))
    (hc : Function.Injective (fun j => (c j : K[X]).rootMultiplicity a)) :
    k * (M-1) ≤ (∑ j, (b j : K[X]).rootMultiplicity a) +
      (∑ j, (c j : K[X]).rootMultiplicity a) := by
  classical
  have hbd : ∀ j, (b j : K[X]).rootMultiplicity a ≤ M-1 := by
    intro j
    have hle : (b j : K[X]).rootMultiplicity a ≤ (b j : K[X]).natDegree := by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      exact (natTrailingDegree_le_natDegree _).trans (le_of_eq (natDegree_taylor _ _))
    apply hle.trans
    have hh := polynomialSpace_bound (reducedSubspace U) _ (b j).property
      (fun hz => b.ne_zero j (Subtype.ext hz))
    omega
  have hcd : ∀ j, (c j : K[X]).rootMultiplicity a ≤ M-1 := by
    intro j
    have hle : (c j : K[X]).rootMultiplicity a ≤ (c j : K[X]).natDegree := by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      exact (natTrailingDegree_le_natDegree _).trans (le_of_eq (natDegree_taylor _ _))
    apply hle.trans
    have hh := polynomialSpace_bound (reducedSubspace W) _ (c j).property
      (fun hz => c.ne_zero j (Subtype.ext hz))
    omega
  have hh := Finset.sum_le_sum (s := Finset.range (M-1))
    (fun A _ => order_reversal_counts M a A U W hW b c hb hc)
  rw [sum_threshold_counts, sum_reversed_counts _ _ hcd] at hh
  have he : (∑ j, (M-1 - (b j : K[X]).rootMultiplicity a)) +
      (∑ j, (b j : K[X]).rootMultiplicity a) = k * (M-1) := by
    rw [← Finset.sum_add_distrib]
    simp only [Nat.sub_add_cancel (hbd _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  omega


lemma sum_fin_val_le_square (h : ℕ) : (∑ j : Fin h, j.val) ≤ h*h := by
  calc
    _ ≤ ∑ _j : Fin h, h := Finset.sum_le_sum fun j _ => Nat.le_of_lt j.isLt
    _ = h*h := by simp

lemma expansion_numeric (w B M N k l : ℕ) (hw : 1 ≤ w) (hN : 1 ≤ N)
    (hMN : M = N + 2*w^3*B) (hk : 1 ≤ k) (hkB : k ≤ B)
    (hh : w * (k*(M-1)) ≤ k*(N-1) + w*(∑ j : Fin k, j.val) +
      (l*(M-1) + w*(∑ j : Fin l, j.val))) :
    (w-1)*k < l := by
  by_contra! hl
  have hk2 := sum_fin_val_le_square k
  have hl2 := sum_fin_val_le_square l
  have hh' : w*(k*(M-1)) ≤ k*(N-1) + w*(k*k) +
      (l*(M-1) + w*(l*l)) := by
    exact hh.trans (by gcongr)
  have hgap : M-1 = N-1 + 2*w^3*B := by omega
  have hw' : w-1+1 = w := by omega
  have hmul := Nat.mul_le_mul_right (M-1) hl
  have hlSq : l*l ≤ ((w-1)*k)*((w-1)*k) := Nat.mul_self_le_mul_self hl
  have hwSq : (w-1)*(w-1)+1 ≤ w*w := by nlinarith
  have hsq : k*k + l*l ≤ w*w*(k*k) := by
    have hm := Nat.mul_le_mul_right (k*k) hwSq
    nlinarith
  have hkSq : k*k ≤ B*k := Nat.mul_le_mul_right k hkB
  have hfinal : w*(k*k + l*l) ≤ w^3*B*k := by
    calc
      _ ≤ w*(w*w*(k*k)) := Nat.mul_le_mul_left w hsq
      _ ≤ w*(w*w*(B*k)) := by gcongr
      _ = w^3*B*k := by ring
  have hB : 0 < B := by omega
  have hpos : 0 < w^3*B*k := by positivity
  have hbase : k*(M-1) ≤ k*(N-1)+w*(k*k+l*l) := by
    have he : w*(k*(M-1)) = k*(M-1) + (w-1)*k*(M-1) := by
      calc
        _ = (1+(w-1))*(k*(M-1)) := by congr 1; omega
        _ = _ := by ring
    have hb : w*(k*(M-1)) ≤ k*(N-1)+w*(k*k+l*l)+(w-1)*k*(M-1) := by
      calc
        _ ≤ k*(N-1)+w*(k*k)+((w-1)*k*(M-1)+w*(l*l)) :=
          hh'.trans (by gcongr)
        _ = _ := by ring
    rw [he] at hb
    exact Nat.le_of_add_le_add_right hb
  have hneed : k*(2*w^3*B) ≤ w*(k*k+l*l) := by
    rw [hgap] at hbase
    nlinarith only [hbase]
  nlinarith

lemma reduced_degree_bound {M N : ℕ} (U : Submodule (F K) (Fin M → F K))
    (hU : ∀ x ∈ U, ∀ j : Fin M, N ≤ j.val → x j = 0) :
    ∀ f ∈ polynomialSpace (reducedSubspace U), f ≠ 0 → f.natDegree < N := by
  have hr : ∀ y ∈ reducedSubspace U, ∀ j : Fin M, N ≤ j.val → y j = 0 := by
    intro y hy
    obtain ⟨b⟩ := exists_integralFrame U
    have hyy : y ∈ ReducedSet U := by
      rw [reducedSet_eq_span b]
      rwa [reducedSubspace_eq_span b] at hy
    obtain ⟨x, hx, hI, rfl⟩ := hyy
    intro j hj
    simp only [reduce, hU x hx j hj, reduction_zero]
  rintro f ⟨x, hx, rfl⟩ hn
  apply (natDegree_lt_iff_degree_lt hn).mpr
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  by_cases hjM : j < M
  · exact (polynomialMap_coeff M x ⟨j, hjM⟩).trans (hr x hx ⟨j, hjM⟩ hj)
  · exact polynomialMap_coeff_high M x j (Nat.le_of_not_gt hjM)

/-- Small-subspace expansion in monomial coordinates in a common output space.
The input subspace is restricted to degrees < N, not changed by padding. -/

theorem small_expansion [CharZero K] (w B M N : ℕ) (hw : 1 ≤ w) (hN : 1 ≤ N)
    (hMN : M = N + 2*w^3*B) (points : Fin w → K) (hp : Function.Injective points)
    (U W : Submodule (F K) (Fin M → F K))
    (hU : ∀ x ∈ U, ∀ j : Fin M, N ≤ j.val → x j = 0)
    (hW : ∀ i, U.map (testMap M (points i)) ≤ W)
    (hk : 1 ≤ finrank (F K) U) (hkB : finrank (F K) U ≤ B) :
    (w-1) * finrank (F K) U < finrank (F K) W := by
  classical
  let k := finrank (F K) U
  let l := finrank (F K) W
  let V := polynomialSpace (reducedSubspace U)
  let Z := polynomialSpace (reducedSubspace W)
  let : Module.Finite K V := by
    dsimp [V, polynomialSpace]
    exact Module.Finite.map (reducedSubspace U) (polynomialMap M)
  let : Module.Finite K Z := by
    dsimp [Z, polynomialSpace]
    exact Module.Finite.map (reducedSubspace W) (polynomialMap M)
  have hVdim : finrank K V = k := by
    rw [finrank_polynomialSpace, finrank_reducedSubspace]
  have hZdim : finrank K Z = l := by
    rw [finrank_polynomialSpace, finrank_reducedSubspace]
  let b : Basis (Fin k) K V := (Module.finBasis K V).reindex (finCongr hVdim)
  let c : Basis (Fin l) K Z := (Module.finBasis K Z).reindex (finCongr hZdim)
  have hV := reduced_degree_bound U hU
  have hZ := polynomialSpace_bound (reducedSubspace W)
  choose be hbe using (fun i : Fin w => exists_echelon_basis_at N V b hV (points i))
  choose ce hce using (fun i : Fin w => exists_echelon_basis_at M Z c hZ (points i))
  have horder := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => order_reversal_sum M (points i) U W (hW i) (be i) (ce i) (hbe i) (hce i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib] at horder
  have hWrU := wronskian_order_bound N b points hp be hV hbe
  have hWrW := wronskian_order_bound M c points hp ce hZ hce
  exact expansion_numeric w B M N k l hw hN hMN hk hkB
    (horder.trans (Nat.add_le_add hWrU hWrW))

end
end RationalHitting.SmallExpansion

end OAI

end

-- OAI/Computability/RationalHitting/Rectangular.lean
section

namespace OAI

namespace RationalHitting.Rectangular
open Module Matrix
open scoped BigOperators Kronecker
noncomputable section
variable {F : Type*} [Field F]

/-- The ordinary Kronecker evaluation, with the two vector indices curried in
reverse order. This is only a coordinate convention. -/
def blockEval {w q e : ℕ} (A : Fin w → Matrix (Fin q) (Fin q) F)
    (X : Fin w → Matrix (Fin e) (Fin e) F) :
    (Fin e → Fin q → F) →ₗ[F] (Fin e → Fin q → F) where
  toFun v β := ∑ i, ∑ δ, X i β δ • (A i).mulVec (v δ)
  map_add' v u := by
    funext β
    simp only [Pi.add_apply, Matrix.mulVec_add, smul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext β
    simp only [Pi.smul_apply, RingHom.id_apply, Matrix.mulVec_smul,
      Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro δ _
    rw [mul_comm]

lemma no_shrunk_subspace {w q e : ℕ} (he : 0 < e)
    (A : Fin w → Matrix (Fin q) (Fin q) F)
    (X : Fin w → Matrix (Fin e) (Fin e) F)
    (hX : Function.Injective (blockEval A X))
    (V W : Submodule F (Fin q → F))
    (hVW : ∀ i, V.map (A i).mulVecLin ≤ W) : finrank F V ≤ finrank F W := by
  let g : (Fin e → V) →ₗ[F] (Fin e → W) :=
    { toFun := fun v β => ⟨∑ i, ∑ δ, X i β δ • (A i).mulVec (v δ), by
        apply W.sum_mem
        intro i _
        apply W.sum_mem
        intro δ _
        exact W.smul_mem _ (hVW i ⟨v δ, (v δ).property, rfl⟩)⟩
      map_add' := by
        intro v u
        funext β
        apply Subtype.ext
        simp only [Submodule.coe_add, Pi.add_apply, Matrix.mulVec_add,
          smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        funext β
        apply Subtype.ext
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply,
          Matrix.mulVec_smul, Finset.smul_sum, smul_smul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro δ _
        rw [mul_comm] }
  have hg : Function.Injective g := by
    intro v u h
    have hh : blockEval A X (fun δ => (v δ : Fin q → F)) =
        blockEval A X (fun δ => (u δ : Fin q → F)) := by
      funext β
      exact congrArg Subtype.val (congrFun h β)
    have heq := hX hh
    funext δ
    exact Subtype.ext (congrFun heq δ)
  have hd := LinearMap.finrank_le_finrank_of_injective hg
  simp only [Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
  exact Nat.le_of_mul_le_mul_left hd he

/-- Full-rank blocks preserve the dimension of a common input subspace; this
form avoids any unwarranted specialization of Laurent-series coefficients. -/
lemma blockEval_injective_of_leftInverse {w q e : ℕ}
    (A : Fin w → Matrix (Fin q) (Fin q) F)
    (X : Fin w → Matrix (Fin e) (Fin e) F)
    (J : (Fin e → Fin q → F) →ₗ[F] (Fin e → Fin q → F))
    (hJ : J.comp (blockEval A X) = LinearMap.id) :
    Function.Injective (blockEval A X) := by
  apply Function.HasLeftInverse.injective
  exact ⟨J, fun v => DFunLike.congr_fun hJ v⟩


variable {P Q : Type*} [AddCommGroup P] [Module F P]
  [AddCommGroup Q] [Module F Q]

def componentSpace {q : ℕ} (f : Fin q → P) : Submodule F P :=
  Submodule.span F (Set.range f)

def component {q : ℕ} (f : Fin q → P) (α : Fin q) : componentSpace (F := F) f :=
  ⟨f α, Submodule.subset_span ⟨α, rfl⟩⟩

def coefficientMatrix {q k : ℕ} (f : Fin q → P)
    (b : Basis (Fin k) F (componentSpace (F := F) f)) : Matrix (Fin q) (Fin k) F :=
  fun α => b.equivFun (component (F := F) f α)

lemma span_component_top {q : ℕ} (f : Fin q → P) :
    Submodule.span F (Set.range (component (F := F) f)) = ⊤ := by
  apply Submodule.map_injective_of_injective (componentSpace (F := F) f).injective_subtype
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
  rfl

lemma rank_coefficientMatrix {q k : ℕ} (f : Fin q → P)
    (b : Basis (Fin k) F (componentSpace (F := F) f)) : (coefficientMatrix f b).rank = k := by
  have hs : Submodule.span F (Set.range (coefficientMatrix f b)) = ⊤ := by
    have hh := congrArg (Submodule.map b.equivFun.toLinearMap) (span_component_top f)
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      LinearMap.range_eq_top.mpr b.equivFun.surjective] at hh
    exact hh
  rw [Matrix.rank_eq_finrank_span_row]
  change finrank F (Submodule.span F (Set.range (coefficientMatrix f b))) = k
  rw [hs]
  simp

lemma coefficientMatrix_expansion {q k : ℕ} (f : Fin q → P)
    (b : Basis (Fin k) F (componentSpace (F := F) f)) (α : Fin q) :
    ∑ j, (coefficientMatrix f b) α j • (b j : P) = f α := by
  simpa only [coefficientMatrix, Basis.equivFun_apply, Submodule.coe_sum,
    Submodule.coe_smul, component] using congrArg Subtype.val (b.sum_repr (component (F := F) f α))

/-- The output map of the wk possible component images. -/
def imageCombination {w k : ℕ} (T : Fin w → P →ₗ[F] Q) (u : Fin k → P) :
    (Fin w × Fin k → F) →ₗ[F] Q :=
  Fintype.linearCombination F (fun ij => T ij.1 (u ij.2))

/-- The concatenated coefficient matrix. -/
def concatMatrix {w q k : ℕ} (A : Fin w → Matrix (Fin q) (Fin q) F)
    (P : Matrix (Fin q) (Fin k) F) : Matrix (Fin q) (Fin w × Fin k) F :=
  fun α ij => (A ij.1 * P) α ij.2

lemma concat_row_relation {w q k : ℕ}
    (A : Fin w → Matrix (Fin q) (Fin q) F) (T : Fin w → P →ₗ[F] Q)
    (f : Fin q → P) (b : Basis (Fin k) F (componentSpace (F := F) f))
    (hker : ∀ α, ∑ i, ∑ γ, A i α γ • T i (f γ) = 0) (α : Fin q) :
    (concatMatrix A (coefficientMatrix f b)).row α ∈
      (imageCombination T (fun j => (b j : P))).ker := by
  rw [LinearMap.mem_ker]
  change (∑ ij : Fin w × Fin k,
    (∑ γ, A ij.1 α γ * coefficientMatrix f b γ ij.2) • T ij.1 (b ij.2 : P)) = 0
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_smul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  simp_rw [mul_smul, ← Finset.smul_sum, ← map_smul, ← map_sum,
    coefficientMatrix_expansion]
  exact hker α

lemma rank_concat_lt {w q k : ℕ}
    (A : Fin w → Matrix (Fin q) (Fin q) F) (T : Fin w → P →ₗ[F] Q)
    (f : Fin q → P) (b : Basis (Fin k) F (componentSpace (F := F) f))
    (hker : ∀ α, ∑ i, ∑ γ, A i α γ • T i (f γ) = 0)
    (hex : (w-1)*k < finrank F (imageCombination T (fun j => (b j : P))).range)
    (hw : 1 ≤ w) : (concatMatrix A (coefficientMatrix f b)).rank < k := by
  let H := imageCombination T (fun j => (b j : P))
  have hle : Submodule.span F (Set.range (concatMatrix A (coefficientMatrix f b)).row) ≤
      H.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    exact concat_row_relation A T f b hker α
  have hr := Submodule.finrank_mono hle
  rw [← Matrix.rank_eq_finrank_span_row] at hr
  have hd := H.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hd
  have hw' : (w-1)*k+k = w*k := by
    calc
      _ = (w-1+1)*k := by ring
      _ = _ := by congr 1; omega
  change (w-1)*k < finrank F H.range at hex
  omega

lemma coefficient_image_le_concat {w q k : ℕ}
    (A : Fin w → Matrix (Fin q) (Fin q) F) (P : Matrix (Fin q) (Fin k) F) (i : Fin w) :
    (Submodule.span F (Set.range P.col)).map (A i).mulVecLin ≤
      Submodule.span F (Set.range (concatMatrix A P).col) := by
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨v, ⟨j, rfl⟩, rfl⟩
  apply Submodule.subset_span
  refine ⟨(i,j), ?_⟩
  funext α
  simp [concatMatrix, Matrix.mulVec, Matrix.mul_apply, dotProduct]


lemma component_image_le_range {w q k : ℕ} (T : Fin w → P →ₗ[F] Q)
    (f : Fin q → P) (b : Basis (Fin k) F (componentSpace (F := F) f)) (i : Fin w) :
    (componentSpace (F := F) f).map (T i) ≤
      (imageCombination T (fun j => (b j : P))).range := by
  rw [imageCombination, Fintype.range_linearCombination]
  rintro _ ⟨x, hx, rfl⟩
  have he : (∑ j, (b.repr ⟨x,hx⟩) j • (b j : P)) = x := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (b.sum_repr ⟨x,hx⟩)
  rw [← he, map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨(i,j), rfl⟩

/-- A kernel vector with sufficiently expansive component span contradicts
any invertible block evaluation of the same coefficient matrices. -/
theorem kernel_impossible {w q k e : ℕ} (hw : 1 ≤ w) (he : 0 < e)
    (A : Fin w → Matrix (Fin q) (Fin q) F) (T : Fin w → P →ₗ[F] Q)
    (X : Fin w → Matrix (Fin e) (Fin e) F)
    (hX : Function.Injective (blockEval A X))
    (f : Fin q → P) (b : Basis (Fin k) F (componentSpace (F := F) f))
    (hker : ∀ α, ∑ i, ∑ γ, A i α γ • T i (f γ) = 0)
    (hex : (w-1)*k < finrank F (imageCombination T (fun j => (b j : P))).range) :
    False := by
  let Pmat := coefficientMatrix f b
  let Cmat := concatMatrix A Pmat
  let V := Submodule.span F (Set.range Pmat.col)
  let W := Submodule.span F (Set.range Cmat.col)
  have hVW : ∀ i, V.map (A i).mulVecLin ≤ W :=
    fun i => coefficient_image_le_concat A Pmat i
  have hd := no_shrunk_subspace he A X hX V W hVW
  have hV : finrank F V = k := by
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact rank_coefficientMatrix f b
  have hW : finrank F W < k := by
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact rank_concat_lt A T f b hker hex hw
  omega


def blockMatrix {w q e : ℕ} (A : Fin w → Matrix (Fin q) (Fin q) F)
    (X : Fin w → Matrix (Fin e) (Fin e) F) :
    Matrix (Fin q × Fin e) (Fin q × Fin e) F := ∑ i, A i ⊗ₖ X i

lemma blockMatrix_mulVec {w q e : ℕ} (A : Fin w → Matrix (Fin q) (Fin q) F)
    (X : Fin w → Matrix (Fin e) (Fin e) F) (v : Fin e → Fin q → F)
    (α : Fin q) (β : Fin e) :
    (blockMatrix A X).mulVec (fun j => v j.2 j.1) (α,β) = blockEval A X v β α := by
  classical
  simp only [blockMatrix, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.kronecker_apply, Finset.sum_mul, Fintype.sum_prod_type,
    blockEval, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext δ; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro δ _
  apply Finset.sum_congr rfl
  intro γ _
  ring

lemma blockEval_injective_of_isUnit {w q e : ℕ}
    (A : Fin w → Matrix (Fin q) (Fin q) F)
    (X : Fin w → Matrix (Fin e) (Fin e) F) (h : IsUnit (blockMatrix A X)) :
    Function.Injective (blockEval A X) := by
  have hh := Matrix.mulVec_injective_iff_isUnit.mpr h
  intro v u hv
  have hflat : (fun j : Fin q × Fin e => v j.2 j.1) = (fun j => u j.2 j.1) := by
    apply hh
    funext j
    rw [blockMatrix_mulVec, blockMatrix_mulVec]
    exact congrFun (congrFun hv j.2) j.1
  funext β α
  exact congrFun hflat (α,β)

end
end RationalHitting.Rectangular


namespace RationalHitting.RectangularExpansion
open Module Matrix
open scoped BigOperators
open LaurentReduction SmallExpansion Rectangular
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The rectangular Taylor tests have no nonzero kernel component family when
the same coefficients have an invertible matrix witness. -/
theorem rectangular_kernel_zero (w B M N q e : ℕ) (hw : 1 ≤ w) (hN : 1 ≤ N)
    (hMN : M = N + 2*w^3*B) (hq : q ≤ B) (he : 0 < e)
    (points : Fin w → K) (hp : Function.Injective points)
    (A : Fin w → Matrix (Fin q) (Fin q) (F K))
    (X : Fin w → Matrix (Fin e) (Fin e) (F K))
    (hX : Function.Injective (blockEval A X))
    (f : Fin q → Fin M → F K)
    (hf : ∀ α j, N ≤ j.val → f α j = 0)
    (hker : ∀ α, ∑ i, ∑ γ, A i α γ • testMap M (points i) (f γ) = 0) : f = 0 := by
  classical
  by_contra hn
  obtain ⟨α, hα⟩ : ∃ α, f α ≠ 0 := by
    by_contra! hh
    exact hn (funext hh)
  let U := componentSpace (F := F K) f
  let k := finrank (F K) U
  let b := Module.finBasis (F K) U
  let T := fun i => testMap M (points i)
  let W := (imageCombination T (fun j => (b j : Fin M → F K))).range
  have hk : 1 ≤ k := by
    apply finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨component (F := F K) f α, ?_⟩
    intro hz
    exact hα (congrArg Subtype.val hz)
  have hkq : k ≤ q := by
    simpa using finrank_le_of_span_eq_top (span_component_top (F := F K) f)
  have hU : ∀ x ∈ U, ∀ j : Fin M, N ≤ j.val → x j = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨α, rfl⟩ := hx; exact hf α
    | zero => intro j _; rfl
    | add x y _ _ hx hy => intro j hj; simp [hx j hj, hy j hj]
    | smul c x _ hx => intro j hj; simp [hx j hj]
  have hW : ∀ i, U.map (T i) ≤ W := fun i => component_image_le_range T f b i
  have hex := small_expansion w B M N hw hN hMN points hp U W hU hW hk (hkq.trans hq)
  exact kernel_impossible hw he A T X hX f b hker hex

end
end RationalHitting.RectangularExpansion

end OAI

end
