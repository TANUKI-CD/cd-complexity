module

public import specs.LoopAlgebras.BilinearComplexity
public import specs.«2609.11588».QuadraticRanks
public import proofs.Arithmetic.Bilinear
public import proofs.Arithmetic.BilinearOperations
public import proofs.LoopAlgebras.Structure
public import proofs.LoopAlgebras.Tensor
public import proofs.LoopAlgebras.SharpCoefficients
public import proofs.LoopAlgebras.HadamardSchedule
public import proofs.«2609.11588».QuadraticRanks
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.Tactic.Linarith

/-! Proofs of the bilinear-complexity statements specified in
`specs/LoopAlgebras/BilinearComplexity.lean`. -/

set_option autoImplicit false

public section

open Classical

namespace MachineProofs.LoopAlgebras.Proofs

open Arithmetic
universe u v w t

variable {F : Type u}

theorem bilinear_complexity_le_iff [CommRing F] {U : Type v} {V : Type w} {W : Type t}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module F U] [Module F V] [Module F W] :
    Statements.BilinearComplexityLeIff (F := F) (U := U) (V := V) (W := W) := by
  intro f hex
  have hmem : HasBilinearRankAtMost (R := F) f (bilinearComplexity F f) := Nat.sInf_mem hex
  exact ⟨hmem, fun r => ⟨fun h => Arithmetic.Proofs.bilinear_rank_monotone f _ r h hmem,
    fun h => Nat.sInf_le h⟩⟩

theorem finite_dimensional_bilinear_exists [Field F] {B : Type v} [AddCommGroup B]
    [Module F B] [FiniteDimensional F B] :
    Statements.FiniteDimensionalBilinearExists (F := F) (B := B) := by
  intro mul
  let b := Module.finBasis F B
  refine ⟨_, Arithmetic.Proofs.finite_indexed_bilinear_rank
    (Fin (Module.finrank F B) × Fin (Module.finrank F B)) (fun a c => mul a c)
    (fun p => b.coord p.1) (fun p => b.coord p.2) (fun p => mul (b p.1) (b p.2)) ?_⟩
  intro x y
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Fintype.sum_prod_type, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [Module.Basis.coord_apply]
  ring_nf

theorem bilinear_complexity_isomorphism [CommRing F] {B : Type v} {B' : Type w}
    [AddCommGroup B] [Module F B] [AddCommGroup B'] [Module F B'] :
    Statements.BilinearComplexityIsomorphism (F := F) (B := B) (B' := B') := by
  intro g g' e he
  have h1 : ∀ r, HasBilinearRankAtMost (R := F) g r → HasBilinearRankAtMost (R := F) g' r := by
    intro r h
    have h' := Arithmetic.Proofs.bilinear_rank_linear_composition g r h
      e.symm.toLinearMap e.symm.toLinearMap e.toLinearMap
    have hfun : (fun x y => e.toLinearMap (g (e.symm.toLinearMap x) (e.symm.toLinearMap y))) = g' := by
      funext x y
      simp [he]
    rwa [hfun] at h'
  have h2 : ∀ r, HasBilinearRankAtMost (R := F) g' r → HasBilinearRankAtMost (R := F) g r := by
    intro r h
    have h' := Arithmetic.Proofs.bilinear_rank_linear_composition g' r h
      e.toLinearMap e.toLinearMap e.symm.toLinearMap
    have hfun : (fun x y => e.symm.toLinearMap (g' (e.toLinearMap x) (e.toLinearMap y))) = g := by
      funext x y
      simp [← he]
    rwa [hfun] at h'
  unfold bilinearComplexity
  congr 1
  ext r
  exact ⟨h1 r, h2 r⟩

theorem tensor_product_rank_bound [CommRing F] {B : Type v} {B' : Type w}
    [AddCommGroup B] [Module F B] [AddCommGroup B'] [Module F B'] :
    Statements.TensorProductRankBound (F := F) (B := B) (B' := B') := by
  intro mul mul' r s ⟨L, M, wt, h⟩ ⟨L', M', wt', h'⟩
  let LL : Fin r × Fin s → TensorProduct F B B' →ₗ[F] F := fun p =>
    TensorProduct.lift ((LinearMap.mul F F).compl₁₂ (L p.1) (L' p.2))
  let MM : Fin r × Fin s → TensorProduct F B B' →ₗ[F] F := fun p =>
    TensorProduct.lift ((LinearMap.mul F F).compl₁₂ (M p.1) (M' p.2))
  let ww : Fin r × Fin s → TensorProduct F B B' := fun p => TensorProduct.tmul F (wt p.1) (wt' p.2)
  have key := Arithmetic.Proofs.finite_indexed_bilinear_rank (Fin r × Fin s)
    (fun U V => TensorProduct.map₂ mul mul' U V) LL MM ww ?_
  · simpa only [Fintype.card_prod, Fintype.card_fin] using key
  intro U V
  induction U using TensorProduct.induction_on with
  | zero => simp
  | tmul a a' =>
      induction V using TensorProduct.induction_on with
      | zero => simp
      | tmul b b' =>
          have e1 := h a b
          have e2 := h' a' b'
          simp only at e1 e2
          rw [TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, e1, e2, TensorProduct.sum_tmul,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [LL, MM, ww, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
            LinearMap.mul_apply', TensorProduct.smul_tmul_smul]
          congr 1
          ring
      | add V₁ V₂ h₁ h₂ =>
          simp only [map_add, h₁, h₂, mul_add, add_smul, Finset.sum_add_distrib]
  | add U₁ U₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂, add_mul, add_smul, Finset.sum_add_distrib]

theorem tensor_product_complexity_bound [Field F] {B : Type v} {B' : Type w}
    [AddCommGroup B] [Module F B] [AddCommGroup B'] [Module F B']
    [FiniteDimensional F B] [FiniteDimensional F B'] :
    Statements.TensorProductComplexityBound (F := F) (B := B) (B' := B') := by
  intro mul mul'
  have h1 := (bilinear_complexity_le_iff (F := F) _ (finite_dimensional_bilinear_exists mul)).1
  have h2 := (bilinear_complexity_le_iff (F := F) _ (finite_dimensional_bilinear_exists mul')).1
  exact Nat.sInf_le (tensor_product_rank_bound mul mul' _ _ h1 h2)

theorem scalar_summand_step [Field F] {B : Type v} [AddCommGroup B] [Module F B] :
    Statements.ScalarSummandStep.{u, v, w} (F := F) (B := B) := by
  intro ι _ g i0 r ⟨L, M, wt, h⟩
  let e1 : (ι → F) × B := (Pi.single i0 1, 0)
  have hex : ∃ i, L i e1 ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h0 := congrArg (fun p => p.1 i0) (h e1 e1)
    simp [scalarSummandProduct, e1, hall] at h0
  obtain ⟨j0, hj0⟩ := hex
  let κ := {i : ι // i ≠ i0}
  let extend : (κ → F) →ₗ[F] (ι → F) :=
    LinearMap.pi (fun i => if hi : i = i0 then 0 else LinearMap.proj (⟨i, hi⟩ : κ))
  let Z : (κ → F) × B →ₗ[F] (ι → F) × B := LinearMap.prodMap extend LinearMap.id
  let lam : (κ → F) × B →ₗ[F] F := (-(L j0 e1)⁻¹) • ((L j0).comp Z)
  let Λ : (κ → F) × B →ₗ[F] (ι → F) × B := Z + LinearMap.smulRight lam e1
  let P : (ι → F) × B →ₗ[F] (κ → F) × B :=
    LinearMap.prodMap (LinearMap.funLeft F F (Subtype.val : κ → ι)) LinearMap.id
  have hL0 : ∀ c, L j0 (Λ c) = 0 := by
    intro c
    simp only [Λ, LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul, lam,
      LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    field_simp
    ring
  have hprod : ∀ c c' : (κ → F) × B,
      scalarSummandProduct (F := F) (ι := κ) g c c' =
        P (scalarSummandProduct (F := F) (ι := ι) g (Λ c) (Z c')) := by
    intro c c'
    ext k
    · have hk : k.val ≠ i0 := k.property
      simp [scalarSummandProduct, P, Λ, Z, extend, e1, hk, Pi.single_apply]
    · simp [scalarSummandProduct, P, Λ, Z, e1]
  have hr : 0 < r := Fin.pos j0
  refine ⟨r - 1, by omega, ?_⟩
  have key := Arithmetic.Proofs.finite_indexed_bilinear_rank {i : Fin r // i ≠ j0}
    (scalarSummandProduct (F := F) (ι := κ) g)
    (fun i => (L i.1).comp Λ) (fun i => (M i.1).comp Z) (fun i => P (wt i.1)) ?_
  · simpa [Fintype.card_subtype_compl, Fintype.card_fin] using key
  intro c c'
  rw [hprod, h, map_sum, Fintype.sum_eq_add_sum_subtype_ne _ j0, hL0, zero_mul, zero_smul,
    map_zero, zero_add]
  simp [map_smul]

theorem scalar_summand_indexed [Field F] {B : Type v} [AddCommGroup B] [Module F B] :
    Statements.ScalarSummandIndexed.{u, v, w} (F := F) (B := B) := by
  intro ι _ g hex
  have hupper : ∀ (κ : Type w) [Fintype κ] (s : ℕ), HasBilinearRankAtMost (R := F) g s →
      HasBilinearRankAtMost (R := F) (scalarSummandProduct (F := F) (ι := κ) g)
        (Fintype.card κ + s) := by
    intro κ _ s ⟨L, M, wt, h⟩
    have key := Arithmetic.Proofs.finite_indexed_bilinear_rank (κ ⊕ Fin s)
      (scalarSummandProduct (F := F) (ι := κ) g)
      (Sum.elim (fun i => (LinearMap.proj i).comp (LinearMap.fst F (κ → F) B))
        (fun j => (L j).comp (LinearMap.snd F (κ → F) B)))
      (Sum.elim (fun i => (LinearMap.proj i).comp (LinearMap.fst F (κ → F) B))
        (fun j => (M j).comp (LinearMap.snd F (κ → F) B)))
      (Sum.elim (fun i => (Pi.single i 1, 0)) (fun j => (0, wt j))) ?_
    · simpa only [Fintype.card_sum, Fintype.card_fin] using key
    intro x y
    rw [Fintype.sum_sum_type]
    ext k
    · simp [scalarSummandProduct, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [scalarSummandProduct, h, Prod.snd_sum]
  have hlower : ∀ (n : ℕ) (κ : Type w) [Fintype κ], Fintype.card κ = n → ∀ r,
      HasBilinearRankAtMost (R := F) (scalarSummandProduct (F := F) (ι := κ) g) r →
      n ≤ r ∧ HasBilinearRankAtMost (R := F) g (r - n) := by
    intro n
    induction n with
    | zero =>
        intro κ _ _ r hr
        refine ⟨Nat.zero_le _, ?_⟩
        have h' := Arithmetic.Proofs.bilinear_rank_linear_composition _ r hr
          (LinearMap.inr F (κ → F) B) (LinearMap.inr F (κ → F) B) (LinearMap.snd F (κ → F) B)
        have hfun : (fun x y => (LinearMap.snd F (κ → F) B)
            (scalarSummandProduct (F := F) (ι := κ) g ((LinearMap.inr F (κ → F) B) x)
              ((LinearMap.inr F (κ → F) B) y))) = g := by
          funext x y
          simp [scalarSummandProduct]
        rw [hfun] at h'
        simpa using h'
    | succ n ih =>
        intro κ _ hκ r hr
        have hpos : 0 < Fintype.card κ := by omega
        obtain ⟨i0⟩ := Fintype.card_pos_iff.mp hpos
        obtain ⟨r', rfl, hr'⟩ := scalar_summand_step κ g i0 r hr
        have hcard : Fintype.card {i : κ // i ≠ i0} = n := by
          simp [Fintype.card_subtype_compl, hκ]
        obtain ⟨hle, hg⟩ := ih {i : κ // i ≠ i0} hcard r' hr'
        refine ⟨by omega, ?_⟩
        have he : r' + 1 - (n + 1) = r' - n := by omega
        rw [he]
        exact hg
  have hc := bilinear_complexity_le_iff (F := F) g hex
  have hup := hupper ι _ hc.1
  have hsc := bilinear_complexity_le_iff (F := F) (scalarSummandProduct (F := F) (ι := ι) g) ⟨_, hup⟩
  apply le_antisymm
  · exact (hsc.2 _).2 hup
  · obtain ⟨hle, hg⟩ := hlower _ ι rfl _ hsc.1
    have := (hc.2 _).2 hg
    omega

theorem scalar_summand_rank [Field F] {B : Type v} [AddCommGroup B] [Module F B]
    [FiniteDimensional F B] : Statements.ScalarSummandRank (F := F) (B := B) := by
  intro mul k
  have h := scalar_summand_indexed.{u, v, 0} (F := F) (B := B) (Fin k) (fun a b => mul a b)
    (finite_dimensional_bilinear_exists mul)
  simpa using h

theorem loop_rank_identity [Field F] : Statements.LoopRankIdentity (F := F) := by
  intro hchar n hn
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hhalf : (2 : F)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  obtain ⟨e, he, _, hmul⟩ := loop_diagonalized_equivalence (R := F) (2 : F)⁻¹ hhalf n
  have hiso := bilinear_complexity_isomorphism (F := F) (loopProduct (R := F) n)
    (scalarSummandProduct (F := F) (ι := Index n) (CayleyDickson.multiply (fun _ => (-1 : F)) n)) e
    (fun x y => by rw [hmul]; rfl)
  rw [hiso]
  have hex : ∃ r, HasBilinearRankAtMost (R := F) (CayleyDickson.multiply (fun _ => (-1 : F)) n) r :=
    ⟨_, standard_cd_sharp_rank (R := F) (isUnit_iff_ne_zero.mpr h2) n hn⟩
  rw [scalar_summand_indexed (F := F) (Index n) _ hex, index_cardinality]

theorem loop_rank_bound_difference : Statements.LoopRankBoundDifference := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h3 : 4 + k - 3 = k + 1 := by omega
  rw [h3]
  have hp : (2 : ℤ) ^ (4 + k) = 8 * 2 ^ (k + 1) := by ring
  rw [hp]
  have hpos : (0 : ℤ) < 2 ^ (k + 1) := by positivity
  push_cast
  constructor
  · ring
  · nlinarith

theorem level_two_schedule_excess : Statements.LevelTwoScheduleExcess := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h3 : 4 + k - 3 = k + 1 := by omega
  have h1 : 4 + k - 1 = k + 3 := by omega
  rw [h3, h1]
  push_cast
  ring

theorem loop_rank_explicit_bounds [Field F] : Statements.LoopRankExplicitBounds (F := F) := by
  intro hchar
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hμ : ∀ k : ℕ, 1 ≤ k → (fun _ => (-1 : F)) k ≠ 0 := fun _ _ => neg_ne_zero.mpr one_ne_zero
  have hloop := loop_rank_identity (F := F) hchar
  -- the bound of the square case
  have hsquare : IsSquare (-1 : F) → ∀ n : ℕ, 2 ≤ n →
      (bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) n) : ℤ) ≤
        (3 * (n : ℤ) - 3) * 2 ^ n + 4 := by
    intro hsq n hn
    have hr := CayleyDickson.Proofs.square_parameter_ranks (F := F) (fun _ => (-1 : F)) hchar hμ
      (fun _ _ => hsq) n hn
    have hle := ((bilinear_complexity_le_iff (F := F) _ ⟨_, hr⟩).2 _).2 hr
    have hnonneg : (0 : ℤ) ≤ (3 * (n : ℤ) - 3) * 2 ^ n + 4 := by
      have : (1 : ℤ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have h1 : (0 : ℤ) ≤ 3 * (n : ℤ) - 3 := by linarith
      have : (0 : ℤ) ≤ (3 * (n : ℤ) - 3) * 2 ^ n := mul_nonneg h1 (by positivity)
      linarith
    calc (bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) n) : ℤ)
        ≤ ((((3 * (n : ℤ) - 3) * 2 ^ n + 4).toNat : ℕ) : ℤ) := by exact_mod_cast hle
      _ = (3 * (n : ℤ) - 3) * 2 ^ n + 4 := Int.toNat_of_nonneg hnonneg
  have hleaf : ∀ n : ℕ, 4 ≤ n →
      (bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) n) : ℤ) ≤
        (36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10 := by
    intro n hn
    by_cases hsq : IsSquare (-1 : F)
    · have h := hsquare hsq n (by omega)
      have hd := (loop_rank_bound_difference n hn).2
      have hd' := (loop_rank_bound_difference n hn).1
      linarith
    · -- `K = F[t]/(t²+1)` is a quadratic field containing `ι`
      let f : Polynomial F := Polynomial.X ^ 2 + 1
      have hdeg : f.natDegree = 2 := by
        simp only [f]; compute_degree!
      have hroot : ∀ x : F, ¬ f.IsRoot x := by
        intro x hx
        apply hsq
        refine ⟨x, ?_⟩
        simp only [f, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one] at hx
        linear_combination (-1 : F) * hx
      have hirr : Irreducible f :=
        Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) hroot
      have : Fact (Irreducible f) := ⟨hirr⟩
      have hf0 : f ≠ 0 := hirr.ne_zero
      let ι : AdjoinRoot f := AdjoinRoot.root f
      have hι : ι * ι = -1 := by
        have := AdjoinRoot.eval₂_root f
        simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_one] at this
        linear_combination this
      have hfin : Module.finrank F (AdjoinRoot f) = 2 := by
        rw [(AdjoinRoot.powerBasis hf0).finrank]
        exact hdeg
      have hr := CayleyDickson.Proofs.leaf_improved_bilinear_bound (F := F) (K := AdjoinRoot f)
        (-1) ι hsq (by rw [hι]; simp) hfin (fun _ => (-1 : F)) hchar hμ ι (fun _ => 1)
        (fun _ => ι) hι (fun _ _ _ => by simp) (fun _ _ => by rw [hι]; simp) n hn
      have hle := ((bilinear_complexity_le_iff (F := F) _ ⟨_, hr⟩).2 _).2 hr
      have hnonneg : (0 : ℤ) ≤ (36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10 := by
        have : (4 : ℤ) ≤ n := by exact_mod_cast hn
        have h1 : (0 : ℤ) ≤ 36 * (n : ℤ) - 69 := by linarith
        have : (0 : ℤ) ≤ (36 * (n : ℤ) - 69) * 2 ^ (n - 3) := mul_nonneg h1 (by positivity)
        linarith
      calc (bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) n) : ℤ)
          ≤ ((((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10).toNat : ℕ) : ℤ) := by exact_mod_cast hle
        _ = (36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10 := Int.toNat_of_nonneg hnonneg
  refine ⟨fun n hn => ⟨hleaf n hn, ?_⟩, fun hsq n hn => ⟨hsquare hsq n hn, ?_⟩⟩
  · rw [hloop n (by omega)]
    push_cast
    linarith [hleaf n hn]
  · rw [hloop n (by omega)]
    push_cast
    linarith [hsquare hsq n hn]

theorem central_rank_identity [Field F] : Statements.CentralRankIdentity (F := F) := by
  intro hchar n m hn hm f g hf hg
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hhalf : (2 : F)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  obtain ⟨f0, g0, E, hf0, hg0, _, _, hmul⟩ :=
    central_diagonalized_decomposition (R := F) (2 : F)⁻¹ hhalf n m
  have hff : f0 = f := LinearMap.ext fun a => LinearMap.ext fun b => (hf0 a b).trans (hf a b).symm
  have hgg : g0 = g := LinearMap.ext fun a => LinearMap.ext fun b => (hg0 a b).trans (hg a b).symm
  subst hff hgg
  have hiso := bilinear_complexity_isomorphism (F := F) (centralLoopProduct (R := F) n m)
    (scalarSummandProduct (F := F) (ι := Index (n + m))
      (fun U V : CentralTensor F n m => TensorProduct.map₂ f0 g0 U V)) E
    (fun x y => by rw [hmul]; rfl)
  have hident : bilinearComplexity F (centralLoopProduct (R := F) n m) =
      2 ^ n * 2 ^ m + bilinearComplexity F (fun U V : CentralTensor F n m => TensorProduct.map₂ f0 g0 U V) := by
    rw [hiso, scalar_summand_indexed (F := F) (Index (n + m)) _
      (finite_dimensional_bilinear_exists (F := F) (B := CentralTensor F n m) (TensorProduct.map₂ f0 g0)),
      index_cardinality, pow_add]
  have hfn : (fun a b => f0 a b) = CayleyDickson.multiply (fun _ => (-1 : F)) n := by
    funext a b; exact hf0 a b
  have hgm : (fun a b => g0 a b) = CayleyDickson.multiply (fun _ => (-1 : F)) m := by
    funext a b; exact hg0 a b
  have hprod : bilinearComplexity F (fun U V : CentralTensor F n m => TensorProduct.map₂ f0 g0 U V) ≤
      bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) n) *
        bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) m) := by
    have := tensor_product_complexity_bound (F := F) (B := CayleyDickson.Coordinates F n)
      (B' := CayleyDickson.Coordinates F m) f0 g0
    rwa [hfn, hgm] at this
  refine ⟨hident, hprod, fun hn4 hm4 => ?_⟩
  have hb := loop_rank_explicit_bounds (F := F) hchar
  have hbn := (hb.1 n hn4).1
  have hbm := (hb.1 m hm4).1
  rw [hident]
  have hprodZ : (bilinearComplexity F (fun U V : CentralTensor F n m => TensorProduct.map₂ f0 g0 U V) : ℤ) ≤
      (bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) n) : ℤ) *
        (bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) m) : ℤ) := by
    exact_mod_cast hprod
  have hm0 : (0 : ℤ) ≤ (bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) m) : ℤ) :=
    Nat.cast_nonneg _
  have hn0 : (0 : ℤ) ≤ (bilinearComplexity F (CayleyDickson.multiply (fun _ => (-1 : F)) n) : ℤ) :=
    Nat.cast_nonneg _
  push_cast
  nlinarith [mul_le_mul hbn hbm hm0 (le_trans hn0 hbn)]

end MachineProofs.LoopAlgebras.Proofs
