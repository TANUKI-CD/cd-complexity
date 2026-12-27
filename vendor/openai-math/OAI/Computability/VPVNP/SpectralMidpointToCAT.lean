-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Lemmata.FockCircuits.Duality
import OAI.Computability.VPVNP.PerronRelation
import OAI.Computability.VPVNP.PermanentPadding
import Lemmata.FockCircuits.PartitionAnalysis
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Fin
import Lemmata.FockCircuits.FiniteIdentity
import Mathlib.Data.Fintype.EquivFin
import OAI.Computability.VPVNP.SpectralRealizable
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Relation
import OAI.Computability.VPVNP.FlatteningBlockRank
import OAI.Computability.VPVNP.PermanentRegroup
import OAI.Computability.VPVNP.WireGeodesic
import Mathlib.Topology.Order.Compact

-- OAI/Computability/VPVNP/VacuumPairing.lean
section

/-!
# Vacuum pairing in the shifted crossing

The empty-output matrix entry of the finite fermion field is the signed
Pascal minor in Appendix B. Coordinates of exterior products give the
determinant, and the energy-sector enumeration gives the same pairing as the
unimodularity calculation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
  {n : ℕ}

/-- The coordinate of a wedge on an ordered set of modes is a determinant. -/
private theorem wedge_coefficient_det (b : Module.Basis I R M)
    (B : Set.powersetCard I n) (v : Fin n → M) :
    b.ExteriorAlgebra.repr (ExteriorAlgebra.ιMulti R n v) B.val =
      (Matrix.of fun i j ↦ b.repr (v i) (B.val.orderEmbOfFin B.prop j)).det := by
  classical
  have h : (b.ExteriorAlgebra.coord B.val).comp (⋀[R]^n M).subtype =
      (b.exteriorPower n).coord B := by
    apply (b.exteriorPower n).ext
    intro C
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← ExteriorAlgebra.basis_eq_coe_basis]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Subtype.ext_iff]
  change ((b.ExteriorAlgebra.coord B.val).comp (⋀[R]^n M).subtype)
      (exteriorPower.ιMulti R n v) = _
  rw [h, exteriorPower.basis_coord, exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

/-- A homogeneous wedge has no coordinate in another occupation degree. -/
private theorem wedge_coefficient_eq_zero_of_card_ne (b : Module.Basis I R M)
    (B : Finset I) (v : Fin n → M) (hB : B.card ≠ n) :
    b.ExteriorAlgebra.repr (ExteriorAlgebra.ιMulti R n v) B = 0 := by
  classical
  have h : (b.ExteriorAlgebra.coord B).comp (⋀[R]^n M).subtype = 0 := by
    apply (b.exteriorPower n).ext
    intro C
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← ExteriorAlgebra.basis_eq_coe_basis,
      Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.zero_apply]
    exact Finsupp.single_eq_of_ne (fun h ↦ hB (h ▸ C.prop))
  exact LinearMap.congr_fun h (exteriorPower.ιMulti R n v)

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Set.powersetCard
open scoped BigOperators

/-- At the empty output only deletion modes contribute, in increasing source order. -/
private theorem rightProjection_kernel_single_one (R : Type*) [CommRing R] (L : ℕ) (A : Index L) :
    rightProjection R (kernel R L (Pi.single A 1)) =
      ExteriorAlgebra.ιMulti R A.val.card (fun i => finiteVector R L
        (fun k => (negativeCoefficient (A.val.orderEmbOfFin rfl i) k : R))) := by
  classical
  rw [kernel, realize_single, one_smul, map_mul, rightProjection_kernel, mul_one]
  change ExteriorAlgebra.map (rightParticle R)
    (ExteriorAlgebra.map (substitution R L)
      ((Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra A.val)) = _
  rw [ExteriorAlgebra.basis_apply_ofCard (n := A.val.card) _ rfl]
  unfold ExteriorAlgebra.ιMulti_family
  rw [ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i
  simp [Function.comp_def, Set.powersetCard.ofFinEmbEquiv_symm_apply]

/-- The vacuum matrix entry on an equal-cardinality sector is the signed
minor of the divided-derivative contraction matrix in Appendix B. -/
theorem vacuum_matrix_det (R : Type*) [CommRing R] {L : ℕ} (A B : Index L)
    (h : B.val.card = A.val.card) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      (dualSign B.val : R) *
        (Matrix.of fun i j : Fin A.val.card =>
          (negativeCoefficient (A.val.orderEmbOfFin rfl i) (B.val.orderEmbOfFin h j) : R)).det := by
  classical
  change (dualSign B.val : R) * (colourBasis R).repr _ (colourIndex ∅ B.val) = _
  rw [← rightProjection_coefficient, rightProjection_kernel_single_one]
  have coeff := wedge_coefficient_det (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R))
    (Set.powersetCard.ofCard h)
    (fun i => finiteVector R L (fun k => (negativeCoefficient (A.val.orderEmbOfFin rfl i) k : R)))
  rw [show (Fock.basis R).repr _ B.val = _ from coeff]
  congr 2
  ext i j
  change finiteVector R L _ (B.val.orderEmbOfFin h j) = _
  exact finiteVector_apply R L _ ⟨_, Finset.mem_range.mp ((Finset.mem_powerset.mp B.property)
    (B.val.orderEmbOfFin_mem h j))⟩

/-- Unequal occupation sectors have zero vacuum pairing. -/
theorem vacuum_matrix_eq_zero_of_card_ne (R : Type*) [CommRing R] {L : ℕ} (A B : Index L)
    (h : B.val.card ≠ A.val.card) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B = 0 := by
  classical
  change (dualSign B.val : R) * (colourBasis R).repr _ (colourIndex ∅ B.val) = 0
  rw [← rightProjection_coefficient, rightProjection_kernel_single_one]
  exact mul_eq_zero_of_right _ (wedge_coefficient_eq_zero_of_card_ne _ B.val _ h)


/-- The negative mode gives a sign depending on each row alone. -/
theorem det_negativeCoefficient {m : ℕ} (a b : Fin m → ℕ) :
    (Matrix.of fun i j => Lemmata.FockCircuits.negativeCoefficient (a i) (b j)).det =
      (-1 : ℤ) ^ (∑ i, a i) *
        (Matrix.of fun i j => ((a i + b j).choose (a i) : ℤ)).det := by
  simpa only [Lemmata.FockCircuits.negativeCoefficient, Nat.add_comm, Matrix.of_apply,
    Finset.prod_pow_eq_pow_sum] using
      Matrix.det_mul_column (fun i => (-1 : ℤ) ^ a i)
        (Matrix.of fun i j => ((a i + b j).choose (a i) : ℤ))

/-- With the order reversal from the vacuum contraction, the signed matrix is
exactly the integral pairing in each energy sector of Appendix B. -/
theorem signed_det_negativeCoefficient_eq_sectorPairing {n m bound : ℕ}
    (I J : EnergySector n m bound) :
    (-1 : ℤ) ^ m.choose 2 *
      (Matrix.of fun i j => Lemmata.FockCircuits.negativeCoefficient
        (Set.powersetCard.ofFinEmbEquiv.symm I.val i).val
        (Set.powersetCard.ofFinEmbEquiv.symm J.val j).val).det =
      sectorPairing n m bound I J := by
  rw [det_negativeCoefficient, ← mul_assoc, ← pow_add]
  rfl


/-- The same occupied modes in the larger mode cutoff used for the Wick identity. -/
def sectorIndex {n m L : ℕ} (hn : n ≤ L) (I : Set.powersetCard (Fin n) m) : Index L :=
  ⟨I.val.map Fin.valEmbedding, Finset.mem_powerset.mpr (by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
    exact Finset.mem_range.mpr (j.isLt.trans_le hn))⟩

@[simp] theorem sectorIndex_card {n m L : ℕ} (hn : n ≤ L)
    (I : Set.powersetCard (Fin n) m) : (sectorIndex hn I).val.card = m := by
  change (I.val.map Fin.valEmbedding).card = m
  rw [Finset.card_map, I.prop]

/-- Embedding into a larger cutoff preserves the increasing enumeration of the modes. -/
theorem sectorIndex_order {n m L : ℕ} (hn : n ≤ L) (I : Set.powersetCard (Fin n) m) :
    (fun i => ((ofFinEmbEquiv.symm I i).val)) =
      (sectorIndex hn I).val.orderEmbOfFin (sectorIndex_card hn I) := by
  apply Finset.orderEmbOfFin_unique
  · intro i
    exact Finset.mem_map.mpr ⟨_, I.val.orderEmbOfFin_mem I.prop i, rfl⟩
  · exact (Fin.valOrderEmb n).strictMono.comp (ofFinEmbEquiv.symm I).strictMono

@[simp] theorem sectorIndex_energy {n m L : ℕ} (hn : n ≤ L)
    (I : Set.powersetCard (Fin n) m) : Lemmata.FockCircuits.doubledEnergy (sectorIndex hn I).val =
      doubledSectorEnergy I := by
  unfold Lemmata.FockCircuits.doubledEnergy doubledSectorEnergy
  rw [← Finset.map_orderEmbOfFin_univ (sectorIndex hn I).val (sectorIndex_card hn I),
    Finset.sum_map]
  simp only [RelEmbedding.coe_toEmbedding, ← sectorIndex_order]

private theorem vacuum_matrix_det_of_card {m L : ℕ} (I J : Index L)
    (hI : I.val.card = m) (hJ : J.val.card = m) :
    matrix ℤ L (Pi.single I 1) ⟨∅, by simp⟩ J = (-1 : ℤ) ^ m.choose 2 *
      (Matrix.of fun i j => negativeCoefficient (I.val.orderEmbOfFin hI i)
          (J.val.orderEmbOfFin hJ j)).det := by
  subst m
  rw [vacuum_matrix_det ℤ I J hJ, dualSign, hJ, Nat.choose_two_right]
  rfl

/-- The vacuum coefficient in the finite operator identity is the paper's
integral pairing, with identical orderings of the rows and columns. -/
theorem vacuum_matrix_sectorPairing {n m bound L : ℕ} (hn : n ≤ L)
    (I J : EnergySector n m bound) :
    matrix ℤ L (Pi.single (sectorIndex hn I.val) 1) ⟨∅, by simp⟩ (sectorIndex hn J.val) =
      sectorPairing n m bound I J := by
  rw [vacuum_matrix_det_of_card _ _ (sectorIndex_card hn I.val) (sectorIndex_card hn J.val),
    ← sectorIndex_order, ← sectorIndex_order]
  exact signed_det_negativeCoefficient_eq_sectorPairing I J

/-- The simultaneous matrix of vacuum entries on all nonempty states of bounded
energy is the integral block matrix from Appendix B. -/
theorem vacuum_matrix_crossingPairing {n bound L : ℕ} (hn : n ≤ L)
    (I J : Σ m : Fin n, EnergySector n (m.val + 1) bound) :
    matrix ℤ L (Pi.single (sectorIndex hn I.2.val) 1) ⟨∅, by simp⟩ (sectorIndex hn J.2.val) =
      crossingPairing n bound I J := by
  obtain ⟨i, I⟩ := I
  obtain ⟨j, J⟩ := J
  by_cases h : i = j
  · subst j
    rw [crossingPairing, Matrix.blockDiagonal'_apply_eq]
    exact vacuum_matrix_sectorPairing hn I J
  · rw [crossingPairing, Matrix.blockDiagonal'_apply_ne
      (fun k : Fin n => sectorPairing n (k.val + 1) bound) I J h]
    apply vacuum_matrix_eq_zero_of_card_ne
    simp only [sectorIndex_card]
    exact fun hij => h (Fin.ext (by omega))

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ShiftedBlocks.lean
section

/-!
# Assembly of the shifted crossing blocks

Appendix B indexes a block by the particle number and the two doubled source
energies. We extend both factors of each cut by zero at incompatible source
indices, concatenate their intermediate coordinates, and remove the integral
pairing by its inverse. Each cut retains its own set of intermediate states.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

/-- The nonempty source states of doubled energy at most `H`. -/
abbrev CrossingState (n H : ℕ) := Σ m : Fin n, EnergySector n (m.val + 1) H

/-- The first coordinate is the particle number minus one. The other coordinates
are the doubled energies of the two operator indices. -/
abbrev CrossingBlock (n H : ℕ) := Fin n × Fin (H + 1) × Fin (H + 1)

/-- The doubled energy of a crossing source state, viewed as a grade between zero and the
cutoff. -/
def sourceGrade {n H : ℕ} (i : CrossingState n H) : Fin (H + 1) :=
  ⟨doubledSectorEnergy i.2.val, Nat.lt_succ_of_le i.2.property⟩

/-- The exponent of the multiplier `(z - w)^L` for this block. For an inhabited block it is the
sum of the two source energies minus one. -/
def blockPoleDegree {n H : ℕ} (t : CrossingBlock n H) : ℕ :=
  (t.2.1.val + t.2.2.val) / 2 - 1

/-- A source state belongs to the row block when its particle number and doubled energy agree
with the first source index of the block. -/
def isBlockRow {n H : ℕ} (t : CrossingBlock n H) (i : CrossingState n H) : Prop :=
  (t.1, t.2.1) = (i.1, sourceGrade i)

/-- A source state belongs to the column block when its particle number and doubled energy
agree with the second source index of the block. -/
def isBlockColumn {n H : ℕ} (t : CrossingBlock n H) (i : CrossingState n H) : Prop :=
  (t.1, t.2.2) = (i.1, sourceGrade i)

/-- The source states with the particle number and row energy specified by the crossing block. -/
abbrev BlockRows {n H : ℕ} (t : CrossingBlock n H) := {i // isBlockRow t i}
/-- The source states with the particle number and column energy specified by the crossing
block. -/
abbrev BlockColumns {n H : ℕ} (t : CrossingBlock n H) := {j // isBlockColumn t j}

/-- Each intermediate coordinate retains its block and its binomial index. -/
abbrev BlockCoordinates (n H : ℕ) (M : Type*) :=
  Σ t : CrossingBlock n H, Fin (blockPoleDegree t + 1) × M

theorem blockCoordinates_card_le (n H : ℕ) (M : Type*) [Fintype M] :
    Fintype.card (BlockCoordinates n H M) ≤ n * (H + 1)^3 * Fintype.card M := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : CrossingBlock n H, (H + 1) * Fintype.card M := by
      apply Finset.sum_le_sum
      intro t _
      rw [Fintype.card_prod, Fintype.card_fin]
      apply Nat.mul_le_mul_right
      have := t.2.1.isLt
      have := t.2.2.isLt
      unfold blockPoleDegree
      omega
    _ = _ := by simp [CrossingBlock]; ring

/-- The local decomposition on the block tagged by `t`. It uses the two opposite
orders of the input and output state, with the binomial index ranging to its
actual pole degree. -/
def BlockDecomposition {n H : ℕ} (t : CrossingBlock n H)
    (Y K L : Type*) [Fintype K] [Fintype L] [DecidableEq Y] : Prop :=
  ∃ (a : Fin (blockPoleDegree t + 1) × K → BlockRows t → Y → ℤ)
    (b : Fin (blockPoleDegree t + 1) × K → BlockColumns t → Y → ℤ)
    (c : Fin (blockPoleDegree t + 1) × L → BlockRows t → Y → ℤ)
    (d : Fin (blockPoleDegree t + 1) × L → BlockColumns t → Y → ℤ),
    ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α =
      crossingPairing n H i.val j.val * (if α = β then 1 else 0)

private noncomputable def extendByZero {X Y : Type*} {p : X → Prop}
    (f : {x // p x} → Y → ℤ) (x : X) (y : Y) : ℤ := by
  classical
  exact if h : p x then f ⟨x, h⟩ y else 0

/-- Concatenate the local factorizations and apply the inverse of the signed
integral pairing. The first summand factors on `(i, α) | (j, β)` and the second
on `(i, β) | (j, α)`. -/
theorem assembleCrossingBlocks (n H : ℕ) (Y K L : Type*)
    [Fintype K] [Fintype L] [DecidableEq Y]
    (blocks : ∀ t : CrossingBlock n H, BlockDecomposition t Y K L) :
    ∃ (a b : BlockCoordinates n H K → CrossingState n H → Y → ℤ)
      (c d : BlockCoordinates n H L → CrossingState n H → Y → ℤ),
      ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α =
        (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  classical
  unfold BlockDecomposition at blocks
  choose a b c d hblock using blocks
  let a' (v : BlockCoordinates n H K) := extendByZero (a v.1 v.2)
  let b' (v : BlockCoordinates n H K) := extendByZero (b v.1 v.2)
  let c' (v : BlockCoordinates n H L) := extendByZero (c v.1 v.2)
  let d' (v : BlockCoordinates n H L) := extendByZero (d v.1 v.2)
  suffices h : ∀ i j α β, ∑ k, a' k i α * b' k j β + ∑ l, c' l i β * d' l j α =
      crossingPairing n H i j * (if α = β then 1 else 0) by
    obtain ⟨a'', c'', h'⟩ :=
      normalizeCrossing a' b' c' d' _ (crossingPairing_isUnit n H) h
    exact ⟨a'', b', c'', d', h'⟩
  intro i j α β
  rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  let t₀ : CrossingBlock n H := (i.1, sourceGrade i, sourceGrade j)
  have off (t : CrossingBlock n H) (h : t ≠ t₀ ∨ i.1 ≠ j.1) :
      ¬(isBlockRow t i ∧ isBlockColumn t j) := by
    rintro ⟨hr, hc⟩
    obtain ⟨hm, he⟩ := Prod.mk.inj hr
    obtain ⟨hm', he'⟩ := Prod.mk.inj hc
    have ht : t = t₀ := Prod.ext hm (Prod.ext he he')
    exact h.elim (· ht) (· (hm.symm.trans hm'))
  have zero (t : CrossingBlock n H) (ht : ¬(isBlockRow t i ∧ isBlockColumn t j)) :
      ∑ k, a' ⟨t, k⟩ i α * b' ⟨t, k⟩ j β +
        ∑ l, c' ⟨t, l⟩ i β * d' ⟨t, l⟩ j α = 0 := by
    by_cases hr : isBlockRow t i
    · have hc : ¬isBlockColumn t j := fun hc => ht ⟨hr, hc⟩
      simp [b', d', extendByZero, hc]
    · simp [a', c', extendByZero, hr]
  by_cases hij : i.1 = j.1
  · rw [Finset.sum_eq_single t₀]
    · have hr : isBlockRow t₀ i := rfl
      have hc : isBlockColumn t₀ j := Prod.ext hij rfl
      simpa only [a', b', c', d', extendByZero, dite_eq_left hr, dite_eq_left hc] using
        hblock t₀ ⟨i, hr⟩ ⟨j, hc⟩ α β
    · intro t _ ht
      exact zero t (off t (.inl ht))
    · simp
  · rw [Finset.sum_eq_zero (fun t _ => zero t (off t (.inr hij)))]
    rcases i with ⟨mi, i⟩
    rcases j with ⟨mj, j⟩
    rw [crossingPairing, Matrix.blockDiagonal'_apply_ne _ _ _ hij, zero_mul]


open Lemmata.FockCircuits.FiniteIdentity

/-- Finite-mode states of doubled energy at most `B`. -/
abbrev CrossingCutoff (N : ℕ) (B : ℤ) :=
  Cutoff (fun i : Index N => (Lemmata.FockCircuits.doubledEnergy i.val : ℤ)) B

private theorem degree_of_inhabited_block {n H : ℕ} {t : CrossingBlock n H}
    (i : BlockRows t) (j : BlockColumns t) :
    2 * blockPoleDegree t + 2 = t.2.1.val + t.2.2.val := by
  have hi := Prod.mk.inj i.property
  have hj := Prod.mk.inj j.property
  have he : t.2.1.val = doubledSectorEnergy i.val.2.val := congrArg Fin.val hi.2
  have he' : t.2.2.val = doubledSectorEnergy j.val.2.val := congrArg Fin.val hj.2
  have hm := congrArg Fin.val (hi.1.symm.trans hj.1)
  rw [blockPoleDegree, he, he', doubledSectorEnergy_eq, doubledSectorEnergy_eq]
  omega

/-- Integral crossing at a fixed energy cutoff and shift. The finite-mode
window contains the coefficient of both products, and the sizes of the two
intermediate spaces retain the signs of the shift. -/
theorem finiteShiftedCrossing (N B H E : ℕ) (s : ℤ)
    (hHN : H ≤ N) (hcut : E + B + H + 4 ≤ 2 * N)
    (hs : |2 * (-s - 1)| ≤ (B : ℤ)) :
    ∃ (a b : BlockCoordinates H H (CrossingCutoff N ((E : ℤ) + H + 2*s)) →
        CrossingState H H → CrossingCutoff N E → ℤ)
      (c d : BlockCoordinates H H (CrossingCutoff N ((E : ℤ) + H - 2*s)) →
        CrossingState H H → CrossingCutoff N E → ℤ),
      ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α =
        (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  apply assembleCrossingBlocks
  intro t
  classical
  by_cases ht : Nonempty (BlockRows t × BlockColumns t)
  · obtain ⟨⟨i₀, j₀⟩⟩ := ht
    let A (i : BlockRows t) := sectorIndex hHN i.val.2.val
    let C (j : BlockColumns t) := sectorIndex hHN j.val.2.val
    have hA (i : BlockRows t) : Lemmata.FockCircuits.doubledEnergy (A i).val = t.2.1.val := by
      simp only [A, sectorIndex_energy]
      exact congrArg Fin.val (Prod.mk.inj i.property).2.symm
    have hC (j : BlockColumns t) : Lemmata.FockCircuits.doubledEnergy (C j).val = t.2.2.val := by
      simp only [C, sectorIndex_energy]
      exact congrArg Fin.val (Prod.mk.inj j.property).2.symm
    have hcA (i : BlockRows t) : (A i).val.card = t.1.val + 1 := by
      simp only [A, sectorIndex_card, (Prod.mk.inj i.property).1]
    have hcC (j : BlockColumns t) : (C j).val.card = t.1.val + 1 := by
      simp only [C, sectorIndex_card, (Prod.mk.inj j.property).1]
    obtain ⟨p, q, r, u, hf⟩ := fock_block_cuts N B H E t.2.1.val t.2.2.val
      (t.1.val + 1) (blockPoleDegree t) s A C hA hC hcA hcC
      (degree_of_inhabited_block i₀ j₀) (Nat.le_of_lt_succ t.2.1.isLt)
      (Nat.le_of_lt_succ t.2.2.isLt) hcut hs
    refine ⟨p, q, r, u, ?_⟩
    intro i j α β
    simpa only [A, C, vacuum_matrix_crossingPairing] using (hf i j α β).symm
  · exact ⟨0, 0, 0, 0, fun i j => (ht ⟨(i, j)⟩).elim⟩

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/StateCount.lean
section

/-!
# State counts for the shifted crossing

Appendix B of *VP and VNP differ over every field* bounds the sizes of two
integral factorizations using different energy cutoffs. Energies here are
doubled, so a signed integer shift changes the cutoff by twice that integer.

We use the fermionic partition asymptotic from Khoruzhii's development, count
the finite-mode states, and evaluate the two dimension sequences and both
factorization bounds for the same shift.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped Topology BigOperators
open Lemmata.FockCircuits (partitionSlice partitionDimension mem_partitionSlice fermionIntegral
  fermionIntegral_pos partitionDimension_zero partition_cumulative_log_tendsto cumulativeWeight)

/-- Number of fermionic states of doubled energy at most `H`. Each occupied
mode `i` contributes `2*i+1`. -/
def cutoffCount (H : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (H+1), partitionDimension k

/-- Base-two growth constant for a cutoff measured in doubled energy. -/
noncomputable def stateExponent : ℝ :=
  2 * Real.sqrt (fermionIntegral / 2) / Real.log 2

theorem stateExponent_pos : 0 < stateExponent :=
  div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (half_pos fermionIntegral_pos)))
    (Real.log_pos (by norm_num))

theorem cutoffCount_pos (H : ℕ) : 0 < cutoffCount H := by
  have h := Finset.single_le_sum (s := Finset.range (H+1)) (f := partitionDimension)
    (fun _ _ => Nat.zero_le _) (a := 0) (Finset.mem_range.mpr (Nat.zero_lt_succ H))
  exact (Nat.zero_lt_one.trans_le (by simpa only [partitionDimension_zero, cutoffCount] using h))

/-- The partition-function asymptotic in the logarithmic base and energy units
of the two shifted flattening bounds. -/
theorem cutoffCount_limit :
    Tendsto (fun k : ℕ => Real.logb 2 (cutoffCount k) / Real.sqrt k)
      atTop (𝓝 stateExponent) := by
  have h := partition_cumulative_log_tendsto.div_const (Real.log 2)
  apply h.congr fun k => ?_
  simp only [cumulativeWeight, Real.logb, cutoffCount, Nat.cast_sum]
  ring

private def partitionCutoff (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (k+1)).biUnion partitionSlice

private theorem mem_partitionCutoff {k : ℕ} {s : Finset ℕ} :
    s ∈ partitionCutoff k ↔ Lemmata.FockCircuits.doubledEnergy s ≤ k := by
  simp only [partitionCutoff, Finset.mem_biUnion, Finset.mem_range, mem_partitionSlice]
  constructor
  · rintro ⟨e, he, rfl⟩
    omega
  · intro hs
    exact ⟨_, by omega, rfl⟩

private theorem card_partitionCutoff (k : ℕ) :
    (partitionCutoff k).card = cutoffCount k := by
  apply Finset.card_biUnion
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro s hsa hsb
  exact hab ((mem_partitionSlice.mp hsa).symm.trans (mem_partitionSlice.mp hsb))

theorem doubledEnergy_map_val {N : ℕ} (s : Occupation N) :
    (Lemmata.FockCircuits.doubledEnergy (s.map Fin.valEmbedding) : ℤ) = doubledEnergy s := by
  simp [Lemmata.FockCircuits.doubledEnergy, doubledEnergy, Fin.valEmbedding]

private def forgetModeBound (N k : ℕ) :
    {s : Occupation N // doubledEnergy s ≤ (k : ℤ)} ↪ partitionCutoff k where
  toFun s := ⟨s.val.map Fin.valEmbedding, mem_partitionCutoff.mpr (by
    exact_mod_cast ((doubledEnergy_map_val s.val).le.trans s.property))⟩
  inj' := fun _ _ h => Subtype.ext <| Finset.map_injective Fin.valEmbedding (congrArg Subtype.val h)

/-- The dimension bound for finite occupation states of doubled energy at most `k`. -/
theorem occupationCount_le (N k : ℕ) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ (k : ℤ)} ≤
      cutoffCount k := by
  rw [← card_partitionCutoff, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective _ (forgetModeBound N k).injective

/-- Once modes below `k` are included, the entire partition cutoff occurs. -/
theorem occupationCount_eq (N k : ℕ) (hk : k ≤ N) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ (k : ℤ)} =
      cutoffCount k := by
  rw [← card_partitionCutoff, ← Fintype.card_coe]
  apply Fintype.card_of_bijective (f := forgetModeBound N k)
  refine ⟨(forgetModeBound N k).injective, ?_⟩
  intro s
  have hs := mem_partitionCutoff.mp s.property
  have hb (i : ℕ) (hi : i ∈ s.val) : i < N := by
    have hi' := Finset.single_le_sum (f := fun j : ℕ => 2*j+1) (fun j _ => Nat.zero_le _) hi
    change 2*i+1 ≤ Lemmata.FockCircuits.doubledEnergy s.val at hi'
    omega
  refine ⟨⟨s.val.attachFin hb, ?_⟩, ?_⟩
  · rw [← doubledEnergy_map_val, Finset.map_valEmbedding_attachFin]
    exact_mod_cast hs
  · exact Subtype.ext (Finset.map_valEmbedding_attachFin hb)

/-- A negative doubled-energy cutoff contains no states, including the vacuum. -/
theorem occupationCount_of_neg (N : ℕ) {B : ℤ} (hB : B < 0) :
    Fintype.card {s : Occupation N // doubledEnergy s ≤ B} = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun s => ?_⟩
  have h := s.property
  rw [← doubledEnergy_map_val] at h
  omega

/-- A signed integer cut at quadratic scale. In particular the displacement may be negative. -/
noncomputable def roundedQuadratic (a : ℝ) (n : ℕ) : ℤ :=
  ⌊(n : ℝ) ^ 2 * a⌋

theorem tendsto_roundedQuadratic (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (roundedQuadratic a n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hlower : Tendsto (fun n : ℕ ↦ a - 1 / (n : ℝ) ^ 2) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    change a - 1 / (n : ℝ) ^ 2 ≤ (⌊(n : ℝ) ^ 2 * a⌋ : ℝ) / (n : ℝ) ^ 2
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith only [Int.lt_floor_add_one ((n : ℝ) ^ 2 * a)]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    exact (div_le_iff₀ hn').2 (mul_comm a ((n : ℝ) ^ 2) ▸ Int.floor_le _)

/-- A nonnegative integer energy, obtained from the signed cut by truncation at zero. -/
noncomputable def quadraticEnergy (a : ℝ) (n : ℕ) : ℕ :=
  (roundedQuadratic a n).toNat

private theorem tendsto_quadraticScale_toNat {g : ℕ → ℤ} {a : ℝ} (ha : 0 < a)
    (hg : Tendsto (fun n : ℕ ↦ (g n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ ((g n).toNat : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  apply hg.congr'
  filter_upwards [hg.eventually_const_lt ha] with n hn
  have hnonneg : (0 : ℝ) ≤ g n := by
    by_contra! hneg
    exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _))
  have hcast := Int.toNat_of_nonneg (show 0 ≤ g n by exact_mod_cast hnonneg)
  have heq : ((g n).toNat : ℝ) = g n := by exact_mod_cast hcast
  exact congrArg (fun x : ℝ ↦ x / (n : ℝ) ^ 2) heq.symm

theorem tendsto_quadraticEnergy {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (quadraticEnergy a n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) :=
  tendsto_quadraticScale_toNat ha (tendsto_roundedQuadratic a)

/-- Both shifted energies use the same integer displacement. -/
noncomputable def shiftedEnergy (v w δ : ℝ) (positive : Bool) (n : ℕ) : ℕ :=
  let base : ℤ := quadraticEnergy v n + (quadraticEnergy w n : ℤ)
  let displacement := 2 * roundedQuadratic δ n
  (if positive then base + displacement else base - displacement).toNat

theorem tendsto_shiftedEnergy {v w δ : ℝ} (hv : 0 < v) (hw : 0 < w) (positive : Bool)
    (h : 0 < (if positive then v + w + 2 * δ else v + w - 2 * δ)) :
    Tendsto (fun n : ℕ ↦ (shiftedEnergy v w δ positive n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (if positive then v + w + 2 * δ else v + w - 2 * δ)) := by
  have hbase := (tendsto_quadraticEnergy hv).add (tendsto_quadraticEnergy hw)
  have hdisp := (tendsto_roundedQuadratic δ).const_mul 2
  unfold shiftedEnergy
  apply tendsto_quadraticScale_toNat h
  cases positive
  · simpa only [Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_add, Int.cast_natCast,
      Int.cast_mul, Int.cast_ofNat, sub_div, add_div, mul_div_assoc] using hbase.sub hdisp
  · simpa only [↓reduceIte, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
      add_div, mul_div_assoc] using hbase.add hdisp

/-- The logarithmic state-count asymptotic along an integral cutoff growing as
`v * n²`. The growth constant is expressed in base two. -/
theorem count_quadratic_limit (D H : ℕ → ℕ) {c v : ℝ} (hv : 0 < v)
    (hD : Tendsto (fun k : ℕ => Real.logb 2 (D k) / Real.sqrt k) atTop (𝓝 c))
    (hH : Tendsto (fun n : ℕ => (H n : ℝ) / (n : ℝ)^2) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => Real.logb 2 (D (H n)) / n) atTop (𝓝 (c * Real.sqrt v)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn2 : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn
  have hHreal := hH.pos_mul_atTop hv hn2
  have hHtop : Tendsto H atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply hHreal.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp [hn']
  have hs : Tendsto (fun n : ℕ => Real.sqrt (H n) / n) atTop (𝓝 (Real.sqrt v)) := by
    refine hH.sqrt.congr fun n => ?_
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  refine ((hD.comp hHtop).mul hs).congr' ?_
  filter_upwards [hHtop.eventually_gt_atTop 0] with n hn
  have hp : Real.sqrt (H n) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  change Real.logb 2 (D (H n)) / Real.sqrt (H n) * (Real.sqrt (H n) / n) =
    Real.logb 2 (D (H n)) / n
  field_simp [hp]

/-- A fixed power of the quadratic energy cutoff has subexponential size. -/
theorem logb_polynomial_overhead (h : ℕ → ℕ) (v : ℝ) (d : ℕ)
    (hh : Tendsto (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)^2) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (((h n + 1)^d : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have upper : Tendsto (fun n : ℕ ↦ ((d : ℝ) * 3) * (Real.logb 2 n / n)) atTop (𝓝 0) := by
    simpa using hlog.const_mul ((d : ℝ) * 3)
  apply squeeze_zero' _ _ upper
  · filter_upwards with n
    apply div_nonneg _ (Nat.cast_nonneg n)
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  · filter_upwards [hh.eventually (gt_mem_nhds (show v < v + 1 by linarith)),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (v+2),
      eventually_ge_atTop (1 : ℕ)] with n hn hv hn1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnpos : 0 < (n : ℝ) := by linarith
    have hh' : (h n : ℝ) < (v + 1) * (n : ℝ)^2 :=
      (div_lt_iff₀ (sq_pos_of_pos hnpos)).mp hn
    have bound : (h n : ℝ) + 1 ≤ (n : ℝ)^3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (n : ℝ)),
        sq_nonneg ((n : ℝ)-1)]
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.logb_pow]
    calc
      _ ≤ (d : ℝ) * Real.logb 2 ((n : ℝ)^3) / n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.logb_le_logb_of_le (by norm_num) (by positivity) bound) (by positivity))
          (by positivity)
      _ = _ := by rw [Real.logb_pow]; push_cast; ring

/-- Removing the empty state preserves any positive exponential growth rate. -/
theorem logb_pred_rate (D : ℕ → ℕ) (t : ℝ) (ht : 0 < t)
    (hD : Tendsto (fun n : ℕ ↦ Real.logb 2 (D n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 ((D n - 1 : ℕ) : ℝ) / n) atTop (𝓝 t) := by
  have hlarge : ∀ᶠ n in atTop, 2 ≤ D n := by
    filter_upwards [hD.eventually (lt_mem_nhds ht)] with n hn
    by_contra! h
    have heq : D n = 0 ∨ D n = 1 := by omega
    rcases heq with h0 | h1 <;> simp_all
  have hlower : Tendsto (fun n : ℕ ↦ Real.logb 2 (D n : ℝ) / n - 1 / n) atTop (𝓝 t) := by
    simpa using hD.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hD
  · filter_upwards [hlarge] with n hn
    have h1 : 0 < ((D n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < D n - 1 by omega)
    have h2 : (D n : ℝ) ≤ ((D n - 1 : ℕ) : ℝ) * 2 := by
      exact_mod_cast (show D n ≤ (D n - 1) * 2 by omega)
    have H := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by exact_mod_cast (show 0 < D n by omega)) h2
    rw [Real.logb_mul h1.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at H
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards [hlarge] with n hn
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast (show 0 < D n - 1 by omega)) (by exact_mod_cast Nat.sub_le (D n) 1)

/-- Doubled-energy cutoff of a wire with prescribed base-two logarithmic rate. -/
noncomputable def crossingEnergy (t : ℝ) (n : ℕ) : ℕ :=
  quadraticEnergy ((t / stateExponent)^2) n

/-- The integer shift shared by the two crossing factorizations. -/
noncomputable def crossingShift (δ : ℝ) (n : ℕ) : ℤ :=
  roundedQuadratic (δ / (2 * stateExponent^2)) n

/-- The number of available factor coordinates on one of the two cuts, including
the polynomial cost of summing over cardinalities, energies, and monomials. -/
noncomputable def crossingFactorBound (t u δ : ℝ) (positive : Bool) (n : ℕ) : ℕ :=
  let H := crossingEnergy t n
  let E := crossingEnergy u n
  let s := crossingShift δ n
  let B : ℤ := if positive then H + (E : ℤ) + 2*s else H + (E : ℤ) - 2*s
  (H+1)^4 * cutoffCount B.toNat

theorem crossingEnergy_count_limit (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => Real.logb 2 (cutoffCount (crossingEnergy t n)) / n)
      atTop (𝓝 t) := by
  have hp := div_pos ht stateExponent_pos
  have h := count_quadratic_limit cutoffCount (crossingEnergy t) (sq_pos_of_pos hp)
    cutoffCount_limit (tendsto_quadraticEnergy (sq_pos_of_pos hp))
  rwa [Real.sqrt_sq hp.le, mul_div_cancel₀ _ stateExponent_pos.ne'] at h

/-- The exponential rates in Theorem 3.1, using one integral displacement for both
bounds. The first dimension omits the empty state and the second includes it. -/
theorem shiftedCrossing_rates (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2+u^2) < δ) (hhi : δ < t^2+u^2) :
    Tendsto (fun n : ℕ => Real.logb 2 ((cutoffCount (crossingEnergy t n) - 1 : ℕ) : ℝ) / n)
      atTop (𝓝 t) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (cutoffCount (crossingEnergy u n)) / n)
      atTop (𝓝 u) ∧
    ∀ positive : Bool,
      Tendsto (fun n : ℕ => Real.logb 2 (crossingFactorBound t u δ positive n) / n) atTop
        (𝓝 (Real.sqrt (if positive then t^2+u^2+δ else t^2+u^2-δ))) := by
  refine ⟨logb_pred_rate _ t ht (crossingEnergy_count_limit t ht),
    crossingEnergy_count_limit u hu, ?_⟩
  intro positive
  let v := (t / stateExponent)^2
  let w := (u / stateExponent)^2
  let d := δ / (2 * stateExponent^2)
  let T := if positive then t^2+u^2+δ else t^2+u^2-δ
  have hc := stateExponent_pos
  have hv : 0 < v := sq_pos_of_pos (div_pos ht hc)
  have hw : 0 < w := sq_pos_of_pos (div_pos hu hc)
  have hT : 0 < T := by cases positive <;> dsimp [T] <;> linarith
  have hscale : (if positive then v + w + 2*d else v + w - 2*d) = T / stateExponent^2 := by
    cases positive <;> dsimp [v, w, d, T] <;> field_simp
  have hpos : 0 < (if positive then v + w + 2*d else v + w - 2*d) :=
    hscale ▸ div_pos hT (sq_pos_of_pos hc)
  have hcount := count_quadratic_limit cutoffCount (shiftedEnergy v w d positive)
    hpos cutoffCount_limit (tendsto_shiftedEnergy hv hw positive hpos)
  rw [hscale, Real.sqrt_div hT.le, Real.sqrt_sq hc.le, mul_div_cancel₀ _ hc.ne'] at hcount
  have hpoly := logb_polynomial_overhead (crossingEnergy t) v 4 (tendsto_quadraticEnergy hv)
  have htotal := hpoly.add hcount
  rw [zero_add] at htotal
  apply htotal.congr fun n => ?_
  change Real.logb 2 (((crossingEnergy t n + 1)^4 : ℕ) : ℝ) / n +
    Real.logb 2 (cutoffCount (shiftedEnergy v w d positive n)) / n =
    Real.logb 2 ((((crossingEnergy t n + 1)^4 : ℕ) *
      cutoffCount (shiftedEnergy v w d positive n) : ℕ) : ℝ) / n
  have hn : 0 < (cutoffCount (shiftedEnergy v w d positive n) : ℝ) := by
    exact_mod_cast cutoffCount_pos _
  rw [Nat.cast_mul, Real.logb_mul (by positivity) hn.ne', add_div]

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/CrossingCard.lean
section

/-!
# Dimensions of the two wires in the shifted crossing

The operator indices in Appendix B range over nonvacuum occupation states.
The sigma type used for the integral pairing separates these states by their
positive particle number. Counting that type removes exactly the vacuum.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

private abbrev OccupationsBelow (H : ℕ) :=
  {s : Occupation H // doubledEnergy s ≤ (H : ℤ)}

private def emptyOccupation (H : ℕ) : OccupationsBelow H :=
  ⟨∅, by simp [doubledEnergy]⟩

private def nonvacuumEquiv (H : ℕ) :
    {s : OccupationsBelow H // s ≠ emptyOccupation H} ≃ BoundedState H where
  toFun s := ⟨s.val.val.map Fin.valEmbedding, by
    have hn : s.val.val ≠ ∅ := fun hz => s.prop (Subtype.ext hz)
    exact (Finset.nonempty_iff_ne_empty.mpr hn).map, by
    change Lemmata.FockCircuits.doubledEnergy _ ≤ H
    exact_mod_cast (doubledEnergy_map_val s.val.val).le.trans s.val.prop⟩
  invFun s := by
    have hbound (i : ℕ) (hi : i ∈ s.val) : i < H := by
      have := Finset.single_le_sum (f := fun j : ℕ => 2*j+1) (fun _ _ => Nat.zero_le _) hi
      have := s.prop.2
      omega
    refine ⟨⟨s.val.attachFin hbound, ?_⟩, ?_⟩
    · rw [← doubledEnergy_map_val, Finset.map_valEmbedding_attachFin]
      exact_mod_cast s.prop.2
    · intro he
      have hc := congrArg (fun p : OccupationsBelow H => p.val.card) he
      simp [emptyOccupation] at hc
      exact s.prop.1.ne_empty hc
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    apply Finset.map_injective Fin.valEmbedding
    exact Finset.map_valEmbedding_attachFin _
  right_inv s := Subtype.ext (Finset.map_valEmbedding_attachFin _)

/-- The positive particle-number sectors together index exactly the cutoff count
minus the unique empty occupation state. This includes the zero-energy cutoff. -/
theorem crossingState_card (H : ℕ) :
    Fintype.card (Σ m : Fin H, EnergySector H (m.val + 1) H) = cutoffCount H - 1 := by
  classical
  have h := Fintype.card_congr ((Equiv.optionCongr
    ((boundedStateEquivSectors H).symm.trans (nonvacuumEquiv H).symm)).trans
    (Equiv.optionSubtypeNe (emptyOccupation H)))
  rw [Fintype.card_option, occupationCount_eq H H le_rfl] at h
  omega

open Lemmata.FockCircuits.FiniteIdentity (Index)

private abbrev indexEnergy {N : ℕ} (p : Index N) : ℤ :=
  Lemmata.FockCircuits.doubledEnergy p.val

private theorem modeCutoff_card (N : ℕ) (B : ℤ) :
    Fintype.card (Cutoff (indexEnergy (N := N)) B) =
      Fintype.card (Cutoff (doubledEnergy (N := N)) B) := by
  symm
  let toIndex (s : Cutoff (doubledEnergy (N := N)) B) : Cutoff (indexEnergy (N := N)) B :=
    ⟨⟨s.1.map Fin.valEmbedding, Finset.mem_powerset.mpr (by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_range.mpr j.isLt)⟩, (doubledEnergy_map_val s.1).le.trans s.2⟩
  apply Fintype.card_of_bijective (f := toIndex)
  constructor
  · intro s t h
    exact Subtype.ext <| Finset.map_injective Fin.valEmbedding <| congrArg (fun p => p.val.val) h
  · intro p
    have h (i : ℕ) (hi : i ∈ p.val.val) : i < N :=
      Finset.mem_range.mp (Finset.mem_powerset.mp p.val.property hi)
    refine ⟨⟨p.val.val.attachFin h, ?_⟩, Subtype.ext <| Subtype.ext ?_⟩
    · rw [← doubledEnergy_map_val, Finset.map_valEmbedding_attachFin]
      exact p.property
    · exact Finset.map_valEmbedding_attachFin h

/-- Upper bound for the number of finite-mode matrix indices below an integer cutoff. -/
theorem modeCutoff_card_le (N : ℕ) (B : ℤ) :
    Fintype.card (Cutoff (fun p : Index N => (Lemmata.FockCircuits.doubledEnergy p.1 : ℤ)) B) ≤
      cutoffCount B.toNat := by
  rw [modeCutoff_card]
  by_cases h : 0 ≤ B
  · simpa only [Int.toNat_of_nonneg h] using occupationCount_le N B.toNat
  · rw [occupationCount_of_neg N (lt_of_not_ge h)]
    exact Nat.zero_le _

/-- A finite-mode matrix with at least `E` modes realizes every state at energy at most `E`. -/
theorem modeCutoff_card_eq (N E : ℕ) (h : E ≤ N) :
    Fintype.card (Cutoff (fun p : Index N => (Lemmata.FockCircuits.doubledEnergy p.1 : ℤ)) E) =
      cutoffCount E :=
  (modeCutoff_card N E).trans (occupationCount_eq N E h)

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ShiftedCrossing.lean
section

/-!
# Integral factorizations for the two-wire crossing tensor

The wire labels are numbered from zero, and each of the two summands has its
own number of factor coordinates. The four integer arrays can be reduced into
any field without changing either cut.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped BigOperators Topology

/-- Two integral matrix factorizations, one on each of the two cuts of the
product of the two identity wires. -/
structure IntegralCrossing (x y plus minus : ℕ) where
  /-- The integer factor indexed by the first operator index `i` and output state `α` on the
  forward cut. -/
  leftPlus : Fin plus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the second operator index `j` and input state `β` on the
  forward cut. -/
  rightPlus : Fin plus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the first operator index `i` and input state `β` on the
  reversed cut. -/
  leftMinus : Fin minus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the second operator index `j` and output state `α` on the
  reversed cut. -/
  rightMinus : Fin minus → Fin x → Fin y → ℤ
  identity : ∀ i j α β,
    ∑ k, leftPlus k i α * rightPlus k j β + ∑ k, leftMinus k i β * rightMinus k j α =
      (if i = j then 1 else 0) * (if α = β then 1 else 0)

private noncomputable def padded {K X Y : Type*} [Fintype K] (r : ℕ)
    (f : K → X → Y → ℤ) (k : Fin r) (x : X) (y : Y) : ℤ :=
  if h : k.val < Fintype.card K then f ((Fintype.equivFin K).symm ⟨k.val, h⟩) x y else 0

private theorem padded_contraction {K X Y : Type*} [Fintype K] {r : ℕ}
    (hr : Fintype.card K ≤ r) (f g : K → X → Y → ℤ) (i j : X) (α β : Y) :
    ∑ k, padded r f k i α * padded r g k j β = ∑ k, f k i α * g k j β := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Fin.sum_trunc (hf := fun k => by simp [padded, Fin.natAdd])]
  simpa [padded] using (Fintype.equivFin K).symm.sum_comp (fun k => f k i α * g k j β)

/-- Convert the state and factor indices of an integral crossing to numbered
wires, padding each cut independently to its prescribed bound. -/
theorem integralCrossing_of_factors {X Y K L : Type*}
    [Fintype X] [Fintype Y] [Fintype K] [Fintype L] [DecidableEq X] [DecidableEq Y]
    {x y plus minus : ℕ} (hx : Fintype.card X = x) (hy : Fintype.card Y = y)
    (hk : Fintype.card K ≤ plus) (hl : Fintype.card L ≤ minus)
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ k, c k i β * d k j α =
      (if i = j then 1 else 0) * (if α = β then 1 else 0)) :
    Nonempty (IntegralCrossing x y plus minus) := by
  let ex := (Fintype.equivFinOfCardEq hx).symm
  let ey := (Fintype.equivFinOfCardEq hy).symm
  refine ⟨⟨fun k i α => padded _ a k (ex i) (ey α),
    fun k j β => padded _ b k (ex j) (ey β), fun k i β => padded _ c k (ex i) (ey β),
    fun k j α => padded _ d k (ex j) (ey α), ?_⟩⟩
  intro i j α β
  rw [padded_contraction hk, padded_contraction hl, h]
  simp

/-- The same four integer factors give a decomposition of the two identity
wires over every field with the indicated flattening rank bounds. The first
tensor is flattened on `(i,α)|(j,β)` and the second on `(i,β)|(j,α)`. -/
theorem IntegralCrossing.flatteningRanks {x y plus minus : ℕ}
    (f : IntegralCrossing x y plus minus) (R : Type*) [Field R] :
    ∃ P M : Matrix (Fin x × Fin y) (Fin x × Fin y) R,
      P.rank ≤ plus ∧ M.rank ≤ minus ∧ ∀ i j α β,
        P (i,α) (j,β) + M (i,β) (j,α) =
          (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  let P : Matrix (Fin x × Fin y) (Fin x × Fin y) R :=
    fun a b => (↑(∑ k, f.leftPlus k a.1 a.2 * f.rightPlus k b.1 b.2) : R)
  let M : Matrix (Fin x × Fin y) (Fin x × Fin y) R :=
    fun a b => (↑(∑ k, f.leftMinus k a.1 a.2 * f.rightMinus k b.1 b.2) : R)
  refine ⟨P, M, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using
      factorization_rank (R := R) (fun k (p : Fin x × Fin y) => f.leftPlus k p.1 p.2)
        (fun k (p : Fin x × Fin y) => f.rightPlus k p.1 p.2)
  · simpa only [Fintype.card_fin] using
      factorization_rank (R := R) (fun k (p : Fin x × Fin y) => f.leftMinus k p.1 p.2)
        (fun k (p : Fin x × Fin y) => f.rightMinus k p.1 p.2)
  · intro i j α β
    dsimp only [P, M]
    rw [← Int.cast_add, f.identity]
    simp only [Int.cast_mul, apply_ite Int.cast, Int.cast_one, Int.cast_zero]


/-- Finite, integer form of the shifted crossing in doubled energy units.
The first wire omits the empty state, and the intermediate cutoffs differ by
twice the Laurent coefficient shift. -/
theorem integral_shifted_crossing (H E : ℕ) (s : ℤ) :
    Nonempty (IntegralCrossing (cutoffCount H - 1) (cutoffCount E)
      ((H+1)^4 * cutoffCount ((E : ℤ) + H + 2*s).toNat)
      ((H+1)^4 * cutoffCount ((E : ℤ) + H - 2*s).toNat)) := by
  let B := (2*(-s-1)).natAbs
  let N := E + B + H + 4
  have hs : |2*(-s-1)| ≤ (B : ℤ) := by simp [B]
  obtain ⟨a, b, c, d, hid⟩ := finiteShiftedCrossing N B H E s (by dsimp [N]; omega)
    (by dsimp [N]; omega) hs
  have bound (v : ℤ) : Fintype.card (BlockCoordinates H H (CrossingCutoff N v)) ≤
      (H+1)^4 * cutoffCount v.toNat := by
    apply (blockCoordinates_card_le H H (CrossingCutoff N v)).trans
    apply Nat.mul_le_mul _ (modeCutoff_card_le N v)
    calc
      H * (H+1)^3 ≤ (H+1) * (H+1)^3 := Nat.mul_le_mul_right _ (by omega)
      _ = (H+1)^4 := by ring
  exact integralCrossing_of_factors (crossingState_card H) (modeCutoff_card_eq N E (by dsimp [N]; omega))
    (bound _) (bound _) a b c d hid

/-- Theorem 3.1 of *VP and VNP differ over every field*. For two prescribed
wire rates and one signed shift, the same integer tensors work over every field.
The limits of the two factor bounds are distinct when the shift is nonzero.
The ordinary flattening ranks follow from `IntegralCrossing.flatteningRanks`. -/
theorem shiftedCrossing (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2+u^2) < δ) (hhi : δ < t^2+u^2) :
    ∃ x y plus minus : ℕ → ℕ,
      Tendsto (fun n : ℕ => Real.logb 2 (x n) / n) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (y n) / n) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (plus n) / n) atTop (𝓝 (Real.sqrt (t^2+u^2+δ))) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (minus n) / n) atTop (𝓝 (Real.sqrt (t^2+u^2-δ))) ∧
      ∀ n, Nonempty (IntegralCrossing (x n) (y n) (plus n) (minus n)) := by
  obtain ⟨hx, hy, hr⟩ := shiftedCrossing_rates t u δ ht hu hlo hhi
  refine ⟨_, _, crossingFactorBound t u δ true, crossingFactorBound t u δ false,
    hx, hy, hr true, hr false, ?_⟩
  intro n
  simpa only [crossingFactorBound, Bool.false_eq_true, ↓reduceIte, add_comm
    (crossingEnergy t n : ℤ) (crossingEnergy u n : ℤ)] using
      integral_shifted_crossing (crossingEnergy t n) (crossingEnergy u n) (crossingShift δ n)

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/CrossingPlacement.lean
section

/-!
# Placing the two crossing wires at tensor parties

The four roles in Lemma 3.2 are the positive and negative endpoints of the two
wires. An arbitrary map from roles to parties may put several endpoints at one
party. Its local basis retains a coordinate for each role at that party.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open VPVNP.WireTensor
open scoped BigOperators

/-- The two copies of `Bool` label the two wires. On either wire, `false` is
the positive endpoint and `true` is the negative endpoint. -/
abbrev Terminal := Bool ⊕ Bool

/-- Basis label carried by each terminal. -/
abbrev terminalBasis (x y : ℕ) : Terminal → Type
  | .inl _ => Fin x
  | .inr _ => Fin y

instance (x y : ℕ) (r : Terminal) : Fintype (terminalBasis x y r) := by
  cases r <;> exact inferInstanceAs (Fintype (Fin _))

variable {x y plus minus : ℕ} {J k : Type*}

/-- The first ordinary summand uses the cut pairing equal endpoint signs. -/
def plusArray (k : Type*) [Ring k] (f : IntegralCrossing x y plus minus) :
    WireTensor.Array k (terminalBasis x y) := fun z =>
  ∑ a, (f.leftPlus a (z (.inl false)) (z (.inr false)) : k) *
    (f.rightPlus a (z (.inl true)) (z (.inr true)) : k)

/-- The second ordinary summand pairs opposite endpoint signs. -/
def minusArray (k : Type*) [Ring k] (f : IntegralCrossing x y plus minus) :
    WireTensor.Array k (terminalBasis x y) := fun z =>
  ∑ a, (f.leftMinus a (z (.inl false)) (z (.inr true)) : k) *
    (f.rightMinus a (z (.inl true)) (z (.inr false)) : k)

/-- The chosen integral crossing factors sum to the product of the two
Kronecker deltas in any coefficient ring. -/
theorem plusArray_add_minusArray [Ring k] (f : IntegralCrossing x y plus minus)
    (z : (r : Terminal) → terminalBasis x y r) :
    plusArray k f z + minusArray k f z =
      (if (z (.inl false) : Fin x) = z (.inl true) then 1 else 0) *
      (if (z (.inr false) : Fin y) = z (.inr true) then 1 else 0) := by
  simpa only [plusArray, minusArray, map_add, map_mul, map_sum, apply_ite (Int.castRingHom k),
    map_one, map_zero, Int.coe_castRingHom] using congrArg (Int.castRingHom k)
    (f.identity (z (.inl false)) (z (.inl true)) (z (.inr false)) (z (.inr true)))

variable [Fintype J] [CommRing k]

/-- Product of the two identity wires at the designated parties. -/
noncomputable def terminalWires (p : Terminal → J) (x y : ℕ) : Tensor k J :=
  tensorProduct (wire (p (.inl false)) (p (.inl true)) (Fin x))
    (wire (p (.inr false)) (p (.inr true)) (Fin y))

private def terminalEquiv (p : Terminal → J) (x y : ℕ) (j : J) :
    (terminalWires (k := k) p x y).Basis j ≃
      ((r : Terminal) → j = p r → terminalBasis x y r) where
  toFun w
    | .inl false => w.1.1
    | .inl true => w.1.2
    | .inr false => w.2.1
    | .inr true => w.2.2
  invFun z := ((z (.inl false), z (.inl true)), z (.inr false), z (.inr true))
  left_inv _ := rfl
  right_inv z := by funext r; rcases r with (_ | _) | (_ | _) <;> rfl

/-- The direct sum of the two placed ordinary summands locally restricts to
the two-wire tensor. This covers arbitrary coincidences among all terminals. -/
theorem placed_crossing_restricts (p : Terminal → J) (f : IntegralCrossing x y plus minus) :
    Restricts (directSum (placedTensor p (terminalBasis x y) (plusArray k f))
      (placedTensor p (terminalBasis x y) (minusArray k f))) (terminalWires p x y) := by
  let P := placedTensor p (terminalBasis x y) (plusArray k f)
  let M := placedTensor p (terminalBasis x y) (minusArray k f)
  apply (directSum_restricts_add P.coeff M.coeff).trans
  apply (restricts_of_reindex (fun j => terminalEquiv p x y j) _).1
  intro z
  let coords : (r : Terminal) → terminalBasis x y r :=
    fun r => terminalEquiv p x y (p r) (z (p r)) r rfl
  change (terminalWires p x y).coeff z = plusArray k f coords + minusArray k f coords
  rw [plusArray_add_minusArray]
  have hxPlus : coords (.inl false) = (z (p (.inl false))).1.1 rfl := rfl
  have hxMinus : coords (.inl true) = (z (p (.inl true))).1.2 rfl := rfl
  have hyPlus : coords (.inr false) = (z (p (.inr false))).2.1 rfl := rfl
  have hyMinus : coords (.inr true) = (z (p (.inr true))).2.2 rfl := rfl
  simp only [terminalWires, tensorProduct, wire, hxPlus, hxMinus, hyPlus, hyMinus]
  split_ifs <;> simp_all

/-- Side of the two-center cut. The second cut reverses the ends of the Y wire. -/
def cutSide (flipY : Bool) : Terminal → Bool
  | .inl b => b
  | .inr b => b.xor flipY

/-- The four terminal wires to their respective centers and the wire carrying
the factorization index between the two centers. -/
noncomputable def crossingNetwork (p : Terminal → J) (center : Bool → J)
    (flipY : Bool) (x y rank : ℕ) : Tensor k J :=
  wireNetwork (cutSource p center) (cutTarget (cutSide flipY) center)
    (cutBasis (terminalBasis x y) (Fin rank))

/-- Realize the two shifted factors at independently placed pairs of centers.
A local restriction of the direct sum of the two wire networks gives the two
original identity wires at the four terminals. -/
theorem crossingNetworks_restricts (p : Terminal → J) (centerPlus centerMinus : Bool → J)
    (f : IntegralCrossing x y plus minus) :
    Restricts (directSum (crossingNetwork p centerPlus false x y plus)
      (crossingNetwork p centerMinus true x y minus)) (terminalWires (k := k) p x y) := by
  apply Restricts.trans _ (placed_crossing_restricts p f)
  apply directSum_restricts
  · exact cutFactorization_restricts p (cutSide false) centerPlus (terminalBasis x y) (Fin plus)
      (fun z a => (f.leftPlus a (z (.inl false) rfl) (z (.inr false) rfl) : k))
      (fun z a => (f.rightPlus a (z (.inl true) rfl) (z (.inr true) rfl) : k))
  · exact cutFactorization_restricts p (cutSide true) centerMinus (terminalBasis x y) (Fin minus)
      (fun z a => (f.leftMinus a (z (.inl false) rfl) (z (.inr true) rfl) : k))
      (fun z a => (f.rightMinus a (z (.inl true) rfl) (z (.inr false) rfl) : k))

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/CrossingSpectralBound.lean
section

/-!
# Spectral bounds for the two shifted crossing cuts

Section 3.2 of *VP and VNP differ over every field* places four terminals and
two pairs of auxiliary centers at a single spectral point. The two cuts have
independent ranks. This file derives the numerical inequality in the wire
distances from the integral factors and local restrictions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open VPVNP.WireTensor
open scoped NNReal

variable {k J : Type*} [Field k] [Fintype J] (F : SpectralPoint k J)
variable {x y plus minus : ℕ}

/-- The sum of the spectral values of the two cut networks bounds the value
of the original wires, including when some of the wire dimensions vanish. -/
theorem crossing_value_le (p : Terminal → J) (cp cm : Bool → J)
    (f : IntegralCrossing x y plus minus) :
    F.value (terminalWires p x y) ≤ F.value (crossingNetwork p cp false x y plus) +
      F.value (crossingNetwork p cm true x y minus) :=
  (F.monotone (crossingNetworks_restricts p cp cm f)).trans_eq (F.value_directSum _ _)

private theorem card_fin_instance (n : ℕ) (inst : Fintype (Fin n)) :
    @Fintype.card (Fin n) inst = n := by
  exact (@Fintype.card_congr _ _ inst (Fin.fintype n) (Equiv.refl _)).trans (Fintype.card_fin n)

/-- The four terminal wires and one rank wire give the cost of either cut.
Reversing the second wire exchanges its assignments to the two centers. -/
theorem crossingNetwork_value (p : Terminal → J) (c : Bool → J) (flipY : Bool) {rank : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < rank) :
    (F.value (crossingNetwork p c flipY x y rank) : ℝ) =
      (x : ℝ) ^ (F.wireDistance (p (.inl false)) (c false) +
        F.wireDistance (p (.inl true)) (c true)) *
      (y : ℝ) ^ (F.wireDistance (p (.inr flipY)) (c false) +
        F.wireDistance (p (.inr (!flipY))) (c true)) *
      (rank : ℝ) ^ F.wireDistance (c false) (c true) := by
  have hx' : 0 < (x : ℝ) := Nat.cast_pos.mpr hx
  have hy' : 0 < (y : ℝ) := Nat.cast_pos.mpr hy
  let dims : Option Terminal → ℕ
    | none => rank
    | some (.inl _) => x
    | some (.inr _) => y
  have hcard (e : Option Terminal) :
      Fintype.card (cutBasis (terminalBasis x y) (Fin rank) e) = dims e := by
    rcases e with _ | (b | b) <;> exact card_fin_instance _ _
  unfold crossingNetwork
  rw [F.value_wireNetwork_eq_prod_rpow]
  · simp only [hcard, Fintype.prod_option, Fintype.prod_sum_type, Fintype.prod_bool]
    cases flipY <;>
      simp only [dims, cutSource, cutTarget, cutSide, Bool.xor_false, Bool.xor_true,
        Bool.not_true, Bool.not_false, Real.rpow_add hx', Real.rpow_add hy'] <;> ring
  · intro e
    rw [hcard]
    rcases e with _ | (b | b)
    · exact hr
    · exact hx
    · exact hy

/-- The spectral inequality used in the proof of norm rigidity. Both pairs
of centers and all four terminals may occupy arbitrary, even coincident,
parties at the same spectral point. The cut ranks need not agree. -/
theorem crossing_spectral_inequality (p : Terminal → J) (cp cm : Bool → J)
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < plus) (hm : 0 < minus)
    (f : IntegralCrossing x y plus minus) :
    (x : ℝ) ^ F.wireDistance (p (.inl false)) (p (.inl true)) *
      (y : ℝ) ^ F.wireDistance (p (.inr false)) (p (.inr true)) ≤
    (x : ℝ) ^ (F.wireDistance (p (.inl false)) (cp false) +
      F.wireDistance (p (.inl true)) (cp true)) *
    (y : ℝ) ^ (F.wireDistance (p (.inr false)) (cp false) +
      F.wireDistance (p (.inr true)) (cp true)) *
    (plus : ℝ) ^ F.wireDistance (cp false) (cp true) +
    (x : ℝ) ^ (F.wireDistance (p (.inl false)) (cm false) +
      F.wireDistance (p (.inl true)) (cm true)) *
    (y : ℝ) ^ (F.wireDistance (p (.inr true)) (cm false) +
      F.wireDistance (p (.inr false)) (cm true)) *
    (minus : ℝ) ^ F.wireDistance (cm false) (cm true) := by
  have h := NNReal.coe_le_coe.mpr (crossing_value_le F p cp cm f)
  simpa only [terminalWires, F.value_tensorProduct, NNReal.coe_mul, NNReal.coe_add,
    F.value_wire_eq_rpow _ _ hx, F.value_wire_eq_rpow _ _ hy,
    crossingNetwork_value F p cp false hx hy hp, crossingNetwork_value F p cm true hx hy hm,
    Bool.not_true, Bool.not_false] using h

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MotifSelector.lean
section

/-!
# Synchronizing selectors on a wire motif

In Theorem 6.1 of *VP and VNP differ over every field* the same finite
selector list is carried on every supply edge. Each party checks only
its incident edges. Connectivity makes the surviving selector lists
global, with each list contributing once.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifSelector

open Relation

variable {J E S R : Type*}

/-- Endpoint data and connectedness of the supply wires, with an incident
edge chosen at each party for reading its selector. -/
structure Supply (J E : Type*) where
  /-- Party at the source of each directed supply edge. -/
  src : E → J
  /-- Party at the destination of each directed supply edge. -/
  dst : E → J
  /-- Incident edge at each party whose selector is compared with the selectors on all other
  incident edges. -/
  anchor : J → E
  anchor_incident : ∀ j, src (anchor j) = j ∨ dst (anchor j) = j
  connected : ∀ j k, ReflTransGen
    (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) j k

/-- Each selector incident to the party agrees with the selector at its anchor edge. -/
def Agrees (G : Supply J E) (x : E → S) (j : J) : Prop :=
  ∀ e, (G.src e = j ∨ G.dst e = j) → x e = x (G.anchor j)

/-- All local consistency checks succeed exactly on constant assignments. -/
theorem agrees_iff_constant [Nonempty J] (G : Supply J E) (x : E → S) :
    (∀ j, Agrees G x j) ↔ ∃ s, x = fun _ => s := by
  constructor
  · intro h
    let j₀ := Classical.choice ‹Nonempty J›
    have hloc (j k : J) : x (G.anchor j) = x (G.anchor k) := by
      induction G.connected j k with
      | refl => rfl
      | @tail j' k _ step ih =>
        obtain ⟨e, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩ := step
        · exact ih.trans ((h j' e (Or.inl hs)).symm.trans (h k e (Or.inr hd)))
        · exact ih.trans ((h j' e (Or.inr hd)).symm.trans (h k e (Or.inl hs)))
    exact ⟨x (G.anchor j₀), funext fun e => (h (G.src e) e (Or.inl rfl)).trans (hloc _ _)⟩
  · rintro ⟨s, rfl⟩ j e _
    rfl

open scoped Classical in
/-- Summing over all edge selectors with the local checks gives a single
sum over global selectors. The factors may vanish or cancel in the ring. -/
theorem sum_local_checks [Nonempty J] [Fintype J] [Fintype E] [Fintype S] [CommSemiring R]
    (G : Supply J E) (L : J → S → R) :
    (∑ x : E → S, ∏ j, if Agrees G x j then L j (x (G.anchor j)) else 0) =
      ∑ s : S, ∏ j, L j s := by
  classical
  let e₀ := G.anchor (Classical.choice ‹Nonempty J›)
  have hconst {s t : S} (h : (fun _ : E => s) = fun _ => t) : s = t := congrFun h e₀
  have hf (x : E → S) :
      (∏ j, if Agrees G x j then L j (x (G.anchor j)) else 0) =
        ∑ s : S, if x = (fun _ => s) then ∏ j, L j s else 0 := by
    by_cases h : ∀ j, Agrees G x j
    · obtain ⟨t, rfl⟩ := (agrees_iff_constant G x).mp h
      rw [Finset.sum_eq_single t]
      · simp [h]
      · intro s _ hs
        exact ite_eq_right (fun he => hs (hconst he).symm)
      · simp
    · obtain ⟨j, hj⟩ := not_forall.mp h
      have hleft : (∏ j, if Agrees G x j then L j (x (G.anchor j)) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
      rw [hleft]
      apply Eq.symm (Finset.sum_eq_zero _)
      intro s _
      exact ite_eq_right (fun he => h ((agrees_iff_constant G x).mpr ⟨s, he⟩))
  simp_rw [hf]
  rw [Finset.sum_comm]
  simp

end MotifSelector

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralMidpointToCAT.lean
section

/-!
# From midpoint comparison to CAT(0) comparison

Section 4.1 passes from (4.1) to the full geodesic inequality (4.2). Along a
constant-speed segment, subtracting the comparison quadratic from the squared
distance gives a continuous midpoint-convex function that vanishes at both
ends. At a maximum, express its parameter as the midpoint of an interval with
one end at a boundary point. The maximum is then at most half itself.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open scoped unitInterval
open VPVNP.SpectralGeometry

/-- A continuous midpoint-convex function vanishing at both ends of the unit interval is
nonpositive on the whole interval. -/
private theorem nonpos_of_midpoint_convex {f : I → ℝ} (hf : Continuous f)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hm : ∀ s m t : I, (m : ℝ) = ((s : ℝ) + t)/2 → 2 * f m ≤ f s + f t) :
    ∀ t, f t ≤ 0 := by
  obtain ⟨m, _, hmMax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  have hmax := isMaxOn_univ_iff.mp hmMax
  have hnonpos : f m ≤ 0 := by
    by_cases h : (m : ℝ) ≤ 1/2
    · let r : I := ⟨2 * (m : ℝ), mul_nonneg (by norm_num) m.property.1, by linarith⟩
      have hr := hm 0 m r (by change (m : ℝ) = (0 + 2*(m:ℝ))/2; ring)
      linarith only [hr, h₀, hmax r]
    · let l : I := ⟨2*(m:ℝ)-1, by linarith, by linarith [m.property.2]⟩
      have hl := hm l m 1 (by change (m : ℝ) = (2*(m:ℝ)-1+1)/2; ring)
      linarith only [hl, h₁, hmax l]
  exact fun t ↦ (hmax t).trans hnonpos

variable {X : Type*} [MetricSpace X]

/-- The squared midpoint comparison (4.1) implies the full CAT(0) inequality (4.2). -/
theorem hasCATZeroSegments_of_midpoint (hf : HasFractions X) (hT : FractionTransport X)
    (hm : ∀ x y z m : X, AtFraction x y (1/2) m →
      2 * dist z m ^ 2 + (1/2 : ℝ) * dist x y ^ 2 ≤ dist z x ^ 2 + dist z y ^ 2) :
    HasCATZeroSegments X := by
  intro a b t ht ht'
  have hfrac (x y : X) (s : I) : ∃! w, AtFraction x y (s : ℝ) w := by
    obtain ⟨w, hw⟩ := hf x y s s.property.1 s.property.2
    exact ⟨w, hw, fun u hu ↦ atFraction_unique hT s.property.1 s.property.2 hu hw⟩
  obtain ⟨g, hg₀, hg₁, hg⟩ := exists_constantSpeedSegment hfrac a b
  let u : I := ⟨t, ht, ht'⟩
  refine ⟨g u, fun z ↦ ?_⟩
  let f (s : I) := dist z (g s)^2 - ((1-(s:ℝ)) * dist z a^2 + s * dist z b^2 -
    s * (1-s) * dist a b^2)
  have hcg := continuous_of_constantSpeed a b hg
  have hcf : Continuous f := by dsimp [f]; fun_prop
  have h₀ : f 0 = 0 := by simp [f, hg₀]
  have h₁ : f 1 = 0 := by simp [f, hg₁]
  apply sub_nonpos.mp (nonpos_of_midpoint_convex hcf h₀ h₁ ?_ u)
  intro s m v hmid
  have hgm : AtFraction (g s) (g v) (1/2) (g m) := by
    constructor
    · rw [hg, hg, hmid, show (s:ℝ) - ((s:ℝ)+v)/2 = (1/2)*((s:ℝ)-v) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      ring
    · rw [hg, hg, hmid, show ((s:ℝ)+v)/2 - v = (1/2)*((s:ℝ)-v) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      ring
  have h := hm _ _ z _ hgm
  rw [hg, mul_pow, sq_abs] at h
  dsimp only [f]
  rw [hmid]
  linarith only [h]

end WireGeometry

end VPVNP
end Computability
end OAI

end
