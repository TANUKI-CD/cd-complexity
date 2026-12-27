-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.SpectralRealizable
import Mathlib.Logic.Equiv.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.CastCard
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

-- OAI/Computability/VPVNP/SubpartyEmbedding.lean
section

/-!
# Trivial legs outside a subset of parties

Section 2.2 of *VP and VNP differ over every field* restricts a spectral
point to a smaller party set, with a one-dimensional leg at every remaining
party. The embedding preserves products and restrictions. The embedded
direct sum is a restriction of the full-party direct sum.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {I : Type v} {O : Type w}

/-- Extend a tensor to the disjoint union of its parties with a new set, giving each new party
a one-dimensional leg. -/
def trivialExtension (O : Type w) (T : Tensor.{u, v, 0} k I) :
    Tensor.{u, max v w, 0} k (I ⊕ O) where
  Basis
    | .inl i => T.Basis i
    | .inr _ => PUnit
  finiteBasis
    | .inl _ => inferInstance
    | .inr _ => inferInstance
  coeff x := T.coeff (fun i ↦ x (.inl i))

private def extendTuple (T : Tensor.{u, v, 0} k I) (x : ∀ i, T.Basis i) :
    (j : I ⊕ O) → (trivialExtension O T).Basis j
  | .inl i => x i
  | .inr _ => .unit

private def tupleEquiv (T : Tensor.{u, v, 0} k I) :
    ((j : I ⊕ O) → (trivialExtension O T).Basis j) ≃ ((i : I) → T.Basis i) where
  toFun x i := x (.inl i)
  invFun := extendTuple T
  left_inv x := by
    funext j
    cases j with
    | inl i => rfl
    | inr o => exact Subsingleton.elim (α := PUnit) _ _
  right_inv _ := rfl

variable [Fintype I] [Fintype O] [Field k]

/-- Local maps supported on the old parties act on the original tensor. -/
private theorem applyLocal_trivialExtension (T : Tensor.{u, v, 0} k I) {C : I ⊕ O → Type}
    (L : ∀ j, C j → (trivialExtension O T).Basis j → k)
    (hout : ∀ (o : O) c b, L (.inr o) c b = 1) (c : ∀ j, C j) :
    applyLocal L (trivialExtension O T).coeff c =
      applyLocal (fun i ↦ L (.inl i)) T.coeff (fun i ↦ c (.inl i)) := by
  classical
  let : DecidableEq (I ⊕ O) := Classical.decEq _
  unfold applyLocal
  apply Fintype.sum_equiv (tupleEquiv T)
  intro x
  rw [Fintype.prod_sum_type]
  simp [hout, tupleEquiv, trivialExtension]
  rfl

/-- Local restrictions extend to the larger set of parties. -/
theorem trivialExtension_restricts {T U : Tensor.{u, v, 0} k I} (h : Restricts T U) :
    Restricts (trivialExtension O T) (trivialExtension O U) := by
  obtain ⟨L, hL⟩ := h
  let K : ∀ j, (trivialExtension O U).Basis j → (trivialExtension O T).Basis j → k :=
    fun j ↦ match j with
    | .inl i => L i
    | .inr _ => fun _ _ ↦ 1
  refine ⟨K, ?_⟩
  funext c
  exact (applyLocal_trivialExtension T K (fun _ _ _ ↦ rfl) c).trans (congrFun hL _)

/-- Extension commutes with the tensor product after identifying singleton factors. -/
theorem trivialExtension_product (T U : Tensor.{u, v, 0} k I) :
    Restricts (trivialExtension O (tensorProduct T U))
      (tensorProduct (trivialExtension O T) (trivialExtension O U)) ∧
    Restricts (tensorProduct (trivialExtension O T) (trivialExtension O U))
      (trivialExtension O (tensorProduct T U)) := by
  apply restricts_of_reindex (fun j ↦ match j with
    | .inl _ => Equiv.refl _
    | .inr _ => Equiv.prodPUnit PUnit)
  intro c
  rfl

theorem trivialExtension_unit :
    Restricts (trivialExtension O (unit (k := k) (J := I))) (unit.{u, max v w, 0}) ∧
    Restricts (unit.{u, max v w, 0}) (trivialExtension O (unit (k := k) (J := I))) := by
  apply restricts_of_reindex (fun j ↦ match j with
    | .inl _ => Equiv.refl _
    | .inr _ => Equiv.refl _)
  intro c
  rfl

/-- Merging the two singleton blocks at each outside party produces the
embedded direct sum on the old parties. -/
theorem trivialExtension_directSum (T U : Tensor.{u, v, 0} k I) :
    Restricts (directSum (trivialExtension O T) (trivialExtension O U))
      (trivialExtension O (directSum T U)) := by
  classical
  let L : ∀ j, (trivialExtension O (directSum T U)).Basis j →
      ((trivialExtension O T).Basis j ⊕ (trivialExtension O U).Basis j) → k :=
    fun j ↦ match j with
    | .inl _ => fun c b ↦ if c = b then 1 else 0
    | .inr _ => fun _ _ ↦ 1
  refine ⟨L, ?_⟩
  refine (applyLocal_directSum (trivialExtension O T) (trivialExtension O U) L).trans ?_
  funext c
  rw [Pi.add_apply, applyLocal_trivialExtension T _ (fun _ _ _ ↦ rfl),
    applyLocal_trivialExtension U _ (fun _ _ _ ↦ rfl)]
  simp only [L, trivialExtension, directSum, Pi.add_apply]
  congr 1 <;> congr 2 <;> funext i c b <;> split_ifs with hb <;> simp [hb]

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TensorRestriction.lean
section

/-!
# Tensor classes modulo mutual restriction

Each class retains its concrete restriction comparisons. The smaller class
is the demand and the larger class is the supply. Direct sums and products
descend to the quotient because independent local maps act on both factors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v

variable (k : Type u) (J : Type v) [Field k] [Fintype J]

/-- Identifying exactly those tensors that restrict to each other. -/
def restrictionSetoid : Setoid (Tensor.{u,v,0} k J) where
  r T U := Restricts T U ∧ Restricts U T
  iseqv := ⟨fun T => ⟨.refl T, .refl T⟩, fun h => h.symm,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

/-- The restriction classes used to form the semiring of Section 2. -/
def RestrictionClass := Quotient (restrictionSetoid k J)

namespace RestrictionClass

variable {k J}

/-- Map a concrete tensor to its equivalence class under mutual restriction by local linear
maps. -/
def ofTensor (T : Tensor.{u,v,0} k J) : RestrictionClass k J :=
  Quotient.mk (restrictionSetoid k J) T

theorem ofTensor_eq_iff (T U : Tensor.{u,v,0} k J) :
    ofTensor T = ofTensor U ↔ Restricts T U ∧ Restricts U T :=
  Quotient.eq

theorem ofTensor_surjective : Function.Surjective (ofTensor (k := k) (J := J)) :=
  Quotient.exists_rep

instance : LE (RestrictionClass k J) where
  le x y := Quotient.liftOn₂ x y (fun T U => Restricts U T) <| by
    intro a b c d hab hcd
    exact propext ⟨fun h => hcd.2.trans (h.trans hab.1), fun h => hcd.1.trans (h.trans hab.2)⟩

theorem ofTensor_le_iff (T U : Tensor.{u,v,0} k J) :
    ofTensor T ≤ ofTensor U ↔ Restricts U T := Iff.rfl

instance : PartialOrder (RestrictionClass k J) where
  le_refl x := Quotient.inductionOn x Restricts.refl
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ h g => Restricts.trans g h
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h g => Quotient.sound ⟨g, h⟩

noncomputable instance : Add (RestrictionClass k J) where
  add := Quotient.map₂ directSum fun _ _ h _ _ g =>
    ⟨directSum_restricts h.1 g.1, directSum_restricts h.2 g.2⟩

instance : Mul (RestrictionClass k J) where
  mul := Quotient.map₂ tensorProduct fun _ _ h _ _ g =>
    ⟨h.1.tensorProduct g.1, h.2.tensorProduct g.2⟩

noncomputable instance : Zero (RestrictionClass k J) := ⟨ofTensor (diagonal (Fin 0))⟩

instance : One (RestrictionClass k J) := ⟨ofTensor unit⟩

@[simp] theorem ofTensor_directSum (T U : Tensor.{u,v,0} k J) :
    ofTensor (directSum T U) = ofTensor T + ofTensor U := rfl

@[simp] theorem ofTensor_tensorProduct (T U : Tensor.{u,v,0} k J) :
    ofTensor (tensorProduct T U) = ofTensor T * ofTensor U := rfl

@[simp] theorem ofTensor_diagonal_zero : ofTensor (diagonal (Fin 0)) = (0 : RestrictionClass k J) :=
  rfl

@[simp] theorem ofTensor_unit : ofTensor unit = (1 : RestrictionClass k J) := rfl

end RestrictionClass
end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TensorDistributivity.lean
section

/-!
# Direct sums and products up to local restriction

Relabeling local bases lets us permute and regroup direct summands, and distribute
a tensor product over a direct sum. Pure coordinate blocks carry the entries of
their summands and mixed blocks vanish.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

variable {k : Type u} {J : Type v}

/-- An assignment to disjoint local bases lies in one block at every party, or uses both. -/
theorem sum_assignment_cases {A : J → Type*} {B : J → Type*} (x : ∀ j, A j ⊕ B j) :
    (∃ a : ∀ j, A j, x = fun j ↦ Sum.inl (a j)) ∨
      (∃ b : ∀ j, B j, x = fun j ↦ Sum.inr (b j)) ∨
      (∃ (i j : J) (a : A i) (b : B j), x i = Sum.inl a ∧ x j = Sum.inr b) := by
  classical
  by_cases hl : ∀ j, ∃ a, x j = Sum.inl a
  · choose a ha using hl
    exact Or.inl ⟨a, funext ha⟩
  by_cases hr : ∀ j, ∃ b, x j = Sum.inr b
  · choose b hb using hr
    exact Or.inr (Or.inl ⟨b, funext hb⟩)
  push Not at hl hr
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hl
  cases hai : x i with
  | inr b => exact (hi b hai).elim
  | inl a =>
    cases hbj : x j with
    | inl b => exact (hj b hbj).elim
    | inr b => exact Or.inr (Or.inr ⟨i, j, a, b, hai, hbj⟩)

/-- Regrouping the three coordinate blocks at every party preserves the tensor. -/
theorem directSum_assoc_mutual [Fintype J] [CommSemiring k] (T U V : Tensor k J) :
    Restricts (directSum (directSum T U) V) (directSum T (directSum U V)) ∧
      Restricts (directSum T (directSum U V)) (directSum (directSum T U) V) := by
  classical
  let e (j : J) := Equiv.sumAssoc (T.Basis j) (U.Basis j) (V.Basis j)
  let M (j : J) (c b : T.Basis j ⊕ (U.Basis j ⊕ V.Basis j)) : k := if c = b then 1 else 0
  let L (j : J) (c : T.Basis j ⊕ (U.Basis j ⊕ V.Basis j))
      (b : (T.Basis j ⊕ U.Basis j) ⊕ V.Basis j) := M j c (e j b)
  have h :
      applyLocal L (directSum (directSum T U) V).coeff =
      applyLocal M (directSum T (directSum U V)).coeff := by
    erw [applyLocal_directSum (directSum T U) V L, applyLocal_directSum T (directSum U V) M,
      applyLocal_directSum T U, applyLocal_directSum U V, add_assoc]
    rfl
  have hL : L = fun j c b ↦ if (e j).symm c = b then 1 else 0 := by
    funext j c b
    simp [L, M, Equiv.symm_apply_eq]
  dsimp only [M] at h
  erw [hL, applyLocal_pullback (fun j c ↦ (e j).symm c), applyLocal_id] at h
  apply restricts_of_reindex (fun j ↦ (e j).symm)
  exact fun c ↦ (congrFun h c).symm

variable [CommSemiring k] [Fintype J] [Nonempty J]

/-- Swapping the left and right local blocks interchanges the summands. -/
theorem directSum_comm_mutual (T U : Tensor.{u,v,0} k J) :
    Restricts (directSum T U) (directSum U T) ∧ Restricts (directSum U T) (directSum T U) := by
  apply restricts_of_reindex (fun j ↦ Equiv.sumComm (U.Basis j) (T.Basis j))
  intro x
  rcases sum_assignment_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨i, j, a, b, hi, hj⟩
  · exact (directSum_coeff_inl U T a).trans (directSum_coeff_inr T U a).symm
  · exact (directSum_coeff_inr U T b).trans (directSum_coeff_inl T U b).symm
  · rw [directSum_coeff_mixed U T x hi hj]
    symm
    apply directSum_coeff_mixed T U _ (a := j) (b := i) (i := b) (l := a)
    · rw [hj]
      rfl
    · rw [hi]
      rfl

/-- Local distribution of product coordinates over a disjoint union gives
mutual restrictions for the distributive law. -/
theorem tensorProduct_directSum_mutual (T U V : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (directSum U V))
      (directSum (tensorProduct T U) (tensorProduct T V)) ∧
    Restricts (directSum (tensorProduct T U) (tensorProduct T V))
      (tensorProduct T (directSum U V)) := by
  let e (j : J) := (Equiv.prodSumDistrib (T.Basis j) (U.Basis j) (V.Basis j)).symm
  apply restricts_of_reindex e
  intro x
  rcases sum_assignment_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨i, j, a, b, hi, hj⟩
  · rw [directSum_coeff_inl]
    change _ = T.coeff (fun j ↦ (a j).1) * (directSum U V).coeff (fun j ↦ Sum.inl (a j).2)
    rw [directSum_coeff_inl]
    rfl
  · rw [directSum_coeff_inr]
    change _ = T.coeff (fun j ↦ (b j).1) * (directSum U V).coeff (fun j ↦ Sum.inr (b j).2)
    rw [directSum_coeff_inr]
    rfl
  · rw [directSum_coeff_mixed _ _ x hi hj]
    change 0 = T.coeff _ * (directSum U V).coeff (fun l ↦ (e l (x l)).2)
    have hl : (e i (x i)).2 = Sum.inl a.2 := by rw [hi]; rfl
    have hr : (e j (x j)).2 = Sum.inr b.2 := by rw [hj]; rfl
    rw [directSum_coeff_mixed U V _ hl hr, mul_zero]

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TensorUnitLaws.lean
section

/-!
# Tensor identities under mutual local restriction

Regrouping or permuting tensor factors only relabels their local bases.
The diagonal with empty bases represents zero under local restriction.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k] [Fintype J]

/-- The simple tensor is the multiplicative unit up to local restriction. -/
theorem tensorProduct_unit_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (unit.{u,v,0})) T ∧
      Restricts T (tensorProduct T (unit.{u,v,0})) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.prodPUnit (T.Basis j)).symm)
  intro x
  exact (mul_one (T.coeff x)).symm

/-- Reassociating three tensor factors preserves the local restriction class. -/
theorem tensorProduct_assoc_mutual (T U V : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct (tensorProduct T U) V) (tensorProduct T (tensorProduct U V)) ∧
      Restricts (tensorProduct T (tensorProduct U V)) (tensorProduct (tensorProduct T U) V) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.prodAssoc (T.Basis j) (U.Basis j) (V.Basis j)).symm)
  intro x
  exact (mul_assoc _ _ _).symm

/-- Swapping the two factors preserves the local restriction class. -/
theorem tensorProduct_comm_mutual (T U : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T U) (tensorProduct U T) ∧
      Restricts (tensorProduct U T) (tensorProduct T U) := by
  apply restricts_of_reindex (fun j ↦ Equiv.prodComm (U.Basis j) (T.Basis j))
  intro x
  exact mul_comm _ _

variable [Nonempty J]

/-- The empty diagonal is the additive unit up to local restriction. -/
theorem directSum_zero_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (directSum T (diagonal (Fin 0))) T ∧
      Restricts T (directSum T (diagonal (Fin 0))) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.sumEmpty (T.Basis j) (Fin 0)).symm)
  intro x
  exact (directSum_coeff_inl T (diagonal (Fin 0)) x).symm

/-- Every tensor restricts to the empty diagonal. -/
theorem restricts_zero (T : Tensor.{u,v,0} k J) : Restricts T (diagonal (Fin 0)) := by
  refine ⟨fun _ _ _ ↦ 0, ?_⟩
  funext c
  exact Fin.elim0 (c (Classical.choice ‹Nonempty J›))

/-- The empty diagonal restricts exactly to tensors with zero coefficient array. -/
theorem zero_restricts_iff (T : Tensor.{u,v,0} k J) :
    Restricts (diagonal (Fin 0)) T ↔ T.coeff = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    rw [← hL]
    funext x
    simp [applyLocal, diagonal]
  · intro hT
    refine ⟨fun _ _ _ ↦ 0, ?_⟩
    rw [hT]
    funext x
    simp [applyLocal, diagonal]

/-- The tensor product with the empty diagonal has zero coefficient array. -/
theorem tensorProduct_zero_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (diagonal (Fin 0))) (diagonal (Fin 0)) ∧
      Restricts (diagonal (Fin 0)) (tensorProduct T (diagonal (Fin 0))) := by
  refine ⟨restricts_zero _, (zero_restricts_iff _).2 ?_⟩
  funext x
  exact Fin.elim0 (x (Classical.choice ‹Nonempty J›)).2

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpanningStar.lean
section

/-! # Diameter of a spectral configuration on all parties

A star joining a central party to every party restricts to the all-parties
diagonal. The loop at the central party has spectral wire distance zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

open scoped NNReal

variable {k : Type u} {J : Type v} [Fintype J]

/-- At each party keep the basis vectors whose incident wire labels are all
the output coordinate. Along a spanning star these restrictions impose the
all-parties diagonal. -/
theorem starNetwork_restricts_diagonal [CommSemiring k] {E : Type*} [Fintype E]
    (center : J) (leaf : E → J) (hcover : Function.Surjective leaf)
    (I : Type w) [Fintype I] :
    Restricts (wireNetwork (k := k) (fun _ ↦ center) leaf (fun _ ↦ I)) (diagonal I) := by
  classical
  let W := wireNetwork (k := k) (fun _ : E ↦ center) leaf (fun _ ↦ I)
  let select (j : J) (i : I) : W.Basis j := ⟨fun _ _ ↦ i, fun _ _ ↦ i⟩
  refine ⟨_, (applyLocal_pullback select W.coeff).trans ?_⟩
  funext x
  simp only [W, select, wireNetwork, diagonal]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨x center, fun j ↦ by obtain ⟨e, rfl⟩ := hcover j; exact (h e).symm⟩
  · rintro ⟨i, hi⟩ e
    exact (hi center).trans (hi (leaf e)).symm

namespace SpectralPoint

variable [Field k] (F : SpectralPoint k J)

/-- The total wire distance along the spanning star is at least one. -/
theorem one_le_sum_wireDistance (center : J) : 1 ≤ ∑ j, F.wireDistance center j := by
  have : Nonempty J := ⟨center⟩
  let leaf := (Fintype.equivFin J).symm
  have h := F.monotone (starNetwork_restricts_diagonal (k := k) center leaf leaf.surjective (Fin 2))
  rw [F.value_diagonal_fin, F.value_wireNetwork] at h
  have hprod : (2 : ℝ) ≤ ∏ i, F.wireDimension center (leaf i) 2 := by
    change (2 : ℝ) ≤ ∏ i, (F.value (wire center (leaf i) (Fin 2)) : ℝ)
    exact_mod_cast h
  have hpos (j : J) : 0 < F.wireDimension center j 2 :=
    zero_lt_one.trans_le (F.one_le_wireDimension center j (by decide))
  have hlog := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hprod
  rw [Real.log_prod fun i _ ↦ (hpos (leaf i)).ne',
    leaf.sum_comp (fun j ↦ Real.log (F.wireDimension center j 2))] at hlog
  simp only [wireDistance, ← Finset.sum_div]
  exact (one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

include F in
/-- A nonempty party set admitting a spectral point has at least two parties.
For a singleton, the star sum would vanish. -/
theorem nontrivial_parties [Nonempty J] : Nontrivial J := by
  by_contra! h
  have : Subsingleton J := h
  let center : J := Classical.ofNonempty
  have hzero (j : J) : F.wireDistance center j = 0 := by
    rw [Subsingleton.elim center j, F.wireDistance_self]
  simpa only [hzero, Finset.sum_const_zero, not_le.mpr zero_lt_one] using
    F.one_le_sum_wireDistance center

/-- The sharp normalization bound for the diameter of any configuration whose
labels cover all parties. -/
theorem inv_card_sub_one_le_wire_diameter {ι : Type*} [Fintype ι] [Nonempty ι]
    (label : ι → J) (hlabel : Function.Surjective label) (hcard : 1 < Fintype.card J) :
    1 / ((Fintype.card J : ℝ) - 1) ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2)) := by
  classical
  let c : ι := Classical.ofNonempty
  let center := label c
  let diam := Finset.univ.sup' Finset.univ_nonempty
    (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2))
  have hdist (j : J) : F.wireDistance center j ≤ diam := by
    obtain ⟨i, rfl⟩ := hlabel j
    exact Finset.le_sup' (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2))
      (Finset.mem_univ (c, i))
  have hpos : (0 : ℝ) < Fintype.card J - 1 := sub_pos.mpr (by exact_mod_cast hcard)
  apply (div_le_iff₀ hpos).mpr
  calc
    1 ≤ ∑ j, F.wireDistance center j := F.one_le_sum_wireDistance center
    _ = ∑ j ∈ Finset.univ.erase center, F.wireDistance center j := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ center), F.wireDistance_self, add_zero]
    _ ≤ ∑ _j ∈ Finset.univ.erase center, diam := Finset.sum_le_sum fun j _ ↦ hdist j
    _ = diam * ((Fintype.card J : ℝ) - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.cast_card_erase_of_mem (Finset.mem_univ center),
        Finset.card_univ, mul_comm]

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectrumCompactness.lean
section

/-!
# Compactness of the tensor spectrum

Section 2 of *VP and VNP differ over every field* uses the topology of
pointwise convergence on spectral points. Their defining equations and
restriction inequalities cut out a closed subset of a product of compact
intervals. The upper endpoints are the coordinate rank bounds.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

open scoped NNReal
open Set

namespace WireTensor.SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

/-- The defining conditions of spectral points are closed under pointwise limits. -/
theorem isClosed_range_value : IsClosed (range (value (k := k) (J := J))) := by
  let A := Tensor.{u,v,0} k J
  have hrange : range (value (k := k) (J := J)) =
      {f : A → ℝ≥0 | (∀ Y X, Restricts Y X → f X ≤ f Y) ∧ f unit = 1 ∧
        (∀ T, T.coeff = 0 → f T = 0) ∧
        (∀ T U, f (directSum T U) = f T + f U) ∧
        (∀ T U, f (tensorProduct T U) = f T * f U)} := by
    ext f
    constructor
    · rintro ⟨F, rfl⟩
      exact ⟨fun _ _ h ↦ F.monotone h, F.value_unit, F.value_zero,
        F.value_directSum, F.value_tensorProduct⟩
    · rintro ⟨hm, hu, hz, hs, hp⟩
      exact ⟨⟨f, fun {Y X} ↦ hm Y X, hu, hz, hs, hp⟩, rfl⟩
  rw [hrange]
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun Y ↦ isClosed_iInter fun X ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply X) (continuous_apply Y)).inter ?_
  refine (isClosed_eq (continuous_apply unit) continuous_const).inter ?_
  refine (isClosed_iInter fun T ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply T) continuous_const).inter ?_
  exact (isClosed_iInter fun T ↦ isClosed_iInter fun U ↦ isClosed_eq
    (continuous_apply (directSum T U)) ((continuous_apply T).add (continuous_apply U))).inter
    (isClosed_iInter fun T ↦ isClosed_iInter fun U ↦ isClosed_eq
      (continuous_apply (tensorProduct T U)) ((continuous_apply T).mul (continuous_apply U)))

/-- The spectrum of tensors on a finite nonempty party set is compact for the
topology of pointwise convergence. -/
theorem isCompact_range_value [Nonempty J] : IsCompact (range (value (k := k) (J := J))) := by
  let bound (T : Tensor.{u,v,0} k J) : ℝ≥0 := ↑(∏ j, Fintype.card (T.Basis j) : ℕ)
  have hc := isCompact_pi_infinite (fun T ↦ isCompact_Icc (a := (0 : ℝ≥0)) (b := bound T))
  apply hc.of_isClosed_subset isClosed_range_value
  rintro _ ⟨F, rfl⟩ T
  exact ⟨zero_le, F.value_le_basis_product T⟩

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ConfigurationLimits.lean
section

/-! # Limits of scaled finite spectral configurations

The compactness step in Lemma 2.3 uses a positive lower bound on the diameter
of a normalized configuration. For a fixed set of `k ≥ 2` used parties, the
spanning-tree estimate supplies the lower bound `1 / (k - 1)`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Set
open scoped Topology

/-- A nonzero coordinatewise limit of scaled configurations is realized by a
point of the same compact spectrum at a positive scale. The coordinates can
be the ordered pairs of a finite label set. -/
theorem exists_scaled_configuration_limit {ι K : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace K] {spectrum : Set K} (hcompact : IsCompact spectrum)
    (wire : K → ι → ℝ) (hwire : ∀ i, Continuous (fun k ↦ wire k i))
    {x : ℕ → K} {r : ℕ → ℝ} (hx : ∀ m, x m ∈ spectrum) (hr : ∀ m, 0 ≤ r m)
    {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ m, δ ≤ Finset.univ.sup' Finset.univ_nonempty (wire (x m)))
    {v : ι → ℝ} (hv : v ≠ 0)
    (hlim : ∀ i, Tendsto (fun m ↦ r m * wire (x m) i) atTop (𝓝 (v i))) :
    ∃ k ∈ spectrum, ∃ t : ℝ, 0 < t ∧ ∀ i, t * wire k i = v i := by
  classical
  let diameter (y : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty y
  have hdiam : Tendsto (fun m ↦ diameter (fun i ↦ r m * wire (x m) i)) atTop
      (𝓝 (diameter v)) :=
    Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty fun i _ ↦ hlim i
  obtain ⟨U, hU⟩ := hdiam.bddAbove_range
  have hscale (m : ℕ) : r m ∈ Icc 0 (U / δ) := by
    obtain ⟨i, hi, hiδ⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).mp (hnorm m)
    refine ⟨hr m, (le_div_iff₀ hδ).2 ?_⟩
    calc
      r m * δ ≤ r m * wire (x m) i := mul_le_mul_of_nonneg_left hiδ (hr m)
      _ ≤ diameter (fun j ↦ r m * wire (x m) j) := Finset.le_sup' (fun j ↦ r m * wire (x m) j) hi
      _ ≤ U := hU ⟨m, rfl⟩
  let realize (p : K × ℝ) : ι → ℝ := fun i ↦ p.2 * wire p.1 i
  have hrealize : Continuous realize := continuous_pi fun i ↦
    continuous_snd.mul ((hwire i).comp continuous_fst)
  have hclosed : IsClosed (realize '' (spectrum ×ˢ Icc 0 (U / δ))) :=
    ((hcompact.prod isCompact_Icc).image hrealize).isClosed
  have hmem := hclosed.mem_of_tendsto (tendsto_pi_nhds.mpr hlim) <|
    Eventually.of_forall fun m ↦ ⟨(x m, r m), ⟨hx m, hscale m⟩, rfl⟩
  obtain ⟨⟨k, t⟩, ⟨hk, ht⟩, heq⟩ := hmem
  refine ⟨k, hk, t, lt_of_le_of_ne ht.1 ?_, fun i ↦ congrFun heq i⟩
  rintro rfl
  apply hv
  funext i
  simpa [realize] using congrFun heq.symm i

end Spectral

namespace WireTensor.SpectralPoint

open Filter Set
open scoped NNReal Topology

universe u v

variable {k : Type u} [Field k] {J : Type v} [Fintype J] [Nonempty J]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A nonzero coordinatewise limit of normalized configurations on fixed
parties is realized on the same parties. Labels may repeat. -/
theorem exists_wire_configuration_limit (label : ι → J) (F : ℕ → SpectralPoint k J)
    {r : ℕ → ℝ} (hr : ∀ m, 0 ≤ r m) {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ m, δ ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : ι × ι ↦ (F m).wireDistance (label i.1) (label i.2)))
    {d : ι × ι → ℝ} (hd : d ≠ 0)
    (hlim : ∀ i : ι × ι, Tendsto (fun m ↦ r m * (F m).wireDistance (label i.1) (label i.2))
      atTop (𝓝 (d i))) :
    ∃ G : SpectralPoint k J, ∃ t : ℝ, 0 < t ∧ ∀ i : ι × ι,
      t * G.wireDistance (label i.1) (label i.2) = d i := by
  let extended (g : Tensor.{u,v,0} k J → ℝ≥0) (i : ι × ι) :=
    Real.logb 2 (max 1 (g (wire (label i.1) (label i.2) (Fin 2)) : ℝ))
  have hcontinuous (i : ι × ι) : Continuous (extended · i) := by
    let W := wire (k := k) (label i.1) (label i.2) (Fin 2)
    have hW : Continuous (fun g : Tensor.{u,v,0} k J → ℝ≥0 ↦ (g W : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_apply W)
    exact (continuous_const.max hW).logb
      fun _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne'
  have hdist (G : SpectralPoint k J) (i : ι × ι) :
      extended G.value i = G.wireDistance (label i.1) (label i.2) := by
    change Real.logb 2 (max 1 (G.wireDimension (label i.1) (label i.2) 2)) = _
    rw [max_eq_right (G.one_le_wireDimension _ _ (by decide))]
    rfl
  obtain ⟨_, ⟨G, rfl⟩, t, ht, hGt⟩ := VPVNP.Spectral.exists_scaled_configuration_limit
    (isCompact_range_value (k := k) (J := J)) extended hcontinuous
    (x := fun m ↦ (F m).value) (fun m ↦ mem_range_self (F m)) hr hδ
    (by simpa only [hdist] using hnorm) hd (by simpa only [hdist] using hlim)
  exact ⟨G, t, ht, by simpa only [hdist] using hGt⟩

/-- A matrix of labeled wire distances realized at one spectral point and one
positive common scale. -/
def Realizes (k : Type u) [Field k] {J : Type v} [Fintype J] {ι : Type*}
    (label : ι → J) (d : ι × ι → ℝ) : Prop :=
  ∃ G : SpectralPoint k J, ∃ t : ℝ, 0 < t ∧ ∀ i : ι × ι,
    t * G.wireDistance (label i.1) (label i.2) = d i

omit [Fintype ι] in
/-- After normalization on the used parties, there are finitely many label
patterns. One pattern occurs along an infinite subsequence, so its spectrum
realizes the nonzero limiting configuration. -/
theorem realizes_limit_of_finite_patterns [Finite ι] {P : Type*} [Finite P] (parties : P → Type v)
    [∀ p, Fintype (parties p)] (labels : ∀ p, ι → parties p)
    (hcover : ∀ p, Function.Surjective (labels p)) {d : ι × ι → ℝ} (hd : d ≠ 0)
    (seq : ℕ → ι × ι → ℝ) (hseq : ∃ᶠ m in atTop, ∃ p, Realizes k (labels p) (seq m))
    (hlim : ∀ i, Tendsto (fun m ↦ seq m i) atTop (𝓝 (d i))) :
    ∃ p, Realizes k (labels p) d := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨p, hp⟩ := frequently_exists.mp hseq
  obtain ⟨φ, hφ, hreal⟩ := extraction_of_frequently_atTop hp
  choose G r hr heq using hreal
  have : Nonempty (parties p) := ⟨labels p Classical.ofNonempty⟩
  have hsub (i : ι × ι) : Tendsto
      (fun m ↦ r m * (G m).wireDistance (labels p i.1) (labels p i.2)) atTop (𝓝 (d i)) :=
    ((hlim i).comp hφ.tendsto_atTop).congr fun m ↦ (heq m i).symm
  have hcard := Fintype.one_lt_card_iff_nontrivial.mpr (G 0).nontrivial_parties
  have hden : 0 < (Fintype.card (parties p) : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hcard)
  exact ⟨p, exists_wire_configuration_limit (labels p) G (fun m ↦ (hr m).le)
    (one_div_pos.mpr hden) (fun m ↦ (G m).inv_card_sub_one_le_wire_diameter _ (hcover p) hcard)
    hd hsub⟩

omit [Nonempty J] [Fintype ι] [Nonempty ι] in
/-- Repeating one party realizes the zero configuration at unit scale. -/
theorem zero_wire_configuration (G : SpectralPoint k J) (a : J) :
    ∃ label : ι → J, ∀ i : ι × ι, G.wireDistance (label i.1) (label i.2) = 0 :=
  ⟨fun _ ↦ a, fun _ ↦ G.wireDistance_self a⟩

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/FractionalGeodesic.lean
section

/-! # Geodesics from unique fractional points

In Corollary 2.5 of *VP and VNP differ over every field*, fractional points are
characterized by their distances to the two endpoints. Uniqueness for every pair of
endpoints makes these fractional points a constant-speed geodesic.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*} [MetricSpace X]

/-- Unique fractional points determine a constant-speed segment between each pair. -/
theorem exists_constantSpeedSegment
    (h : ∀ (a b : X) (t : unitInterval), ∃! z,
      dist a z = (t : ℝ) * dist a b ∧ dist z b = (1 - (t : ℝ)) * dist a b)
    (a b : X) : ∃ g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
      ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  choose g hg using fun t => (h a b t).exists
  have ordered (s t : unitInterval) (hst : (s : ℝ) ≤ t) :
      dist (g s) (g t) = ((t : ℝ) - s) * dist a b := by
    rcases lt_or_eq_of_le hst with hlt | heq
    · have ht : (t : ℝ) ≠ 0 := ne_of_gt (lt_of_le_of_lt s.property.1 hlt)
      let u : unitInterval := ⟨(s : ℝ) / t, unitInterval.div_mem s.property.1 t.property.1 hst⟩
      obtain ⟨z, hl, hr⟩ := (h a (g t) u).exists
      have hzleft : dist a z = (s : ℝ) * dist a b := by
        rw [hl, (hg t).1]
        change (s : ℝ) / t * ((t : ℝ) * _) = _
        field_simp
      have hzstep : dist z (g t) = ((t : ℝ) - s) * dist a b := by
        rw [hr, (hg t).1]
        change (1 - (s : ℝ) / t) * ((t : ℝ) * _) = _
        field_simp
      have hzright : dist z b = (1 - (s : ℝ)) * dist a b := by
        have upper := dist_triangle z (g t) b
        rw [hzstep, (hg t).2] at upper
        have lower := dist_triangle a z b
        rw [hzleft] at lower
        linarith only [upper, lower]
      rwa [(h a b s).unique ⟨hzleft, hzright⟩ (hg s)] at hzstep
    · have : s = t := Subtype.ext heq
      subst t
      simp
  refine ⟨g, ?_, ?_, fun s t => ?_⟩
  · exact (eq_of_dist_eq_zero (by simpa using (hg 0).1)).symm
  · exact eq_of_dist_eq_zero (by simpa using (hg 1).2)
  · rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · rw [ordered s t hst, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    · rw [dist_comm, ordered t s hts, abs_of_nonneg (sub_nonneg.mpr hts)]

/-- Any two constant-speed segments with these endpoints agree at every parameter. -/
theorem existsUnique_constantSpeedSegment
    (h : ∀ (a b : X) (t : unitInterval), ∃! z,
      dist a z = (t : ℝ) * dist a b ∧ dist z b = (1 - (t : ℝ)) * dist a b)
    (a b : X) : ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
      ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  have atFraction (g : unitInterval → X) (hg₀ : g 0 = a) (hg₁ : g 1 = b)
      (hg : ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b) (t : unitInterval) :
      dist a (g t) = (t : ℝ) * dist a b ∧ dist (g t) b = (1 - (t : ℝ)) * dist a b := by
    constructor
    · simpa [hg₀, abs_of_nonneg t.property.1] using hg 0 t
    · simpa [hg₁, abs_sub_comm (t : ℝ) 1, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
        using hg t 1
  obtain ⟨g, hg₀, hg₁, hg⟩ := exists_constantSpeedSegment h a b
  refine ⟨g, ⟨hg₀, hg₁, hg⟩, fun f ⟨hf₀, hf₁, hf⟩ => ?_⟩
  exact funext fun t => (h a b t).unique (atFraction f hf₀ hf₁ hf t) (atFraction g hg₀ hg₁ hg t)

/-- A constant-speed segment is Lipschitz, hence continuous. -/
theorem continuous_of_constantSpeed (a b : X) {g : unitInterval → X}
    (h : ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b) : Continuous g := by
  apply (LipschitzWith.continuous (K := nndist a b))
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (g s) (g t) ≤ dist a b * dist (s : ℝ) (t : ℝ)
  rw [h, Real.dist_eq, mul_comm]

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MetricMidpoints.lean
section

/-! # From exact midpoints to fractional points

In the geodesic-completion argument of Corollary 2.5, bisect a segment
repeatedly, keeping the half that contains the prescribed distance from its
left endpoint. The left endpoints are Cauchy and their limit has both
prescribed endpoint distances.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

open Filter
open scoped Topology

variable {X : Type*} [MetricSpace X]

/-- In a complete metric space with exact midpoints, every segment admits
a point at each fraction of its length. -/
theorem exists_fractionalPoint_of_midpoints [CompleteSpace X]
    (hm : ∀ a b : X, ∃ m, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2)
    (a b : X) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃ z, dist a z = t * dist a b ∧ dist z b = (1 - t) * dist a b := by
  classical
  choose mid mid_left mid_right using hm
  let step (p : X × X) : X × X :=
    if dist a p.1 + dist p.1 p.2 / 2 ≤ t * dist a b then (mid p.1 p.2, p.2)
    else (p.1, mid p.1 p.2)
  let p : ℕ → X × X := Nat.rec (a, b) fun _ prev => step prev
  have bracket (n : ℕ) :
      dist a (p n).1 ≤ t * dist a b ∧
      dist (p n).2 b ≤ (1 - t) * dist a b ∧
      dist a (p n).1 + dist (p n).1 (p n).2 + dist (p n).2 b ≤ dist a b ∧
      dist (p n).1 (p n).2 = dist a b * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero =>
      change dist a a ≤ _ ∧ dist b b ≤ _ ∧ dist a a + dist a b + dist b b ≤ _ ∧ dist a b = _
      simp only [dist_self, zero_add, add_zero, pow_zero, mul_one, le_refl, and_true]
      exact ⟨mul_nonneg ht₀ dist_nonneg, mul_nonneg (sub_nonneg.mpr ht₁) dist_nonneg⟩
    | succ n ih =>
      obtain ⟨hl, hr, hpath, hlen⟩ := ih
      let l := (p n).1
      let r := (p n).2
      have hL := dist_triangle a l (mid l r)
      have hR := dist_triangle (mid l r) r b
      rw [mid_left] at hL
      rw [mid_right] at hR
      change dist a (step (l, r)).1 ≤ _ ∧ dist (step (l, r)).2 b ≤ _ ∧
        dist a (step (l, r)).1 + dist (step (l, r)).1 (step (l, r)).2 +
          dist (step (l, r)).2 b ≤ _ ∧ dist (step (l, r)).1 (step (l, r)).2 = _
      change dist a l + dist l r + dist r b ≤ _ at hpath
      change dist l r = _ at hlen
      by_cases hc : dist a l + dist l r / 2 ≤ t * dist a b
      · simp only [step, ite_eq_left hc, mid_right, pow_succ]
        exact ⟨hL.trans hc, hr, by linarith only [hL, hpath], by rw [hlen]; ring⟩
      · simp only [step, ite_eq_right hc, mid_left, pow_succ]
        exact ⟨hl, by linarith only [hc, hR, hpath], by linarith only [hR, hpath],
          by rw [hlen]; ring⟩
  have hstep (n : ℕ) : dist (p n).1 (p (n + 1)).1 ≤ dist a b * (1 / 2 : ℝ) ^ n := by
    change dist (p n).1 (step (p n)).1 ≤ _
    rw [← (bracket n).2.2.2]
    unfold step
    split
    · rw [mid_left]
      linarith only [dist_nonneg (x := (p n).1) (y := (p n).2)]
    · simp
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2 : ℝ) (dist a b) (by norm_num) hstep)
  have hleft : dist a z ≤ t * dist a b :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist hz) tendsto_const_nhds
      (fun n => (bracket n).1)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hlen : Tendsto (fun n : ℕ => dist a b * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using hpow.const_mul (dist a b)
  have hright : dist z b ≤ (1 - t) * dist a b := by
    have bound := hlen.add_const ((1 - t) * dist a b)
    rw [zero_add] at bound
    refine le_of_tendsto_of_tendsto' (hz.dist tendsto_const_nhds) bound fun n => ?_
    have tri := dist_triangle (p n).1 (p n).2 b
    rw [(bracket n).2.2.2] at tri
    exact tri.trans (add_le_add_right (bracket n).2.1 _)
  exact ⟨z, by linarith only [hleft, hright, dist_triangle a z b],
    by linarith only [hleft, hright, dist_triangle a z b]⟩

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/StarTensor.lean
section

/-!
# Adding a center to a tensor

In the star construction of Theorem 2.4, the added party holds one end of
every wire. Its product basis is indexed by the full tuple of leaf indices.
A covector at the center can therefore specify the entries of an arbitrary
old-party tensor independently.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {J : Type v}

/-- Extend an old tuple of indices by an index for the additional party. -/
def withCenter {B : Option J → Type w} (c : B none) (x : (j : J) → B (some j)) :
    (t : Option J) → B t
  | none => c
  | some j => x j

/-- Embed an old tensor by using a one-dimensional factor at the center. -/
def embedOld (T : Tensor.{u,v,w} k J) : Tensor.{u,v,w} k (Option J) where
  Basis
    | none => PUnit
    | some j => T.Basis j
  finiteBasis
    | none => inferInstance
    | some j => T.finiteBasis j
  coeff x := T.coeff (fun j ↦ x (some j))

/-- Evaluate a covector on the center leg while keeping all the old legs. -/
def contractCenter [CommSemiring k] (T : Tensor.{u,v,w} k (Option J))
    (ξ : T.Basis none → k) : Tensor.{u,v,w} k J where
  Basis j := T.Basis (some j)
  finiteBasis j := T.finiteBasis (some j)
  coeff x := ∑ c, ξ c * T.coeff (withCenter c x)

/-- The basis of a star of wires. The center stores a tuple and leaf `j`
stores only its component at `j`. -/
def starBasis (I : J → Type v) : Option J → Type v
  | none => (j : J) → I j
  | some j => I j

/-- Equality wires from the center to every old party, in their product basis. -/
noncomputable def starTensor [Fintype J] [Zero k] [One k]
    (I : J → Type v) [∀ j, Fintype (I j)] : Tensor k (Option J) where
  Basis := starBasis I
  finiteBasis
    | none => by classical exact Pi.instFintype
    | some j => inferInstanceAs (Fintype (I j))
  coeff x := by
    classical exact if x none = fun j ↦ x (some j) then 1 else 0

/-- A single unrestricted covector on the center of the star realizes any
coefficient array in the indicated local dimensions. -/
theorem contractCenter_starTensor [Fintype J] [CommSemiring k]
    (I : J → Type v) [b : ∀ j, Fintype (I j)] (T : Array k I) :
    contractCenter (starTensor I) T = Tensor.mk I b T := by
  classical
  unfold contractCenter
  dsimp only [starTensor, starBasis, withCenter]
  congr 1
  funext x
  rw [Finset.sum_eq_single x]
  · simp
  · intro c _ hc
    simp [hc]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- A tensor power with its copies indexed by `Fin n` and their local legs
grouped at each party. -/
def tensorPowerFin [CommMonoid k] (n : ℕ) (T : Tensor.{u,v,w} k J) :
    Tensor.{u,v,w} k J where
  Basis j := Fin n → T.Basis j
  finiteBasis j := inferInstanceAs (Fintype (Fin n → T.Basis j))
  coeff x := ∏ a, T.coeff (fun j ↦ x j a)


private def starNetworkBasisEquiv (I : J → Type v) (t : Option J) :
    starBasis I t ≃ (((j : J) → t = none → I j) × ((j : J) → t = some j → I j)) :=
  match t with
  | none =>
    { toFun := fun c ↦ ⟨fun j _ ↦ c j, fun _ h ↦ nomatch h⟩
      invFun := fun x j ↦ x.1 j rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by
        apply Prod.ext
        · rfl
        · funext j h; exact nomatch h }
  | some i =>
    { toFun := fun c ↦ ⟨(fun _ h ↦ nomatch h), fun j h ↦ cast (congrArg I (Option.some.inj h)) c⟩
      invFun := fun x ↦ x.2 i rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by
        apply Prod.ext
        · funext j h; exact nomatch h
        · funext j h
          obtain rfl := Option.some.inj h
          rfl }

/-- The tuple-indexed star is the wire network joining the center to each
leaf, up to invertible local changes of basis. -/
theorem starTensor_wireNetwork [Fintype J] [CommSemiring k]
    (I : J → Type v) [∀ j, Fintype (I j)] :
    Restricts (wireNetwork (k := k) (fun _ ↦ none) some I) (starTensor I) ∧
    Restricts (starTensor I) (wireNetwork (k := k) (fun _ ↦ none) some I) := by
  classical
  apply restricts_of_reindex (starNetworkBasisEquiv I)
  intro x
  simp only [starTensor, wireNetwork, Fintype.prod_boole]
  congr 1
  apply propext
  change (x none = fun j ↦ x (some j)) ↔ ∀ j : J, x none j = x (some j)
  exact funext_iff

private def starProductBasisEquiv (I K : J → Type v) (t : Option J) :
    starBasis (fun j ↦ I j × K j) t ≃ (starBasis I t × starBasis K t) :=
  match t with
  | none => Equiv.arrowProdEquivProdArrow J I K
  | some _ => Equiv.refl _

private theorem indicator_eq_product [MulZeroOneClass k] {P Q R : Prop}
    [Decidable P] [Decidable Q] [Decidable R] (h : P ↔ Q ∧ R) :
    (if P then (1 : k) else 0) = (if Q then 1 else 0) * (if R then 1 else 0) := by
  split_ifs <;> simp_all

/-- Multiplying two stars independently combines their two sets of wire
indices at each leaf and at the center. -/
theorem starTensor_tensorProduct [Fintype J] [CommSemiring k]
    (I K : J → Type v) [∀ j, Fintype (I j)] [∀ j, Fintype (K j)] :
    Restricts (tensorProduct (starTensor (k := k) I) (starTensor K))
      (starTensor (fun j ↦ I j × K j)) ∧
    Restricts (starTensor (k := k) (fun j ↦ I j × K j))
      (tensorProduct (starTensor I) (starTensor K)) := by
  classical
  apply restricts_of_reindex (starProductBasisEquiv I K)
  intro x
  let f : (j : J) → I j × K j := x none
  let g : (j : J) → I j × K j := fun j ↦ x (some j)
  let e := Equiv.arrowProdEquivProdArrow J I K
  have he : f = g ↔ (e f).1 = (e g).1 ∧ (e f).2 = (e g).2 :=
    e.injective.eq_iff.symm.trans Prod.ext_iff
  apply indicator_eq_product
  exact he

private def starPowerBasisEquiv (I : J → Type v) (n : ℕ) (t : Option J) :
    starBasis (fun j ↦ Fin n → I j) t ≃ (Fin n → starBasis I t) :=
  match t with
  | none => ⟨fun x a j ↦ x j a, fun x j a ↦ x a j, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | some _ => Equiv.refl _

/-- The power of a star has one enlarged wire of dimension `|I j| ^ n` at
each leaf. This identifies its joint center, including the zeroth power. -/
theorem starTensor_powerFin [Fintype J] [CommSemiring k]
    (I : J → Type v) [∀ j, Fintype (I j)] (n : ℕ) :
    Restricts (tensorPowerFin n (starTensor (k := k) I))
      (starTensor (fun j ↦ Fin n → I j)) ∧
    Restricts (starTensor (k := k) (fun j ↦ Fin n → I j))
      (tensorPowerFin n (starTensor I)) := by
  classical
  apply restricts_of_reindex (starPowerBasisEquiv I n)
  intro x
  simp only [starTensor, tensorPowerFin, Fintype.prod_boole]
  congr 1
  apply propext
  change (x none = fun j ↦ x (some j)) ↔
    ∀ a : Fin n, (fun j ↦ x none j a) = fun j ↦ x (some j) a
  constructor
  · intro h a
    exact funext fun j ↦ congrFun (congrFun h j) a
  · intro h
    exact funext fun j ↦ funext fun a ↦ congrFun (h a) j

/-- Arbitrary leaf coefficients on a power of the star are realized by one
covector on its entire center leg. Its coordinates transpose the copy and
party indices. -/
theorem contractCenter_starPowerFin [Fintype J] [CommSemiring k]
    (I : J → Type v) [∀ j, Fintype (I j)] (n : ℕ) (T : Array k (fun j ↦ Fin n → I j)) :
    ∃ ξ : (tensorPowerFin n (starTensor (k := k) I)).Basis none → k,
      (contractCenter (tensorPowerFin n (starTensor I)) ξ).coeff = T := by
  classical
  refine ⟨fun c ↦ T (fun j a ↦ c a j), ?_⟩
  funext x
  change (j : J) → Fin n → I j at x
  simp only [contractCenter, tensorPowerFin, starTensor, withCenter, starBasis]
  let c : Fin n → (j : J) → I j := fun a j ↦ x j a
  rw [Finset.sum_eq_single c]
  · simp [c]
  · intro b _ hb
    have h : ¬ ∀ a : Fin n, b a = fun j ↦ x j a := fun H ↦ hb (funext H)
    obtain ⟨a, ha⟩ := Classical.not_forall.mp h
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a) (by simp only [ha, ↓reduceIte]))
  · intro h
    exact (h (Finset.mem_univ _)).elim

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/StarContraction.lean
section

/-!
# Transport of a center covector

For the extension in Theorem 2.4, a covector on the output of a restriction
pulls back through the matrix at the new party. The matrices at the old
parties act after this contraction. Direct sums split the pulled-back
covector into its two coordinate blocks. An embedded old tensor has a
singleton center basis, so it factors through an arbitrary contraction.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w w'

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k]

section Local

variable [Fintype J]

/-- The center covector pulled back through a local restriction matrix. -/
def pullCovector {A B : Type*} [Fintype B] (L : B → A → k) (ξ : B → k) (a : A) : k :=
  ∑ b, ξ b * L b a

open scoped Classical in
/-- Split the center index out of a sum over all local basis tuples. -/
private theorem sum_withCenter {A : Option J → Type*} [∀ j, Fintype (A j)]
    (f : ((j : Option J) → A j) → k) :
    ∑ a, f a = ∑ t, ∑ b : (j : J) → A (some j), f (withCenter t b) := by
  classical
  rw [← Fintype.sum_prod_type']
  refine ((Equiv.piOptionEquivProd (β := A)).symm.sum_comp f).symm.trans ?_
  apply Finset.sum_congr rfl
  intro z _
  apply congrArg f
  funext j
  cases j <;> rfl

/-- The matrix at the center acts on its covector, and all other matrices act
on the resulting old-party array. -/
theorem contractCenter_applyLocal {A : Option J → Type w} {B : Option J → Type w'}
    [a : ∀ j, Fintype (A j)] [b : ∀ j, Fintype (B j)]
    (L : ∀ j, B j → A j → k) (T : Array k A) (ξ : B none → k) :
    (contractCenter (.mk B b (applyLocal L T)) ξ).coeff =
      applyLocal (fun j ↦ L (some j))
        (contractCenter (.mk A a T) (pullCovector (L none) ξ)).coeff := by
  classical
  funext x
  change (j : J) → B (some j) at x
  simp only [contractCenter, applyLocal, pullCovector]
  have split (c : B none) := sum_withCenter (A := A)
    (fun z ↦ (∏ j, L j (withCenter c x j) (z j)) * T z)
  calc
    _ = ∑ c, ξ c * ∑ t, ∑ y : (j : J) → A (some j),
          (∏ j, L j (withCenter c x j) (withCenter t y j)) * T (withCenter t y) := by
      apply Finset.sum_congr rfl
      intro c _
      apply congrArg (ξ c * ·)
      convert! split c using 2
      ext z
      simp
    _ = _ := ?_
  simp_rw [Fintype.prod_option]
  simp only [withCenter, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun y t ↦
    ∑ c, (∏ j, L (some j) (x j) (y j)) * (ξ c * L none c t * T (withCenter t y)))]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro c _
  ac_rfl

/-- Every contraction of the demand tensor is obtained by restricting a
contraction of the supply tensor. The pulled-back covector can be entangled
across all factors at the center. -/
theorem contractCenter_restricts {Y : Tensor.{u,v,w} k (Option J)}
    {X : Tensor.{u,v,w'} k (Option J)} (h : Restricts Y X) (ξ : X.Basis none → k) :
    ∃ η, Restricts (contractCenter Y η) (contractCenter X ξ) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨pullCovector (L none) ξ, fun j ↦ L (some j), ?_⟩
  have hcoeff := (contractCenter_applyLocal L Y.coeff ξ).symm
  rw [hL] at hcoeff
  exact hcoeff

/-- Each coordinate block of the center covector contracts its own summand.
The old-party bases still form a direct sum. -/
theorem contractCenter_directSum (T : Tensor.{u,v,w} k (Option J))
    (U : Tensor.{u,v,w'} k (Option J)) (ξ : (directSum T U).Basis none → k) :
    contractCenter (directSum T U) ξ =
      directSum (contractCenter T (fun x ↦ ξ (.inl x))) (contractCenter U (fun y ↦ ξ (.inr y))) := by
  classical
  let B (j : Option J) := T.Basis j ⊕ U.Basis j
  let l (j : Option J) (c : B j) (x : T.Basis j) : k := if c = Sum.inl x then 1 else 0
  let r (j : Option J) (c : B j) (x : U.Basis j) : k := if c = Sum.inr x then 1 else 0
  have hl : pullCovector (l none) ξ = fun x ↦ ξ (.inl x) := by
    funext x
    unfold pullCovector
    rw [Finset.sum_eq_single (Sum.inl x)]
    · simp [l]
    · intro z _ hz
      simp [l, hz]
    · simp
  have hr : pullCovector (r none) ξ = fun y ↦ ξ (.inr y) := by
    funext y
    unfold pullCovector
    rw [Finset.sum_eq_single (Sum.inr y)]
    · simp [r]
    · intro z _ hz
      simp [r, hz]
    · simp
  have hlt := contractCenter_applyLocal l T.coeff ξ
  have hrt := contractCenter_applyLocal r U.coeff ξ
  rw [hl] at hlt
  rw [hr] at hrt
  unfold contractCenter directSum
  congr 1
  funext x
  change (j : J) → B (some j) at x
  change (∑ c, ξ c * ((applyLocal l T.coeff) (withCenter c x) +
      (applyLocal r U.coeff) (withCenter c x))) = _
  simp only [mul_add, Finset.sum_add_distrib, Pi.add_apply]
  exact congrArg₂ (· + ·) (congrFun hlt x) (congrFun hrt x)

/-- The old-party maps after restricting an extended direct sum act on the
contracted branches separately, with ordinary addition of their output arrays. -/
theorem contractCenter_restricted_directSum (T : Tensor.{u,v,w} k (Option J))
    (U : Tensor.{u,v,w'} k (Option J)) {X : Tensor k (Option J)}
    (h : Restricts (directSum T U) X) (ξ : X.Basis none → k) :
    ∃ (η : T.Basis none → k) (θ : U.Basis none → k)
        (L : ∀ j : J, X.Basis (some j) → T.Basis (some j) → k)
        (M : ∀ j : J, X.Basis (some j) → U.Basis (some j) → k),
      (contractCenter X ξ).coeff =
        applyLocal L (contractCenter T η).coeff + applyLocal M (contractCenter U θ).coeff := by
  obtain ⟨γ, hγ⟩ := contractCenter_restricts h ξ
  rw [contractCenter_directSum] at hγ
  obtain ⟨K, hK⟩ := hγ
  refine ⟨_, _, _, _, hK.symm.trans (applyLocal_directSum _ _ K)⟩

/-- An extended tensor can supply any center contraction with the trivial leg
restored. This lets an extending spectral point bound the old spectral value
of every contraction. -/
theorem restricts_embedOld_contractCenter (T : Tensor.{u,v,w} k (Option J))
    (ξ : T.Basis none → k) : Restricts T (embedOld (contractCenter T ξ)) := by
  classical
  let L (j : Option J) : (embedOld (contractCenter T ξ)).Basis j → T.Basis j → k :=
    match j with
    | none => fun _ t ↦ ξ t
    | some i => fun c t ↦ if c = t then 1 else 0
  refine ⟨L, ?_⟩
  funext x
  unfold applyLocal
  calc
    _ = ∑ t, ∑ y : (j : J) → T.Basis (some j),
          (∏ j, L j (x j) (withCenter t y j)) * T.coeff (withCenter t y) := by
      convert! sum_withCenter (A := T.Basis) (fun z ↦ (∏ j, L j (x j) (z j)) * T.coeff z) using 2
      ext z
      simp
    _ = _ := by
      let y₀ : (j : J) → T.Basis (some j) := fun j ↦ x (some j)
      simp only [Fintype.prod_option, L, withCenter, embedOld, contractCenter]
      apply Finset.sum_congr rfl
      intro t _
      change (∑ y, (ξ t * ∏ j, if y₀ j = y j then 1 else 0) * T.coeff (withCenter t y)) =
        ξ t * T.coeff (withCenter t y₀)
      simp [Fintype.prod_boole, ← funext_iff, mul_ite, ite_mul]

/-- Adding a trivial party preserves local restriction. -/
theorem embedOld_restricts {T : Tensor.{u,v,w} k J} {U : Tensor.{u,v,w'} k J}
    (h : Restricts T U) : Restricts (embedOld T) (embedOld U) := by
  classical
  obtain ⟨L, hL⟩ := h
  let M (j : Option J) : (embedOld U).Basis j → (embedOld T).Basis j → k :=
    match j with
    | none => fun _ _ ↦ 1
    | some i => L i
  refine ⟨M, ?_⟩
  funext x
  unfold applyLocal
  calc
    _ = ∑ t, ∑ y : (j : J) → (embedOld T).Basis (some j),
          (∏ j, M j (x j) (withCenter t y j)) * (embedOld T).coeff (withCenter t y) := by
      convert! sum_withCenter (A := (embedOld T).Basis)
        (fun z ↦ (∏ j, M j (x j) (z j)) * (embedOld T).coeff z) using 2
      ext z
      simp
    _ = _ := by
      change (∑ t : PUnit, ∑ y : (j : J) → T.Basis j,
        (∏ j, M j (x j) (withCenter t y j)) * (embedOld T).coeff (withCenter t y)) = _
      simpa only [Fintype.sum_unique, Fintype.prod_option, M, withCenter, embedOld, one_mul, applyLocal] using
        congrFun hL (fun j ↦ x (some j))

/-- Parallel products of embedded old tensors differ from the embedded
product only by the canonical bijection of their singleton center bases. -/
theorem embedOld_product_mutual (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) :
    Restricts (embedOld (tensorProduct T U)) (tensorProduct (embedOld T) (embedOld U)) ∧
      Restricts (tensorProduct (embedOld T) (embedOld U)) (embedOld (tensorProduct T U)) := by
  let e (j : Option J) : (tensorProduct (embedOld T) (embedOld U)).Basis j ≃
      (embedOld (tensorProduct T U)).Basis j :=
    match j with
    | none => (⟨fun _ ↦ .unit, fun _ ↦ (.unit, .unit), fun p ↦ by cases p; rfl,
        fun _ ↦ rfl⟩ : (PUnit × PUnit) ≃ PUnit)
    | some _ => Equiv.refl _
  exact restricts_of_reindex e (fun _ ↦ rfl)

end Local

/-- Evaluating the embedded singleton leg at one returns the old tensor. -/
theorem contractCenter_embedOld_one (T : Tensor.{u,v,w} k J) :
    contractCenter (embedOld T) (fun _ ↦ 1) = T := by
  cases T with
  | mk A a T =>
    unfold contractCenter embedOld
    congr 1
    funext x
    change (∑ _ : PUnit.{w+1}, 1 * T x) = T x
    rw [Fintype.sum_unique, one_mul]

/-- A scalar multiple of an old tensor is a local restriction: one old
party absorbs the scalar into its identity matrix. -/
theorem restricts_contractCenter_embedOld [Fintype J] [Nonempty J]
    (T : Tensor.{u,v,w} k J) (ξ : (embedOld T).Basis none → k) :
    Restricts T (contractCenter (embedOld T) ξ) := by
  classical
  let p : J := Classical.choice inferInstance
  let L (j : J) (c b : T.Basis j) : k :=
    if c = b then (if j = p then ξ PUnit.unit else 1) else 0
  refine ⟨L, ?_⟩
  funext x
  change (j : J) → T.Basis j at x
  change (∑ b, (∏ j, L j (x j) (b j)) * T.coeff b) =
    ∑ t : PUnit.{w+1}, ξ t * T.coeff x
  rw [Finset.sum_eq_single x, Fintype.sum_unique]
  · simp [L, Finset.prod_ite_eq']
  · intro b _ hb
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ b j := Classical.not_forall.mp (fun he ↦ hb (funext he).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [L, hj]), zero_mul]
  · simp

/-- A general covector on the center leg of an old tensor times an extended
tensor leaves the old tensor intact. -/
theorem contractCenter_old_product (T : Tensor.{u,v,w} k J)
    (U : Tensor.{u,v,w'} k (Option J)) (ξ : (tensorProduct (embedOld T) U).Basis none → k) :
    contractCenter (tensorProduct (embedOld T) U) ξ =
      tensorProduct T (contractCenter U (fun y ↦ ξ (PUnit.unit, y))) := by
  classical
  unfold contractCenter tensorProduct embedOld
  congr 1
  funext x
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Finset.mul_sum, withCenter, mul_left_comm]
  apply Finset.sum_congr rfl
  intro y _
  congr 2
  apply congrArg U.coeff
  funext j
  cases j <;> rfl

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentRegroup.lean
section

/-!
# Products indexed by the selected ports

Each marked ring row can use one input port. A clause row chooses one occurrence in that
clause. Reindexing these products counts the occupied ports once per gadget.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

variable {U G A : Type*} [Fintype U] [Fintype G] [CommMonoid A]

/-- Reindex a product of optional factors by the occupied ports. -/
theorem prod_optional_ports (pick : U → Option G) (pos : G → U) (active : G → Bool)
    (hf : ∀ u g, pick u = some g ↔ u = pos g ∧ active g = true) (w : G → A) :
    (∏ u, (pick u).elim 1 w) = ∏ g, if active g then w g else 1 := by
  classical
  calc
    _ = ∏ u, ∏ g, if pick u = some g then w g else 1 := by
      apply Finset.prod_congr rfl
      intro u _
      cases h : pick u <;> simp
    _ = ∏ g, ∏ u, if u = pos g ∧ active g = true then w g else 1 := by
      simp_rw [hf]
      exact Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro g _
      cases active g <;> simp

/-- Reindex one selected occurrence per clause by the occurrence set. -/
theorem prod_clause_ports [DecidableEq G] (pick : U → G) (owner : G → U)
    (howner : ∀ u, owner (pick u) = u) (w : G → A) :
    (∏ u, w (pick u)) = ∏ g, if pick (owner g) = g then w g else 1 := by
  classical
  have hport (u : U) (g : G) : some (pick u) = some g ↔ u = owner g ∧ decide (pick (owner g) = g) = true := by
    simp only [Option.some.injEq, decide_eq_true_eq]
    constructor
    · rintro rfl
      simp [howner]
    · rintro ⟨rfl, h⟩
      exact h
  simpa using prod_optional_ports (fun u => some (pick u)) owner
    (fun g => decide (pick (owner g) = g)) hport w

end PermanentReduction

end VPVNP
end Computability
end OAI

end
