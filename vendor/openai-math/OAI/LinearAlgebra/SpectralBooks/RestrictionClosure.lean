-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic

-- OAI/LinearAlgebra/SpectralBooks/SpectralSpace.lean
section

/-! # Prices of tensors placed in a metric space

Each tensor has one finite-dimensional coordinate space per index. A map of the
indices groups all factors in each fiber at one site, including the scalar slot
of an empty fiber. Thus prices indexed by arbitrary lists of sites also handle
collisions, relabelings and insertion of trivial slots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
section

namespace SiteTensor.Raw

variable {I J K : Type*} [Fintype I]

/-- Group the local coordinates over the fibers of a placement. -/
def group (T : SiteTensor.Raw I K) (σ : I → J) : SiteTensor.Raw J K where
  Leg := fun j => (i : {i : I // σ i = j}) → T.Leg i.1
  finiteLeg := fun _ => inferInstance
  coeff := fun x => T.coeff (fun i => x (σ i) ⟨i, rfl⟩)

/-- Grouping sites preserves the underlying array of coefficients up to a bijection. -/
theorem group_ne_zero_iff [Zero K] (T : SiteTensor.Raw I K) (σ : I → J) :
    (T.group σ).coeff ≠ 0 ↔ T.coeff ≠ 0 := by
  constructor
  · intro h hzero
    exact h (funext fun x => congrFun hzero _)
  · intro h hzero
    apply h
    exact funext fun x => congrFun hzero (fun _ i => x i.1)

end SiteTensor.Raw

open SiteTensor

/-- Prices of finite nonzero placed tensors over a fixed field, with the price at
the zero tensor extended by zero. The normalization is the price of the binary
diagonal on the occupied sites. The transport and diameter bounds are the
corresponding estimates in the manuscript's preliminaries. -/
structure SpectralPlacementPrices (K : Type*) [Field K] (X : Type*) [PseudoMetricSpace X] where
  price {I : Type} [Fintype I] (T : Raw.{0} I K) (x : I → X) : ℝ
  zero_tensor {I : Type} [Fintype I] (T : Raw.{0} I K) (h : T.coeff = 0) (x : I → X) :
    price T x = 0
  collapsed {I : Type} [Fintype I] (T : Raw.{0} I K) (p : X) : price T (fun _ => p) = 0
  group {I J : Type} [Fintype I] [Fintype J] (T : Raw.{0} I K) (σ : I → J) (x : J → X) :
    price T (x ∘ σ) = price (T.group σ) x
  wire (x : Fin 2 → X) : price (Raw.diagonal (Fin 2) K (Fin 2)) x = dist (x 0) (x 1)
  transport {I : Type} [Fintype I] (T : Raw.{0} I K) (x y : I → X) :
    dist (price T x) (price T y) ≤ ∑ i, dist (x i) (y i) * Real.logb 2 (Fintype.card (T.Leg i))
  dist_le_diagonal {I : Type} [Fintype I] (x : I → X) (i j : I) :
    dist (x i) (x j) ≤ price (Raw.diagonal I K (Fin 2)) x
  normalized {I : Type} [Fintype I] [Nontrivial I] (x : I ↪ X) :
    ∃ φ : normalizedSpectrum (fun a b : TensorClass.{0} I K => a ≤ b), ∀ T : Raw.{0} I K,
      T.coeff ≠ 0 → price T x =
        price (Raw.diagonal I K (Fin 2)) x * Real.logb 2 (φ.val (ofRaw T) : ℝ)

namespace SpectralPlacementPrices

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

/-- Restrict all tensor prices to an isometrically embedded metric subspace. -/
def pullback {Y : Type*} [MetricSpace Y] (P : SpectralPlacementPrices K X) (f : Y → X)
    (hf : Isometry f) : SpectralPlacementPrices K Y where
  price T x := P.price T (f ∘ x)
  zero_tensor T h x := P.zero_tensor T h (f ∘ x)
  collapsed T p := P.collapsed T (f p)
  group T σ x := P.group T σ (f ∘ x)
  wire x := (P.wire (f ∘ x)).trans (hf.dist_eq (x 0) (x 1))
  transport T x y := by simpa only [Function.comp_apply, hf.dist_eq] using P.transport T (f ∘ x) (f ∘ y)
  dist_le_diagonal x i j := by simpa only [Function.comp_apply, hf.dist_eq] using P.dist_le_diagonal (f ∘ x) i j
  normalized x := P.normalized (x.trans ⟨f, hf.injective⟩)

/-- On an injective placement with at least two sites the diagonal normalization
is strictly positive. -/
theorem diagonal_pos {Y : Type*} [MetricSpace Y] (P : SpectralPlacementPrices K Y)
    {I : Type} [Fintype I] [Nontrivial I] (x : I ↪ Y) :
    0 < P.price (Raw.diagonal I K (Fin 2)) x := by
  obtain ⟨i, j, hne⟩ := exists_pair_ne I
  exact (dist_pos.mpr (x.injective.ne hne)).trans_le (P.dist_le_diagonal x i j)

/-- For any map to a fixed finite set of distinct sites, a single spectral
point computes the prices of every tensor after its indices are grouped at
those sites. The number of tensor indices and their multiplicities can vary. -/
theorem normalized_group {Y : Type*} [MetricSpace Y] (P : SpectralPlacementPrices K Y)
    {J : Type} [Fintype J] [Nontrivial J] (y : J ↪ Y) :
    ∃ φ : normalizedSpectrum (fun a b : TensorClass.{0} J K => a ≤ b),
      0 < P.price (Raw.diagonal J K (Fin 2)) y ∧
      ∀ {I : Type} [Fintype I] (σ : I → J) (T : Raw.{0} I K), T.coeff ≠ 0 →
        P.price T (y ∘ σ) = P.price (Raw.diagonal J K (Fin 2)) y *
          Real.logb 2 (φ.val (ofRaw (T.group σ)) : ℝ) := by
  obtain ⟨φ, hφ⟩ := P.normalized y
  refine ⟨φ, P.diagonal_pos y, ?_⟩
  intro I _ σ T hT
  exact (P.group T σ y).trans (hφ _ ((T.group_ne_zero_iff σ).2 hT))

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TensorGroupRaw.lean
section

/-! # Grouping local indices along a placement

A matrix acting at an occupied site is the tensor product of the matrices
on its preimages. This makes grouping monotone for arbitrary placements.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

/-- Regrouping a coordinate tuple over the fibers of a placement is a bijection. -/
def groupIndexEquiv {I J : Type*} (σ : I → J) (A : I → Type*) :
    (∀ i, A i) ≃ (∀ j, (t : {i // σ i = j}) → A t.1) :=
  Equiv.piCongrFiberwise (fun _ => Equiv.refl _)

@[simp] theorem groupIndexEquiv_apply {I J : Type*} (σ : I → J) (A : I → Type*)
    (a : ∀ i, A i) (j : J) (t : {i // σ i = j}) : groupIndexEquiv σ A a j t = a t.1 := rfl

@[simp] theorem groupIndexEquiv_symm_apply {I J : Type*} (σ : I → J) (A : I → Type*)
    (a : ∀ j, (t : {i // σ i = j}) → A t.1) (i : I) :
    (groupIndexEquiv σ A).symm a i = a (σ i) ⟨i, rfl⟩ := rfl

namespace Raw

variable {I J K : Type*} [Fintype I] [Fintype J] [CommSemiring K]

/-- Grouped matrices are Kronecker products inside each fiber of the placement. -/
theorem group_restricts (σ : I → J) {X Y : Raw I K} (h : X.Restricts Y) :
    (X.group σ).Restricts (Y.group σ) := by
  classical
  obtain ⟨M, hM⟩ := h
  refine ⟨fun j b a => ∏ i : {i // σ i = j}, M i.1 (b i) (a i), fun x => ?_⟩
  change X.coeff ((groupIndexEquiv σ X.Leg).symm x) = _
  rw [hM]
  refine Fintype.sum_equiv (groupIndexEquiv σ Y.Leg) _ _ fun a => ?_
  apply congrArg (Y.coeff a * ·)
  let w (p : Σ j, {i // σ i = j}) := M p.2.1 (x p.1 p.2) (a p.2.1)
  calc
    _ = ∏ p, w p := Fintype.prod_equiv (Equiv.sigmaFiberEquiv σ).symm _ _ (fun i => rfl)
    _ = _ := Fintype.prod_sigma w

/-- Grouping commutes with the tensor product by collecting first and second coordinates. -/
theorem group_mul_equivalent (σ : I → J) (X Y : Raw I K) :
    ((X.mul Y).group σ).Equivalent ((X.group σ).mul (Y.group σ)) := by
  apply reindex_equivalent (fun j =>
    Equiv.arrowProdEquivProdArrow {i // σ i = j} (fun i => X.Leg i.1) (fun i => Y.Leg i.1))
  intro x
  rfl

/-- A grouped product of singleton bases still represents the scalar unit. -/
theorem group_one_equivalent (σ : I → J) :
    ((one I K).group σ).Equivalent (one J K) := by
  let (j : J) : Unique (((one I K).group σ).Leg j) := inferInstanceAs (Unique (∀ _ : {i // σ i = j}, PUnit))
  apply reindex_equivalent (fun _ => Equiv.equivPUnit _)
  intro x
  rfl

/-- A nonempty fiber contains an empty factor when every original leg is empty. -/
theorem group_zero_equivalent (σ : I → J) (hs : Function.Surjective σ) :
    ((zero I K).group σ).Equivalent (zero J K) := by
  classical
  have (j : J) : IsEmpty (((zero I K).group σ).Leg j) := by
    obtain ⟨i, hi⟩ := hs j
    exact ⟨fun x => (x ⟨i, hi⟩).elim⟩
  apply reindex_equivalent (fun _ => Equiv.equivPEmpty _)
  intro x
  rfl

end Raw
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TensorGroupAdd.lean
section

/-! # Grouping a direct sum over occupied sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical

namespace SiteTensor.Raw

universe v

variable {I J K : Type*} [Fintype I] [Fintype J] [CommSemiring K]

/-- Grouping sends uniform summand tags to uniform tags at every old site in a fiber.
Surjectivity ensures at least one old site is available to distinguish the tags. -/
private def groupedTags (σ : I → J) (hs : Function.Surjective σ) (A B : I → Type v) (j : J) :
    ((∀ t : {i // σ i = j}, A t.1) ⊕ (∀ t : {i // σ i = j}, B t.1)) ↪
      (∀ t : {i // σ i = j}, A t.1 ⊕ B t.1) where
  toFun := Sum.elim (fun a t => Sum.inl (a t)) (fun b t => Sum.inr (b t))
  inj' := by
    obtain ⟨i, hi⟩ := hs j
    intro a b h
    cases a <;> cases b
    · congr 1
      funext t
      exact Sum.inl.inj (congrFun h t)
    · cases congrFun h ⟨i, hi⟩
    · cases congrFun h ⟨i, hi⟩
    · congr 1
      funext t
      exact Sum.inr.inj (congrFun h t)

omit [Fintype J] in
private theorem group_eq_push (σ : I → J) (X : Raw.{v} I K) :
    (X.group σ).coeff = pushCoeff (groupIndexEquiv σ X.Leg) X.coeff := by
  funext x
  exact (pushCoeff_equiv (groupIndexEquiv σ X.Leg) X.coeff x).symm

/-- Grouping sites along a surjection preserves direct sums up to local restriction. -/
theorem group_add_equivalent (σ : I → J) (hs : Function.Surjective σ) (X Y : Raw.{v} I K) :
    ((X.add Y).group σ).Equivalent ((X.group σ).add (Y.group σ)) := by
  let g := groupedTags σ hs X.Leg Y.Leg
  let e := groupIndexEquiv σ (fun i => X.Leg i ⊕ Y.Leg i)
  let S := (X.group σ).add (Y.group σ)
  have h : ((X.add Y).group σ).coeff = pushCoeff (fun x j => g j (x j)) S.coeff := by
    rw [group_eq_push]
    change pushCoeff e (pushCoeff (fun x i => Sum.inl (x i)) X.coeff +
      pushCoeff (fun y i => Sum.inr (y i)) Y.coeff) =
      pushCoeff (fun (x : ∀ j, (X.group σ).Leg j ⊕ (Y.group σ).Leg j) j => g j (x j)) (pushCoeff (fun x j => Sum.inl (x j)) (X.group σ).coeff +
        pushCoeff (fun y j => Sum.inr (y j)) (Y.group σ).coeff)
    rw [group_eq_push, group_eq_push, pushCoeff_add, pushCoeff_add]
    congr 1 <;> (erw [pushCoeff_comp, pushCoeff_comp, pushCoeff_comp]) <;> rfl
  have hg := equivalent_pushCoeff g S.coeff
  unfold Equivalent Restricts
  rw [h]
  exact ⟨hg.2, hg.1⟩

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CopyLabelContraction.lean
section

/-! # Local maps controlled by an existing basis index

At each occupied site, retain the old basis index and act on every auxiliary
leg in its fiber using a matrix selected by that index.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical

namespace SiteTensor.Raw

variable {H J : Type} {K : Type*} [Fintype H] [Fintype J] [CommSemiring K]

/-- Apply the auxiliary matrices, retaining the controlling coordinate. -/
def controlledContraction (f : H → J) (T : Raw.{0} J K) (U : Raw.{0} H K)
    (D : H → Type) [∀ h, Fintype (D h)]
    (M : ∀ h, T.Leg (f h) → D h → U.Leg h → K) : Raw.{0} J K where
  Leg j := T.Leg j × ((h : {h // f h = j}) → D h.1)
  finiteLeg _ := inferInstance
  coeff y := T.coeff (fun j => (y j).1) *
    ∑ z, U.coeff z * ∏ h, M h (y (f h)).1 ((y (f h)).2 ⟨h, rfl⟩) (z h)

/-- The controlled contraction is a restriction of the old tensor times the
grouped auxiliary tensor, including when the placement has collisions. -/
theorem restrict_controlled_contraction (f : H → J) (T : Raw.{0} J K) (U : Raw.{0} H K)
    (D : H → Type) [∀ h, Fintype (D h)]
    (M : ∀ h, T.Leg (f h) → D h → U.Leg h → K) :
    (controlledContraction f T U D M).Restricts (T.mul (U.group f)) := by
  classical
  let localMap (j : J) (b : T.Leg j) (d : (h : {h // f h = j}) → D h.1)
      (u : (h : {h // f h = j}) → U.Leg h.1) :=
    ∏ h, M h.1 (h.2.symm ▸ b) (d h) (u h)
  refine ⟨fun j y x => (if x.1 = y.1 then 1 else 0) * localMap j y.1 y.2 x.2, fun y => ?_⟩
  let old : ∀ j, T.Leg j := fun j => (y j).1
  let factor (z : ∀ h, U.Leg h) := ∏ h, M h (old (f h)) ((y (f h)).2 ⟨h, rfl⟩) (z h)
  let e := (Equiv.arrowProdEquivProdArrow J T.Leg (U.group f).Leg).trans
    (Equiv.prodCongr (Equiv.refl _) (groupIndexEquiv f U.Leg).symm)
  have hf (z : ∀ h, U.Leg h) :
      (∏ j, localMap j (old j) (y j).2 (groupIndexEquiv f U.Leg z j)) = factor z := by
    let w (p : Σ j, {h // f h = j}) :=
      M p.2.1 (p.2.2.symm ▸ old p.1) ((y p.1).2 p.2) (z p.2.1)
    calc
      _ = ∏ p, w p := (Fintype.prod_sigma w).symm
      _ = _ := (Fintype.prod_equiv (Equiv.sigmaFiberEquiv f).symm _ _ (fun _ => rfl)).symm
  change T.coeff old * ∑ z, U.coeff z * factor z = _
  symm
  calc
    _ = ∑ p : (∀ j, T.Leg j) × (∀ h, U.Leg h),
        T.coeff p.1 * U.coeff p.2 *
          (∏ j, (if p.1 j = old j then 1 else 0) *
            localMap j (old j) (y j).2 (groupIndexEquiv f U.Leg p.2 j)) := by
      apply Fintype.sum_equiv e
      intro x
      have hz : groupIndexEquiv f U.Leg (e x).2 = fun j => (x j).2 :=
        (groupIndexEquiv f U.Leg).apply_symm_apply _
      rw [hz]
      rfl
    _ = _ := by
      simp_rw [Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff, hf]
      rw [Fintype.sum_prod_type]
      simp_rw [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
      simp [Finset.mul_sum, mul_assoc]

/-- Retain the old labels and apply local matrices to a common auxiliary label. -/
def controlledDiagonal (f : H → J) (T : Raw.{0} J K)
    (D : H → Type) [∀ h, Fintype (D h)] (L : ℕ)
    (M : ∀ h, T.Leg (f h) → D h → Fin L → K) : Raw.{0} J K where
  Leg j := T.Leg j × ((h : {h // f h = j}) → D h.1)
  finiteLeg _ := inferInstance
  coeff y := T.coeff (fun j => (y j).1) *
    ∑ l, ∏ h, M h (y (f h)).1 ((y (f h)).2 ⟨h, rfl⟩) l

/-- A single grouped diagonal supplies the common summation label. -/
theorem restrict_controlled_diagonal (f : H → J) (T : Raw.{0} J K)
    (D : H → Type) [∀ h, Fintype (D h)] (L : ℕ)
    (M : ∀ h, T.Leg (f h) → D h → Fin L → K) :
    (controlledDiagonal f T D L M).Restricts (T.mul ((diagonal H K (Fin L)).group f)) := by
  have he : (controlledDiagonal f T D L M).coeff =
      (controlledContraction f T (diagonal H K (Fin L)) D M).coeff := by
    funext y
    simp only [controlledDiagonal, controlledContraction, diagonal]
    congr 1
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  unfold Restricts
  rw [he]
  exact restrict_controlled_contraction f T (diagonal H K (Fin L)) D M

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CopyLabelTensor.lean
section

/-! # Appending a shared basis label

The extra index at its receiving site is given by the fiber of a one-element
placement. This keeps the original tensor format visible even when two
designated sites coincide.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {K : Type*} [CommSemiring K]

/-- Append at `s` the specified label of each old coefficient. -/
def appendLabel (T : Raw.{0} I K) (s : I) (D : Type) [Fintype D] (label : (∀ i, T.Leg i) → D) :
    Raw.{0} I K where
  Leg i := T.Leg i × ({_u : Unit // s = i} → D)
  finiteLeg _ := inferInstance
  coeff x := if (x s).2 ⟨(), rfl⟩ = label (fun i => (x i).1)
    then T.coeff (fun i => (x i).1) else 0

/-- The output of the copying degeneration: an independent equal pair of
labels at the first two sites, with a copy of the old label at the third. -/
def copyOutput (T : Raw.{0} I K) (σ : Fin 3 → I) {q : ℕ} (hA : T.Leg (σ 0) → Fin q) :
    Raw.{0} I K where
  Leg i := T.Leg i × ({r : Fin 3 // σ r = i} → Fin q)
  finiteLeg _ := inferInstance
  coeff x := T.coeff (fun i => (x i).1) *
    (if (x (σ 0)).2 ⟨0, rfl⟩ = (x (σ 1)).2 ⟨1, rfl⟩ ∧
        (x (σ 2)).2 ⟨2, rfl⟩ = hA (x (σ 0)).1 then 1 else 0)

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/WireSymmetry.lean
section

/-! # Relabeling the ends of a placed wire -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

open scoped Classical
universe u

/-- Permuting the indices of a common-label tensor does not change its
mutual-restriction class at the occupied sites. -/
theorem grouped_diagonal_reindex {A B : Type u} {J : Type*} [Fintype A] [Fintype B] [Fintype J]
    (K D : Type*) [CommSemiring K] [Fintype D] (e : A ≃ B) (σ : B → J) :
    ((diagonal B K D).group σ).Equivalent ((diagonal A K D).group (σ ∘ e)) := by
  let fiber (j : J) : {i : A // σ (e i) = j} ≃ {i : B // σ i = j} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  apply reindex_equivalent (fun j => Equiv.arrowCongr (fiber j).symm (Equiv.refl D))
  intro x
  apply Finset.sum_congr rfl
  intro d _
  change (if (fun i => x (σ i) ⟨i, rfl⟩) = (fun _ => d) then (1 : K) else 0) =
    (if (fun i => x (σ (e i)) ⟨e i, rfl⟩) = (fun _ => d) then 1 else 0)
  let labels (i : B) : D := x (σ i) ⟨i, rfl⟩
  have heq : (labels = fun _ => d) ↔ ((labels ∘ e) = fun _ => d) := by
    constructor
    · intro h
      exact funext fun i => congrFun h (e i)
    · intro h
      exact funext fun i => by simpa [Function.comp] using congrFun h (e.symm i)
  exact if_congr heq rfl rfl

/-- Interchanging the ends of a placed wire gives a mutual restriction,
including when the two endpoints coincide. -/
theorem grouped_wire_symm {J : Type*} [Fintype J] (K D : Type*) [CommSemiring K]
    [Fintype D] (s t : J) :
    ((diagonal (Fin 2) K D).group ![s, t]).Equivalent
      ((diagonal (Fin 2) K D).group ![t, s]) := by
  have h : ![s, t] ∘ Fin.revPerm = ![t, s] := by
    funext i
    fin_cases i <;> rfl
  rw [← h]
  exact grouped_diagonal_reindex K D (Fin.revPerm (n := 2)) ![s, t]

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/WireTransport.lean
section

/-!
# Moving one index along an identity wire

For two placements differing only at one index, its old site contracts that
index with the first end of a wire of the same dimension. Its new site reads
the second end of the wire. The equality of the two wire labels recovers
exactly the coefficients of the original tensor at the new placement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

open scoped Classical BigOperators

variable {I J K : Type*} [Fintype I] [Fintype J] [CommSemiring K]

private theorem diagonal_pair_coeff {D : Type*} [Fintype D] (z : Fin 2 → D) :
    (diagonal (Fin 2) K D).coeff z = if z 0 = z 1 then 1 else 0 := by
  classical
  have he (a : D) : (z = fun _ => a) ↔ z 0 = a ∧ z 1 = a := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · intro h
      funext i
      fin_cases i <;> simp [h]
  unfold diagonal
  dsimp only
  rw [Finset.sum_eq_single (z 0)]
  · simp only [he, true_and, eq_comm]
  · intro a _ ha
    exact ite_eq_right (fun h => ha ((he a).mp h).1.symm)
  · simp

/-- Moving a single index between two placed tensors is a local restriction
after tensoring with the two-site diagonal of that index dimension. -/
theorem move_restricts_with_wire (T : Raw I K) (p q : I → J) (i₀ : I)
    (hagree : ∀ i, i ≠ i₀ → p i = q i) :
    (T.group q).Restricts ((T.group p).mul ((diagonal (Fin 2) K (T.Leg i₀)).group
      ![p i₀, q i₀])) := by
  classical
  let loc : Fin 2 → J := ![p i₀, q i₀]
  let W := (diagonal (Fin 2) K (T.Leg i₀)).group loc
  let S := (T.group p).mul W
  let ok (j : J) (x : (T.group q).Leg j) (y : S.Leg j) : Prop :=
    (∀ (i : I), i ≠ i₀ → ∀ (h : p i = j) (h' : q i = j),
      y.1 ⟨i, h⟩ = x ⟨i, h'⟩) ∧
    (∀ h : p i₀ = j, y.1 ⟨i₀, h⟩ = y.2 ⟨0, h⟩) ∧
    (∀ h : q i₀ = j, y.2 ⟨1, h⟩ = x ⟨i₀, h⟩)
  refine ⟨fun j x y => if ok j x y then 1 else 0, ?_⟩
  intro x
  let v (i : I) := x (q i) ⟨i, rfl⟩
  let keep (j : J) : S.Leg j := (fun i => v i.val, fun _ => v i₀)
  have hok (j : J) : ok j (x j) (keep j) := by
    refine ⟨?_, fun _ => rfl, ?_⟩
    · rintro i _ h rfl
      rfl
    · rintro rfl
      rfl
  have hcoeff (y : ∀ j, S.Leg j) : S.coeff y =
      T.coeff (fun i => (y (p i)).1 ⟨i, rfl⟩) *
        (if (y (p i₀)).2 ⟨0, rfl⟩ = (y (q i₀)).2 ⟨1, rfl⟩ then 1 else 0) :=
    congrArg (_ * ·) (diagonal_pair_coeff (fun k => (y (loc k)).2 ⟨k, rfl⟩))
  change T.coeff v = ∑ y : ∀ j, S.Leg j, S.coeff y * ∏ j, if ok j (x j) (y j) then 1 else 0
  have hp (y : ∀ j, S.Leg j) : (∏ j, if ok j (x j) (y j) then (1 : K) else 0) =
      if ∀ j, ok j (x j) (y j) then 1 else 0 := Fintype.prod_boole
  simp_rw [hp]
  rw [Finset.sum_eq_single keep]
  · rw [hcoeff keep]
    have hw : (keep (p i₀)).2 ⟨0, rfl⟩ = (keep (q i₀)).2 ⟨1, rfl⟩ := rfl
    rw [ite_eq_left hw, ite_eq_left hok, mul_one, mul_one]
  · intro y _ hy
    by_cases hc : ∀ j, ok j (x j) (y j)
    · by_cases hw : (y (p i₀)).2 ⟨0, rfl⟩ = (y (q i₀)).2 ⟨1, rfl⟩
      · exfalso
        apply hy
        have hright : (y (q i₀)).2 ⟨1,rfl⟩ = v i₀ := (hc _).2.2 rfl
        have hleft := hw.trans hright
        funext j
        apply Prod.ext
        · funext ⟨i, hi⟩
          subst j
          by_cases h : i = i₀
          · subst i
            exact ((hc _).2.1 rfl).trans hleft
          · have transport (j : J) (hj : q i = j) : x j ⟨i, hj⟩ = v i := by
              subst j
              rfl
            exact ((hc _).1 i h rfl (hagree i h).symm).trans (transport _ _)
        · funext ⟨k, hk⟩
          subst j
          fin_cases k
          · exact hleft
          · exact hright
      · simp [hcoeff, hw]
    · simp [hc]
  · simp

/-- The same wire transports the index in either direction. -/
theorem move_restricts_with_wire_reverse (T : Raw I K) (p q : I → J) (i₀ : I)
    (hagree : ∀ i, i ≠ i₀ → p i = q i) :
    (T.group p).Restricts ((T.group q).mul ((diagonal (Fin 2) K (T.Leg i₀)).group
      ![p i₀, q i₀])) := by
  apply restrict_trans (move_restricts_with_wire T q p i₀ (fun i hi => (hagree i hi).symm))
  exact mul_restricts (restrict_refl _) (grouped_wire_symm K (T.Leg i₀) _ _).1

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CopyLabelOutput.lean
section

/-! # Factoring the output of label copying

The free equal pair of labels forms a wire. The third label augments the old
tensor at its receiving site. Separating the marked factors in each fiber
gives this factorization even when several marked sites agree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {K : Type*} [CommSemiring K]

omit [Fintype I] in
/-- Appending a uniquely prescribed label preserves nonzero coefficients. -/
theorem appendLabel_nonzero_iff (T : Raw.{0} I K) (s : I) (D : Type) [Fintype D]
    (label : (∀ i, T.Leg i) → D) :
    (T.appendLabel s D label).coeff ≠ 0 ↔ T.coeff ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext x
    let y (i : I) : (T.appendLabel s D label).Leg i := (x i, fun _ => label x)
    simpa [y, appendLabel] using congrFun h y
  · intro h
    funext y
    simp [appendLabel, h]

private def copyLegEquiv {D : Type} (σ : Fin 3 → I) (i : I) :
    ({t : Fin 3 // σ t = i} → D) ≃
      ({_u : Unit // σ 2 = i} → D) × ({r : Fin 2 // ![σ 0, σ 1] r = i} → D) where
  toFun x := (fun u => x ⟨2, u.property⟩, fun r =>
    x ⟨r.val.castSucc, (show σ r.val.castSucc = ![σ 0, σ 1] r.val by
      obtain ⟨k,hk⟩ := r
      fin_cases k <;> rfl).trans r.property⟩)
  invFun y t := by
    obtain ⟨k,hk⟩ := t
    by_cases h₀ : k = 0
    · exact y.2 ⟨0, h₀ ▸ hk⟩
    by_cases h₁ : k = 1
    · exact y.2 ⟨1, h₁ ▸ hk⟩
    have h₂ : k = 2 := by omega
    exact y.1 ⟨(), h₂ ▸ hk⟩
  left_inv x := by
    funext ⟨k,hk⟩
    fin_cases k <;> rfl
  right_inv y := by
    apply Prod.ext
    · funext u
      rfl
    · funext ⟨k,hk⟩
      fin_cases k <;> rfl

/-- The copying output is the tensor with its label appended, tensored with
the independent wire between the first two marked slots. -/
theorem copyOutput_equivalent (T : Raw.{0} I K) (σ : Fin 3 → I) {q : ℕ}
    (hA : T.Leg (σ 0) → Fin q) :
    (T.copyOutput σ hA).Equivalent
      ((T.appendLabel (σ 2) (Fin q) (fun t => hA (t (σ 0)))).mul
        ((diagonal (Fin 2) K (Fin q)).group ![σ 0, σ 1])) := by
  let e (i : I) := ((Equiv.refl (T.Leg i)).prodCongr (copyLegEquiv (D := Fin q) σ i)).trans
    (Equiv.prodAssoc _ _ _).symm
  apply reindex_equivalent e
  intro x
  let z (r : Fin 2) : Fin q := (e (![σ 0, σ 1] r) (x _)).2 ⟨r, rfl⟩
  have hd : (diagonal (Fin 2) K (Fin q)).coeff z = if z 0 = z 1 then 1 else 0 := by
    rw [diagonal_coeff_at (1 : Fin 2)]
    simp [Fin.forall_fin_two]
  change _ = _ * (diagonal (Fin 2) K (Fin q)).coeff z
  rw [hd]
  have z₀ : z 0 = (x (σ 0)).2 ⟨0,rfl⟩ := rfl
  have z₁ : z 1 = (x (σ 1)).2 ⟨1,rfl⟩ := rfl
  rw [z₀,z₁]
  change T.coeff (fun i => (x i).1) *
    (if (x (σ 0)).2 ⟨0,rfl⟩ = (x (σ 1)).2 ⟨1,rfl⟩ ∧
      (x (σ 2)).2 ⟨2,rfl⟩ = hA (x (σ 0)).1 then 1 else 0) =
    @ite K ((x (σ 2)).2 ⟨2,rfl⟩ = hA (x (σ 0)).1) (Classical.propDecidable _)
      (T.coeff (fun i => (x i).1)) 0 *
      (if (x (σ 0)).2 ⟨0,rfl⟩ = (x (σ 1)).2 ⟨1,rfl⟩ then 1 else 0)
  split_ifs <;> simp_all

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TensorGroupCompose.lean
section

/-! # Identity and composition of tensor groupings -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

universe u v
variable {I J : Type u} {D K : Type*} [Fintype I] [Fintype J] [Fintype D] [CommSemiring K]

/-- Grouping first over the fibers of `p` and then of `q` reindexes the local
basis of the tensor grouped directly along their composite. -/
theorem group_group_equivalent (T : Raw.{max u v} I K) (p : I → J) (q : J → D) :
    ((T.group p).group q).Equivalent (T.group (q ∘ p)) := by
  apply reindex_equivalent (X := (T.group p).group q) (Y := T.group (q ∘ p)) (fun d => {
    toFun := fun f t => f ⟨p t.1, t.2⟩ ⟨t.1, rfl⟩
    invFun := fun f j i => f ⟨i.1, (congrArg q i.2).trans j.2⟩
    left_inv := by
      intro f
      funext ⟨j, hj⟩ ⟨i, hi⟩
      change p i = j at hi
      subst j
      rfl
    right_inv := fun _ => rfl })
  intro x
  rfl

/-- Each fiber of the identity has a canonical coordinate, so grouping along
the identity preserves the tensor up to mutual restriction. -/
theorem group_id_equivalent (T : Raw.{max u v} I K) : (T.group id).Equivalent T := by
  apply reindex_equivalent (X := T.group id) (Y := T) (fun i => {
    toFun := fun f => f ⟨i, rfl⟩
    invFun := fun x j => cast (congrArg T.Leg (show i = j.1 from j.2.symm)) x
    left_inv := by
      intro f
      funext ⟨j, hj⟩
      change j = i at hj
      subst j
      rfl
    right_inv := fun _ => rfl })
  intro x
  rfl

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PriceMetricQuotient.lean
section

/-! # Removing zero distances from spectral placements

The transport inequality makes finite tensor prices independent of the choice
of representatives of points of the metric separation quotient.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SpectralPlacementPrices

open SiteTensor

variable {X K : Type*} [PseudoMetricSpace X] [Field K]

private noncomputable def representative (x : SeparationQuotient X) : X :=
  (SeparationQuotient.surjective_mk x).choose

private theorem mk_representative (x : SeparationQuotient X) :
    SeparationQuotient.mk (representative x) = x :=
  (SeparationQuotient.surjective_mk x).choose_spec

private theorem isometry_representative : Isometry (representative (X := X)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← SeparationQuotient.dist_mk, mk_representative, mk_representative]

/-- Every pseudometric spectral placement descends to the metric quotient. -/
noncomputable def separationQuotient (P : SpectralPlacementPrices K X) :
    SpectralPlacementPrices K (SeparationQuotient X) :=
  P.pullback representative isometry_representative

/-- The quotient projection preserves the price of every finite placed tensor. -/
theorem separationQuotient_price (P : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] (T : Raw.{0} I K) (x : I → X) :
    P.separationQuotient.price T (SeparationQuotient.mk ∘ x) = P.price T x := by
  let y := representative ∘ SeparationQuotient.mk ∘ x
  have hdist (i : I) : dist (y i) (x i) = 0 := by
    change dist (representative _) _ = 0
    rw [← SeparationQuotient.dist_mk, mk_representative]
    exact dist_self _
  have h := P.transport T y x
  change P.price T y = P.price T x
  simpa [hdist] using h

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GeodesicExtensionTower.lean
section

/-! # Iterating finite midpoint extensions of spectral spaces

Starting from one-point extensions preserving all old prices, insert
midpoints for every pair of sites in a finite configuration. Iterating
these finite enlargements gives a countable system of spectral spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open SiteTensor

variable {K : Type*} [Field K]

/-- An isometry that preserves the price of every finite placement. -/
structure PriceEmbedding {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (P : SpectralPlacementPrices K X) (Q : SpectralPlacementPrices K Y) where
  map : X → Y
  isometry : Isometry map
  price {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → X) :
    Q.price T (map ∘ p) = P.price T p

namespace PriceEmbedding

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
  {R : SpectralPlacementPrices K Z}

/-- Identity price embedding. -/
def refl (P : SpectralPlacementPrices K X) : PriceEmbedding P P :=
  ⟨id, isometry_id, fun _ _ ↦ rfl⟩

/-- Successive price-preserving embeddings. -/
def trans (f : PriceEmbedding P Q) (g : PriceEmbedding Q R) : PriceEmbedding P R :=
  ⟨g.map ∘ f.map, g.isometry.comp f.isometry, fun T p ↦
    (g.price T (f.map ∘ p)).trans (f.price T p)⟩

end PriceEmbedding

/-- The two distances prescribing an exact midpoint. -/
def IsWireMidpoint {X : Type*} [PseudoMetricSpace X] (a b m : X) : Prop :=
  dist a m = dist a b / 2 ∧ dist b m = dist a b / 2

theorem IsWireMidpoint.map {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {a b m : X} (h : IsWireMidpoint a b m) {f : X → Y} (hf : Isometry f) :
    IsWireMidpoint (f a) (f b) (f m) := by
  simpa only [IsWireMidpoint, hf.dist_eq] using h

/-- Finite metric realizations of spectral prices over the fixed field. -/
structure FinitePriceSpace (K : Type*) [Field K] where
  carrier : Type
  metric : MetricSpace carrier
  finite : Finite carrier
  prices : @SpectralPlacementPrices K _ carrier metric.toPseudoMetricSpace

attribute [instance] FinitePriceSpace.metric FinitePriceSpace.finite

/-- Finite one-new-party interpolation in a metric realization. -/
def HasFiniteMidpointExtensions (K : Type*) [Field K] : Prop :=
  ∀ (A : FinitePriceSpace K) (a b : A.carrier), ∃ (B : FinitePriceSpace K)
    (f : PriceEmbedding A.prices B.prices) (m : B.carrier), IsWireMidpoint (f.map a) (f.map b) m

private theorem insert_finite_midpoints (h : HasFiniteMidpointExtensions K) (A : FinitePriceSpace K)
    (s : Finset (A.carrier × A.carrier)) :
    ∃ (B : FinitePriceSpace K) (f : PriceEmbedding A.prices B.prices),
      ∀ p ∈ s, ∃ m, IsWireMidpoint (f.map p.1) (f.map p.2) m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨A, PriceEmbedding.refl _, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨B, f, hs⟩ := ih
    obtain ⟨C, g, m, hm⟩ := h B (f.map p.1) (f.map p.2)
    refine ⟨C, f.trans g, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨m, hm⟩
    obtain ⟨n, hn⟩ := hs q hq
    exact ⟨g.map n, hn.map g.isometry⟩

/-- One finite enlargement inserts midpoints for every pair of old sites. -/
theorem HasFiniteMidpointExtensions.all_pairs (h : HasFiniteMidpointExtensions K)
    (A : FinitePriceSpace K) :
    ∃ (B : FinitePriceSpace K) (f : PriceEmbedding A.prices B.prices),
      ∀ a b, ∃ m, IsWireMidpoint (f.map a) (f.map b) m := by
  classical
  let := Fintype.ofFinite A.carrier
  obtain ⟨B, f, hf⟩ := insert_finite_midpoints h A Finset.univ
  exact ⟨B, f, fun a b ↦ hf (a,b) (Finset.mem_univ _)⟩

/-- A sequence in which the next finite spectral space realizes all midpoints
of the previous one. -/
structure MidpointTower (K : Type*) [Field K] where
  stage : ℕ → FinitePriceSpace K
  step n : PriceEmbedding (stage n).prices (stage (n + 1)).prices
  midpoint n (a b : (stage n).carrier) :
    ∃ m, IsWireMidpoint ((step n).map a) ((step n).map b) m

/-- Any finite spectral space starts a midpoint tower. -/
theorem HasFiniteMidpointExtensions.tower (h : HasFiniteMidpointExtensions K)
    (A : FinitePriceSpace K) :
    ∃ T : MidpointTower K, Nonempty (PriceEmbedding A.prices (T.stage 0).prices) := by
  classical
  choose next embed mid using h.all_pairs
  let stage : ℕ → FinitePriceSpace K := Nat.rec A (fun _ B ↦ next B)
  let T : MidpointTower K := ⟨stage, fun n ↦ embed (stage n), fun n ↦ mid (stage n)⟩
  exact ⟨T, ⟨PriceEmbedding.refl _⟩⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookFiber.lean
section

/-! # Local coordinates in singleton and empty placement fibers -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Reading the unique occupied tensor coordinate in a placement fiber. -/
def fiberAtEquiv {I J : Type} (σ : I → J) (A : I → Type) (i : I)
    (h : ∀ k, σ k = σ i → k = i) : ((k : {k // σ k = σ i}) → A k.val) ≃ A i where
  toFun f := f ⟨i, rfl⟩
  invFun x k := (h k.val k.property).symm ▸ x
  left_inv f := by
    funext ⟨k, hk⟩
    obtain rfl := h k hk
    rfl
  right_inv _ := rfl

/-- A tensor with an empty placement fiber has a one-dimensional leg there. -/
def fiberEmptyEquiv {I J : Type} (σ : I → J) (A : I → Type) (j : J)
    (h : ∀ i, σ i ≠ j) : ((k : {k // σ k = j}) → A k.val) ≃ Unit where
  toFun _ := ()
  invFun _ k := (h k.val k.property).elim
  left_inv _ := funext fun k => (h k.val k.property).elim
  right_inv _ := rfl

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookGroupSupport.lean
section

/-! # Grouping a tensor inside its set of occupied sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

variable {I S : Type} {K : Type*} [Fintype I] [Fintype S] [CommSemiring K]

private def supportFiber (σ : I → S) (A : I → Type) (O : Type) (s : S) :
    ((k : {i // (Sum.inl (σ i) : S ⊕ O) = Sum.inl s}) → A k.val) ≃
      ((k : {i // σ i = s}) → A k.val) where
  toFun f k := f ⟨k.val, congrArg Sum.inl k.property⟩
  invFun f k := f ⟨k.val, Sum.inl.inj k.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Grouping into a summand of the entire site set gives the grouped tensor
on that summand with a one-dimensional slot at every other site. -/
theorem group_support_equivalent (T : Raw.{0} I K) (σ : I → S) (O : Type) [Fintype O] :
    (T.group (fun i => (Sum.inl (σ i) : S ⊕ O))).Equivalent (withTrivial O (T.group σ)) := by
  let e (j : S ⊕ O) : (T.group (fun i => (Sum.inl (σ i) : S ⊕ O))).Leg j ≃
      (withTrivial O (T.group σ)).Leg j := match j with
    | .inl s => supportFiber σ T.Leg O s
    | .inr o => fiberEmptyEquiv (fun i => (Sum.inl (σ i) : S ⊕ O)) T.Leg (.inr o) (fun _ => Sum.inl_ne_inr)
  exact reindex_equivalent e (fun _ => rfl)

/-- Placing the sites by inclusion into a larger set is equivalent to
extending the original tensor by trivial slots. -/
theorem group_inl_equivalent (T : Raw.{0} S K) (O : Type) [Fintype O] :
    (T.group (Sum.inl : S → S ⊕ O)).Equivalent (withTrivial O T) := by
  let e (j : S ⊕ O) : (T.group (Sum.inl : S → S ⊕ O)).Leg j ≃
      (withTrivial O T).Leg j := match j with
    | .inl s => fiberAtEquiv (Sum.inl : S → S ⊕ O) T.Leg s (fun _ => Sum.inl.inj)
    | .inr o => fiberEmptyEquiv (Sum.inl : S → S ⊕ O) T.Leg (.inr o) (fun _ => Sum.inl_ne_inr)
  exact reindex_equivalent e (fun _ => rfl)

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/ExtensionMatrix.lean
section

/-! # Endpoint matrices and their two wire bounds

A matrix on two occupied slots is obtained by applying its columns or its rows
to one end of an identity wire. All other tensor sites have trivial factors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace SiteTensor.Raw

variable {I K : Type*}

/-- A matrix placed at two named slots. The equality witnesses index exactly the
local factors present at a site. -/
def endpointMatrix (a b : I) (A B : Type) [Fintype A] [Fintype B] (M : A → B → K) :
    Raw.{0} I K :=
  ⟨fun i ↦ (i = a → A) × (i = b → B), fun _ ↦ Fintype.ofFinite _,
    fun x ↦ M ((x a).1 rfl) ((x b).2 rfl)⟩

variable [Fintype I] [Field K]

private theorem grouped_diagonal_coeff_basis (a b : I) (D : Type) [Fintype D] :
    ((diagonal (Fin 2) K D).group ![a,b]).coeff =
      Crossing.basisTensor (F := K)
        (fun (d : D) (i : I) (_ : {j : Fin 2 // ![a,b] j = i}) ↦ d) := by
  funext x
  apply Finset.sum_congr rfl
  intro d _
  let z (j : Fin 2) : D := x (![a,b] j) ⟨j, rfl⟩
  have he : (z = fun _ ↦ d) ↔ x = fun _ _ ↦ d := by
    constructor
    · intro h
      funext i ⟨j, hj⟩
      subst i
      exact congrFun h j
    · rintro rfl
      rfl
  by_cases h : z = fun _ ↦ d
  · exact (ite_eq_left h).trans (ite_eq_left (he.mp h)).symm
  · exact (ite_eq_right h).trans (ite_eq_right (h ∘ he.mpr)).symm

private theorem endpointMatrix_restricts_factor (a b : I) {A B D : Type}
    [Fintype A] [Fintype B] [Fintype D] (M : A → B → K) (L : A → D → K) (R : B → D → K)
    (hM : ∀ x y, M x y = ∑ d, L x d * R y d) :
    (endpointMatrix a b A B M).Restricts ((diagonal (Fin 2) K D).group ![a,b]) := by
  unfold Restricts
  rw [grouped_diagonal_coeff_basis]
  apply (Crossing.restriction_basisTensor_iff _ _).mpr
  refine ⟨fun i x y ↦
    (if h : i = a then L (x.1 h) (y ⟨0,h.symm⟩) else 1) *
    (if h : i = b then R (x.2 h) (y ⟨1,h.symm⟩) else 1), fun x ↦ ?_⟩
  change M ((x a).1 rfl) ((x b).2 rfl) = _
  rw [hM]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_eq_single a] <;> simp_all
  · rw [Finset.prod_eq_single b] <;> simp_all

/-- The identity wire on row labels restricts to the matrix. -/
theorem endpointMatrix_restricts_leftWire (a b : I) {A B : Type} [Fintype A] [Fintype B]
    (M : A → B → K) :
    (endpointMatrix a b A B M).Restricts ((diagonal (Fin 2) K A).group ![a,b]) := by
  apply endpointMatrix_restricts_factor a b M (fun x d ↦ if d = x then 1 else 0)
    (fun y d ↦ M d y)
  intro x y
  simp [ite_mul]

/-- The identity wire on column labels restricts to the matrix. -/
theorem endpointMatrix_restricts_rightWire (a b : I) {A B : Type} [Fintype A] [Fintype B]
    (M : A → B → K) :
    (endpointMatrix a b A B M).Restricts ((diagonal (Fin 2) K B).group ![a,b]) := by
  apply endpointMatrix_restricts_factor a b M (fun x d ↦ M x d)
    (fun y d ↦ if d = y then 1 else 0)
  intro x y
  simp [mul_ite]

private def endpointLegEquiv (a b i : I) (D : Type) :
    ({j : Fin 2 // ![a,b] j = i} → D) ≃ ((i = a → D) × (i = b → D)) where
  toFun x := (fun h ↦ x ⟨0,h.symm⟩, fun h ↦ x ⟨1,h.symm⟩)
  invFun x t := by
    obtain ⟨t,ht⟩ := t
    by_cases h : t = 0
    · exact x.1 ((h ▸ ht : ![a,b] (0 : Fin 2) = i).symm)
    · have h1 : t = 1 := by omega
      exact x.2 ((h1 ▸ ht : ![a,b] (1 : Fin 2) = i).symm)
  left_inv x := by
    funext ⟨t,ht⟩
    fin_cases t <;> rfl
  right_inv x := by rfl

/-- An identity endpoint matrix is the placed two-slot diagonal. -/
theorem ofRaw_endpointMatrix_diagonal (a b : I) (A : Type) [Fintype A] :
    ofRaw (endpointMatrix a b A A (fun x y ↦ if x = y then (1 : K) else 0)) =
      ofRaw ((diagonal (Fin 2) K A).group ![a,b]) := by
  symm
  apply ofRaw_eq_iff.mpr (reindex_equivalent (fun i ↦ endpointLegEquiv a b i A) ?_)
  intro x
  let z (j : Fin 2) : A := x (![a,b] j) ⟨j,rfl⟩
  change (diagonal (Fin 2) K A).coeff z = if z 0 = z 1 then 1 else 0
  rw [diagonal_coeff_at (1 : Fin 2)]
  simp [Fin.forall_fin_two]

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteSpectrum.lean
section

/-!
# Finite-party diagonal bounds and simultaneous extension constraints

Each coordinate tensor is a restriction of the full diagonal indexed by its
coordinate positions. Conversely a nonzero coefficient supplies a restriction
to the scalar unit. The resulting bounds give compactness for spectral
evaluations, which lets the old tensor prices in a site extension be prescribed
simultaneously once every finite list can be matched.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal
noncomputable section

section

namespace Crossing

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable {B : I → Type*} [∀ i, Fintype (B i)]

/-- Expand a tensor in the local coordinate bases. A common diagonal label
selects the entire coordinate tuple. A distinguished site supplies its coefficient. -/
theorem restricts_from_coordinate_diagonal_equiv {L : Type*} [Fintype L]
    (e : L ≃ (∀ i, B i)) (T : (∀ i, B i) → K) :
    IsRestriction T (basisTensor (I := I) (fun (l : L) _ ↦ l)) := by
  classical
  let o : I := Classical.choice inferInstance
  let M (i : I) (b : B i) (a : ∀ i, B i) : K :=
    (if b = a i then 1 else 0) * (if i = o then T a else 1)
  apply (restriction_basisTensor_iff _ _).mpr
  refine ⟨fun i b l ↦ M i b (e l), fun b ↦ ?_⟩
  have hprod (a : ∀ i, B i) :
      (∏ i, M i (b i) a) = if b = a then T a else 0 := by
    simp only [M, Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
    simp
  rw [e.sum_comp (fun a ↦ ∏ i, M i (b i) a)]
  simp [hprod]

/-- A single nonzero coefficient makes the scalar unit a local linear image. -/
theorem unit_restricts_of_nonzero {T : (∀ i, B i) → K} (h : T ≠ 0) :
    IsRestriction (fun _ : I → PUnit ↦ (1 : K)) T := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T a ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  let o : I := Classical.choice inferInstance
  let M (i : I) (_ : PUnit) (b : B i) : K :=
    (if b = a i then 1 else 0) * (if i = o then (T a)⁻¹ else 1)
  refine ⟨M, fun _ ↦ ?_⟩
  have hprod (b : ∀ i, B i) :
      (∏ i, M i PUnit.unit (b i)) = if b = a then (T a)⁻¹ else 0 := by
    simp only [M, Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
    simp
  simp [hprod, mul_ite, ha]

end Crossing

namespace SiteTensor.Raw

universe v

/-- A concrete diagonal of finite size supplies every coefficient array,
even if the coordinate spaces and the set of sites use different universes. -/
theorem restricts_diagonal (I : Type*) [Fintype I] [Nonempty I]
    {K : Type*} [Field K] (X : Raw.{v} I K) :
    X.Restricts (diagonal I K (ULift.{v} (Fin (Fintype.card (∀ i, X.Leg i))))) := by
  classical
  let e : ULift.{v} (Fin (Fintype.card (∀ i, X.Leg i))) ≃ (∀ i, X.Leg i) :=
    Equiv.ulift.trans (Fintype.equivFin _).symm
  have h := Crossing.restricts_from_coordinate_diagonal_equiv e X.coeff
  unfold Crossing.basisTensor at h
  convert! h using 1
  funext x
  simp only [diagonal]
  congr 1
  funext a
  split_ifs <;> simp_all

/-- Conversely the multiplicative unit is a restriction of every nonzero tensor. -/
theorem one_restricts_of_nonzero {I : Type*} [Fintype I] [Nonempty I]
    {K : Type*} [Field K] (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    (one I K).Restricts X :=
  Crossing.unit_restricts_of_nonzero h

end SiteTensor.Raw

/-- On the enlarged site set, finite compatibility gives agreement on all
old evaluations and retains any closed wire-distance constraint. This also
allows prescribed values on uncountably many old tensors. -/
theorem exists_matching_spectral_point {S A : Type*} [Semiring S]
    (restricts : S → S → Prop) (hrank : ∀ x, ∃ n : ℕ, restricts x n)
    (tensor : A → S) (target : A → ℝ≥0)
    (wire : Set (normalizedSpectrum restricts)) (hclosed : IsClosed wire)
    (hfinite : ∀ a : Finset A, ∃ f ∈ wire, ∀ i ∈ a, f.val (tensor i) = target i) :
    ∃ f ∈ wire, ∀ i, f.val (tensor i) = target i := by
  classical
  let : CompactSpace (normalizedSpectrum restricts) :=
    isCompact_iff_compactSpace.mp (isCompact_normalizedSpectrum restricts hrank)
  let C (a : A) : Set (normalizedSpectrum restricts) := {f | f.val (tensor a) = target a}
  have hc (a : A) : IsClosed (C a) :=
    isClosed_eq ((continuous_apply (tensor a)).comp continuous_subtype_val) continuous_const
  have hp : (wire ∩ ⋂ a, C a).Nonempty :=
    hclosed.isCompact.inter_iInter_nonempty _ hc (fun a ↦ by
      obtain ⟨f, hf, ha⟩ := hfinite a
      exact ⟨f, hf, Set.mem_iInter₂.mpr ha⟩)
  obtain ⟨f, hf, h⟩ := hp
  exact ⟨f, hf, Set.mem_iInter.mp h⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/Nonzero.lean
section

/-! # Nonzero tensors up to restriction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} [Fintype I] {K : Type w}

section Semiring

variable [CommSemiring K]

/-- The zero tensor is a restriction of every tensor. -/
theorem zero_le_tensor [Nonempty I] (X : TensorClass.{v} I K) : 0 ≤ X := by
  induction X using Quotient.inductionOn with
  | h x =>
    change (Raw.zero I K).Restricts x
    refine ⟨fun _ _ _ => 0, fun y => ?_⟩
    exact (y (Classical.arbitrary I)).elim

/-- A tensor represents zero precisely when every coefficient vanishes. -/
theorem ofRaw_eq_zero_iff (X : Raw.{v} I K) : ofRaw X = 0 ↔ X.coeff = 0 := by
  change ofRaw X = ofRaw (Raw.zero I K) ↔ _
  rw [ofRaw_eq_iff]
  constructor
  · rintro ⟨⟨M, hM⟩, _⟩
    funext x
    simpa [Raw.zero] using hM x
  · intro h
    constructor
    · refine ⟨fun _ _ _ => 0, fun x => ?_⟩
      simp [Raw.zero, h]
    · refine ⟨fun _ _ _ => 0, fun y => ?_⟩
      simp [Raw.zero, h]

instance [Nonempty I] [Nontrivial K] : Nontrivial (TensorClass.{v} I K) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h' := (ofRaw_eq_zero_iff (Raw.one.{v} I K)).mp h
  exact one_ne_zero (congrFun h' (fun _ => PUnit.unit))

instance [Nonempty I] [NoZeroDivisors K] : NoZeroDivisors (TensorClass.{v} I K) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} := by
    induction a using Quotient.inductionOn with | h X =>
    induction b using Quotient.inductionOn with | h Y =>
    change ofRaw (X.mul Y) = 0 → ofRaw X = 0 ∨ ofRaw Y = 0
    simp only [ofRaw_eq_zero_iff]
    intro h
    by_cases hX : X.coeff = 0
    · exact Or.inl hX
    · apply Or.inr
      obtain ⟨x, hx⟩ : ∃ x, X.coeff x ≠ 0 := by
        by_contra! h0
        exact hX (funext h0)
      funext y
      exact (mul_eq_zero.mp (congrFun h (fun i => (x i, y i)))).resolve_left hx

end Semiring

/-- A nonzero class dominates the unit, by contracting onto a nonzero coefficient. -/
theorem one_le_of_ne_zero [Nonempty I] [Field K] {X : TensorClass.{v} I K}
    (h : X ≠ 0) : 1 ≤ X := by
  induction X using Quotient.inductionOn with
  | h x =>
    exact x.one_restricts_of_nonzero (fun h0 => h ((ofRaw_eq_zero_iff x).mpr h0))

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PriceOrdinary.lean
section

/-! # Spectral price of an ordinary sum

For a normalized spectral point on the occupied sites, restriction
monotonicity and direct-sum additivity bound the value of the sum by the
sum of the values. Taking logarithms selects one nonzero summand.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal

/-- Taking the logarithm of a sum bound selects a positive summand. The scale
is allowed to vanish so that this includes a collapsed placement. -/
private theorem exists_logb_summand {L : Type*} [Fintype L] {v : ℝ≥0} (f : L → ℝ≥0)
    (hv : 0 < v) (hs : v ≤ ∑ j, f j) {c : ℝ} (hc : 0 ≤ c) :
    ∃ j, 0 < f j ∧ c * Real.logb 2 v ≤ c * Real.logb 2 (f j) + c * Real.logb 2 (Fintype.card L) := by
  classical
  cases isEmpty_or_nonempty L with
  | inl h => simp at hs; exact False.elim (hv.ne' hs)
  | inr h =>
    obtain ⟨j, hj⟩ := Finite.exists_max f
    have hsum : v ≤ (Fintype.card L : ℝ≥0) * f j := calc
      _ ≤ ∑ l, f l := hs
      _ ≤ ∑ _l : L, f j := Finset.sum_le_sum fun l _ => hj l
      _ = _ := by simp
    have hp : 0 < (f j : ℝ) := by exact_mod_cast pos_of_mul_pos_right (hv.trans_le hsum) (by positivity)
    have hn : 0 < (Fintype.card L : ℝ) := by exact_mod_cast (Fintype.card_pos (α := L))
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast hv : 0 < (v : ℝ)) (show (v : ℝ) ≤ (Fintype.card L : ℝ) * f j by exact_mod_cast hsum)
    rw [Real.logb_mul hn.ne' hp.ne'] at hlog
    exact ⟨j, by exact_mod_cast hp, by linarith [mul_le_mul_of_nonneg_left hlog hc]⟩

namespace SiteTensor

/-- The local map at each site adds its two direct-sum blocks. Applying all
these maps to a tensor direct sum gives ordinary addition in the fixed format. -/
theorem ordinary_add_restricts {I K : Type*} [Fintype I] [CommSemiring K]
    {A : I → Type*} [∀ i, Fintype (A i)] (T U : (∀ i, A i) → K) :
    Crossing.IsRestriction (T + U) (sumCoeff T U) := by
  classical
  let fold (i : I) (a : A i) (s : A i ⊕ A i) : K := if Sum.elim id id s = a then 1 else 0
  refine ⟨fold, fun x => ?_⟩
  simp only [sumCoeff, add_mul, Finset.sum_add_distrib, Pi.add_apply]
  rw [sum_pushCoeff_mul, sum_pushCoeff_mul]
  have elim (V : (∀ i, A i) → K) :
      (∑ a, V a * ∏ i, (if a i = x i then (1 : K) else 0)) = V x := by
    simp_rw [Fintype.prod_boole]
    simp [← funext_iff, mul_ite]
  exact congrArg₂ (· + ·) (elim T).symm (elim U).symm

universe v
noncomputable section

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable {A : I → Type v} [∀ i, Fintype (A i)]

/-- The restriction class of a coefficient tensor in its given finite format. -/
def ofCoeffs (T : (∀ i, A i) → K) : TensorClass.{v} I K :=
  ofRaw ⟨A, inferInstance, T⟩

@[simp] theorem ofCoeffs_zero : ofCoeffs (0 : (∀ i, A i) → K) = 0 := by
  apply ofRaw_eq_iff.mpr
  constructor <;> exact ⟨fun _ _ _ => 0, fun _ => by simp [Raw.zero]⟩

/-- Local block addition also gives a restriction from a finite direct sum. -/
theorem ordinary_sum_le {J : Type*} [Fintype J] (T : J → (∀ i, A i) → K) :
    ofCoeffs (∑ j, T j) ≤ ∑ j, ofCoeffs (T j) := by
  classical
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (ofRaw_le_iff.mpr (ordinary_add_restricts _ _)).trans (add_mono le_rfl ih)

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- Evaluation by an actual normalized spectral point in fixed tensor spaces. -/
def coeffValue (T : (∀ i, A i) → K) : ℝ≥0 := φ.val (ofCoeffs T)

@[simp] theorem coeffValue_zero : coeffValue φ (0 : (∀ i, A i) → K) = 0 := by
  simp [coeffValue, φ.2.1]

theorem coeffValue_one_le {T : (∀ i, A i) → K} (h : T ≠ 0) : 1 ≤ coeffValue φ T := by
  have hle : (1 : TensorClass.{v} I K) ≤ ofCoeffs T :=
    ofRaw_le_iff.mpr (Crossing.unit_restricts_of_nonzero h)
  simpa [coeffValue, φ.2.2.1] using φ.2.2.2.2.2 _ _ hle

theorem ordinary_sum_value_le {J : Type*} [Fintype J] (T : J → (∀ i, A i) → K) :
    coeffValue φ (∑ j, T j) ≤ ∑ j, coeffValue φ (T j) := by
  have h := φ.2.2.2.2.2 _ _ (ordinary_sum_le T)
  change coeffValue φ (∑ j, T j) ≤ normalizedSpectrum.toRingHom φ (∑ j, ofCoeffs (T j)) at h
  rw [map_sum] at h
  exact h

/-- Equation `price-ordinary` for a nonnegative multiple of the log of a point
normalized on the occupied site set. Among the nonzero summands, one attains
the stated bound. This also covers zero summands and a collapsed price. -/
theorem ordinary_sum_logb_le {J : Type*} [Fintype J] (T : J → (∀ i, A i) → K)
    (hT : ∑ j, T j ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    ∃ j, T j ≠ 0 ∧ c * Real.logb 2 (coeffValue φ (∑ k, T k)) ≤
      c * Real.logb 2 (coeffValue φ (T j)) + c * Real.logb 2 (Fintype.card J) := by
  obtain ⟨j, hj, h⟩ := exists_logb_summand _ (zero_lt_one.trans_le (coeffValue_one_le φ hT))
    (ordinary_sum_value_le φ T) hc
  exact ⟨j, fun h0 => by simp [h0] at hj, h⟩

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/RestrictionClosure.lean
section

/-! # Zariski closure under local linear maps -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- A local linear map of the target preserves membership in the Zariski
closure of restrictions of the source. Its coordinates are linear polynomials
in the intermediate tensor's coefficients. -/
theorem mem_restrictionClosure_of_isRestriction {K I : Type*} [Field K] [Fintype I]
    {A B C : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {X : (∀ i, A i) → K} {Y : (∀ i, B i) → K} {Z : (∀ i, C i) → K}
    (hZY : Crossing.IsRestriction Z Y)
    (hYX : Y ∈ affineZariskiClosure {T | Crossing.IsRestriction T X}) :
    Z ∈ affineZariskiClosure {T | Crossing.IsRestriction T X} := by
  classical
  obtain ⟨M, hM⟩ := hZY
  let p (c : ∀ i, C i) := ∑ b : (∀ i, B i),
    MvPolynomial.X b * MvPolynomial.C (∏ i, M i (c i) (b i))
  have heval (T : (∀ i, B i) → K) (c : ∀ i, C i) :
      MvPolynomial.eval T (p c) = ∑ b, T b * ∏ i, M i (c i) (b i) := by simp [p]
  have hm : Set.MapsTo (fun T c ↦ MvPolynomial.eval T (p c))
      {T | Crossing.IsRestriction T X} {T | Crossing.IsRestriction T X} := by
    intro T hT
    exact SiteTensor.restrict_trans ⟨M, heval T⟩ hT
  have hz : Z = (fun c ↦ MvPolynomial.eval Y (p c)) :=
    funext fun c ↦ (hM c).trans (heval Y c).symm
  exact hz ▸ mapsTo_affineZariskiClosure_of_polynomial p hm hYX

end SpectralBooks
end LinearAlgebra
end OAI

end
