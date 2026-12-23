module

public import OctonionRank.RankTwenty.Cyclic
public import OctonionRank.LowerBound.PlaneRestriction

@[expose] public section

/-! Support, disjointness and the two-space bound. Supports retain labels,
including multiplicity when first factors have the same direction. -/

namespace OctonionRank.RankTwenty
open Module LinearMap

noncomputable section
variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]

def supp (a : ι → Dual F V) (v : V) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => a i v ≠ 0

def used (a : ι → Dual F V) (W : Submodule F V) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => ∃ v ∈ W, a i v ≠ 0

section General
variable {a : ι → Dual F V} {x : V} {W U : Submodule F V} {s : Finset ι} {i : ι}

@[simp] theorem mem_supp : i ∈ supp a x ↔ a i x ≠ 0 := by
  classical
  simp [supp]

theorem notMem_supp : i ∉ supp a x ↔ a i x = 0 := by simp

@[simp] theorem mem_used : i ∈ used a W ↔ ∃ v ∈ W, a i v ≠ 0 := by
  classical
  simp [used]

theorem notMem_used : i ∉ used a W ↔ ∀ v ∈ W, a i v = 0 := by simp

theorem supp_subset (hx : x ∈ W) : supp a x ⊆ used a W :=
  fun _ hi => mem_used.mpr ⟨_,hx,mem_supp.mp hi⟩

theorem used_mono (h : U ≤ W) : used a U ⊆ used a W := by
  intro i hi
  obtain ⟨x,hx,hax⟩ := mem_used.mp hi
  exact mem_used.mpr ⟨_,h hx,hax⟩

theorem used_le : used a W ⊆ s ↔ ∀ i, i ∉ s → ∀ x ∈ W, a i x = 0 := by
  constructor
  · intro h i hi
    exact notMem_used.mp (fun hm => hi (h hm))
  · intro h i hi
    by_contra hns
    exact notMem_used.mpr (h i hns) hi

theorem supp_le : supp a x ⊆ s ↔ ∀ i, i ∉ s → a i x = 0 := by
  constructor
  · intro h i hi
    exact notMem_supp.mp (fun hm => hi (h hm))
  · intro h i hi
    by_contra hns
    exact mem_supp.mp hi (h i hns)

omit [Fintype ι] in
theorem mem_evaluate_ker : x ∈ (evaluate a s).ker ↔ ∀ i ∈ s, a i x = 0 :=
  evaluate_zero

theorem supp_disjoint : Disjoint (supp a x) s ↔ x ∈ (evaluate a s).ker := by
  rw [Finset.disjoint_left,mem_evaluate_ker]
  constructor
  · intro h i hi
    exact notMem_supp.mp fun hn => h hn hi
  · intro h i hi hs
    exact mem_supp.mp hi (h i hs)

theorem used_disjoint : Disjoint (used a W) s ↔ W ≤ (evaluate a s).ker := by
  rw [Finset.disjoint_left]
  constructor
  · intro h x hx
    apply mem_evaluate_ker.mpr
    intro i hi
    exact notMem_used.mp (fun hn => h hn hi) x hx
  · intro h i hi hs
    obtain ⟨x,hx,hax⟩ := mem_used.mp hi
    exact hax (mem_evaluate_ker.mp (h hx) i hs)

theorem generic_input [Infinite F] (a : ι → Dual F V) (W : Submodule F V) :
    ∃ x ∈ W, supp a x = used a W := by
  have ht (i : ι) (hi : i ∈ used a W) : ∃ v : W, (a i).domRestrict W v ≠ 0 := by
    obtain ⟨v,hv,hav⟩ := mem_used.mp hi
    exact ⟨⟨v,hv⟩,hav⟩
  obtain ⟨v,hv⟩ := avoid_forms (fun i => (a i).domRestrict W) _ ht
  exact ⟨v, v.property, Finset.Subset.antisymm (supp_subset v.property)
    (fun i hi => mem_supp.mpr (hv i hi))⟩

@[simp] theorem supp_zero (a : ι → Dual F V) : supp a 0 = ∅ := by
  ext
  simp

theorem used_ker_bound (a : ι → Dual F V) (s : Finset ι) :
    (used a (evaluate a s).ker).card + s.card ≤ Fintype.card ι := by
  classical
  have hd : Disjoint (used a (evaluate a s).ker) s := used_disjoint.mpr le_rfl
  rw [← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_univ

theorem supp_ker_bound (hx : x ∈ (evaluate a s).ker) :
    (supp a x).card + s.card ≤ Fintype.card ι := by
  exact (Nat.add_le_add_right (Finset.card_le_card (supp_subset hx)) _).trans (used_ker_bound a s)

end General

variable {a b c : ι → Form F} {x y z : Vec 8 F} {W : Space F} {s : Finset ι}

@[simp] theorem supp_pull (a : ι → Form F) (e : Vec 8 F ≃ₗ[F] Vec 8 F) (v : Vec 8 F) :
    supp (pull a e) v = supp a (e v) := by
  ext
  simp

theorem Law.restrict (h : Law a b c) (hs : used a W ⊆ s) :
    OnSpace W s a b (pull c trEquiv) :=
  h.onSpace.restrict le_top (Finset.subset_univ _) (fun i _ hi => used_le.mp hs i hi)

theorem Law.active (h : Law a b c) (W : Space F) :
    OnSpace W (used a W) a b (pull c trEquiv) := h.restrict (Finset.Subset.refl _)

theorem Law.weight_two [Infinite F] (h : Law a b c) (hd : 2 ≤ finrank F W) :
    8 ≤ (used a W).card := by
  refine le_trans ?_ (h.active W).rank_le
  exact zorn_two_restriction_lower (restrictionMatrix W rfl) (by rwa [restrictionMatrix_range])

theorem Law.weight_three [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0)
    (hW : Singular W) (hd : finrank F W = 3) : 11 ≤ (used a W).card :=
  (h.active W).eleven h2 hW hd

theorem Law.weight_four [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0)
    (hW : Singular W) (hd : finrank F W = 4) : 13 ≤ (used a W).card :=
  (h.active W).thirteen h2 hW hd

theorem Law.disjoint (h : Law a b c) (hd : Disjoint (supp a x) (supp b y)) :
    zorn x y = 0 := by
  apply (cyc_zero_iff _ _).mp
  intro z
  rw [h x y z]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : a i x = 0
  · rw [hi, zero_mul, zero_mul]
  have hj : b i y = 0 :=
    notMem_supp.mp (fun hm => Finset.disjoint_left.mp hd (mem_supp.mpr hi) hm)
  rw [hj, mul_zero, zero_mul]

theorem Law.kerB (h : Law a b c) (hy : y ∈ (evaluate b (supp a x)).ker) : zorn x y = 0 :=
  h.disjoint (supp_disjoint.mpr hy).symm

theorem Law.kerC (h : Law a b c) (hz : z ∈ (evaluate c (supp a x)).ker) : zorn z x = 0 :=
  h.rot.rot.disjoint (supp_disjoint.mpr hz)

theorem Law.singularB (h : Law a b c) (hx : x ≠ 0) :
    Singular (evaluate b (supp a x)).ker :=
  fun _ hy => zornNorm_eq_zero_of_mul_eq_zero_right hx (h.kerB hy)

theorem Law.singularC (h : Law a b c) (hx : x ≠ 0) :
    Singular (evaluate c (supp a x)).ker :=
  fun _ hz => zero_product_left hx (h.kerC hz)

end
end OctonionRank.RankTwenty
