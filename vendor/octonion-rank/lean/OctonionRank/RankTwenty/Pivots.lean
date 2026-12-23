module

public import OctonionRank.RankTwenty.KoszulLaw

@[expose] public section

/-! Pivot coordinates and the rank of a match. Choosing a dual basis on
the multiplier space leaves at most one pivot for each of its members.
The resulting rank bound is valid for repeated directions. -/
namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] {k : ℕ}

theorem extract_coordinates [FiniteDimensional F V] [Fintype ι]
    (a : ι → Dual F V) (h : Function.Injective (evaluate a Finset.univ)) :
    ∃ s : Finset ι, s.card = finrank F V ∧ Function.Bijective (evaluate a s) := by
  classical
  let B := Finset.univ.powerset.filter (fun s : Finset ι => Function.Injective (evaluate a s))
  have hb : B.Nonempty := ⟨Finset.univ,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),h⟩⟩
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image B Finset.card hb
  have hi := (Finset.mem_filter.mp hs).2
  have hu : Function.Surjective (evaluate a s) := by
    apply singleton_surjective
    intro i his
    have hn : ¬ Function.Injective (evaluate a (s.erase i)) := by
      intro he
      have hl := hmin _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),he⟩)
      have := Finset.card_pos.mpr (show s.Nonempty from ⟨i,his⟩)
      rw [Finset.card_erase_of_mem his] at hl
      omega
    rw [← ker_eq_bot,ker_eq_bot'] at hn
    push Not at hn
    obtain ⟨v,hv,hv'⟩ := hn
    have he (j : ι) (hj : j ∈ s) (hji : j ≠ i) : a j v = 0 :=
      evaluate_zero.mp hv _ (Finset.mem_erase.mpr ⟨hji,hj⟩)
    refine ⟨v,fun hzero => hv' (hi ?_),he⟩
    rw [map_zero,evaluate_zero]
    intro j hj
    by_cases hji : j = i
    · rwa [hji]
    exact he j hj hji
  have hh := (LinearEquiv.ofBijective (evaluate a s) ⟨hi,hu⟩).finrank_eq
  rw [finrank_fintype_fun_eq_card,Fintype.card_coe] at hh
  exact ⟨s,hh.symm,hi,hu⟩

theorem pivots [Fintype ι] (U : Submodule F (ι → F)) (hk : k ≤ finrank F U) :
    ∃ (p : Fin k → ι) (d : Fin k → ι → F), (∀ j, d j ∈ U) ∧
      ∀ j r, d j (p r) = if r = j then 1 else 0 := by
  classical
  obtain ⟨T,ht,hd⟩ := choose_space U hk
  let a : ι → Dual F T := fun i => (LinearMap.proj i).domRestrict T
  have hi : Function.Injective (evaluate a Finset.univ) := by
    intro x y h
    apply Subtype.ext
    funext i
    exact congrFun h ⟨i,Finset.mem_univ _⟩
  obtain ⟨s,hs,_,hu⟩ := extract_coordinates a hi
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans (hs.trans hd))).symm
  have hj (j : Fin k) := hu (Pi.single (e j) 1)
  choose d hv using hj
  refine ⟨fun i => e i,fun i => d i,fun i => ht (d i).property,?_⟩
  intro j r
  change evaluate a s (d j) (e r) = _
  rw [hv]
  simp [Pi.single_apply]

def coords (p : Fin k → ι) : (ι → F) →ₗ[F] Vec k F :=
  LinearMap.pi fun j => LinearMap.proj (p j)

theorem coords_apply (p : Fin k → ι) (v : ι → F) (j : Fin k) :
    coords p v j = v (p j) := rfl

theorem coords_onto {p : Fin k → ι} {U : Submodule F (ι → F)}
    (h : ∀ i, ∃ v ∈ U, ∀ j, v (p j) = if j = i then 1 else 0) :
    U.map (coords p) = ⊤ := by
  choose v hv he using h
  apply top_unique
  intro w _
  refine ⟨∑ i, w i • v i, U.sum_mem fun i _ => U.smul_mem _ (hv i),?_⟩
  funext j
  simp [coords_apply,Finset.sum_apply,he,mul_ite]

theorem coords_dim [Fintype ι] {p : Fin k → ι} {U : Submodule F (ι → F)}
    (h : ∀ i, ∃ v ∈ U, ∀ j, v (p j) = if j = i then 1 else 0) :
    k + finrank F ↥(U ⊓ (coords p).ker) = finrank F U := by
  have he := dim_map_inf (coords p) U
  rw [coords_onto h,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  exact he

theorem coords_inj [Fintype ι] {p : Fin k → ι} {U : Submodule F (ι → F)}
    (h : ∀ i, ∃ v ∈ U, ∀ j, v (p j) = if j = i then 1 else 0)
    (hd : finrank F U = k) :
    Set.InjOn (coords (F := F) p) ↑U := by
  have h₀ := coords_dim h
  have hz : U ⊓ (coords p).ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  intro x hx y hy he
  apply sub_eq_zero.mp
  have hm : x-y ∈ U ⊓ (coords p).ker :=
    ⟨U.sub_mem hx hy,mem_ker.mpr (by rw [map_sub,he,sub_self])⟩
  rwa [hz,Submodule.mem_bot] at hm

structure PivotFamily (a : ι → Dual F V) (U : Submodule F (ι → F)) (k : ℕ) where
  p : Fin k → ι
  d : Fin k → ι → F
  mem : ∀ j, d j ∈ matching a U
  at_p : ∀ j r, d j (p r) = if r = j then 1 else 0
  active : ∀ i, ∃ v, a i v ≠ 0

theorem get_pivots [Fintype ι] {a : ι → Dual F V} {U : Submodule F (ι → F)}
    (hk : k ≤ finrank F (matching a U)) (ha : ∀ i, ∃ v, a i v ≠ 0) :
    Nonempty (PivotFamily a U k) := by
  obtain ⟨p,d,hd,hp⟩ := pivots _ hk
  exact ⟨⟨p,d,hd,hp,ha⟩⟩

namespace PivotFamily
variable {a : ι → Dual F V} {U : Submodule F (ι → F)} (D : PivotFamily a U k)

theorem scale_p (j : Fin k) (v : V) : coords D.p (scaleRows a (D.d j) v) =
    Pi.single j (a (D.p j) v) := by
  funext r
  rw [coords_apply,scaleRows_apply,D.at_p]
  by_cases h : r = j
  · simp [h]
  simp [h,Pi.single_eq_of_ne]

theorem at_one (j : Fin k) : ∃ w, a (D.p j) w = 1 := by
  obtain ⟨v,hv⟩ := D.active (D.p j)
  exact ⟨(a (D.p j) v)⁻¹ • v,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]⟩

theorem onto (j : Fin k) : ∃ v ∈ U, ∀ r, v (D.p r) = if r = j then 1 else 0 := by
  obtain ⟨v,hv⟩ := D.at_one j
  refine ⟨_,mem_matching.mp (D.mem j) v,fun r => ?_⟩
  rw [scaleRows_apply,D.at_p]
  by_cases h : r = j
  · simp [h,hv]
  simp [h]

theorem range_bound [Fintype ι] (j : Fin k) :
    finrank F (scaleRows a (D.d j)).range + k ≤ finrank F U + 1 := by
  let A := (scaleRows a (D.d j)).range
  have ha : A ≤ U := matching_iff.mp (D.mem j)
  have he : A.map (coords D.p) ≤ Submodule.span F {Pi.single j 1} := by
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    rw [D.scale_p]
    exact Submodule.mem_span_singleton.mpr ⟨a (D.p j) u,by funext i; by_cases hi : i = j <;> simp [hi]⟩
  have hi := Submodule.finrank_mono he
  rw [finrank_span_singleton (by simp)] at hi
  have hs := Submodule.finrank_mono (inf_le_inf ha (le_refl (coords D.p).ker))
  have hu := coords_dim D.onto
  have hl := dim_map_inf (coords D.p) A
  change finrank F A + k ≤ _
  omega

theorem supported [Fintype ι] (hd : finrank F U = k) (j : Fin k)
    {i : ι} (hi : D.d j i ≠ 0) (v : V) (hv : a (D.p j) v = 0) : a i v = 0 := by
  have he : coords D.p (scaleRows a (D.d j) v) = coords D.p 0 := by
    rw [D.scale_p,hv, map_zero,Pi.single_zero]
  have hz := coords_inj D.onto hd (mem_matching.mp (D.mem j) v) U.zero_mem he
  exact (mul_eq_zero.mp (congrFun hz i)).resolve_left hi

end PivotFamily
end
end OctonionRank.RankTwenty
