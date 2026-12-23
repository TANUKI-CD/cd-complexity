module

public import OctonionRank.RankTwenty.SixRelations

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {l : Fin 3 → Labels} {r t : Fin 3 → Vec 8 F}


structure DualRows (Z : Space F) (r : Fin 3 → Vec 8 F) (y : Vec 8 F) (d : Fin 3 → Z) :
    Prop where
  unit : ∀ i j, cyc (r i) y (d j) = if i = j then 1 else 0
  total : ∀ v ∈ Z, (∀ i, cyc (r i) y v = 0) → v = 0

variable {d : Fin 3 → Z}

theorem DualRows.off (f : DualRows Z r y d) {m n : Fin 3} (hmn : m ≠ n) :
    cyc (r m) y (d n) = 0 := by simp [f.unit,hmn]

theorem DualRows.expand (f : DualRows Z r y d) (hv : v ∈ Z) :
    v = ∑ i, cyc (r i) y v • (d i : Vec 8 F) := by
  apply sub_eq_zero.mp
  apply f.total _ (Z.sub_mem hv (Z.sum_mem fun _ _ => Z.smul_mem _ (d _).property))
  intro i
  rw [← cycForm_apply,map_sub,map_sum]
  simp [map_smul,cycForm_apply,f.unit]

theorem DualRows.value_ne (f : DualRows Z r y d) (hi : i ∈ used c Z) :
    ∃ j, c i (d j) ≠ 0 := by
  obtain ⟨v,hv,hn⟩ := mem_used.mp hi
  by_contra! he
  apply hn
  rw [f.expand hv,map_sum]
  simp [he]

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


omit [Infinite F] h in
theorem regular_zero (hz : z ∉ Z) (hv : v ∈ Z) (he : v ∈ Submodule.span F {z}) : v = 0 := by
  by_contra hn
  exact hz (span_nonzero_mem (Submodule.mem_span_singleton.mp he).choose_spec.symm hn hv)

variable (hz : z ∉ Z) (e : BThree a b W z s l r) (hy : zornPolar x y = 1)
include hz e hy


omit [Infinite F] in
theorem regular_total (hv : v ∈ Z) (he : ∀ k, cyc (r k) y v = 0) : v = 0 := by
  apply regular_zero hz hv
  rw [← h.flag.lineC,mem_P_iff]
  exact e.basis.contains fun k => (h.flag.q_zero hy (h.right hv) (e.basis.mem k)).mp (he k)

theorem dual_rows : ∃ d, DualRows Z r y d := by
  let t : Z →ₗ[F] Vec 3 F := LinearMap.pi fun k => (cycForm (r k) y).domRestrict Z
  have hi : Function.Injective t := by
    rw [← ker_eq_bot,ker_eq_bot']
    intro v hv
    exact Subtype.ext (h.regular_total hz e hy v.property fun k => congrFun hv k)
  have hs := (injective_iff_surjective_of_finrank_eq_finrank (f := t)
    (by rw [h.pair.dimZ,finrank_fintype_fun_eq_card,Fintype.card_fin])).mp hi
  choose d hd using fun k => hs (Pi.single k 1)
  refine ⟨d,?_,fun _ => h.regular_total hz e hy⟩
  intro i j
  change t (d j) i = _
  rw [hd,Pi.single_apply]

omit hz in
theorem row_kernel {m : Fin 3 → Z} (hm : rowProducts a c Z s r m = 0)
    {j k : Fin 3} (hjk : j ≠ k) : cyc (r j) y (m k) = 0 := by
  have hh : (m k : Vec 8 F) ∈ (evaluate c (group a W (l k))).ker := by
    apply mem_evaluate_ker.mpr
    intro i hi
    let n : s := ⟨i,h.active.le (group_sub _ _ _ hi)⟩
    have he := e.basis.on_group (c := c) m n hi
    rw [hm,Pi.zero_apply,eq_comm] at he
    exact (mul_eq_zero.mp he).resolve_left
      (mem_supp.mp (group_subset_supp (e.basis.mem k) (mem_supp.mpr (e.basis.on k)) hi))
  exact (h.flag.q_zero hy (h.right (m k).property) (e.basis.mem j)).mpr
    (h.off_B (e.supported k) (m k).property hh ⟨e.basis.mem j,e.basis.off hjk.symm⟩)

theorem products_eq :
    (pairingDiag Z r y).ker.map (rowProducts a c Z s r) = relations b s := by
  apply Submodule.eq_of_le_of_finrank_le (h.products_le e.basis hy)
  have hbot : (pairingDiag Z r y).ker ⊓ (rowProducts a c Z s r).ker = ⊥ := by
    apply bot_unique
    intro m hm
    apply (Submodule.mem_bot F).mpr
    funext k
    apply Subtype.ext
    apply h.regular_total hz e hy (m k).property
    intro j
    by_cases hh : j = k
    · subst j
      exact mem_pairingDiag.mp hm.1 k
    exact h.row_kernel e hy (mem_ker.mp hm.2) hh
  have hh := dim_map_inf (rowProducts a c Z s r) (pairingDiag Z r y).ker
  rw [hbot,finrank_bot,add_zero] at hh
  rw [h.rel_dim,hh]
  exact pairingDiag_lower h.pair.dimZ

/-- A diagonal contraction in the scalar relation space is zero. -/
theorem zero_diagonal (m : Fin 3 → Z) (hm : rowProducts a c Z s r m ∈ relations b s)
    (ho : ∀ j k, j ≠ k → cyc (r j) y (m k) = 0) : rowProducts a c Z s r m = 0 := by
  obtain ⟨u,hu,he⟩ := (h.products_eq hz e hy).ge hm
  have hmu : rowProducts a c Z s r (m-u) = 0 := by rw [map_sub,he,sub_self]
  have hu' : u = 0 := by
    funext k
    apply Subtype.ext
    apply h.regular_total hz e hy (u k).property
    intro j
    by_cases hj : j = k
    · subst j
      exact mem_pairingDiag.mp hu k
    have h₀ := h.row_kernel e hy hmu hj
    rw [Pi.sub_apply,Submodule.coe_sub,← cycForm_apply,map_sub,cycForm_apply,
      ho _ _ hj,zero_sub,neg_eq_zero] at h₀
    exact h₀
  rw [← he,hu',map_zero]


theorem diagonal_equal (f : DualRows Z r y d) (hi : i ∈ s) (k j : Fin 3) :
    a i (r k) * c i (d k) = a i (r j) * c i (d j) := by
  let M (k : Fin 3) : Fin 3 → Z := Pi.single k (d k)
  have hl (k : Fin 3) (n : s) :
      rowProducts a c Z s r (M k) n = a n (r k) * c n (d k) := by
    rw [rowProducts_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp [M]
    intro j _ hj
    simp [M,hj]
  have hm : rowProducts a c Z s r (M k - M j) ∈ relations b s := by
    apply mem_relations.mpr
    intro u
    simp only [map_sub,Pi.sub_apply,hl,mul_sub,Finset.sum_sub_distrib]
    rw [h.product_sum (e.basis.mem k),h.product_sum (e.basis.mem j),
      pair_scalar h.flag.first (h.flag.left (e.basis.mem k)) (h.right (d k).property) hy,
      pair_scalar h.flag.first (h.flag.left (e.basis.mem j)) (h.right (d j).property) hy,
      f.unit,f.unit]
    simp
  have ho (t n : Fin 3) (htn : t ≠ n) (p : Fin 3) : cyc (r t) y (M p n) = 0 := by
    by_cases hnp : n = p
    · subst p
      simpa [M] using f.off htn
    simp [M,hnp]
  have hh := h.zero_diagonal hz e hy (M k - M j) hm (by
    intro t n htn
    rw [Pi.sub_apply,Submodule.coe_sub,← cycForm_apply,map_sub,cycForm_apply,cycForm_apply,
      ho _ _ htn,ho _ _ htn,sub_zero])
  have he := congrFun hh ⟨i,hi⟩
  rw [map_sub,Pi.sub_apply,hl,hl,Pi.zero_apply,sub_eq_zero] at he
  exact he


end SixCut

end
end OctonionRank.RankTwenty
