module

public import OctonionRank.RankTwenty.NoThirteen

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


theorem Point.conj (h : Point x) : Point (conjEquiv x) :=
  ⟨conjEquiv.map_ne_zero_iff.mpr h.1,(zornNorm_conjugate _).trans h.2⟩

@[simp] theorem conj_twice (x : Vec 8 F) : conjEquiv (conjEquiv x) = x :=
  zornConjugate_involutive x

theorem conj_product (x y : Vec 8 F) :
    zorn (conjEquiv x) (conjEquiv y) = conjEquiv (zorn y x) :=
  (zorn_conjugate_product _ _).symm

theorem conj_mem_prev : conjEquiv y ∈ prevKernel (conjEquiv x) ↔ y ∈ nextKernel x := by
  rw [mem_prev,conj_product,conjEquiv.map_eq_zero_iff,mem_next]

theorem conj_mem_next : conjEquiv y ∈ nextKernel (conjEquiv x) ↔ y ∈ prevKernel x := by
  rw [mem_next,conj_product,conjEquiv.map_eq_zero_iff,mem_prev]

theorem conj_used (a : Factors F) (x : Vec 8 F) :
    used (pull a conjEquiv) (prevKernel (conjEquiv x)) = used a (nextKernel x) := by
  ext i
  rw [mem_used,mem_used]
  constructor
  · rintro ⟨v,hv,hb⟩
    exact ⟨conjEquiv v,conj_mem_prev.mp (by rwa [conj_twice]),hb⟩
  · rintro ⟨u,hu,ha⟩
    exact ⟨conjEquiv u,conj_mem_prev.mpr hu,by rwa [pull_apply,conj_twice]⟩

theorem add_line_eq (hle : W ≤ P) (hd : finrank F W + 1 = finrank F P) (hp : u ∈ P)
    (hn : u ∉ W) : W ⊔ Submodule.span F {u} = P :=
  Submodule.eq_of_le_of_finrank_le (sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hp))
    (by rw [span_grow hn,hd])

/-- A singular three-space has just two maximal extensions.
Their sum is its polar perpendicular. -/
theorem two_extensions (hd : finrank F W = 3)
    (hy : Singular Y) (hz : Singular Z) (hy' : finrank F Y = 4) (hz' : finrank F Z = 4)
    (hwy : W ≤ Y) (hwz : W ≤ Z) (hne : Y ≠ Z)
    (hp : Singular P) (hp' : finrank F P = 4) (hwp : W ≤ P) : P = Y ∨ P = Z := by
  have hly : Y ≤ perp W := hy.le_perp.trans (perp_anti hwy)
  have hlz : Z ≤ perp W := hz.le_perp.trans (perp_anti hwz)
  have hlt : Y < Y ⊔ Z := lt_of_le_of_ne le_sup_left (fun he =>
    hne (Submodule.eq_of_le_of_finrank_le (le_sup_right.trans he.ge) (by rw [hy',hz'])).symm)
  have hh := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hy'] at hh
  have he := Submodule.eq_of_le_of_finrank_le (sup_le hly hlz) (by rw [perp_dim,hd]; omega)
  obtain ⟨v,hv,hn⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hwp
    (by intro he; rw [he,hp'] at hd; omega))
  have hv' : v ∈ Y ⊔ Z := he.ge ((hp.le_perp.trans (perp_anti hwp)) hv)
  have hV := add_line_eq hwp (by rw [hd,hp']) hv hn
  have eq (T : Space F) (hle : W ≤ T) (hT : finrank F T = 4) (h : v ∈ T) : P = T :=
    hV.symm.trans (add_line_eq hle (by rw [hd,hT]) h hn)
  obtain ⟨u,hu,t,ht,huv⟩ := Submodule.mem_sup.mp hv'
  by_cases hm : u ∈ W
  · exact Or.inr (eq Z hwz hz' (huv ▸ Z.add_mem (hwz hm) ht))
  have hi := add_line_eq hwy (by rw [hd,hy']) hu hm
  have ho : zornPolar u t = 0 := by
    have hv₀ := hp _ hv
    rwa [← huv,zornNorm_add,hy u hu,hz t ht,zero_add,zero_add] at hv₀
  have htY : t ∈ Y := by
    rw [← hy.perp_eq hy',mem_perp]
    intro w hw'
    rw [← hi] at hw'
    obtain ⟨s,hs,l,hl,rfl⟩ := Submodule.mem_sup.mp hw'
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hl
    rw [zornPolar_add_left,zornPolar_smul_left,ho,mul_zero,add_zero]
    exact hz.ortho (hwz hs) ht
  exact Or.inl (eq Y hwy hy' (huv ▸ Y.add_mem hu htY))

theorem four_types (hp : Singular P) (hd : finrank F P = 4) :
    (∃ x, Point x ∧ P = prevKernel x) ∨ (∃ z, Point z ∧ P = nextKernel z) := by
  obtain ⟨W,hw,h₃⟩ := choose_space (d := 3) P (by omega)
  obtain ⟨e⟩ := frame_exists W (hp.restrict hw) h₃
  have hn : prevKernel e.X ≠ nextKernel e.Z := by
    intro he
    have ht : e.Z ∈ commonP (prevKernel e.X) := mem_P_iff.mpr he.le
    rw [commonP_prev e.X_point,Submodule.mem_bot] at ht
    exact e.Z_ne ht
  exact (two_extensions h₃ (prev_singular e.X_ne)
    (next_singular e.Z_ne) (prev_dim e.X_point) (next_dim e.Z_point) e.X_common e.Z_common
    hn hp hd hw).imp (fun h => ⟨_,e.X_point,h⟩) (fun h => ⟨_,e.Z_point,h⟩)

variable [Infinite F]

theorem Law.next_fourteen (h : Law a b c) (h2 : (2 : F) ≠ 0) (hx : Point x) :
    14 ≤ (used a (nextKernel x)).card := by
  rw [← conj_used]
  exact h.rev.prev_fourteen h2 hx.conj

theorem Law.four_fourteen (h : Law a b c) (h2 : (2 : F) ≠ 0) :
    Capacity a 4 14 := by
  intro P hp hd
  rcases four_types hp hd with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
  · exact h.prev_fourteen h2 hx
  · exact h.next_fourteen h2 hx

theorem Law.six_ranks (h : Law a b c) (h2 : (2 : F) ≠ 0) (hx : Point x)
    (hs : (supp a x).card = 6) :
    localRank b (supp a x) = 5 ∧ localRank c (supp a x) = 5 := by
  have := h.opp_ranks hx.1 (h.rot.four_fourteen h2) (h.rot.rot.four_fourteen h2) (by omega)
  have := (h.null_ranks hx.1 hx.2).2.2
  omega

end
end OctonionRank.RankTwenty
