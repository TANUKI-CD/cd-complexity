module

public import OctonionRank.RankTwenty.ActiveGroups

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


/-- At an input of weight eight, if the opposing ranks are both six,
the entire perpendicular to the first image is provided by the second. -/
theorem Law.eight_perp (h : Law a b c) (hx : Point x) (hs : supp a x = D)
    (hd : D.card = 8) (hb : localRank b D = 6) (hc : localRank c D = 6) :
    (nextKernel x).map (evaluate b D) =
      (weighted (weights a x D)).orthogonal (evaluate c D).range := by
  have hle : (evaluate b D).ker ≤ nextKernel x := by
    rw [← hs]
    exact fun _ hv => mem_next.mpr (h.kerB hv)
  have hw : ∀ i, weights a x D i ≠ 0 := fun i => mem_supp.mp (hs.ge i.property)
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,hv,rfl⟩
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    rintro _ ⟨u,rfl⟩
    rw [weighted_symm,← hs,← h.on_support]
    exact (cyc_zero_iff _ _).mpr (mem_next.mp hv) u
  · rw [LinearMap.BilinForm.finrank_orthogonal (weighted_nd hw),
      finrank_fintype_fun_eq_card,Fintype.card_coe,hd,show finrank F (evaluate c D).range = 6 from hc]
    have hh := dim_map_of_le _ hle
    rw [next_dim hx] at hh
    have := localRank_add8 b D
    omega

/-- The middle three coordinates in the symmetric frame. -/
def wing (v : Vec 3 F) : Vec 8 F := ![0,0,0,v 0,v 1,v 2,0,0]

theorem Frame.wing_sum (e : Frame W) (u : Vec 8 F) (v : Vec 3 F) :
    cyc u (e.B (wing v)) e.Z + cyc u e.X (e.C' (wing v)) = 0 := by
  obtain ⟨w,rfl⟩ := e.fullA.surjective u
  rw [X,Z,e.cyc_full,e.cyc_full]
  simp [tri,zorn,secondSlot,thirdSlot,wing,center,dot,Fin.sum_univ_succ]
  ring

theorem Frame.wing_zero (e : Frame W) (w v : Vec 3 F) (hz : z ∈ nextKernel e.X) :
    cyc (e.A w) (e.B (wing v)) z = 0 := by
  rw [← e.four_C_eq] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨h₃,h₄,h₅,h₆⟩ := (mem_four u).mp hu
  change cyc _ _ (e.C' u) = _
  rw [e.cyc_law]
  simp [wing,slices,dot,Fin.sum_univ_succ,h₃,h₄,h₅,h₆]

theorem Frame.wing_nonsymm (h2 : (2 : F) ≠ 0) (e : Frame W) {w : Vec 3 F} (hw : e.A w ≠ 0)
    (hs : ∀ v t : Vec 3 F, cyc (e.A w) (e.B (wing v)) (e.C' (wing t)) =
      cyc (e.A w) (e.B (wing t)) (e.C' (wing v))) : False := by
  have h0 (v t : Vec 3 F) : dot w (slices (wing v) (wing t)) = 0 := by
    have he := hs v t
    rw [e.cyc_law,e.cyc_law,slices_skew (wing t)] at he
    have hn : dot w (-slices (wing v) (wing t)) = -dot w (slices (wing v) (wing t)) :=
      map_neg (dotLinear w) _
    rw [hn] at he
    apply (mul_eq_zero.mp (show 2 * dot w (slices (wing v) (wing t)) = 0 by
      rw [two_mul,← eq_neg_iff_add_eq_zero]; exact he)).resolve_left h2
  have h₀ := h0 ![0,1,0] ![0,0,1]
  have h₁ := h0 ![0,0,1] ![1,0,0]
  have h₂ := h0 ![1,0,0] ![0,1,0]
  simp [wing,slices,dot,Fin.sum_univ_succ] at h₀ h₁ h₂
  have he : w = 0 := by funext i; fin_cases i <;> assumption
  exact hw (by rw [he,map_zero])

/-- Express B's evaluations in C's normalization. -/
def rescale (b c : Factors F) (y z : Vec 8 F) (D : LabelSet) (v : Vec 8 F) : D → F :=
  fun i => c i z * b i v / b i y

theorem Law.rescale_pair (h : Law a b c) (hy : supp b y = D) (hz : supp c z = D)
    (u v : Vec 8 F) :
    weighted (weights b y D) (evaluate a D u) (rescale b c y z D v) = cyc u v z := by
  rw [← cyc_rot z,h.rot.rot.on_support,hz]
  apply Finset.sum_congr rfl
  intro i _
  change b i y * a i u * (c i z * b i v / b i y) = c i z * a i u * b i v
  have hb : b i y ≠ 0 := mem_supp.mp (hy.ge i.property)
  rw [← mul_div_assoc,div_eq_iff hb]
  ring

theorem rescale_symm (a b c : Factors F) (x y z : Vec 8 F) (D : LabelSet) (u v : Vec 8 F) :
    weighted (weights a x D) (evaluate b D u) (rescale b c y z D v) =
    weighted (weights a x D) (evaluate b D v) (rescale b c y z D u) := by
  apply Finset.sum_congr rfl
  intro i _
  change a i x * b i u * (c i z * b i v / b i y) = a i x * b i v * (c i z * b i u / b i y)
  ring

theorem Law.wing_eq (h : Law a b c) (e : Frame W) (w : Vec 3 F)
    (hx : supp a (e.A w) = D) (hy : supp b e.X = D) (hz : supp c e.Z = D)
    (hd : D.card = 8) (hc : localRank c D = 6) (ha : localRank a D = 6) (v t : Vec 3 F) :
    cyc (e.A w) (e.B (wing v)) (e.C' (wing t)) =
      -weighted (weights a (e.A w) D) (evaluate b D (e.B (wing v)))
        (rescale b c e.X e.Z D (e.B (wing t))) := by
  have hmem : evaluate c D (e.C' (wing t)) + rescale b c e.X e.Z D (e.B (wing t)) ∈
      (nextKernel e.X).map (evaluate c D) := by
    rw [h.rot.eight_perp e.X_point hy hd hc ha]
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    rintro _ ⟨u,rfl⟩
    rw [map_add,h.rescale_pair hy hz,weighted_symm,← hy,← h.rot.on_support,
      ← cyc_rot u,add_comm,e.wing_sum]
  obtain ⟨p,hp,he⟩ := hmem
  rw [h.on_support,hx,eq_neg_iff_add_eq_zero,← map_add,← he,← hx,← h.on_support]
  exact e.wing_zero w v hp

theorem Law.no_wing (h : Law a b c) (h2 : (2 : F) ≠ 0) (e : Frame W) (w : Vec 3 F)
    (hw : e.A w ≠ 0) (hx : supp a (e.A w) = D) (hy : supp b e.X = D) (hz : supp c e.Z = D)
    (hd : D.card = 8) (hc : localRank c D = 6) (ha : localRank a D = 6) : False := by
  apply e.wing_nonsymm h2 hw
  intro v t
  rw [h.wing_eq e w hx hy hz hd hc ha, h.wing_eq e w hx hy hz hd hc ha,rescale_symm]

theorem supp_span_eq (a : Factors F) (hx : x ≠ 0) (hp : x ∈ Submodule.span F {y}) :
    supp a x = supp a y := by
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hp
  have hr : r ≠ 0 := by rintro rfl; simp at hx
  ext i
  simp [hr]

theorem Law.no_triangle [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 7)
    (hx : Point x) (hy : Point y) (hz : Point z)
    (hxy : zorn x y = 0) (hyz : zorn y z = 0) (hzx : zorn z x = 0)
    (hD : supp a x = D) (hE : supp b y = D) (hG : supp c z = D) (hd : D.card = 8) : False := by
  let U := nextKernel z ⊓ prevKernel y
  have hu : Singular U := (next_singular hz.1).restrict inf_le_left
  obtain ⟨e⟩ := frame_exists U hu (pair_inter_next hz (mem_prev.mpr hyz) hy.1)
  have hX := supp_span_eq b hy.1 (e.common_B (show U ≤ prevKernel y from inf_le_right))
  have hZ := supp_span_eq c hz.1 (e.common_C (show U ≤ nextKernel z from inf_le_left))
  have hr := h.rot.eight_ranks h2 hm.rot hy (hE ▸ hd)
  rw [hE] at hr
  obtain ⟨w,rfl⟩ := e.obtain_A (show x ∈ U from ⟨mem_next.mpr hzx,mem_prev.mpr hxy⟩)
  exact h.no_wing h2 e w hx.1 hD (hX.symm.trans hE) (hZ.symm.trans hG) hd hr.1 hr.2

end
end OctonionRank.RankTwenty
