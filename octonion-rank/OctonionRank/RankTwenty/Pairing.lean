module

public import OctonionRank.RankTwenty.Seven

@[expose] public section

/-! Polar orthogonality and the scalar pairing between the kernels at
a nonzero null input. Everything here works before scalar extension. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {W P : Space F} {u v x y z : Vec 8 F}

def perp (W : Space F) : Space F := zornPolarForm.orthogonal W

theorem mem_perp : v ∈ perp W ↔ ∀ x ∈ W, zornPolar x v = 0 :=
  LinearMap.BilinForm.mem_orthogonal_iff

theorem perp_dim (W : Space F) : finrank F (perp W) = 8 - finrank F W := by
  rw [perp, LinearMap.BilinForm.finrank_orthogonal zornPolarForm_nondegenerate,
    finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem perp_perp (W : Space F) : perp (perp W) = W := by
  apply LinearMap.BilinForm.orthogonal_orthogonal zornPolarForm_nondegenerate
  intro x y he
  exact (zornPolar_symm _ _).trans he

theorem perp_inj {W P : Space F} (h : perp W = perp P) : W = P := by
  rw [← perp_perp W,h,perp_perp]

theorem perp_anti (h : W ≤ P) : perp P ≤ perp W :=
  fun _ hx => mem_perp.mpr fun y hy => mem_perp.mp hx y (h hy)

theorem Singular.ortho (h : Singular W) (hx : x ∈ W) (hy : y ∈ W) : zornPolar x y = 0 :=
  zornPolar_eq_zero_of_totallySingular h hx hy

theorem Singular.le_perp (h : Singular W) : W ≤ perp W :=
  fun _ hy => mem_perp.mpr fun _ hx => h.ortho hx hy

theorem Singular.perp_eq (h : Singular W) (hd : finrank F W = 4) : perp W = W := by
  exact (Submodule.eq_of_le_of_finrank_le h.le_perp (by rw [perp_dim,hd])).symm

theorem Singular.le_four (h : Singular W) : finrank F W ≤ 4 :=
  totallySingular_finrank_le_four h

def cycForm (x y : Vec 8 F) : Form F := (dotLinear (zorn x y)).comp traceDual

theorem cycForm_apply (x y z : Vec 8 F) : cycForm x y z = cyc x y z := rfl

theorem cyc_polar (x y z : Vec 8 F) : cyc x y z = zornPolar (zorn x y) (zornConjugate z) := by
  rw [cyc,tri,← zornPolar_polarDualCoordinates]
  have he : polarDualCoordinates (traceDual z) = zornConjugate z := by
    funext i
    fin_cases i <;> simp [traceDual,polarDualCoordinates,zornConjugate]
  rw [he]

theorem cyc_add_left (x x' y z : Vec 8 F) : cyc (x+x') y z = cyc x y z + cyc x' y z := by
  rw [cyc_rot,cyc_rot x,cyc_rot x']
  exact map_add (cycForm y z) x x'

theorem cyc_smul_left (t : F) (x y z : Vec 8 F) : cyc (t • x) y z = t * cyc x y z := by
  rw [cyc_rot,cyc_rot x]
  exact map_smul (cycForm y z) t x

theorem cyc_add_mid (x y y' z : Vec 8 F) : cyc x (y+y') z = cyc x y z + cyc x y' z := by
  rw [cyc_rot,cyc_add_left,← cyc_rot x,← cyc_rot x]

theorem cyc_smul_mid (t : F) (x y z : Vec 8 F) : cyc x (t • y) z = t * cyc x y z := by
  rw [cyc_rot,cyc_smul_left,← cyc_rot x]

theorem cyc_smul_end (t : F) (x y z : Vec 8 F) : cyc x y (t • z) = t * cyc x y z :=
  map_smul (cycForm x y) t z

@[simp] theorem cyc_zero_left (y z : Vec 8 F) : cyc 0 y z = 0 := by
  rw [cyc_rot]
  exact map_zero (cycForm y z)

@[simp] theorem cyc_zero_mid (x z : Vec 8 F) : cyc x 0 z = 0 := by rw [cyc_rot,cyc_zero_left]

@[simp] theorem cyc_zero_end (x y : Vec 8 F) : cyc x y 0 = 0 := map_zero (cycForm x y)

def partner (x u : Vec 8 F) := zornConjugate (zorn x u)

theorem partner_mem (hx : zornNorm x = 0) (u : Vec 8 F) : partner x u ∈ prevKernel x := by
  have he := congrArg zornConjugate (zorn_conjugate_left x u)
  rw [zorn_conjugate_product,zornConjugate_involutive,hx,zero_smul] at he
  exact he.trans (map_zero zornConjugateLinear)

theorem partner_surj (hx : Point x) (hp : v ∈ prevKernel x) : ∃ u, partner x u = v := by
  have h₀ : zornConjugate x ≠ 0 := conjEquiv.map_ne_zero_iff.mpr hx.1
  have h₁ : zornConjugate v ∈ (zornLeft (zornConjugate x)).ker := by
    change zorn (zornConjugate x) (zornConjugate v) = 0
    rw [← zorn_conjugate_product,mem_prev.mp hp]
    exact map_zero zornConjugateLinear
  rw [zornLeft_ker_eq_range_conjugate h₀ (by rw [zornNorm_conjugate,hx.2]),
    zornConjugate_involutive] at h₁
  obtain ⟨u,hu⟩ := h₁
  exact ⟨u,(congrArg zornConjugate hu).trans (zornConjugate_involutive _)⟩

theorem partner_eq_zero (x u : Vec 8 F) : partner x u = 0 ↔ u ∈ nextKernel x := by
  rw [mem_next]
  exact conjEquiv.map_eq_zero_iff

theorem cyc_partner (hv : v ∈ nextKernel x) (u g : Vec 8 F) :
    cyc (partner x u) g v = zornPolar x g * zornPolar v u := by
  have he := zorn_polarized_composition x g v
  rw [mem_next.mp hv,zorn_zero_right,add_zero] at he
  rw [cyc_rot,cyc_polar,partner,zornConjugate_involutive,zornPolar_symm,zorn_polar_adjoint,
    he,zornPolar_smul_right,zornPolar_symm u]

theorem pair_scalar (hx : Point x) (hp : u ∈ prevKernel x) (hq : v ∈ nextKernel x)
    (hg : zornPolar x y = 1) (w : Vec 8 F) :
    cyc u w v = zornPolar x w * cyc u y v := by
  obtain ⟨u,rfl⟩ := partner_surj hx hp
  rw [cyc_partner hq,cyc_partner hq,hg,one_mul]

theorem pair_zero (hx : Point x) (hp : u ∈ prevKernel x) (hq : v ∈ nextKernel x)
    (hg : zornPolar x y = 1) : cyc u y v = 0 ↔ zorn v u = 0 := by
  rw [← cyc_zero_iff]
  constructor
  · intro h w
    rw [cyc_rot,pair_scalar hx hp hq hg,h,mul_zero]
  · intro h
    rw [← cyc_rot v,h]

theorem pair_nonzero_left (hx : Point x) (hp : u ∈ prevKernel x) (hu : u ≠ 0)
    (hg : zornPolar x y = 1) : ∃ v ∈ nextKernel x, cyc u y v ≠ 0 := by
  obtain ⟨t,rfl⟩ := partner_surj hx hp
  by_contra! h
  apply hu
  rw [partner_eq_zero, ← (next_singular hx.1).perp_eq (next_dim hx),mem_perp]
  intro v hv
  have he := h v hv
  rwa [cyc_partner hv,hg,one_mul] at he

theorem pair_nonzero_right (hx : Point x) (hp : v ∈ nextKernel x) (hv : v ≠ 0)
    (hg : zornPolar x y = 1) : ∃ u ∈ prevKernel x, cyc u y v ≠ 0 := by
  obtain ⟨u,hu⟩ := exists_polar_eq_one hv
  refine ⟨_,partner_mem hx.2 u,?_⟩
  rw [cyc_partner hp,hg,hu,one_mul]
  exact one_ne_zero

theorem pair_inter_next (hx : Point x) (hp : u ∈ prevKernel x) (hu : u ≠ 0) :
    finrank F ↥(nextKernel x ⊓ prevKernel u) = 3 := by
  obtain ⟨g,hg⟩ := exists_polar_eq_one hx.1
  have he : nextKernel x ⊓ prevKernel u = nextKernel x ⊓ (cycForm u g).ker := by
    ext v
    rw [Submodule.mem_inf,Submodule.mem_inf]
    exact and_congr_right fun hv => (pair_zero hx hp hv hg).symm
  obtain ⟨v,hv,he'⟩ := pair_nonzero_left hx hp hu hg
  have hd := cut_dim (nextKernel x) (f := cycForm u g) hv he'
  rw [next_dim hx] at hd
  rw [he]
  omega

end
end OctonionRank.RankTwenty
