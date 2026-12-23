module

public import OctonionRank.LowerBound.TangentRestriction
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

namespace OctonionRank

variable {F : Type*} [Field F]

/-- Local form of nondegeneracy, with the second vector required in the subspace. -/
def ZornPolarRegular (W : Submodule F (Vec 8 F)) : Prop :=
  ∀ x ∈ W, x ≠ 0 → ∃ y ∈ W, zornPolar x y = 1

theorem zornNorm_sub_of_nulls {x y : Vec 8 F} (hx : zornNorm x = 0) (hy : zornNorm y = 0) :
    zornNorm (x - y) = -zornPolar x y := by
  rw [sub_eq_add_neg, ← neg_one_smul F y, zornNorm_add, zornNorm_smul,
    zornPolar_smul_right, hx, hy]
  ring

theorem zorn_exists_polar_pair_not_zero {W : Submodule F (Vec 8 F)}
    (hW : ZornPolarRegular W) {x y : Vec 8 F}
    (hx : x ∈ W) (hy : y ∈ W) (hxn : x ≠ 0) (hyn : y ≠ 0) :
    ∃ s ∈ W, zornPolar x s ≠ 0 ∧ zornPolar y s ≠ 0 := by
  obtain ⟨s, hs, hsx⟩ := hW x hx hxn
  by_cases hsy : zornPolar y s = 0
  · obtain ⟨t, ht, hty⟩ := hW y hy hyn
    by_cases htx : zornPolar x t = 0
    · refine ⟨s + t, W.add_mem hs ht, ?_, ?_⟩
      · rw [zornPolar_add_right, hsx, htx, add_zero]
        exact one_ne_zero
      · rw [zornPolar_add_right, hsy, hty, zero_add]
        exact one_ne_zero
    · exact ⟨t, ht, htx, fun h => one_ne_zero (hty.symm.trans h)⟩
  · exact ⟨s, hs, fun h => one_ne_zero (hsx.symm.trans h), hsy⟩

/-- Orthogonal nonzero null vectors admit an intermediate null vector with
nonzero pairings to each, inside the given regular subspace. -/
theorem zorn_null_intermediate_of_orthogonal {W : Submodule F (Vec 8 F)}
    (hW : ZornPolarRegular W) {x y : Vec 8 F}
    (hx : x ∈ W) (hy : y ∈ W) (hxn : x ≠ 0) (hyn : y ≠ 0)
    (hxq : zornNorm x = 0) (hxy : zornPolar x y = 0) :
    ∃ w ∈ W, zornNorm w = 0 ∧ zornPolar x w ≠ 0 ∧ zornPolar y w ≠ 0 := by
  obtain ⟨s, hs, hsx, hsy⟩ := zorn_exists_polar_pair_not_zero hW hx hy hxn hyn
  let c := -(zornNorm s / zornPolar x s)
  refine ⟨s + c • x, W.add_mem hs (W.smul_mem c hx), ?_, ?_, ?_⟩
  · rw [zornNorm_add, zornNorm_smul, zornPolar_smul_right, hxq,
      zornPolar_symm s x, mul_zero, add_zero]
    change zornNorm s + (-(zornNorm s / zornPolar x s)) * zornPolar x s = 0
    rw [neg_mul, div_mul_cancel₀ _ hsx, add_neg_cancel]
  · rw [zornPolar_add_right, zornPolar_smul_right, zornPolar_self, hxq, mul_zero,
      mul_zero, add_zero]
    exact hsx
  · rw [zornPolar_add_right, zornPolar_smul_right, zornPolar_symm y x, hxy, mul_zero, add_zero]
    exact hsy

theorem zornReflection_maps_null {x y : Vec 8 F} (hx : zornNorm x = 0)
    (hy : zornNorm y = 0) (hxy : zornPolar x y ≠ 0) :
    zornNorm (x - y) ≠ 0 ∧ zornReflection (x - y) x = y := by
  have h : zornNorm (x - y) ≠ 0 := by
    rw [zornNorm_sub_of_nulls hx hy]
    exact neg_ne_zero.mpr hxy
  exact ⟨h, zornReflection_map_of_equal_norm (hx.trans hy.symm) h⟩

/-- An intermediate null partner in the affine section paired to one with u. -/
theorem zorn_null_partner_intermediate [Infinite F] {W : Submodule F (Vec 8 F)}
    {u x y e : Vec 8 F} (hu : u ∈ W) (hx : x ∈ W) (he : e ∈ W)
    (huq : zornNorm u = 0) (hxq : zornNorm x = 0)
    (hux : zornPolar u x = 1) (huy : zornPolar u y = 1)
    (hue : zornPolar u e = 0) (hxe : zornPolar x e = 0)
    (hxy : zornPolar x y = 0) (heq : zornNorm e ≠ 0) :
    ∃ w ∈ W, zornNorm w = 0 ∧ zornPolar u w = 1 ∧
      zornPolar x w ≠ 0 ∧ zornPolar y w ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, zornPolar y e / zornNorm e} : Finset F)
  have ht0 : t ≠ 0 := fun h => ht (by simp [h])
  have ht1 : t ≠ zornPolar y e / zornNorm e := fun h => ht (by simp [h])
  let c := -(t ^ 2 * zornNorm e)
  refine ⟨(x + t • e) + c • u,
    W.add_mem (W.add_mem hx (W.smul_mem t he)) (W.smul_mem c hu), ?_, ?_, ?_, ?_⟩
  · simp only [zornNorm_add, zornNorm_smul, zornPolar_add_left, zornPolar_smul_right,
      zornPolar_smul_left, zornPolar_symm x u, zornPolar_symm e u, hux, hue, hxe, hxq, huq]
    simp [c]
  · rw [zornPolar_add_right, zornPolar_add_right, zornPolar_smul_right, zornPolar_smul_right,
      zornPolar_self, hux, hue, huq]
    simp
  · rw [zornPolar_add_right, zornPolar_add_right, zornPolar_smul_right, zornPolar_smul_right,
      zornPolar_self, zornPolar_symm x u, hux, hxe, hxq]
    simpa [c] using mul_ne_zero (pow_ne_zero 2 ht0) heq
  · rw [zornPolar_add_right, zornPolar_add_right, zornPolar_smul_right, zornPolar_smul_right,
      zornPolar_symm y u, zornPolar_symm y x, hxy, huy]
    simp only [zero_add, mul_one, c]
    have hlin : zornPolar y e - t * zornNorm e ≠ 0 := by
      intro hzero
      apply ht1
      exact (eq_div_iff heq).2 (sub_eq_zero.mp hzero).symm
    have heq' : t * zornPolar y e + -(t ^ 2 * zornNorm e) =
        t * (zornPolar y e - t * zornNorm e) := by ring
    rw [heq']
    exact mul_ne_zero ht0 hlin

def zornReflectionProduct (l : List (Vec 8 F)) (x : Vec 8 F) : Vec 8 F :=
  l.foldl (fun v a => zornReflection a v) x

def zornReflectionLinear (a : Vec 8 F) : Vec 8 F →ₗ[F] Vec 8 F :=
  LinearMap.id - (zornPolarForm a).smulRight ((zornNorm a)⁻¹ • a)

theorem zornReflectionLinear_apply (a x : Vec 8 F) :
    zornReflectionLinear a x = zornReflection a x := by
  change x - zornPolar a x • ((zornNorm a)⁻¹ • a) = _
  rw [smul_smul, ← div_eq_mul_inv]
  rfl

theorem zornReflection_polar (a x y : Vec 8 F) (ha : zornNorm a ≠ 0) :
    zornPolar (zornReflection a x) (zornReflection a y) = zornPolar x y := by
  have hAdd : zornReflection a (x + y) = zornReflection a x + zornReflection a y := by
    simp only [← zornReflectionLinear_apply, map_add]
  have h := zornNorm_polar (zornReflection a x) (zornReflection a y)
  rw [← hAdd, zornReflection_norm _ _ ha, zornReflection_norm _ _ ha,
    zornReflection_norm _ _ ha, zornNorm_polar] at h
  exact h.symm

theorem reflectionProduct_append (l₁ l₂ : List (Vec 8 F)) (x : Vec 8 F) :
    zornReflectionProduct (l₁ ++ l₂) x =
      zornReflectionProduct l₂ (zornReflectionProduct l₁ x) :=
  List.foldl_append

theorem zornReflection_mem {W : Submodule F (Vec 8 F)} {a x : Vec 8 F}
    (ha : a ∈ W) (hx : x ∈ W) : zornReflection a x ∈ W :=
  W.sub_mem hx (W.smul_mem _ ha)

theorem reflectionProduct_mem {W : Submodule F (Vec 8 F)} (l : List (Vec 8 F))
    {x : Vec 8 F} (hx : x ∈ W) (h : ∀ a ∈ l, a ∈ W) :
    zornReflectionProduct l x ∈ W := by
  induction l generalizing x with
  | nil => exact hx
  | cons a l ih =>
      exact ih (zornReflection_mem (h a (by simp)) hx) (fun b hb => h b (by simp [hb]))

theorem reflectionProduct_norm (l : List (Vec 8 F)) (x : Vec 8 F)
    (h : ∀ a ∈ l, zornNorm a ≠ 0) :
    zornNorm (zornReflectionProduct l x) = zornNorm x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
      change zornNorm (zornReflectionProduct l (zornReflection a x)) = zornNorm x
      rw [ih _ (fun b hb => h b (by simp [hb])), zornReflection_norm _ _ (h a (by simp))]

theorem reflectionProduct_polar (l : List (Vec 8 F)) (x y : Vec 8 F)
    (h : ∀ a ∈ l, zornNorm a ≠ 0) :
    zornPolar (zornReflectionProduct l x) (zornReflectionProduct l y) = zornPolar x y := by
  induction l generalizing x y with
  | nil => rfl
  | cons a l ih =>
      change zornPolar (zornReflectionProduct l (zornReflection a x))
        (zornReflectionProduct l (zornReflection a y)) = zornPolar x y
      rw [ih _ _ (fun b hb => h b (by simp [hb])), zornReflection_polar _ _ _ (h a (by simp))]

def zornReflectionProductLinear : List (Vec 8 F) → (Vec 8 F →ₗ[F] Vec 8 F)
  | [] => LinearMap.id
  | a :: l => (zornReflectionProductLinear l).comp (zornReflectionLinear a)

theorem zornReflectionProductLinear_apply (l : List (Vec 8 F)) (x : Vec 8 F) :
    zornReflectionProductLinear l x = zornReflectionProduct l x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
      change zornReflectionProductLinear l (zornReflectionLinear a x) =
        zornReflectionProduct l (zornReflection a x)
      rw [zornReflectionLinear_apply, ih]

theorem zornReflectionProductLinear_injective (l : List (Vec 8 F))
    (h : ∀ a ∈ l, zornNorm a ≠ 0) : Function.Injective (zornReflectionProductLinear l) := by
  rw [← LinearMap.ker_eq_bot]
  refine le_antisymm (fun x hx => ?_) bot_le
  have h0 : zornReflectionProduct l x = 0 := by
    rw [← zornReflectionProductLinear_apply]
    exact hx
  rw [Submodule.mem_bot]
  apply zornPolarForm_nondegenerate.1
  intro y
  change zornPolar x y = 0
  rw [← reflectionProduct_polar l x y h, h0]
  simp [zornPolar]

theorem reflectionProduct_fixes (l : List (Vec 8 F)) (x : Vec 8 F)
    (h : ∀ a ∈ l, zornPolar a x = 0) : zornReflectionProduct l x = x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      change zornReflectionProduct l (zornReflection a x) = x
      rw [zornReflection_fixes a x (h a (by simp))]
      exact ih fun a ha => h a (by simp [ha])

theorem zorn_reflectionProduct_maps_null {W : Submodule F (Vec 8 F)}
    (hW : ZornPolarRegular W) {x y : Vec 8 F}
    (hx : x ∈ W) (hy : y ∈ W) (hxn : x ≠ 0) (hyn : y ≠ 0)
    (hxq : zornNorm x = 0) (hyq : zornNorm y = 0) :
    ∃ l : List (Vec 8 F), (∀ a ∈ l, a ∈ W ∧ zornNorm a ≠ 0) ∧
      zornReflectionProduct l x = y := by
  by_cases hxy : zornPolar x y = 0
  · obtain ⟨w, hw, hwq, hxw, hyw⟩ := zorn_null_intermediate_of_orthogonal hW hx hy hxn hyn hxq hxy
    have hwy : zornPolar w y ≠ 0 := by rwa [zornPolar_symm]
    obtain ⟨hp, hfirst⟩ := zornReflection_maps_null hxq hwq hxw
    obtain ⟨hq, hsecond⟩ := zornReflection_maps_null hwq hyq hwy
    refine ⟨[x - w, w - y], ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨W.sub_mem hx hw, hp⟩
      · exact ⟨W.sub_mem hw hy, hq⟩
    · change zornReflection (w - y) (zornReflection (x - w) x) = y
      rw [hfirst, hsecond]
  · obtain ⟨hn, he⟩ := zornReflection_maps_null hxq hyq hxy
    refine ⟨[x - y], ?_, he⟩
    intro a ha
    have h : a = x - y := by simpa using ha
    subst a
    exact ⟨W.sub_mem hx hy, hn⟩

theorem zorn_reflectionProduct_maps_partner [Infinite F] {W : Submodule F (Vec 8 F)}
    {u x y e : Vec 8 F} (hu : u ∈ W) (hx : x ∈ W) (hy : y ∈ W) (he : e ∈ W)
    (huq : zornNorm u = 0) (hxq : zornNorm x = 0) (hyq : zornNorm y = 0)
    (hux : zornPolar u x = 1) (huy : zornPolar u y = 1)
    (hue : zornPolar u e = 0) (hxe : zornPolar x e = 0) (heq : zornNorm e ≠ 0) :
    ∃ l : List (Vec 8 F), (∀ a ∈ l, a ∈ W ∧ zornNorm a ≠ 0 ∧ zornPolar a u = 0) ∧
      zornReflectionProduct l x = y := by
  have hsub (a b : Vec 8 F) (ha : zornPolar u a = 1) (hb : zornPolar u b = 1) :
      zornPolar (a - b) u = 0 := by
    rw [zornPolar_symm, sub_eq_add_neg, ← neg_one_smul F b, zornPolar_add_right,
      zornPolar_smul_right, ha, hb]
    ring
  by_cases hxy : zornPolar x y = 0
  · obtain ⟨w, hw, hwq, huw, hxw, hyw⟩ :=
      zorn_null_partner_intermediate hu hx he huq hxq hux huy hue hxe hxy heq
    have hwy : zornPolar w y ≠ 0 := by rwa [zornPolar_symm]
    obtain ⟨hp, hfirst⟩ := zornReflection_maps_null hxq hwq hxw
    obtain ⟨hq, hsecond⟩ := zornReflection_maps_null hwq hyq hwy
    refine ⟨[x - w, w - y], ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨W.sub_mem hx hw, hp, hsub _ _ hux huw⟩
      · exact ⟨W.sub_mem hw hy, hq, hsub _ _ huw huy⟩
    · change zornReflection (w - y) (zornReflection (x - w) x) = y
      rw [hfirst, hsecond]
  · obtain ⟨hn, hmap⟩ := zornReflection_maps_null hxq hyq hxy
    refine ⟨[x - y], ?_, hmap⟩
    intro a ha
    have h : a = x - y := by simpa using ha
    subst a
    exact ⟨W.sub_mem hx hy, hn, hsub _ _ hux huy⟩

def ZornAutotopy.identity : ZornAutotopy F where
  first := LinearEquiv.refl F _
  second := LinearEquiv.refl F _
  output := LinearEquiv.refl F _
  law _ _ := rfl

theorem zorn_autotopy_of_even_reflectionProduct (l : List (Vec 8 F))
    (hA : ∀ a ∈ l, zornNorm a ≠ 0) (hEven : l.length % 2 = 0) :
    ∃ g : ZornAutotopy F, ∀ x, g.first x = zornReflectionProduct l x := by
  match l with
  | [] => exact ⟨ZornAutotopy.identity, fun _ => rfl⟩
  | [a] => simp at hEven
  | a :: b :: l =>
      obtain ⟨g, hg⟩ := zornReflection_pair b a (hA b (by simp)) (hA a (by simp))
      have hE : l.length % 2 = 0 := by
        simp only [List.length_cons] at hEven
        omega
      obtain ⟨f, hf⟩ := zorn_autotopy_of_even_reflectionProduct l
        (fun x hx => hA x (by simp [hx])) hE
      refine ⟨g.trans f, fun x => ?_⟩
      change f.first (g.first x) = zornReflectionProduct l (zornReflection b (zornReflection a x))
      rw [hg, hf]

def pairOrthogonal (W : Submodule F (Vec 8 F)) (u v : Vec 8 F) : Submodule F (Vec 8 F) :=
  W ⊓ ((zornPolarForm u).ker ⊓ (zornPolarForm v).ker)

theorem mem_pairOrthogonal (W : Submodule F (Vec 8 F)) (u v x : Vec 8 F) :
    x ∈ pairOrthogonal W u v ↔ x ∈ W ∧ zornPolar u x = 0 ∧ zornPolar v x = 0 :=
  Iff.rfl

theorem pairOrthogonal_finrank_of_self (W : Submodule F (Vec 8 F)) {u v : Vec 8 F}
    (hu : u ∈ W) (hv : v ∈ W) (huq : zornPolar u u = 0) (hvq : zornPolar v v = 0)
    (huv : zornPolar u v = 1) :
    Module.finrank F (pairOrthogonal W u v) + 2 = Module.finrank F W := by
  let f := ((zornPolarForm u).prod (zornPolarForm v)).domRestrict W
  have hvu : zornPolar v u = 1 := by rwa [zornPolar_symm]
  have hf : Function.Surjective f := by
    rintro ⟨a, b⟩
    refine ⟨⟨a • v + b • u, W.add_mem (W.smul_mem a hv) (W.smul_mem b hu)⟩, ?_⟩
    change (zornPolar u (a • v + b • u), zornPolar v (a • v + b • u)) = (a, b)
    simp [zornPolar_add_right, zornPolar_smul_right, huq, hvq, huv, hvu]
  let g : pairOrthogonal W u v →ₗ[F] f.ker := {
    toFun := fun x => ⟨⟨x, x.2.1⟩, Prod.ext x.2.2.1 x.2.2.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hbij : Function.Bijective g := by
    constructor
    · intro x y h
      exact Subtype.ext (congrArg (fun z : f.ker => z.1.1) h)
    · intro y
      have hzero : (zornPolar u y.1.1, zornPolar v y.1.1) = (0, 0) := y.2
      refine ⟨⟨y.1.1, y.1.2, congrArg Prod.fst hzero, congrArg Prod.snd hzero⟩, rfl⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_prod,
    Module.finrank_self, ← (LinearEquiv.ofBijective g hbij).finrank_eq, add_comm] at h
  exact h

theorem pairOrthogonal_finrank (W : Submodule F (Vec 8 F)) {u v : Vec 8 F}
    (hu : u ∈ W) (hv : v ∈ W) (huq : zornNorm u = 0) (hvq : zornNorm v = 0)
    (huv : zornPolar u v = 1) :
    Module.finrank F (pairOrthogonal W u v) + 2 = Module.finrank F W :=
  pairOrthogonal_finrank_of_self W hu hv (by simp [zornPolar_self, huq])
    (by simp [zornPolar_self, hvq]) huv

def pairOrthogonalProjection (u v t : Vec 8 F) : Vec 8 F :=
  t + (-zornPolar v t) • u + (-zornPolar u t) • v

theorem pairOrthogonalProjection_mem {W : Submodule F (Vec 8 F)} {u v t : Vec 8 F}
    (hu : u ∈ W) (hv : v ∈ W) (ht : t ∈ W)
    (huq : zornPolar u u = 0) (hvq : zornPolar v v = 0) (huv : zornPolar u v = 1) :
    pairOrthogonalProjection u v t ∈ pairOrthogonal W u v := by
  have hvu : zornPolar v u = 1 := by rwa [zornPolar_symm]
  refine (mem_pairOrthogonal _ _ _ _).mpr ⟨W.add_mem
    (W.add_mem ht (W.smul_mem _ hu)) (W.smul_mem _ hv), ?_, ?_⟩
  · simp only [pairOrthogonalProjection, zornPolar_add_right, zornPolar_smul_right, huq, huv]
    ring
  · simp only [pairOrthogonalProjection, zornPolar_add_right, zornPolar_smul_right, hvq, hvu]
    ring

theorem pairOrthogonalProjection_polar {W : Submodule F (Vec 8 F)} {u v t x : Vec 8 F}
    (hx : x ∈ pairOrthogonal W u v) :
    zornPolar (pairOrthogonalProjection u v t) x = zornPolar t x := by
  have hux := ((mem_pairOrthogonal _ _ _ _).mp hx).2.1
  have hvx := ((mem_pairOrthogonal _ _ _ _).mp hx).2.2
  simp only [pairOrthogonalProjection, zornPolar_add_left, zornPolar_smul_left, hux, hvx]
  ring

theorem pairOrthogonal_regular_of_self {W : Submodule F (Vec 8 F)} (hW : ZornPolarRegular W)
    {u v : Vec 8 F} (hu : u ∈ W) (hv : v ∈ W)
    (huq : zornPolar u u = 0) (hvq : zornPolar v v = 0)
    (huv : zornPolar u v = 1) : ZornPolarRegular (pairOrthogonal W u v) := by
  intro x hx hx0
  have hxW := ((mem_pairOrthogonal _ _ _ _).mp hx).1
  obtain ⟨t, ht, hxt⟩ := hW x hxW hx0
  refine ⟨pairOrthogonalProjection u v t, pairOrthogonalProjection_mem hu hv ht huq hvq huv, ?_⟩
  rw [zornPolar_symm, pairOrthogonalProjection_polar hx, zornPolar_symm, hxt]

theorem pairOrthogonal_regular {W : Submodule F (Vec 8 F)} (hW : ZornPolarRegular W)
    {u v : Vec 8 F} (hu : u ∈ W) (hv : v ∈ W) (huq : zornNorm u = 0) (hvq : zornNorm v = 0)
    (huv : zornPolar u v = 1) : ZornPolarRegular (pairOrthogonal W u v) :=
  pairOrthogonal_regular_of_self hW hu hv (by simp [zornPolar_self, huq])
    (by simp [zornPolar_self, hvq]) huv

theorem zorn_exists_anisotropic {W : Submodule F (Vec 8 F)} (hW : ZornPolarRegular W)
    (hDim : 0 < Module.finrank F W) : ∃ x ∈ W, zornNorm x ≠ 0 := by
  have hNe : W ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hDim
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNe
  by_cases hxq : zornNorm x = 0
  · obtain ⟨y, hy, hxy⟩ := hW x hx hx0
    by_cases hyq : zornNorm y = 0
    · refine ⟨x + y, W.add_mem hx hy, ?_⟩
      rw [zornNorm_add, hxq, hyq, hxy, zero_add, zero_add]
      exact one_ne_zero
    · exact ⟨y, hy, hyq⟩
  · exact ⟨x, hx, hxq⟩

theorem zorn_autotopy_maps_null {u v : Vec 8 F}
    (hu : u ≠ 0) (hv : v ≠ 0) (huq : zornNorm u = 0) (hvq : zornNorm v = 0) :
    ∃ g : ZornAutotopy F, g.first u = v := by
  let W : Submodule F (Vec 8 F) := ⊤
  have hW : ZornPolarRegular W := by
    intro x _ hx
    obtain ⟨y, hy⟩ := exists_polar_eq_one hx
    exact ⟨y, Submodule.mem_top, hy⟩
  obtain ⟨l, hN, hMap⟩ :=
    zorn_reflectionProduct_maps_null hW Submodule.mem_top Submodule.mem_top hu hv huq hvq
  by_cases hEven : l.length % 2 = 0
  · obtain ⟨g, hg⟩ := zorn_autotopy_of_even_reflectionProduct l (fun a ha => (hN a ha).2) hEven
    exact ⟨g, (hg u).trans hMap⟩
  obtain ⟨p, hp⟩ := exists_polar_eq_one hv
  let w := p + (-zornNorm p) • v
  have hwq : zornNorm w = 0 := by
    rw [show w = p + (-zornNorm p) • v from rfl, zornNorm_add, zornNorm_smul,
      zornPolar_smul_right, zornPolar_symm p v, hp, hvq]
    ring
  have hvw : zornPolar v w = 1 := by
    change zornPolar v (p + (-zornNorm p) • v) = 1
    rw [zornPolar_add_right, zornPolar_smul_right, zornPolar_self, hvq, hp]
    ring
  let H := pairOrthogonal W v w
  have hH : ZornPolarRegular H :=
    pairOrthogonal_regular hW Submodule.mem_top Submodule.mem_top hvq hwq hvw
  have hDim : Module.finrank F H + 2 = 8 := by
    have h := pairOrthogonal_finrank W Submodule.mem_top Submodule.mem_top hvq hwq hvw
    simpa [W, finrank_top, Module.finrank_fintype_fun_eq_card] using h
  obtain ⟨a, ha, haq⟩ := zorn_exists_anisotropic hH (by omega)
  have hFix : zornReflection a v = v :=
    zornReflection_fixes a v ((zornPolar_symm a v).trans ha.2.1)
  have hAll (b : Vec 8 F) (hb : b ∈ l ++ [a]) : zornNorm b ≠ 0 := by
    rcases List.mem_append.mp hb with hb | hb
    · exact (hN b hb).2
    · have he : b = a := by simpa using hb
      simpa [he] using haq
  have hParity : (l ++ [a]).length % 2 = 0 := by
    simp only [List.length_append, List.length_singleton]
    omega
  obtain ⟨g, hg⟩ := zorn_autotopy_of_even_reflectionProduct (l ++ [a]) hAll hParity
  refine ⟨g, ?_⟩
  rw [hg, reflectionProduct_append, hMap]
  exact hFix

theorem zorn_reflectionProduct_maps_pair [Infinite F] {W : Submodule F (Vec 8 F)}
    (hW : ZornPolarRegular W) (hDim : 2 < Module.finrank F W)
    {u v a b : Vec 8 F} (hu : u ∈ W) (hv : v ∈ W) (ha : a ∈ W) (hb : b ∈ W)
    (huq : zornNorm u = 0) (hvq : zornNorm v = 0) (haq : zornNorm a = 0) (hbq : zornNorm b = 0)
    (huv : zornPolar u v = 1) (hab : zornPolar a b = 1) :
    ∃ l : List (Vec 8 F), (∀ n ∈ l, n ∈ W ∧ zornNorm n ≠ 0) ∧
      zornReflectionProduct l u = a ∧ zornReflectionProduct l v = b := by
  have hu0 : u ≠ 0 := by
    intro h
    simp [h, zornPolar] at huv
  have ha0 : a ≠ 0 := by
    intro h
    simp [h, zornPolar] at hab
  obtain ⟨l₁, h₁, hu₁⟩ := zorn_reflectionProduct_maps_null hW hu ha hu0 ha0 huq haq
  let w := zornReflectionProduct l₁ v
  have hw : w ∈ W := reflectionProduct_mem l₁ hv fun n hn => (h₁ n hn).1
  have hwq : zornNorm w = 0 :=
    (reflectionProduct_norm l₁ v fun n hn => (h₁ n hn).2).trans hvq
  have haw : zornPolar a w = 1 := by
    rw [← hu₁]
    exact (reflectionProduct_polar l₁ u v fun n hn => (h₁ n hn).2).trans huv
  have hReg := pairOrthogonal_regular hW ha hw haq hwq haw
  have hDim' := pairOrthogonal_finrank W ha hw haq hwq haw
  obtain ⟨e, he, heq⟩ := zorn_exists_anisotropic hReg (by omega)
  obtain ⟨heW, hae, hwe⟩ := (mem_pairOrthogonal _ _ _ _).mp he
  obtain ⟨l₂, h₂, hw₂⟩ :=
    zorn_reflectionProduct_maps_partner ha hw hb heW haq hwq hbq haw hab hae hwe heq
  refine ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
  · intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact h₁ n hn
    · exact ⟨(h₂ n hn).1, (h₂ n hn).2.1⟩
  · rw [reflectionProduct_append, hu₁]
    exact reflectionProduct_fixes l₂ a fun n hn => (h₂ n hn).2.2
  · rw [reflectionProduct_append]
    exact hw₂

/-- Over an algebraically closed field a regular subspace of dimension at least
two contains a hyperbolic pair, in any characteristic. -/
theorem zorn_exists_hyperbolic_pair [IsAlgClosed F]
    {W : Submodule F (Vec 8 F)} (hW : ZornPolarRegular W) (hDim : 2 ≤ Module.finrank F W) :
    ∃ u ∈ W, ∃ v ∈ W, zornNorm u = 0 ∧ zornNorm v = 0 ∧ zornPolar u v = 1 := by
  obtain ⟨u, hu, hu0, huq⟩ := zorn_exists_null_of_finrank_ge_two W hDim
  obtain ⟨z, hz, huz⟩ := hW u hu hu0
  let v := z + (-zornNorm z) • u
  refine ⟨u, hu, v, W.add_mem hz (W.smul_mem _ hu), huq, ?_, ?_⟩
  · simp only [v, zornNorm_add, zornNorm_smul, zornPolar_smul_right, zornPolar_symm z u,
      huq, huz]
    ring
  · simp only [v, zornPolar_add_right, zornPolar_smul_right, zornPolar_self, huq, huz]
    ring

structure ZornQuadFrame (F : Type*) [Field F] where
  u₁ : Vec 8 F
  v₁ : Vec 8 F
  u₂ : Vec 8 F
  v₂ : Vec 8 F
  nullu₁ : zornNorm u₁ = 0
  nullv₁ : zornNorm v₁ = 0
  nullu₂ : zornNorm u₂ = 0
  nullv₂ : zornNorm v₂ = 0
  polar₁ : zornPolar u₁ v₁ = 1
  polar₂ : zornPolar u₂ v₂ = 1
  orthou₂ : zornPolar u₁ u₂ = 0 ∧ zornPolar v₁ u₂ = 0
  orthov₂ : zornPolar u₁ v₂ = 0 ∧ zornPolar v₁ v₂ = 0

theorem zorn_exists_quad_frame [IsAlgClosed F]
    {W : Submodule F (Vec 8 F)} (hW : ZornPolarRegular W) (hDim : 4 ≤ Module.finrank F W) :
    ∃ q : ZornQuadFrame F, q.u₁ ∈ W ∧ q.v₁ ∈ W ∧ q.u₂ ∈ W ∧ q.v₂ ∈ W := by
  obtain ⟨u, hu, v, hv, huq, hvq, huv⟩ := zorn_exists_hyperbolic_pair hW (by omega)
  have hreg := pairOrthogonal_regular hW hu hv huq hvq huv
  have hdim := pairOrthogonal_finrank W hu hv huq hvq huv
  obtain ⟨x, hx, y, hy, hxq, hyq, hxy⟩ := zorn_exists_hyperbolic_pair hreg (by omega)
  obtain ⟨hxW, hux, hvx⟩ := (mem_pairOrthogonal _ _ _ _).mp hx
  obtain ⟨hyW, huy, hvy⟩ := (mem_pairOrthogonal _ _ _ _).mp hy
  exact ⟨⟨u, v, x, y, huq, hvq, hxq, hyq, huv, hxy, ⟨hux, hvx⟩, ⟨huy, hvy⟩⟩,
    hu, hv, hxW, hyW⟩

theorem zorn_isometric_first_autotopy_maps_quad_frame [Infinite F] (p q : ZornQuadFrame F) :
    ∃ g : ZornAutotopy F, g.first p.u₁ = q.u₁ ∧ g.first p.v₁ = q.v₁ ∧
      g.first p.u₂ = q.u₂ ∧ g.first p.v₂ = q.v₂ ∧
      ∀ z, zornNorm (g.first z) = zornNorm z := by
  let V : Submodule F (Vec 8 F) := ⊤
  have hV : ZornPolarRegular V := by
    intro x _ hx
    obtain ⟨y, hy⟩ := exists_polar_eq_one hx
    exact ⟨y, Submodule.mem_top, hy⟩
  have hDimV : Module.finrank F V = 8 := by
    simp [V, finrank_top, Module.finrank_fintype_fun_eq_card]
  obtain ⟨l₁, h₁, hu₁, hv₁⟩ := zorn_reflectionProduct_maps_pair hV (by omega)
    (Submodule.mem_top : p.u₁ ∈ V) (Submodule.mem_top : p.v₁ ∈ V)
    (Submodule.mem_top : q.u₁ ∈ V) (Submodule.mem_top : q.v₁ ∈ V)
    p.nullu₁ p.nullv₁ q.nullu₁ q.nullv₁ p.polar₁ q.polar₁
  let H := pairOrthogonal V q.u₁ q.v₁
  have hH : ZornPolarRegular H :=
    pairOrthogonal_regular hV Submodule.mem_top Submodule.mem_top q.nullu₁ q.nullv₁ q.polar₁
  have hDimH : Module.finrank F H + 2 = Module.finrank F V :=
    pairOrthogonal_finrank V Submodule.mem_top Submodule.mem_top q.nullu₁ q.nullv₁ q.polar₁
  have hN₁ (n : Vec 8 F) (hn : n ∈ l₁) := (h₁ n hn).2
  let x := zornReflectionProduct l₁ p.u₂
  let y := zornReflectionProduct l₁ p.v₂
  have hx : x ∈ H := by
    refine (mem_pairOrthogonal _ _ _ _).mpr ⟨Submodule.mem_top, ?_, ?_⟩
    · rw [← hu₁, reflectionProduct_polar _ _ _ hN₁]
      exact p.orthou₂.1
    · rw [← hv₁, reflectionProduct_polar _ _ _ hN₁]
      exact p.orthou₂.2
  have hy : y ∈ H := by
    refine (mem_pairOrthogonal _ _ _ _).mpr ⟨Submodule.mem_top, ?_, ?_⟩
    · rw [← hu₁, reflectionProduct_polar _ _ _ hN₁]
      exact p.orthov₂.1
    · rw [← hv₁, reflectionProduct_polar _ _ _ hN₁]
      exact p.orthov₂.2
  have hxq : zornNorm x = 0 := (reflectionProduct_norm _ _ hN₁).trans p.nullu₂
  have hyq : zornNorm y = 0 := (reflectionProduct_norm _ _ hN₁).trans p.nullv₂
  have hxy : zornPolar x y = 1 := (reflectionProduct_polar _ _ _ hN₁).trans p.polar₂
  have hqu : q.u₂ ∈ H := (mem_pairOrthogonal _ _ _ _).mpr ⟨Submodule.mem_top, q.orthou₂⟩
  have hqv : q.v₂ ∈ H := (mem_pairOrthogonal _ _ _ _).mpr ⟨Submodule.mem_top, q.orthov₂⟩
  obtain ⟨l₂, h₂, hu₂, hv₂⟩ := zorn_reflectionProduct_maps_pair hH (by omega) hx hy hqu hqv
    hxq hyq q.nullu₂ q.nullv₂ hxy q.polar₂
  let J := pairOrthogonal H q.u₂ q.v₂
  have hJ : ZornPolarRegular J :=
    pairOrthogonal_regular hH hqu hqv q.nullu₂ q.nullv₂ q.polar₂
  have hDimJ : Module.finrank F J + 2 = Module.finrank F H :=
    pairOrthogonal_finrank H hqu hqv q.nullu₂ q.nullv₂ q.polar₂
  obtain ⟨e, he, heq⟩ := zorn_exists_anisotropic hJ (by omega)
  obtain ⟨heH, heu₂, hev₂⟩ := (mem_pairOrthogonal _ _ _ _).mp he
  obtain ⟨_, heu₁, hev₁⟩ := (mem_pairOrthogonal _ _ _ _).mp heH
  let l := l₁ ++ l₂
  let tail := if l.length % 2 = 0 then [] else [e]
  have hEven : (l ++ tail).length % 2 = 0 := by
    by_cases heven : l.length % 2 = 0
    · simp [tail, heven]
    · simp only [tail, heven, ite_false, List.length_append, List.length_cons, List.length_nil]
      omega
  have hN (n : Vec 8 F) (hn : n ∈ l ++ tail) : zornNorm n ≠ 0 := by
    rcases List.mem_append.mp hn with hn | hn
    · rcases List.mem_append.mp hn with hn | hn
      · exact hN₁ n hn
      · exact (h₂ n hn).2
    · have hne : n = e := by
        by_cases heven : l.length % 2 = 0
        · simp [tail, heven] at hn
        · simpa [tail, heven] using hn
      rw [hne]
      exact heq
  have hTail (z : Vec 8 F) (hz : zornPolar z e = 0) : zornReflectionProduct tail z = z := by
    by_cases h : l.length % 2 = 0
    · simp [tail, h, zornReflectionProduct]
    · have hSym : zornPolar e z = 0 := by rwa [zornPolar_symm]
      simpa [tail, h, zornReflectionProduct] using zornReflection_fixes e z hSym
  obtain ⟨g, hg⟩ := zorn_autotopy_of_even_reflectionProduct (l ++ tail) hN hEven
  refine ⟨g, ?_, ?_, ?_, ?_, fun z => (congrArg zornNorm (hg z)).trans (reflectionProduct_norm _ _ hN)⟩
  · rw [hg, reflectionProduct_append]
    dsimp only [l]
    rw [reflectionProduct_append, hu₁]
    have hFix := reflectionProduct_fixes l₂ q.u₁ (fun n hn => by
      rw [zornPolar_symm]
      exact ((mem_pairOrthogonal _ _ _ _).mp (h₂ n hn).1).2.1)
    rw [hFix, hTail _ heu₁]
  · rw [hg, reflectionProduct_append]
    dsimp only [l]
    rw [reflectionProduct_append, hv₁]
    have hFix := reflectionProduct_fixes l₂ q.v₁ (fun n hn => by
      rw [zornPolar_symm]
      exact ((mem_pairOrthogonal _ _ _ _).mp (h₂ n hn).1).2.2)
    rw [hFix, hTail _ hev₁]
  · rw [hg, reflectionProduct_append]
    dsimp only [l]
    rw [reflectionProduct_append]
    change zornReflectionProduct tail (zornReflectionProduct l₂ x) = q.u₂
    rw [hu₂, hTail _ heu₂]
  · rw [hg, reflectionProduct_append]
    dsimp only [l]
    rw [reflectionProduct_append]
    change zornReflectionProduct tail (zornReflectionProduct l₂ y) = q.v₂
    rw [hv₂, hTail _ hev₂]

theorem zorn_autotopy_maps_quad_frame [Infinite F] (p q : ZornQuadFrame F) :
    ∃ g : ZornAutotopy F, g.first p.u₁ = q.u₁ ∧ g.first p.v₁ = q.v₁ ∧
      g.first p.u₂ = q.u₂ ∧ g.first p.v₂ = q.v₂ := by
  obtain ⟨g, hu₁, hv₁, hu₂, hv₂, _⟩ := zorn_isometric_first_autotopy_maps_quad_frame p q
  exact ⟨g, hu₁, hv₁, hu₂, hv₂⟩

theorem zorn_quadFrame_of_two_orthogonal_nulls {x y : Vec 8 F}
    (hx : x ≠ 0) (hind : ∀ s : F, y ≠ s • x) (hxq : zornNorm x = 0)
    (hyq : zornNorm y = 0) (hxy : zornPolar x y = 0) :
    ∃ q : ZornQuadFrame F, q.u₁ = x ∧ q.u₂ = y := by
  let V : Submodule F (Vec 8 F) := ⊤
  have hV : ZornPolarRegular V := by
    intro u _ hu
    obtain ⟨v, hv⟩ := exists_polar_eq_one hu
    exact ⟨v, Submodule.mem_top, hv⟩
  obtain ⟨w, hw⟩ := exists_polar_eq_one hx
  have hExists : ∃ t, zornPolar x t = 0 ∧ zornPolar y t ≠ 0 := by
    by_contra! h
    have he (v : Vec 8 F) : zornPolar y v = zornPolar y w * zornPolar x v := by
      let s := v - zornPolar x v • w
      have hs : zornPolar x s = 0 := by
        change zornPolar x (v - zornPolar x v • w) = 0
        rw [zornPolar_sub_right, zornPolar_smul_right, hw, mul_one, sub_self]
      have hy := h s hs
      change zornPolar y (v - zornPolar x v • w) = 0 at hy
      rw [zornPolar_sub_right, zornPolar_smul_right, sub_eq_zero] at hy
      exact hy.trans (mul_comm _ _)
    have hZero : y - zornPolar y w • x = 0 := by
      apply zornPolarForm_nondegenerate.1
      intro z
      change zornPolar (y - zornPolar y w • x) z = 0
      rw [zornPolar_sub_left, zornPolar_smul_left, he, sub_self]
    exact hind _ (sub_eq_zero.mp hZero)
  obtain ⟨t, hxt, hyt⟩ := hExists
  let z := w - (zornPolar y w / zornPolar y t) • t
  have hxz : zornPolar x z = 1 := by
    change zornPolar x (w - (zornPolar y w / zornPolar y t) • t) = 1
    rw [zornPolar_sub_right, zornPolar_smul_right, hw, hxt, mul_zero, sub_zero]
  have hyz : zornPolar y z = 0 := by
    change zornPolar y (w - (zornPolar y w / zornPolar y t) • t) = 0
    rw [zornPolar_sub_right, zornPolar_smul_right, div_mul_cancel₀ _ hyt, sub_self]
  let v := z + (-zornNorm z) • x
  have hvq : zornNorm v = 0 := by
    simp only [v, zornNorm_add, zornNorm_smul, zornPolar_smul_right,
      zornPolar_symm z x, hxz, hxq]
    ring
  have hxv : zornPolar x v = 1 := by
    simp only [v, zornPolar_add_right, zornPolar_smul_right, zornPolar_self, hxq, hxz]
    ring
  have hvy : zornPolar v y = 0 := by
    rw [zornPolar_symm]
    simp only [v, zornPolar_add_right, zornPolar_smul_right, zornPolar_symm y x, hxy, hyz]
    ring
  let H := pairOrthogonal V x v
  have hH : ZornPolarRegular H :=
    pairOrthogonal_regular hV Submodule.mem_top Submodule.mem_top hxq hvq hxv
  have hyH : y ∈ H := (mem_pairOrthogonal _ _ _ _).2 ⟨Submodule.mem_top, hxy, hvy⟩
  have hy0 : y ≠ 0 := by simpa using hind 0
  obtain ⟨s, hs, hys⟩ := hH y hyH hy0
  let v' := s + (-zornNorm s) • y
  have hv'q : zornNorm v' = 0 := by
    simp only [v', zornNorm_add, zornNorm_smul, zornPolar_smul_right,
      zornPolar_symm s y, hys, hyq]
    ring
  have hyv' : zornPolar y v' = 1 := by
    simp only [v', zornPolar_add_right, zornPolar_smul_right, zornPolar_self, hyq, hys]
    ring
  have hv'H : v' ∈ H := H.add_mem hs (H.smul_mem _ hyH)
  exact ⟨⟨x, v, y, v', hxq, hvq, hyq, hv'q, hxv, hyv', ⟨hxy, hvy⟩,
    ((mem_pairOrthogonal _ _ _ _).1 hv'H).2⟩, rfl, rfl⟩

end OctonionRank
