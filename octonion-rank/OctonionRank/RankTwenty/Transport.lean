module

public import OctonionRank.LowerBound.HyperbolicFrames
public import OctonionRank.LowerBound.ModeSymmetry
public import OctonionRank.LowerBound.QuaternionRestriction

@[expose] public section

/-! Characteristic-independent reflection transport from the sibling
characteristic-two project, ReflectionRestrictions and SingularTransport.
Only their general parts are needed. The characteristic-two statement
about the canonical four-space is not imported. -/

namespace OctonionRank.RankTwenty

variable {F : Type*} [Field F] {n : ℕ}

theorem zorn_restriction_rank_le_of_reflection
    (W V : Matrix (Fin 8) (Fin n) F) (a : Vec 8 F) (ha : zornNorm a ≠ 0)
    (h : ∀ x, V.mulVec x = zornReflection a (W.mulVec x)) :
    tensorRank (restrictTensor zornTensor W) ≤ tensorRank (restrictTensor zornTensor V) := by
  let U := LinearMap.toMatrix' (zornConjugateLinear.comp W.mulVecLin)
  have hU (x : Vec n F) : U.mulVec x = zornConjugate (W.mulVec x) := by
    change (LinearMap.toMatrix' (zornConjugateLinear.comp W.mulVecLin)).mulVec x = _
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hV (x : Vec n F) : V.mulVec x = (zornNormalizedMoufang a ha).first (U.mulVec x) := by
    rw [h, hU, zornReflection_first _ _ ha]
  exact (zorn_restriction_rank_le_of_conjugate W U hU).trans
    (zorn_restriction_rank_le_of_autotopy U V (zornNormalizedMoufang a ha) hV)

theorem zorn_restriction_rank_le_of_reflectionProduct
    (l : List (Vec 8 F)) (hN : ∀ a ∈ l, zornNorm a ≠ 0)
    (W V : Matrix (Fin 8) (Fin n) F)
    (h : ∀ x, V.mulVec x = zornReflectionProduct l (W.mulVec x)) :
    tensorRank (restrictTensor zornTensor W) ≤ tensorRank (restrictTensor zornTensor V) := by
  induction l generalizing W V with
  | nil =>
      have hEq : V = W := by
        apply Matrix.ext_of_mulVec_single
        intro j
        exact h (Pi.single j 1)
      rw [hEq]
  | cons a l ih =>
      let A := LinearMap.toMatrix' ((zornReflectionLinear a).comp W.mulVecLin)
      have hA (x : Vec n F) : A.mulVec x = zornReflection a (W.mulVec x) := by
        change (LinearMap.toMatrix' ((zornReflectionLinear a).comp W.mulVecLin)).mulVec x = _
        rw [LinearMap.toMatrix'_mulVec]
        exact zornReflectionLinear_apply a _
      have hRest (x : Vec n F) : V.mulVec x = zornReflectionProduct l (A.mulVec x) := by
        rw [hA]
        exact h x
      exact (zorn_restriction_rank_le_of_reflection W A a (hN a (by simp)) hA).trans
        (ih (fun b hb => hN b (by simp [hb])) A V hRest)

open Module



theorem zornPolar_eq_zero_of_totallySingular {S : Submodule F (Vec 8 F)}
    (hS : ∀ x ∈ S, zornNorm x = 0) {x y : Vec 8 F} (hx : x ∈ S) (hy : y ∈ S) :
    zornPolar x y = 0 := by
  have h := zornNorm_polar x y
  simpa [hS _ hx, hS _ hy, hS _ (S.add_mem hx hy)] using h.symm

theorem singular_pairOrthogonal_finrank {S W : Submodule F (Vec 8 F)} {v w : Vec 8 F}
    (hSW : S ≤ W) (hS : ∀ x ∈ S, zornNorm x = 0) (hv : v ∈ S)
    (hvw : zornPolar v w = 1) :
    finrank F ↥(S ⊓ pairOrthogonal W v w) + 1 = finrank F S := by
  let f := (zornPolarForm w).domRestrict S
  have hwv : zornPolar w v = 1 := (zornPolar_symm w v).trans hvw
  have hsurj : Function.Surjective f := by
    intro a
    refine ⟨⟨a • v, S.smul_mem a hv⟩, ?_⟩
    change zornPolar w (a • v) = a
    rw [zornPolar_smul_right, hwv, mul_one]
  let g : ↥(S ⊓ pairOrthogonal W v w) →ₗ[F] f.ker := {
    toFun := fun x => ⟨⟨x, x.2.1⟩, x.2.2.2.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hbij : Function.Bijective g := by
    constructor
    · intro x y h
      exact Subtype.ext (congrArg (fun z : f.ker => z.1.1) h)
    · intro y
      have hy : y.1.1 ∈ S := y.1.2
      refine ⟨⟨y.1.1, hy, hSW hy, zornPolar_eq_zero_of_totallySingular hS hv hy, y.2⟩, rfl⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    ← (LinearEquiv.ofBijective g hbij).finrank_eq, add_comm] at h
  exact h

theorem zorn_reflectionProduct_maps_singular_subspaces (W S T : Submodule F (Vec 8 F))
    (hW : ZornPolarRegular W) (hSW : S ≤ W) (hTW : T ≤ W)
    (hS : ∀ x ∈ S, zornNorm x = 0) (hT : ∀ x ∈ T, zornNorm x = 0)
    (hDim : finrank F S = finrank F T) :
    ∃ l : List (Vec 8 F), (∀ a ∈ l, a ∈ W ∧ zornNorm a ≠ 0) ∧
      S.map (zornReflectionProductLinear l) = T := by
  have aux (n : ℕ) (hn : finrank F S = n) :
      ∃ l : List (Vec 8 F), (∀ a ∈ l, a ∈ W ∧ zornNorm a ≠ 0) ∧
        ∀ x ∈ S, zornReflectionProduct l x ∈ T := by
    induction n using Nat.strong_induction_on generalizing W S T with
    | h n ih =>
      by_cases hZero : S = ⊥
      · refine ⟨[], by simp, fun x hx => ?_⟩
        have hx0 : x = 0 := by simpa [hZero] using hx
        simp [hx0, zornReflectionProduct]
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZero
      have hNe : T ≠ ⊥ := by
        intro h
        apply hZero
        apply Submodule.finrank_eq_zero.mp
        rw [hDim, h, finrank_bot]
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNe
      obtain ⟨l₁, h₁, huv⟩ :=
        zorn_reflectionProduct_maps_null hW (hSW hu) (hTW hv) hu0 hv0 (hS u hu) (hT v hv)
      have hN₁ (a : Vec 8 F) (ha : a ∈ l₁) := (h₁ a ha).2
      let A := S.map (zornReflectionProductLinear l₁)
      have hvA : v ∈ A :=
        ⟨u, hu, (zornReflectionProductLinear_apply l₁ u).trans huv⟩
      have hAW : A ≤ W := by
        rintro _ ⟨x, hx, rfl⟩
        rw [zornReflectionProductLinear_apply]
        exact reflectionProduct_mem l₁ (hSW hx) (fun a ha => (h₁ a ha).1)
      have hA (x : Vec 8 F) (hx : x ∈ A) : zornNorm x = 0 := by
        obtain ⟨y, hy, rfl⟩ := hx
        rw [zornReflectionProductLinear_apply, reflectionProduct_norm l₁ y hN₁]
        exact hS y hy
      have hDimA : finrank F A = finrank F S :=
        (Submodule.equivMapOfInjective _ (zornReflectionProductLinear_injective l₁ hN₁) S).finrank_eq.symm
      obtain ⟨w₀, hw₀, hvw₀⟩ := hW v (hTW hv) hv0
      let w := w₀ + (-zornNorm w₀) • v
      have hw : w ∈ W := W.add_mem hw₀ (W.smul_mem _ (hTW hv))
      have hwq : zornNorm w = 0 := by
        rw [show w = w₀ + (-zornNorm w₀) • v from rfl, zornNorm_add, zornNorm_smul,
          zornPolar_smul_right, zornPolar_symm w₀ v, hvw₀, hT v hv]
        ring
      have hvw : zornPolar v w = 1 := by
        change zornPolar v (w₀ + (-zornNorm w₀) • v) = 1
        rw [zornPolar_add_right, zornPolar_smul_right, zornPolar_self, hT v hv, hvw₀]
        ring
      let H := pairOrthogonal W v w
      have hH : ZornPolarRegular H := pairOrthogonal_regular hW (hTW hv) hw (hT v hv) hwq hvw
      have hA' := singular_pairOrthogonal_finrank hAW hA hvA hvw
      have hT' := singular_pairOrthogonal_finrank hTW hT hv hvw
      obtain ⟨l₂, h₂, hMap⟩ := ih (finrank F ↥(A ⊓ H)) (by
        change finrank F ↥(A ⊓ H) + 1 = finrank F A at hA'
        omega) H (A ⊓ H) (T ⊓ H)
        hH inf_le_right inf_le_right (fun x hx => hA x hx.1) (fun x hx => hT x hx.1)
        (by
          change finrank F ↥(A ⊓ H) + 1 = finrank F A at hA'
          change finrank F ↥(T ⊓ H) + 1 = finrank F T at hT'
          omega) rfl
      refine ⟨l₁ ++ l₂, ?_, ?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact h₁ a ha
        · exact ⟨((h₂ a ha).1).1, (h₂ a ha).2⟩
      · intro x hx
        rw [reflectionProduct_append]
        let y := zornReflectionProduct l₁ x
        have hy : y ∈ A := ⟨x, hx, zornReflectionProductLinear_apply l₁ x⟩
        let s := zornPolar w y
        let z := y - s • v
        have hzA : z ∈ A := A.sub_mem hy (A.smul_mem s hvA)
        have hzH : z ∈ H := by
          refine (mem_pairOrthogonal W v w z).2 ⟨hAW hzA,
            zornPolar_eq_zero_of_totallySingular hA hvA hzA, ?_⟩
          have hwv : zornPolar w v = 1 := (zornPolar_symm w v).trans hvw
          change zornPolar w (y - s • v) = 0
          rw [zornPolar_sub_right, zornPolar_smul_right, hwv, mul_one, sub_self]
        have hFix : zornReflectionProduct l₂ v = v := by
          apply reflectionProduct_fixes
          intro a ha
          rw [zornPolar_symm]
          exact ((h₂ a ha).1).2.1
        have hzT : zornReflectionProduct l₂ z ∈ T := (hMap z ⟨hzA, hzH⟩).1
        have hyz : y = z + s • v := (sub_add_cancel y (s • v)).symm
        change zornReflectionProduct l₂ y ∈ T
        rw [← zornReflectionProductLinear_apply, hyz, map_add, map_smul,
          zornReflectionProductLinear_apply, zornReflectionProductLinear_apply, hFix]
        exact T.add_mem hzT (T.smul_mem s hv)
  obtain ⟨l, h, hMap⟩ := aux (finrank F S) rfl
  refine ⟨l, h, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [zornReflectionProductLinear_apply]
    exact hMap x hx
  · rw [← (Submodule.equivMapOfInjective _
      (zornReflectionProductLinear_injective l (fun a ha => (h a ha).2)) S).finrank_eq, hDim]

/-- The two ordinary restriction ranks agree for any totally singular
subspaces of the same dimension, even with redundant parametrizations. -/
theorem zorn_singular_restriction_rank_le {m n : ℕ}
    (W : Matrix (Fin 8) (Fin m) F) (V : Matrix (Fin 8) (Fin n) F)
    (hW : ∀ x, zornNorm (W.mulVec x) = 0) (hV : ∀ x, zornNorm (V.mulVec x) = 0)
    (hDim : finrank F (LinearMap.range W.mulVecLin) = finrank F (LinearMap.range V.mulVecLin)) :
    tensorRank (restrictTensor zornTensor W) ≤ tensorRank (restrictTensor zornTensor V) := by
  have hReg : ZornPolarRegular (⊤ : Submodule F (Vec 8 F)) := by
    intro x _ hx
    obtain ⟨y, hy⟩ := exists_polar_eq_one hx
    exact ⟨y, Submodule.mem_top, hy⟩
  obtain ⟨l, hl, hlMap⟩ := zorn_reflectionProduct_maps_singular_subspaces
    ⊤ (LinearMap.range W.mulVecLin) (LinearMap.range V.mulVecLin)
    hReg le_top le_top (by rintro _ ⟨x, rfl⟩; exact hW x)
    (by rintro _ ⟨x, rfl⟩; exact hV x) hDim
  let P := LinearMap.toMatrix' ((zornReflectionProductLinear l).comp W.mulVecLin)
  have hP (x : Vec m F) : P.mulVec x = zornReflectionProduct l (W.mulVec x) := by
    change (LinearMap.toMatrix' ((zornReflectionProductLinear l).comp W.mulVecLin)).mulVec x = _
    rw [LinearMap.toMatrix'_mulVec]
    exact zornReflectionProductLinear_apply l _
  apply (zorn_restriction_rank_le_of_reflectionProduct l (fun a ha => (hl a ha).2) W P hP).trans
  apply tensorRank_restrict_le_of_range_le _ _ _
  rw [← hlMap]
  rintro _ ⟨x, rfl⟩
  exact ⟨W.mulVec x, ⟨x, rfl⟩, (zornReflectionProductLinear_apply l _).trans (hP x).symm⟩

end OctonionRank.RankTwenty
