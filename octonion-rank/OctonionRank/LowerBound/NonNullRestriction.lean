module

public import OctonionRank.LowerBound.TangentRestriction
public import OctonionRank.Reductions.Capacity
public import Mathlib.Tactic.Abel

@[expose] public section

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {n r : ℕ}

theorem firstFactors_restriction_separate
    (W : Matrix (Fin 8) (Fin n) F) (hW : Function.Injective W.mulVecLin)
    (d : Decomposition (restrictTensor zornTensor W) r) {x : Vec n F} (hx : x ≠ 0) :
    ∃ i, dot (d.a i) x ≠ 0 := by
  by_contra! h
  have he := d.eval_eq x zornOne
  rw [eval_restrictTensor, eval_zornTensor, zorn_one_right] at he
  have hz : W.mulVecLin x = 0 := by
    change W.mulVec x = 0
    rw [he]
    funext o
    simp [h]
  exact hx (hW (hz.trans (map_zero _).symm))

theorem exists_nonnul_label_hyperplane
    (W : Matrix (Fin 8) (Fin n) F) (hW : Function.Injective W.mulVecLin) (hn : 3 ≤ n)
    (d : Decomposition (restrictTensor zornTensor W) r) (x : Vec n F)
    (hx : zornNorm (W.mulVec x) ≠ 0) :
    ∃ i, d.a i ≠ 0 ∧ ∃ y, dot (d.a i) y = 0 ∧ zornNorm (W.mulVec y) ≠ 0 := by
  by_contra! h
  let L := W.mulVecLin
  have hSep := fun (v : Vec n F) (hv : v ≠ 0) => firstFactors_restriction_separate W hW d hv
  have hDim : finrank F (Vec n F) = n := by simp [Module.finrank_fintype_fun_eq_card]
  have hx0 : x ≠ 0 := by
    intro h0
    exact hx (by simp [h0, zornNorm])
  obtain ⟨i, hi⟩ := hSep x hx0
  let f := dotLinear (d.a i)
  have hf : f x ≠ 0 := hi
  have hDim1 : finrank F F < finrank F (Vec n F) := by rw [hDim, Module.finrank_self]; omega
  obtain ⟨x₂, hx₂, hx₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hDim1)
  obtain ⟨j, hj⟩ := hSep x₂ hx₂0
  let g := dotLinear (d.a j)
  have hg : g x₂ ≠ 0 := hj
  have hDim2 : finrank F (F × F) < finrank F (Vec n F) := by
    rw [hDim, Module.finrank_prod, Module.finrank_self]
    omega
  obtain ⟨x₃, hx₃, hx₃0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f.prod g) hDim2)
  obtain ⟨k, hk⟩ := hSep x₃ hx₃0
  let l := dotLinear (d.a k)
  have hl : l x₃ ≠ 0 := hk
  have h₂f : f x₂ = 0 := hx₂
  have h₃ : (f x₃, g x₃) = (0, 0) := hx₃
  have h₃f : f x₃ = 0 := congrArg Prod.fst h₃
  have h₃g : g x₃ = 0 := congrArg Prod.snd h₃
  have hfa : d.a i ≠ 0 := by intro he; exact hi (by simp [he, dot])
  have hga : d.a j ≠ 0 := by intro he; exact hj (by simp [he, dot])
  have hla : d.a k ≠ 0 := by intro he; exact hk (by simp [he, dot])
  have hF (v : Vec n F) (hv : f v = 0) : zornNorm (L v) = 0 := h i hfa v hv
  have hG (v : Vec n F) (hv : g v = 0) : zornNorm (L v) = 0 := h j hga v hv
  have hL (v : Vec n F) (hv : l v = 0) : zornNorm (L v) = 0 := h k hla v hv
  have hTri (a b c : F) : ∃ v, f v = a ∧ g v = b ∧ l v = c := by
    let v₁ := (a / f x) • x
    let v₂ := v₁ + ((b - g v₁) / g x₂) • x₂
    let v₃ := v₂ + ((c - l v₂) / l x₃) • x₃
    have h1 : f v₁ = a := by
      change f ((a / f x) • x) = a
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hf]
    have h2f : f v₂ = a := by
      change f (v₁ + ((b - g v₁) / g x₂) • x₂) = a
      simp only [map_add, map_smul, h₂f, smul_zero, add_zero, h1]
    have h2g : g v₂ = b := by
      change g (v₁ + ((b - g v₁) / g x₂) • x₂) = b
      simp only [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hg, add_sub_cancel]
    refine ⟨v₃, ?_, ?_, ?_⟩
    · change f (v₂ + ((c - l v₂) / l x₃) • x₃) = a
      simp only [map_add, map_smul, h₃f, smul_zero, add_zero, h2f]
    · change g (v₂ + ((c - l v₂) / l x₃) • x₃) = b
      simp only [map_add, map_smul, h₃g, smul_zero, add_zero, h2g]
    · change l (v₂ + ((c - l v₂) / l x₃) • x₃) = c
      simp only [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hl, add_sub_cancel]
  obtain ⟨v₁, hf₁, hg₁, hl₁⟩ := hTri (f x) 0 0
  obtain ⟨v₂, hf₂, hg₂, hl₂⟩ := hTri 0 (g x) 0
  let v₃ := x - v₁ - v₂
  have hf₃ : f v₃ = 0 := by
    change f (x - v₁ - v₂) = 0
    rw [map_sub, map_sub, hf₁, hf₂, sub_self, sub_zero]
  have hg₃ : g v₃ = 0 := by
    change g (x - v₁ - v₂) = 0
    rw [map_sub, map_sub, hg₁, hg₂, sub_zero, sub_self]
  have hq₁ := hG v₁ hg₁
  have hq₂ := hF v₂ hf₂
  have hq₃ := hF v₃ hf₃
  have hq₁₂ := hL (v₁ + v₂) (by rw [map_add, hl₁, hl₂, add_zero])
  have hq₁₃ := hG (v₁ + v₃) (by rw [map_add, hg₁, hg₃, add_zero])
  have hq₂₃ := hF (v₂ + v₃) (by rw [map_add, hf₂, hf₃, add_zero])
  have hp₁₃ : zornPolar (L v₁) (L v₃) = 0 := by
    rw [map_add, zornNorm_add, hq₁, hq₃, zero_add, zero_add] at hq₁₃
    exact hq₁₃
  have hp₂₃ : zornPolar (L v₂) (L v₃) = 0 := by
    rw [map_add, zornNorm_add, hq₂, hq₃, zero_add, zero_add] at hq₂₃
    exact hq₂₃
  have hsum : v₁ + v₂ + v₃ = x := by
    dsimp only [v₃]
    abel
  apply hx
  change zornNorm (L x) = 0
  rw [← hsum, map_add L, zornNorm_add, hq₁₂, hq₃, map_add L, zornPolar_add_left, hp₁₃, hp₂₃]
  ring

theorem zorn_nonnul_inductive_restriction_lower
    (base offset : ℕ) (hb : 2 ≤ base)
    (P : Submodule F (Vec 8 F) → Prop)
    (hMono : ∀ {U V}, U ≤ V → P V → P U)
    (hBase : ∀ (W : Matrix (Fin 8) (Fin base) F),
      Function.Injective W.mulVecLin → P W.mulVecLin.range →
      (∃ x, zornNorm (W.mulVec x) ≠ 0) →
      base + offset ≤ tensorRank (restrictTensor zornTensor W))
    (n : ℕ) (W : Matrix (Fin 8) (Fin n) F) (hW : Function.Injective W.mulVecLin)
    (hP : P W.mulVecLin.range) (hn : base ≤ n)
    (x : Vec n F) (hx : zornNorm (W.mulVec x) ≠ 0) :
    n + offset ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) W) := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
      let T := restrictTensor (zornTensor : Tensor 8 8 8 F) W
      by_cases hn' : base ≤ n
      · obtain ⟨d⟩ := rank_hasDecomposition T
        obtain ⟨i, hi, y, hy, hyq⟩ := exists_nonnul_label_hyperplane W hW (by omega) d x hx
        let f := dotLinear (d.a i)
        have hf : f ≠ 0 := by
          intro h0
          apply hi
          funext j
          have hz := LinearMap.congr_fun h0 (Pi.single j 1)
          change dot (d.a i) (Pi.single j 1) = 0 at hz
          simpa [dot, Pi.single_apply, mul_ite] using hz
        have hDim := Module.Dual.finrank_ker_add_one_of_ne_zero hf
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hDim
        have hd : finrank F f.ker = n := by omega
        let B := Module.finBasisOfFinrankEq F f.ker hd
        let K : Vec n F →ₗ[F] Vec (n + 1) F := f.ker.subtype.comp B.equivFun.symm.toLinearMap
        let A : Matrix (Fin (n + 1)) (Fin n) F := LinearMap.toMatrix' K
        have hA : A.mulVecLin = K := Matrix.toLin'_toMatrix' K
        have hK : Function.Injective K := Subtype.val_injective.comp B.equivFun.symm.injective
        have hWA : Function.Injective (W * A).mulVecLin := by
          rw [Matrix.mulVecLin_mul, hA]
          exact hW.comp hK
        let s := B.equivFun ⟨y, hy⟩
        have hAy : A.mulVec s = y := by
          rw [← Matrix.mulVecLin_apply, hA]
          exact congrArg Subtype.val (B.equivFun.symm_apply_apply ⟨y, hy⟩)
        have hq : zornNorm ((W * A).mulVec s) ≠ 0 := by
          rw [← Matrix.mulVec_mulVec, hAy]
          exact hyq
        have hPA : P (W * A).mulVecLin.range := by
          apply hMono _ hP
          rw [Matrix.mulVecLin_mul]
          exact LinearMap.range_comp_le_range _ _
        have hLower := ih (W * A) hWA hPA hn' s hq
        rw [← restrictTensor_mul] at hLower
        have hKilled : i ∈ killedTerms d A := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
          change f (A.col j) = 0
          rw [← Matrix.mulVec_single_one, ← Matrix.mulVecLin_apply, hA]
          exact (B.equivFun.symm (Pi.single j 1)).2
        have hCap := capacity_inequality d A (n + offset) hLower
        have hPos := Finset.card_pos.mpr ⟨i, hKilled⟩
        change n + 1 + offset ≤ tensorRank T
        omega
      · have hd : n + 1 = base := by omega
        revert W x
        rw [hd]
        intro W hW hP x hx
        exact hBase W hW hP ⟨x, hx⟩

theorem zorn_nonnul_injective_restriction_lower [IsAlgClosed F] (n : ℕ)
    (W : Matrix (Fin 8) (Fin n) F) (hW : Function.Injective W.mulVecLin) (hn : 3 ≤ n)
    (x : Vec n F) (hx : zornNorm (W.mulVec x) ≠ 0) :
    n + 9 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) W) := by
  refine zorn_nonnul_inductive_restriction_lower 3 9 (by decide) (fun _ => True)
    (fun _ _ => trivial) ?_ n W hW trivial hn x hx
  rintro W hW - ⟨x, hx⟩
  have hDim : 3 ≤ finrank F (LinearMap.range W.mulVecLin) := by
    rw [LinearMap.finrank_range_of_inj hW, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact zorn_nonnull_three_restriction_lower W hDim (W.mulVec x) ⟨x, rfl⟩ hx

theorem zorn_polarZero_nonnul_injective_restriction_lower [IsAlgClosed F] (n : ℕ)
    (W : Matrix (Fin 8) (Fin n) F) (hW : Function.Injective W.mulVecLin) (hn : 2 ≤ n)
    (hPolar : ∀ x ∈ W.mulVecLin.range, ∀ y ∈ W.mulVecLin.range, zornPolar x y = 0)
    (x : Vec n F) (hx : zornNorm (W.mulVec x) ≠ 0) :
    n + 10 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) W) := by
  refine zorn_nonnul_inductive_restriction_lower 2 10 (by decide)
    (fun U => ∀ x ∈ U, ∀ y ∈ U, zornPolar x y = 0)
    (fun h hV x hx y hy => hV x (h hx) y (h hy)) ?_ n W hW hPolar hn x hx
  rintro W hW hPolar ⟨x, hx⟩
  let U := W.mulVecLin.range
  have hDim : 2 ≤ finrank F U := by
    rw [LinearMap.finrank_range_of_inj hW, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨p, hp, hp0, hpq⟩ := zorn_exists_null_of_finrank_ge_two U hDim
  have hxU : W.mulVec x ∈ U := ⟨x, rfl⟩
  have hIncl : (zornTangentColumns (W.mulVec x) p).mulVecLin.range ≤ U := by
    rw [Matrix.range_mulVecLin]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hxU
    · exact hp
  exact (zorn_tangent_pair_restriction_lower hx hp0 hpq (hPolar _ hxU _ hp)).trans
    (tensorRank_restrict_le_of_range_le zornTensor W _ hIncl)

end OctonionRank
