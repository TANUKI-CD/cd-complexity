module

public import OctonionRank.RankTwenty.Local

@[expose] public section

/-! The radical of the intrinsic pairing and its common kernel line.
The division by two below is the step that fails in characteristic two. -/
namespace OctonionRank.RankTwenty
open Module LinearMap

noncomputable section
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]
variable {a : ι → Vec 3 F} {b c : ι → Vec 8 F}

def IsFour (v : Vec 8 F) : Prop :=
  v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 ∧ v 6 = 0

def leading : Vec 8 F →ₗ[F] Vec 3 F where
  toFun v := ![v 0,v 1,v 2]
  map_add' u v := by funext i; fin_cases i <;> simp
  map_smul' r v := by funext i; fin_cases i <;> simp

def center (F : Type*) [Field F] : Vec 8 F := Pi.single 7 1

theorem isFour_eq_center {v : Vec 8 F} (hv : IsFour v) (h : leading v = 0) :
    v = v 7 • center F := by
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hv
  have h₀ : v 0 = 0 := congrFun h 0
  have h₁ : v 1 = 0 := congrFun h 1
  have h₂ : v 2 = 0 := congrFun h 2
  funext i
  fin_cases i <;> simp [center, h₀,h₁,h₂,h₃,h₄,h₅,h₆]

theorem SymmetricCols.intrinsic (h2 : (2 : F) ≠ 0) {x : Cols F}
    (h : SymmetricCols x) :
    (∀ i, IsFour (x i)) ∧ (∀ i j : Fin 3, leading (x i) j = leading (x j) i) := by
  have e01 (k : Fin 8) := h 0 1 (Pi.single k 1)
  have e02 (k : Fin 8) := h 0 2 (Pi.single k 1)
  have e12 (k : Fin 8) := h 1 2 (Pi.single k 1)
  have h01 := e01 0
  have h02 := e01 1
  have h03 := e02 0
  have h04 := e01 3
  have h05 := e01 4
  have h06 := e02 3
  have h07 := e02 5
  have h08 := e12 4
  have h09 := e12 5
  have h10 := e01 5
  have h11 := e02 4
  have h12 := e12 3
  have h13 := e01 6
  have h14 := e02 6
  have h15 := e12 6
  simp [slices] at h01 h02 h03 h04 h05 h06 h07 h08 h09 h10 h11 h12 h13 h14 h15
  have hx : x 0 3 = 0 := by
    apply (mul_eq_zero.mp (show 2 * x 0 3 = 0 by
      linear_combination h10 - h11 - h12)).resolve_left h2
  rw [hx] at h10 h11
  simp at h10 h11
  constructor
  · intro i
    fin_cases i <;> simp [IsFour,h01,←h02,h03,←h04,h05,h06,h07,←h08,h09,h10,h11,hx]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [leading,h13,h14,h15]

theorem SymmetricCols.reconstruct (h2 : (2 : F) ≠ 0) {x : Cols F}
    (h : SymmetricCols x) : kernelMap (readKernel x) = x := by
  obtain ⟨hv,hs⟩ := h.intrinsic h2
  have h0 := hv 0
  have h1 := hv 1
  have h2' := hv 2
  have h10 := hs 1 0
  have h20 := hs 2 0
  have h21 := hs 2 1
  simp [leading] at h10 h20 h21
  obtain ⟨h03,h04,h05,h06⟩ := h0
  obtain ⟨h13,h14,h15,h16⟩ := h1
  obtain ⟨h23,h24,h25,h26⟩ := h2'
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [kernelMap,kernelCols,readKernel,h10,h20,h21,h03,h04,h05,h06,h13,h14,h15,h16,
      h23,h24,h25,h26]

theorem Presents.koszul_kernel_iff (h : Presents a b c) (x : Cols F) :
    x ∈ (koszul a b c).ker ↔ SymmetricCols x := by
  rw [mem_ker]
  constructor
  · intro hx
    have hv (y : Cols F) := DFunLike.congr_fun hx y
    intro j k z
    have h0 := hv ![z,0,0]
    have h1 := hv ![0,z,0]
    have h2 := hv ![0,0,z]
    have hz (x : Vec 8 F) (j : Fin 3) : slices x 0 j = 0 := by
      fin_cases j <;> simp [slices]
    simp [h.koszul_apply,hz,sub_eq_zero] at h0 h1 h2
    fin_cases j <;> fin_cases k <;>
      first | rfl | exact h0 | exact h1 | exact h2 | exact h0.symm | exact h1.symm | exact h2.symm
  · intro hx
    apply LinearMap.ext
    intro y
    rw [h.koszul_apply, hx 1 2, hx 2 0, hx 0 1]
    simp

theorem Presents.koszul_rank (h : Presents a b c) (h2 : (2 : F) ≠ 0) :
    finrank F (koszul a b c).range = 15 := by
  have hker : (koszul a b c).ker = (kernelMap (F := F)).range := by
    ext x
    rw [h.koszul_kernel_iff]
    constructor
    · intro hx
      exact ⟨readKernel x, hx.reconstruct h2⟩
    · rintro ⟨v,rfl⟩
      exact kernelMap_sym v
  have hd : finrank F (Cols F) = 24 := by
    rw [Module.finrank_pi_fintype]
    simp [Vec]
  have h9 : finrank F (Vec 9 F) = 9 := by simp [Vec]
  have hr := (koszul a b c).finrank_range_add_finrank_ker
  rw [hd, hker, finrank_range_of_inj kernelMap_inj, h9] at hr
  omega

theorem slices_center {x : Vec 8 F} (h : ∀ j y, slices x y j = 0) :
    x = x 7 • center F := by
  have h0 := h 0 (Pi.single 6 1)
  have h1 := h 1 (Pi.single 6 1)
  have h2 := h 2 (Pi.single 6 1)
  have h3 := h 1 (Pi.single 5 1)
  have h4 := h 0 (Pi.single 5 1)
  have h5 := h 0 (Pi.single 4 1)
  have h6 := h 0 (Pi.single 0 1)
  simp [slices] at h0 h1 h2 h3 h4 h5 h6
  funext i
  fin_cases i <;> simp [center, h0,h1,h2,h3,h4,h5,h6]

theorem Presents.common_kernel (h : Presents a b c) {x : Vec 8 F}
    (hx : ∀ i, a i ≠ 0 → dot (b i) x = 0) : x = x 7 • center F := by
  apply slices_center
  intro j y
  rw [h]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : a i = 0
  · simp [hi]
  · simp [hx i hi]

end
end OctonionRank.RankTwenty
