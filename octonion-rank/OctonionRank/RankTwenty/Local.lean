module

public import OctonionRank.RankTwenty.Koszul
public import OctonionRank.Zorn
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! A symmetric choice of coordinates on both opposing input spaces.
The restricted trilinear tensor is skew in the last two arguments.
This lets the two match spaces use the same proofs, with no sign convention
particular to characteristic two. -/

namespace OctonionRank.RankTwenty
open Module LinearMap Matrix

noncomputable section
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

abbrev Cols (F : Type*) := Fin 3 → Vec 8 F

def slices (x y : Vec 8 F) : Vec 3 F :=
  ![x 6 * y 0 - x 0 * y 6 + x 4 * y 5 - x 5 * y 4,
    x 6 * y 1 - x 1 * y 6 + x 5 * y 3 - x 3 * y 5,
    x 6 * y 2 - x 2 * y 6 + x 3 * y 4 - x 4 * y 3]

theorem slices_skew (x y : Vec 8 F) : slices x y = -slices y x := by
  funext i
  fin_cases i <;> simp [slices] <;> ring

def secondSlot (x : Vec 8 F) : Vec 8 F :=
  ![x 0, x 4, x 5, x 6, x 1, x 2, x 7, -x 3]

def thirdSlot (x : Vec 8 F) : Vec 8 F :=
  ![-x 6, x 5, -x 4, x 0, x 2, -x 1, x 3, x 7]

def firstSlot (x : Vec 3 F) : Vec 8 F :=
  ![x 0, x 1, x 2, 0, 0, 0, 0, 0]

theorem slices_eq_zorn (w : Vec 3 F) (x y : Vec 8 F) :
    dot w (slices x y) = dot (zorn (firstSlot w) (secondSlot x)) (thirdSlot y) := by
  simp [dot, Fin.sum_univ_succ, zorn, firstSlot, secondSlot, thirdSlot, slices]
  ring

/-- A labeled presentation in this frame. Covectors in all three slots are
ordinary coordinate vectors under the coordinate pairing. -/
def Presents (a : ι → Vec 3 F) (b c : ι → Vec 8 F) : Prop :=
  ∀ j : Fin 3, ∀ x y : Vec 8 F,
    slices x y j = ∑ i, a i j * dot (b i) x * dot (c i) y

variable {a : ι → Vec 3 F} {b c : ι → Vec 8 F}

theorem Presents.swap (h : Presents a b c) : Presents (-a) c b := by
  intro j x y
  rw [slices_skew, Pi.neg_apply, h, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.neg_apply]
  ring

def evalCols (b : ι → Vec 8 F) : Cols F →ₗ[F] (ι → Vec 3 F) :=
  LinearMap.pi (fun i => LinearMap.pi (fun j =>
    (dotLinear (b i)).comp (LinearMap.proj j)))

omit [Fintype ι] in
theorem evalCols_apply (b : ι → Vec 8 F) (x : Cols F) (i : ι) (j : Fin 3) :
    evalCols b x i j = dot (b i) (x j) := rfl

def matchSpace (a : ι → Vec 3 F) (b : ι → Vec 8 F) : Submodule F (Cols F) :=
  ((rowPairing a).comp (evalCols b)).ker

theorem mem_matches {x : Cols F} :
    x ∈ matchSpace a b ↔ ∀ i, a i ⨯₃ evalCols b x i = 0 := by
  rw [matchSpace, mem_ker, LinearMap.comp_apply, rowPairing_zero_iff]

theorem mem_matches_iff {x : Cols F} :
    x ∈ matchSpace a b ↔ ∀ i j k, a i j * dot (b i) (x k) = a i k * dot (b i) (x j) := by
  rw [mem_matches]
  constructor
  · intro h i j k
    have he (u : Fin 3) := congrFun (h i) u
    have h₀ := he 0
    have h₁ := he 1
    have h₂ := he 2
    simp [cross_apply, evalCols_apply, sub_eq_zero] at h₀ h₁ h₂
    fin_cases j <;> fin_cases k <;> first | rfl | exact h₀ | exact h₁ | exact h₂ | exact h₀.symm | exact h₁.symm | exact h₂.symm
  · intro h i
    funext j
    fin_cases j <;> simp [cross_apply, evalCols_apply, sub_eq_zero] <;> apply h

@[simp] theorem matches_neg (a : ι → Vec 3 F) (b : ι → Vec 8 F) :
    matchSpace (-a) b = matchSpace a b := by
  ext x
  simp [mem_matches_iff]

def SymmetricCols (x : Cols F) : Prop :=
  ∀ j k : Fin 3, ∀ y, slices (x k) y j = slices (x j) y k

theorem Presents.symmetric {x : Cols F} (h : Presents a b c) (hx : x ∈ matchSpace a b) :
    SymmetricCols x := by
  intro j k y
  rw [h, h]
  apply Finset.sum_congr rfl
  intro i _
  rw [mem_matches_iff.mp hx i j k]

theorem Presents.symmetric_right {x : Cols F} (h : Presents a b c) (hx : x ∈ matchSpace a c) :
    SymmetricCols x :=
  h.swap.symmetric (by rwa [matches_neg])

def kernelCols (v : Vec 9 F) : Cols F :=
  ![![v 0,v 1,v 2,0,0,0,0,v 6], ![v 1,v 3,v 4,0,0,0,0,v 7],
     ![v 2,v 4,v 5,0,0,0,0,v 8]]

def kernelMap : Vec 9 F →ₗ[F] Cols F where
  toFun := kernelCols
  map_add' u v := by funext i j; fin_cases i <;> fin_cases j <;> simp [kernelCols]
  map_smul' s v := by funext i j; fin_cases i <;> fin_cases j <;> simp [kernelCols]

def readKernel (x : Cols F) : Vec 9 F :=
  ![x 0 0,x 0 1,x 0 2,x 1 1,x 1 2,x 2 2,x 0 7,x 1 7,x 2 7]

theorem kernelMap_inj : Function.Injective (kernelMap (F := F)) := by
  have h : Function.LeftInverse readKernel (kernelMap (F := F)) := by
    intro v
    funext i
    fin_cases i <;> simp [readKernel, kernelMap, kernelCols]
  exact h.injective

theorem kernelMap_sym (v : Vec 9 F) : SymmetricCols (kernelMap v) := by
  intro j k y
  fin_cases j <;> fin_cases k <;> simp [kernelMap,kernelCols,slices]

def koszul (a : ι → Vec 3 F) (b c : ι → Vec 8 F) : Cols F →ₗ[F] Dual F (Cols F) :=
  (evalCols c).dualMap.comp ((rowPairing a).comp (evalCols b))

theorem Presents.koszul_apply (h : Presents a b c) (x y : Cols F) :
    koszul a b c x y =
      (slices (x 2) (y 0) 1 - slices (x 1) (y 0) 2) +
      (slices (x 0) (y 1) 2 - slices (x 2) (y 1) 0) +
      (slices (x 1) (y 2) 0 - slices (x 0) (y 2) 1) := by
  change rowPairing a (evalCols b x) (evalCols c y) = _
  rw [rowPairing_apply]
  unfold Presents at h
  simp only [h, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.vec3_dotProduct]
  simp [cross_apply, evalCols_apply]
  ring

theorem Presents.koszul_kernel (h : Presents a b c) :
    9 ≤ finrank F (koszul a b c).ker := by
  have hle : (kernelMap (F := F)).range ≤ (koszul a b c).ker := by
    rintro _ ⟨v,rfl⟩
    apply mem_ker.mpr
    apply LinearMap.ext
    intro y
    have hv := kernelMap_sym v
    rw [h.koszul_apply, hv 1 2, hv 2 0, hv 0 1]
    simp
  have hr := Submodule.finrank_mono hle
  rw [finrank_range_of_inj kernelMap_inj] at hr
  simpa [Vec] using hr

theorem Presents.koszul_lower (h : Presents a b c) :
    33 ≤ finrank F (matchSpace a b) + finrank F (matchSpace a c) + 2 * Fintype.card ι := by
  have hpack := kernel_packing (rowPairing a) (rowPairing_skew a) (evalCols b) (evalCols c)
  change finrank F (koszul a b c).ker + finrank F (Cols F) ≤
    finrank F (matchSpace a b) + finrank F (matchSpace a c) + finrank F (rowPairing a).range at hpack
  have hd : finrank F (Cols F) = 24 := by
    rw [Module.finrank_pi_fintype]
    simp [Vec]
  have h₁ := h.koszul_kernel
  have h₂ := rowPairing_rank_le a
  omega

end
end OctonionRank.RankTwenty
