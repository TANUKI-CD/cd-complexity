module

public import OctonionRank.RankTwenty.Radical
public import OctonionRank.LowerBound.QuaternionRestriction

@[expose] public section

/-! Dimension bounds for the two raw match spaces in the singular three-space frame. -/
namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {ι : Type*}

/-- Simultaneous avoidance over an infinite field. Adapted from the
characteristic-two project's SingularThreeGenericKernels. -/
theorem avoid_forms {V : Type*} [AddCommGroup V] [Module F V] [Infinite F]
    (a : ι → V →ₗ[F] F) (J : Finset ι) (ha : ∀ i ∈ J, ∃ v, a i v ≠ 0) :
    ∃ v, ∀ i ∈ J, a i v ≠ 0 := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨v,hv⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    obtain ⟨w,hw⟩ := ha i (Finset.mem_insert_self i S)
    have hn (j : (insert i S : Finset ι)) : a j.1 v ≠ 0 ∨ a j.1 w ≠ 0 := by
      rcases Finset.mem_insert.mp j.2 with he | he
      · exact Or.inr (he.symm ▸ hw)
      · exact Or.inl (hv j.1 he)
    obtain ⟨t,ht⟩ := affine_family_avoid_zeros (fun j : (insert i S : Finset ι) => a j.1 v)
      (fun j : (insert i S : Finset ι) => a j.1 w) hn
    refine ⟨v + t • w,fun j hj => ?_⟩
    rw [map_add,map_smul,smul_eq_mul,mul_comm t]
    exact ht ⟨j,hj⟩

theorem avoid_rows [Infinite F] [Fintype ι] {n : ℕ} (a : ι → Vec n F) :
    ∃ w, ∀ i, a i ≠ 0 → dot (a i) w ≠ 0 := by
  classical
  let J := Finset.univ.filter (fun i => a i ≠ 0)
  have h (i : ι) (hi : i ∈ J) : ∃ v, dotLinear (a i) v ≠ 0 := by
    have hn := (Finset.mem_filter.mp hi).2
    obtain ⟨j,hj⟩ : ∃ j, a i j ≠ 0 := by
      by_contra! he
      exact hn (funext he)
    refine ⟨Pi.single j 1, ?_⟩
    change dot (a i) (Pi.single j 1) ≠ 0
    simpa [dot,Pi.single_apply,mul_ite] using hj
  obtain ⟨w,hw⟩ := avoid_forms (fun i => dotLinear (a i)) J h
  exact ⟨w, fun i hi => hw i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩

/-- Evaluate a list of three columns at a first input. -/
def atInput (w : Vec 3 F) : Cols F →ₗ[F] Vec 8 F :=
  ∑ j : Fin 3, w j • LinearMap.proj j

theorem atInput_apply (w : Vec 3 F) (x : Cols F) :
    atInput w x = ∑ j, w j • x j := by
  simp [atInput, LinearMap.sum_apply]

theorem dot_atInput (b : Vec 8 F) (w : Vec 3 F) (x : Cols F) :
    dot b (atInput w x) = ∑ j, w j * dot b (x j) := by
  change dotLinear b (atInput w x) = _
  rw [atInput_apply, map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

variable [Fintype ι] {a : ι → Vec 3 F} {b c : ι → Vec 8 F}

theorem match_evaluation {x : Cols F} (hx : x ∈ matchSpace a b)
    (w : Vec 3 F) (i : ι) (k : Fin 3) :
    dot (a i) w * dot (b i) (x k) = a i k * dot (b i) (atInput w x) := by
  rw [dot_atInput]
  change (∑ j, a i j * w j) * _ = _
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  linear_combination w j * mem_matches_iff.mp hx i j k

theorem Presents.four_atInput (h : Presents a b c) (h2 : (2 : F) ≠ 0)
    {x : Cols F} (hx : x ∈ matchSpace a b) (w : Vec 3 F) : IsFour (atInput w x) := by
  have hf := ((h.symmetric hx).intrinsic h2).1
  obtain ⟨h03,h04,h05,h06⟩ := hf 0
  obtain ⟨h13,h14,h15,h16⟩ := hf 1
  obtain ⟨h23,h24,h25,h26⟩ := hf 2
  simp [IsFour,atInput_apply,Fin.sum_univ_three,h03,h04,h05,h06,h13,h14,h15,h16,
    h23,h24,h25,h26]

theorem Presents.match_center (h : Presents a b c) {x : Cols F}
    (hx : x ∈ matchSpace a b) {w : Vec 3 F}
    (hw : ∀ i, a i ≠ 0 → dot (a i) w ≠ 0) (hzero : atInput w x = 0)
    (j : Fin 3) : x j = x j 7 • center F := by
  apply h.common_kernel
  intro i hi
  apply (mul_eq_zero.mp ?_).resolve_left (hw i hi)
  rw [match_evaluation hx w i j,hzero]
  simp [dot]

def firstAndLast (w : Vec 3 F) : Cols F →ₗ[F] (Vec 3 F × Vec 3 F) :=
  (leading.comp (atInput w)).prod (LinearMap.pi fun j =>
    (LinearMap.proj 7 : Vec 8 F →ₗ[F] F).comp (LinearMap.proj j : Cols F →ₗ[F] Vec 8 F))

def firstAndScalar (w : Vec 3 F) : Cols F →ₗ[F] (Vec 3 F × F) :=
  (leading.comp (atInput w)).prod ((LinearMap.proj 7).comp (atInput w))

theorem Presents.match_le_six [Infinite F] (h : Presents a b c) (h2 : (2 : F) ≠ 0) :
    finrank F (matchSpace a b) ≤ 6 := by
  obtain ⟨w,hw⟩ := avoid_rows a
  let f := (firstAndLast w).domRestrict (matchSpace a b)
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,hx⟩ hg
    have hp : leading (atInput w x) = 0 := congrArg Prod.fst hg
    have hd (j : Fin 3) : x j 7 = 0 := congrFun (congrArg Prod.snd hg) j
    have hz : atInput w x = 0 := by
      have h7 : atInput w x 7 = 0 := by simp [atInput_apply,Finset.sum_apply,hd]
      rw [isFour_eq_center (h.four_atInput h2 hx w) hp,h7,zero_smul]
    apply Subtype.ext
    change x = 0
    exact funext fun j => (h.match_center hx hw hz j).trans (by rw [hd, zero_smul]; rfl)
  have hd : finrank F (Vec 3 F × Vec 3 F) = 6 := by simp [Module.finrank_prod,Vec]
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans_eq hd

/-- If the common kernel line is detected locally, the raw upper bound drops to four. -/
theorem Presents.match_le_four [Infinite F] (h : Presents a b c) (h2 : (2 : F) ≠ 0)
    (i : ι) (hi : a i ≠ 0) (hb : b i 7 ≠ 0) : finrank F (matchSpace a b) ≤ 4 := by
  obtain ⟨w,hw⟩ := avoid_rows a
  let f := (firstAndScalar w).domRestrict (matchSpace a b)
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,hx⟩ hg
    have hp : leading (atInput w x) = 0 := congrArg Prod.fst hg
    have h7 : atInput w x 7 = 0 := congrArg Prod.snd hg
    have hz : atInput w x = 0 := by
      rw [isFour_eq_center (h.four_atInput h2 hx w) hp,h7,zero_smul]
    apply Subtype.ext
    change x = 0
    funext j
    have hj : dot (b i) (x j) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (hw i hi)
      rw [match_evaluation hx w i j,hz]
      simp [dot]
    rw [h.match_center hx hw hz j] at hj ⊢
    have hj' : b i 7 * x j 7 = 0 := by
      simpa [dot,center,Pi.single_apply,mul_ite] using hj
    rw [(mul_eq_zero.mp hj').resolve_left hb,zero_smul]
    rfl
  have hd : finrank F (Vec 3 F × F) = 4 := by simp [Module.finrank_prod,Vec]
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans_eq hd

theorem Presents.eleven [Infinite F] (h : Presents a b c) (h2 : (2 : F) ≠ 0) :
    11 ≤ Fintype.card ι := by
  have hlo := h.koszul_lower
  have hl := h.match_le_six h2
  have hr := h.swap.match_le_six h2
  rw [matches_neg] at hr
  omega

theorem Presents.eleven_silent [Infinite F] (h : Presents a b c) (h2 : (2 : F) ≠ 0)
    (hn : Fintype.card ι = 11) (i : ι) (hi : a i ≠ 0) :
    b i 7 = 0 ∧ c i 7 = 0 := by
  have hlo := h.koszul_lower
  have hl := h.match_le_six h2
  have hr := h.swap.match_le_six h2
  rw [matches_neg] at hr
  constructor
  · by_contra hb
    have hs := h.match_le_four h2 i hi hb
    omega
  · by_contra hc
    have hs := h.swap.match_le_four h2 i (by simpa using hi) hc
    rw [matches_neg] at hs
    omega

end
end OctonionRank.RankTwenty
