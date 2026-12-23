module

public import OctonionRank.Reductions.SliceSupport
public import OctonionRank.Reductions.Restriction

@[expose] public section

namespace OctonionRank

open Module

variable {F : Type*} [Field F] {n : ℕ} {ι : Type*}

/-- Annihilator of the vectors indexed by the supplied label set, under the
coordinate pairing. -/
def labelKernel (v : ι → Vec n F) (S : Finset ι) : Submodule F (Vec n F) :=
  LinearMap.ker (Matrix.mulVecLin (fun i j => v i.1 j : Matrix ↥S (Fin n) F))

theorem mem_labelKernel (v : ι → Vec n F) (S : Finset ι) (x : Vec n F) :
    x ∈ labelKernel v S ↔ ∀ i ∈ S, dot (v i) x = 0 := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    apply LinearMap.mem_ker.mpr
    funext i
    exact h i.1 i.2

theorem labelKernel_finrank (v : ι → Vec n F) (S : Finset ι) :
    finrank F (labelKernel v S) + finrank F (labelSpan (F := F) v S) = n := by
  let M : Matrix ↥S (Fin n) F := fun i j => v i.1 j
  have hrow : Set.range M.row = v '' (S : Set ι) := by
    ext u
    exact ⟨fun ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hu⟩ => ⟨⟨i, hi⟩, hu⟩⟩
  have hr := M.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_eq_finrank_span_row, hrow,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  exact (add_comm _ _).trans hr

theorem zornNorm_eq_zero_of_mul_eq_zero_right {x y : Vec 8 F}
    (hx : x ≠ 0) (hxy : zorn x y = 0) : zornNorm y = 0 := by
  obtain ⟨w, hw⟩ := exists_polar_eq_one hx
  have h := zornNorm_polar (zorn x y) (zorn w y)
  rw [← zorn_add_left, zornNorm_mul, zornNorm_mul, zornNorm_mul, hxy] at h
  have hzero (v : Vec 8 F) : zornPolar 0 v = 0 := by simp [zornPolar]
  rw [hzero, ← sub_mul, ← sub_mul, zornNorm_polar, hw, one_mul] at h
  exact h

def polarDualCoordinates (z : Vec 8 F) : Vec 8 F :=
  ![z 7, -z 4, -z 5, -z 6, -z 1, -z 2, -z 3, z 0]

theorem zornPolar_polarDualCoordinates (c z : Vec 8 F) :
    zornPolar c (polarDualCoordinates z) = dot c z := by
  simp [zornPolar, polarDualCoordinates, dot, Fin.sum_univ_succ]
  ring

theorem dot_polarDualCoordinates (a x : Vec 8 F) :
    dot a x = zornPolar (polarDualCoordinates a) x := by
  rw [zornPolar_symm, zornPolar_polarDualCoordinates]
  simp only [dot, mul_comm]

theorem zornNorm_polarDualCoordinates (z : Vec 8 F) :
    zornNorm (polarDualCoordinates z) = zornNorm z := by
  simp [zornNorm, polarDualCoordinates]
  ring

theorem zorn_right_conjugate (x y : Vec 8 F) :
    zorn (zorn x (zornConjugate y)) y = zornNorm y • x := by
  funext o
  fin_cases o <;> simp [zorn, zornConjugate, zornNorm] <;> ring

theorem zornNorm_eq_zero_of_output_annihilation {y z : Vec 8 F} (hy : y ≠ 0)
    (h : ∀ x, dot (zorn x y) z = 0) : zornNorm z = 0 := by
  let v := polarDualCoordinates z
  by_contra hn
  have hv : zornNorm v ≠ 0 := by rwa [zornNorm_polarDualCoordinates]
  obtain ⟨w, hw⟩ := exists_polar_eq_one hy
  let t := (zornNorm v)⁻¹ • zorn w (zornConjugate v)
  have htv : zorn t v = w := by
    dsimp only [t]
    rw [zorn_smul_left, zorn_right_conjugate, smul_smul, inv_mul_cancel₀ hv, one_smul]
  have hz := h (zornConjugate t)
  rw [← zornPolar_polarDualCoordinates, zorn_polar_adjoint, zornConjugate_involutive] at hz
  change zornPolar y (zorn t v) = 0 at hz
  rw [htv, hw] at hz
  exact one_ne_zero hz

variable {r : ℕ}

/-- The annihilator of a first slice's active second factors is totally singular. -/
theorem active_second_kernel_totallySingular
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) {x : Vec 8 F} (hx : x ≠ 0) :
    TotallySingular (labelKernel d.b (activeLabels d x)) := by
  intro y hy
  apply zornNorm_eq_zero_of_mul_eq_zero_right hx
  rw [← eval_zornTensor, d.eval_eq]
  funext o
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ activeLabels d x
  · rw [(mem_labelKernel _ _ _).1 hy i hi, mul_zero, zero_mul]
  · have hz : dot (d.a i) x = 0 := by
      simpa only [mem_activeLabels, not_not] using hi
    rw [hz, zero_mul, zero_mul]

theorem active_second_kernel_finrank
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (x : Vec 8 F)
    (h : (inputRows d (activeLabels d x)).rank = 6) :
    finrank F (labelKernel d.b (activeLabels d x)) = 2 := by
  have hdim := labelKernel_finrank d.b (activeLabels d x)
  rw [← inputRows_rank, h] at hdim
  omega

/-- A nonzero vector in this kernel uses only labels complementary to the
first slice's active set. -/
theorem second_support_disjoint
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (x y : Vec 8 F)
    (hy : y ∈ labelKernel d.b (activeLabels d x)) :
    Disjoint (activeLabels d x) (activeVectorLabels d.b y) := by
  exact Finset.disjoint_left.2 fun i hi hj =>
    (mem_activeVectorLabels _ _ _).1 hj ((mem_labelKernel _ _ _).1 hy i hi)

/-- If the second covectors on \(S\) have rank below eight, every output covector
supported on \(S\) is null under its polar identification. -/
theorem complementary_output_kernel_totallySingular
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) (S : Finset (Fin r))
    (h : finrank F (labelSpan (F := F) d.b S) < 8) :
    TotallySingular (labelKernel d.c (Finset.univ \ S)) := by
  have hdim := labelKernel_finrank d.b S
  have hne : labelKernel d.b S ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨y, hy, hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  intro z hz
  apply zornNorm_eq_zero_of_output_annihilation hyne
  intro x
  rw [← eval_zornTensor, d.eval_eq]
  change (∑ o, (∑ i, dot (d.a i) x * dot (d.b i) y * d.c i o) * z o) = 0
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp only [mul_assoc, ← Finset.mul_sum]
  change dot (d.a i) x * (dot (d.b i) y * dot (d.c i) z) = 0
  by_cases hi : i ∈ S
  · have hsum := (mem_labelKernel _ _ _).1 hy i hi
    rw [hsum, zero_mul, mul_zero]
  · have hsum := (mem_labelKernel _ _ _).1 hz i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
    rw [hsum, mul_zero, mul_zero]

/-- Every covector has a nonzero root on a pencil. -/
theorem pencil_exists_nonzero_root (W : Submodule F (Vec n F))
    (hW : finrank F W = 2) (a : Vec n F) :
    ∃ y ∈ W, y ≠ 0 ∧ dot a y = 0 := by
  let f := (dotLinear a).domRestrict W
  have hd := f.finrank_range_add_finrank_ker
  rw [hW] at hd
  have hr : finrank F (LinearMap.range f) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range f)
  have hk : LinearMap.ker f ≠ ⊥ := by
    intro hz
    rw [hz, finrank_bot] at hd
    omega
  obtain ⟨y, hy, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨y, y.2, fun hh => hne (Subtype.ext hh), hy⟩

/-- On a nine-label pencil where every nonzero input uses at least eight labels,
each label has an input on which it is the unique erased position. -/
theorem nineLabelPencil_erase {r : ℕ} (v : Fin r → Vec n F)
    (W : Submodule F (Vec n F)) (hW : finrank F W = 2) (S : Finset (Fin r))
    (hcard : S.card = 9) (hSupp : ∀ x ∈ W, activeVectorLabels v x ⊆ S)
    (hMin : ∀ x ∈ W, x ≠ 0 → 8 ≤ (activeVectorLabels v x).card) :
    ∀ i ∈ S, ∃ x ∈ W, x ≠ 0 ∧ activeVectorLabels v x = S.erase i := by
  classical
  intro i hi
  obtain ⟨x, hx, hne, hzero⟩ := pencil_exists_nonzero_root W hW (v i)
  have hSub : activeVectorLabels v x ⊆ S.erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_, hSupp x hx hj⟩
    rintro rfl
    exact (mem_activeVectorLabels _ _ _).1 hj hzero
  have hErase : (S.erase i).card = 8 := by
    rw [Finset.card_erase_of_mem hi, hcard]
  refine ⟨x, hx, hne, Finset.eq_of_subset_of_card_le hSub ?_⟩
  rw [hErase]
  exact hMin x hx hne

theorem nineLabelPencil_finrank_le_six {r m : ℕ} (v : Fin r → Vec n F)
    (opposing : Fin r → Vec m F) (W : Submodule F (Vec n F)) (hW : finrank F W = 2)
    (S : Finset (Fin r)) (hcard : S.card = 9)
    (hSupp : ∀ x ∈ W, activeVectorLabels v x ⊆ S)
    (hMin : ∀ x ∈ W, x ≠ 0 → 8 ≤ (activeVectorLabels v x).card)
    (hRank : ∀ x ∈ W, x ≠ 0 → (activeVectorLabels v x).card = 8 →
      finrank F (labelSpan (F := F) opposing (activeVectorLabels v x)) ≤ 6) :
    finrank F (labelSpan (F := F) opposing S) ≤ 6 := by
  have hErased (i : Fin r) (hi : i ∈ S) :
      finrank F (labelSpan (F := F) opposing (S.erase i)) ≤ 6 := by
    obtain ⟨x, hx, hne, he⟩ := nineLabelPencil_erase v W hW S hcard hSupp hMin i hi
    rw [← he]
    apply hRank x hx hne
    rw [he, Finset.card_erase_of_mem hi, hcard]
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  have hunion : (∅ : Finset (Fin r)) ∪ S = S := Finset.empty_union S
  have hErased' : ∀ i ∈ S,
      finrank F (labelSpan (F := F) opposing ((∅ ∪ S).erase i)) ≤ 6 := by
    rw [hunion]
    exact hErased
  have h := finrank_labelSpan_le_of_erasures (F := F) opposing ∅ S 6
    (Finset.disjoint_empty_left S) hs hErased' (by omega)
  rw [hunion] at h
  exact h

theorem output_pencil_of_four_erasures
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r)
    (E P S : Finset (Fin r)) (hDis : Disjoint E P) (hP : P.card = 4)
    (hComp : Finset.univ \ S = E ∪ P)
    (hSecond : finrank F (labelSpan (F := F) d.b S) < 8)
    (hCircuit : 5 ≤ finrank F (labelSpan (F := F) d.c E))
    (hAll : 6 ≤ finrank F (labelSpan (F := F) d.c (E ∪ P)))
    (hErase : ∀ i ∈ P, finrank F (labelSpan (F := F) d.c ((E ∪ P).erase i)) ≤ 6) :
    ∃ W : Submodule F (Vec 8 F), finrank F W = 2 ∧ TotallySingular W ∧
      (∀ z ∈ W, activeVectorLabels d.c z ⊆ S) := by
  classical
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hUpper := finrank_labelSpan_le_of_erasures (F := F) d.c E P 6 hDis hPne
    hErase (by omega)
  have hDim := labelKernel_finrank d.c (E ∪ P)
  refine ⟨labelKernel d.c (E ∪ P), by omega, ?_, ?_⟩
  · rw [← hComp]
    exact complementary_output_kernel_totallySingular d S hSecond
  · intro z hz i hi
    by_contra hnot
    have hi' : i ∈ E ∪ P := by
      rw [← hComp]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
    exact (mem_activeVectorLabels _ _ _).1 hi ((mem_labelKernel _ _ _).1 hz i hi')

end OctonionRank
