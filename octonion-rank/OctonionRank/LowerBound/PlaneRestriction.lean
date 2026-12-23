module

public import OctonionRank.LowerBound.RegularQuaternion
public import OctonionRank.LowerBound.TangentRestriction
public import OctonionRank.Reductions.SliceSupport

@[expose] public section

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

def canonicalNullPlane : Matrix (Fin 8) (Fin 2) F :=
  zornTangentColumns zornStandardQuadFrame.u₁ zornStandardQuadFrame.u₂

theorem nullPlaneColumns_mulVec (u v : Vec 8 F) (x : Vec 2 F) :
    (zornTangentColumns u v).mulVec x = x 0 • u + x 1 • v := by
  funext i
  simp [zornTangentColumns, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

theorem canonicalNullPlane_mulVec (x : Vec 2 F) :
    (canonicalNullPlane : Matrix (Fin 8) (Fin 2) F).mulVec x =
      ![x 0, x 1, 0, 0, 0, 0, 0, 0] := by
  rw [canonicalNullPlane, nullPlaneColumns_mulVec]
  funext i
  fin_cases i <;> simp [zornStandardQuadFrame]

theorem coordinate_subset_finrank_le {n k : ℕ}
    (U : Submodule F (Vec n F)) (f : Fin k → Fin n) (hf : Function.Injective f)
    (hU : ∀ j, Pi.single (f j) 1 ∈ U) :
    k ≤ finrank F U := by
  classical
  let b (i : Fin k) : U := ⟨Pi.single (f i) 1, hU i⟩
  have h : LinearIndependent F b := by
    apply LinearIndependent.of_comp U.subtype
    simpa only [Function.comp_def, b, Submodule.subtype_apply, Pi.basisFun_apply] using
      (Pi.basisFun F (Fin n)).linearIndependent.comp f hf
  simpa using h.fintype_card_le_finrank

theorem zorn_canonical_null_plane_length [Infinite F] {r : ℕ}
    (d : Decomposition (restrictTensor (zornTensor : Tensor 8 8 8 F) canonicalNullPlane) r)
    (ha : ∀ i, d.a i ≠ 0) : 8 ≤ r := by
  classical
  let T := restrictTensor (zornTensor : Tensor 8 8 8 F) canonicalNullPlane
  let B := labelSpan (F := F) d.b Finset.univ
  let C := labelSpan (F := F) d.c Finset.univ
  have hC (x : Vec 2 F) (y : Vec 8 F) : eval T x y ∈ C := by
    rw [d.eval_eq]
    have hsum : (fun o => ∑ i, dot (d.a i) x * dot (d.b i) y * d.c i o) =
        ∑ i, (dot (d.a i) x * dot (d.b i) y) • d.c i := by
      funext o
      simp [Finset.sum_apply]
    rw [hsum]
    exact C.sum_mem fun i _ => C.smul_mem _ (Submodule.subset_span ⟨i, Finset.mem_univ _, rfl⟩)
  have hB (x : Vec 2 F) (o : Fin 8) : (fun j => eval T x (Pi.single j 1) o) ∈ B := by
    have hsum : (fun j => eval T x (Pi.single j 1) o) =
        ∑ i, (dot (d.a i) x * d.c i o) • d.b i := by
      funext j
      rw [d.eval_eq]
      have hdot (b : Vec 8 F) : dot b (Pi.single j 1) = b j := by
        simp [dot, Pi.single_apply, mul_ite]
      simp only [hdot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_right_comm]
    rw [hsum]
    exact B.sum_mem fun i _ => B.smul_mem _ (Submodule.subset_span ⟨i, Finset.mem_univ _, rfl⟩)
  have hEval (x : Vec 2 F) (y : Vec 8 F) :
      eval T x y = zorn ![x 0, x 1, 0, 0, 0, 0, 0, 0] y := by
    exact (eval_restrictTensor zornTensor canonicalNullPlane x y).trans (by
      rw [eval_zornTensor, canonicalNullPlane_mulVec])
  let inIdx : Fin 6 → Fin 8 := ![0, 1, 2, 3, 4, 7]
  let outIdx : Fin 6 → Fin 8 := ![0, 1, 2, 3, 5, 6]
  have hBdim : 6 ≤ finrank F B := by
    apply coordinate_subset_finrank_le B inIdx
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp [inIdx] at h ⊢
    · intro i
      have hr (x : Vec 2 F) (o : Fin 8) :
          (fun j => zorn ![x 0, x 1, 0, 0, 0, 0, 0, 0] (Pi.single j 1) o) ∈ B := by
        simpa only [hEval] using hB x o
      fin_cases i
      · convert hr ![1, 0] 0 using 1
        funext j; fin_cases j <;> simp [inIdx, zorn]
      · convert hr ![1, 0] 1 using 1
        funext j; fin_cases j <;> simp [inIdx, zorn]
      · convert hr ![1, 0] 2 using 1
        funext j; fin_cases j <;> simp [inIdx, zorn]
      · convert hr ![1, 0] 3 using 1
        funext j; fin_cases j <;> simp [inIdx, zorn]
      · convert hr ![0, 1] 0 using 1
        funext j; fin_cases j <;> simp [inIdx, zorn]
      · convert hr ![0, 1] 1 using 1
        funext j; fin_cases j <;> simp [inIdx, zorn]
  have hCdim : 6 ≤ finrank F C := by
    apply coordinate_subset_finrank_le C outIdx
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp [outIdx] at h ⊢
    · intro i
      have hr (x : Vec 2 F) (y : Vec 8 F) :
          zorn ![x 0, x 1, 0, 0, 0, 0, 0, 0] y ∈ C := by
        simpa only [hEval] using hC x y
      fin_cases i
      · convert hr ![1, 0] (Pi.single 0 1) using 1
        funext j; fin_cases j <;> simp [outIdx, zorn]
      · convert hr ![1, 0] (Pi.single 1 1) using 1
        funext j; fin_cases j <;> simp [outIdx, zorn]
      · convert hr ![1, 0] (Pi.single 2 1) using 1
        funext j; fin_cases j <;> simp [outIdx, zorn]
      · convert hr ![1, 0] (Pi.single 3 1) using 1
        funext j; fin_cases j <;> simp [outIdx, zorn]
      · convert hr ![0, 1] (Pi.single 3 (-1)) using 1
        funext j; fin_cases j <;> simp [outIdx, zorn]
      · convert hr ![0, 1] (Pi.single 2 1) using 1
        funext j; fin_cases j <;> simp [outIdx, zorn]
  have hcoeff (i : Fin r) : d.a i 0 ≠ 0 ∨ d.a i 1 ≠ 0 := by
    by_contra! h
    apply ha i
    funext j
    fin_cases j
    · exact h.1
    · exact h.2
  obtain ⟨t, ht⟩ := affine_family_avoid_zeros (fun i => d.a i 0) (fun i => d.a i 1) hcoeff
  let x : Vec 2 F := ![1, t]
  have hAct : activeLabels d x = Finset.univ := by
    ext i
    simp [mem_activeLabels, dot, Fin.sum_univ_two, x, ht]
  have hSlice : firstSlice T x = firstSlice zornTensor
      ((canonicalNullPlane : Matrix (Fin 8) (Fin 2) F).mulVec x) := by
    ext o j
    exact congrFun (eval_restrictTensor zornTensor canonicalNullPlane x (Pi.single j 1)) o
  have hRank : (firstSlice T x).rank = 4 := by
    rw [hSlice, canonicalNullPlane_mulVec]
    apply firstSlice_zorn_rank_at_null
    · intro e
      exact one_ne_zero (congrFun e 0)
    · simp [zornNorm]
  have h := firstSlice_active_rank_lower d x
  rw [hAct, inputRows_rank, outputColumns_rank, hRank, Finset.card_univ, Fintype.card_fin] at h
  change finrank F C + finrank F B ≤ 4 + r at h
  omega

theorem zorn_canonical_null_plane_lower [Infinite F] :
    8 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) canonicalNullPlane) := by
  classical
  let T := restrictTensor (zornTensor : Tensor 8 8 8 F) canonicalNullPlane
  obtain ⟨d⟩ := rank_hasDecomposition T
  let S := Finset.univ.filter fun i => d.a i ≠ 0
  have hZero (i : Fin (tensorRank T)) (hi : i ∉ S) (j : Fin 2) : d.a i j = 0 := by
    have hz : d.a i = 0 := by simpa [S] using hi
    exact congrFun hz j
  let e := d.retain S hZero
  have hA (i : Fin S.card) : e.a i ≠ 0 := by
    change d.a (S.equivFin.symm i).1 ≠ 0
    exact (Finset.mem_filter.mp (S.equivFin.symm i).2).2
  change 8 ≤ tensorRank T
  exact (zorn_canonical_null_plane_length e hA).trans (Finset.card_filter_le _ _ |>.trans_eq (by simp))

theorem zorn_null_plane_restriction_lower [Infinite F] {u v : Vec 8 F}
    (hu : u ≠ 0) (hind : ∀ s : F, v ≠ s • u)
    (huq : zornNorm u = 0) (hvq : zornNorm v = 0) (huv : zornPolar u v = 0) :
    8 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) (zornTangentColumns u v)) := by
  obtain ⟨q, hqu, hqv⟩ := zorn_quadFrame_of_two_orthogonal_nulls hu hind huq hvq huv
  obtain ⟨g, hgu, _, hgv, _⟩ := zorn_autotopy_maps_quad_frame zornStandardQuadFrame q
  have h (x : Vec 2 F) : (zornTangentColumns u v).mulVec x =
      g.first ((canonicalNullPlane : Matrix (Fin 8) (Fin 2) F).mulVec x) := by
    rw [canonicalNullPlane, nullPlaneColumns_mulVec, nullPlaneColumns_mulVec, map_add,
      map_smul, map_smul, hgu, hgv, hqu, hqv]
  exact zorn_canonical_null_plane_lower.trans
    (zorn_restriction_rank_le_of_autotopy canonicalNullPlane (zornTangentColumns u v) g h)

theorem zorn_two_restriction_lower [Infinite F] {n : ℕ}
    (W : Matrix (Fin 8) (Fin n) F)
    (hDim : 2 ≤ finrank F (LinearMap.range W.mulVecLin)) :
    8 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) W) := by
  let U := LinearMap.range W.mulVecLin
  let T := restrictTensor (zornTensor : Tensor 8 8 8 F) W
  by_cases h : ∃ x ∈ U, zornNorm x ≠ 0
  · obtain ⟨_, ⟨y, rfl⟩, hyv⟩ := h
    obtain ⟨d⟩ := rank_hasDecomposition T
    have hy : (firstSlice T y).rank = 8 := by
      have hSlice : firstSlice T y = firstSlice zornTensor (W.mulVec y) := by
        ext o j
        exact congrFun (eval_restrictTensor zornTensor W y (Pi.single j 1)) o
      rw [hSlice]
      exact firstSlice_zorn_rank_at_regular hyv
    have hc := (outputColumns d (activeLabels d y)).rank_le_card_width
    rw [Fintype.card_coe] at hc
    have hs := (firstSlice_rank_le_active d y).1
    rw [hy] at hs
    have hCard : (activeLabels d y).card ≤ tensorRank T := by
      simpa using Finset.card_le_card (Finset.subset_univ (activeLabels d y))
    exact (hs.trans hc).trans hCard
  · push Not at h
    have hNe : U ≠ ⊥ := by
      intro hbot
      change 2 ≤ finrank F U at hDim
      rw [hbot, finrank_bot] at hDim
      omega
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNe
    have hNotLe : ¬ U ≤ Submodule.span F {u} := by
      intro hLe
      have h := Submodule.finrank_mono hLe
      rw [finrank_span_singleton hu0] at h
      change 2 ≤ finrank F U at hDim
      omega
    obtain ⟨v, hv, hvSpan⟩ := IsConcreteLE.not_le_iff_exists.mp hNotLe
    have hind (s : F) : v ≠ s • u := by
      intro he
      exact hvSpan (he.symm ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
    have huv : zornPolar u v = 0 := by
      have hp := zornNorm_polar u v
      rw [h (u + v) (U.add_mem hu hv), h u hu, h v hv, sub_zero, sub_zero] at hp
      exact hp.symm
    have he : LinearMap.range (zornTangentColumns u v).mulVecLin ≤ U := by
      rw [Matrix.range_mulVecLin]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact hu
      · exact hv
    exact (zorn_null_plane_restriction_lower hu0 hind (h u hu) (h v hv) huv).trans
      (tensorRank_restrict_le_of_range_le zornTensor W (zornTangentColumns u v) he)

end OctonionRank
