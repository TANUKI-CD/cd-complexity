module

public import OctonionRank.RankTwenty.Slots
public import OctonionRank.LowerBound.SubspaceRestriction

@[expose] public section

/-! A restriction with an arbitrary surviving set of labels. We use linear
forms on the ambient space, so that the tensor law can be restricted again
without changing the labels or extending any covectors. -/

namespace OctonionRank.RankTwenty
open Module LinearMap

noncomputable section
variable {F : Type*} [Field F] {ι : Type*} {n r : ℕ}
abbrev Space (F : Type*) [Field F] := Submodule F (Vec 8 F)
abbrev Form (F : Type*) [Field F] := Dual F (Vec 8 F)

def Singular (W : Space F) : Prop := ∀ x ∈ W, zornNorm x = 0

def OnSpace (W : Space F) (s : Finset ι) (a b c : ι → Form F) : Prop :=
  ∀ x ∈ W, ∀ y z, tri x y z = ∑ i ∈ s, a i x * b i y * c i z

variable {W P : Space F} {s t : Finset ι} {a b c : ι → Form F}

theorem OnSpace.restrict (h : OnSpace P s a b c) (hw : W ≤ P) (ht : t ⊆ s)
    (hz : ∀ i ∈ s, i ∉ t → ∀ x ∈ W, a i x = 0) : OnSpace W t a b c := by
  intro x hx y z
  rw [h x (hw hx)]
  exact (Finset.sum_subset ht (fun i hi hit => by simp [hz i hi hit x hx])).symm

theorem OnSpace.erase [DecidableEq ι] (h : OnSpace P s a b c) (hw : W ≤ P)
    (i : ι) (hz : ∀ x ∈ W, a i x = 0) : OnSpace W (s.erase i) a b c := by
  apply h.restrict hw (Finset.erase_subset _ _)
  intro j hj he
  have hji : j = i := by simpa [hj] using he
  exact hji ▸ hz

theorem OnSpace.mono (h : OnSpace P s a b c) (hw : W ≤ P) : OnSpace W s a b c :=
  h.restrict hw (Finset.Subset.refl _) (fun _ hi hn => (hn hi).elim)

def coeff (f : Vec n F →ₗ[F] Vec 8 F) (a : Form F) : Vec n F :=
  fun j => a (f (Pi.single j 1))

theorem dot_coeff (f : Vec n F →ₗ[F] Vec 8 F) (a : Form F) (v : Vec n F) :
    dot (coeff f a) v = a (f v) := (linear_apply_eq_dot (a.comp f) v).symm

theorem OnSpace.toFrame (h : OnSpace W s a b c) (e : Frame W) :
    Presents (fun i : s => coeff e.A (a i)) (fun i => coeff e.B.toLinearMap (b i))
      (fun i => coeff e.C.toLinearMap (c i)) := by
  intro j x y
  have hw : e.A (Pi.single j 1) ∈ W := e.image.le (mem_range_self _ _)
  have he := h _ hw (e.B x) (e.C y)
  rw [e.law, single_dot] at he
  simp only [dot_coeff, LinearEquiv.coe_coe]
  exact he.trans (Finset.sum_coe_sort s (fun i =>
    a i (e.A (Pi.single j 1)) * b i (e.B x) * c i (e.C y))).symm

theorem OnSpace.eleven [Infinite F] (h : OnSpace W s a b c) (h2 : (2 : F) ≠ 0)
    (hW : Singular W) (hd : finrank F W = 3) : 11 ≤ s.card := by
  obtain ⟨e⟩ := frame_exists W hW hd
  simpa only [Fintype.card_coe] using (h.toFrame e).eleven h2

theorem OnSpace.active_at_eleven [Infinite F] (h : OnSpace W s a b c) (h2 : (2 : F) ≠ 0)
    (hW : Singular W) (hd : finrank F W = 3) (hs : s.card = 11) (i : ι) (hi : i ∈ s) :
    ∃ x ∈ W, a i x ≠ 0 := by
  classical
  by_contra! hn
  have hm := (h.erase le_rfl i hn).eleven h2 hW hd
  rw [Finset.card_erase_of_mem hi, hs] at hm
  omega

theorem OnSpace.silent [Infinite F] (h : OnSpace W s a b c) (h2 : (2 : F) ≠ 0)
    (hW : Singular W) (hd : finrank F W = 3) (hs : s.card = 11) (e : Frame W)
    (i : ι) (hi : i ∈ s) : b i (e.B (center F)) = 0 ∧ c i (e.C (center F)) = 0 := by
  obtain ⟨u,hu,hu'⟩ := h.active_at_eleven h2 hW hd hs i hi
  rw [← e.image] at hu
  obtain ⟨w,rfl⟩ := hu
  have ha : coeff e.A (a i) ≠ 0 := by
    intro he
    apply hu'
    rw [← dot_coeff, he]
    simp [dot]
  exact (h.toFrame e).eleven_silent h2 ((Fintype.card_coe s).trans hs) ⟨i,hi⟩ ha

theorem center_ne_zero (F : Type*) [Field F] : center F ≠ 0 := by
  intro h
  have he := congrFun h 7
  simp [center] at he

theorem OnSpace.silent_lines [Infinite F] (h : OnSpace W s a b c) (h2 : (2 : F) ≠ 0)
    (hW : Singular W) (hd : finrank F W = 3) (hs : s.card = 11) :
    ∃ y z, y ≠ 0 ∧ z ≠ 0 ∧ ∀ i ∈ s, b i y = 0 ∧ c i z = 0 := by
  obtain ⟨e⟩ := frame_exists W hW hd
  exact ⟨_, _, e.B.map_ne_zero_iff.mpr (center_ne_zero F),
    e.C.map_ne_zero_iff.mpr (center_ne_zero F), h.silent h2 hW hd hs e⟩

theorem dot_eval {T : Tensor n 8 8 F} (d : Decomposition T r)
    (x : Vec n F) (y z : Vec 8 F) :
    dot (eval T x y) z = ∑ i, dot (d.a i) x * dot (d.b i) y * dot (d.c i) z := by
  rw [d.eval_eq]
  unfold dot
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem onSpace_restriction (d : Decomposition (zornRestriction W) r) :
    ∃ a : Fin r → Form F, OnSpace W Finset.univ a (fun i => dotLinear (d.b i))
       (fun i => dotLinear (d.c i)) := by
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (restrictionCoordinates W).toLinearMap
  refine ⟨fun i => (dotLinear (d.a i)).comp f, ?_⟩
  intro x hx y z
  have he : f x = restrictionCoordinates W ⟨x,hx⟩ :=
    DFunLike.congr_fun hf (⟨x,hx⟩ : W)
  change dot (zorn x y) z = ∑ i, dot (d.a i) (f x) * dot (d.b i) y * dot (d.c i) z
  rw [he, ← dot_eval d, zornRestriction, eval_restrictTensor, eval_zornTensor,
    ← Matrix.mulVecLin_apply, restrictionMatrix_coordinates]

theorem onSpace_zorn (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) :
    OnSpace ⊤ Finset.univ (fun i => dotLinear (d.a i)) (fun i => dotLinear (d.b i))
      (fun i => dotLinear (d.c i)) := by
  intro x _ y z
  rw [tri, ← eval_zornTensor]
  exact dot_eval d x y z

/-- An unconditional restriction bound in the parent rank API. -/
theorem zornRestriction_three [Infinite F] (h2 : (2 : F) ≠ 0) (hW : Singular W)
    (hd : finrank F W = 3) : 11 ≤ tensorRank (zornRestriction W) := by
  obtain ⟨d⟩ := rank_hasDecomposition (zornRestriction W)
  obtain ⟨a,ha⟩ := onSpace_restriction d
  simpa using ha.eleven h2 hW hd

end
end OctonionRank.RankTwenty
