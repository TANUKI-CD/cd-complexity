import CDComplexity.Endpoint.Denominators

/-!
# Compiling a rational linear circuit with bounded denominators

Run the rational circuit on vectors of coefficients. Each wire is
represented by a linear form over the target ring whose coefficients
specialize its rational coordinates. Keep that form up to a free
rescaling until an addition or output needs it.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint
open Sharp Set

variable {I : Type} [Fintype I] {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {x : I → A} {v : I → ℚ} {S T : Set (I → ℚ)} {U V : Set A} {n t : ℕ}

def Ready (R : Type*) [CommRing R] [Algebra R A] (x : I → A) (U : Set A) (v : I → ℚ) : Prop :=
  ∃ w : I → R, (∀ i, Specializes (v i) (w i)) ∧
    ∃ y : A, (y = 0 ∨ y ∈ U) ∧ ∃ r : R, ∑ i, w i • x i = r • y

theorem Ready.mono (h : Ready R x U v) (e : U ⊆ V) : Ready R x V v := by
  obtain ⟨w,hw,y,hy,r,hr⟩ := h
  exact ⟨w,hw,y,hy.imp_right (fun h => e h),r,hr⟩

theorem Ready.read (h : Ready R x U v) :
    ∃ w : I → R, (∀ i, Specializes (v i) (w i)) ∧ Steps R U 1 {∑ i, w i • x i} := by
  obtain ⟨w,hw,y,hy,r,hr⟩ := h
  refine ⟨w,hw,?_⟩
  rw [hr]
  rcases hy with rfl|hy
  · rw [smul_zero]; exact Steps.zero.mono (by decide)
  · exact .smul r hy

theorem Ready.output (h : Ready R x U v) {w : I → R} (hw : ∀ i, Specializes (v i) (w i)) :
    Steps R U 1 {∑ i, w i • x i} := by
  obtain ⟨z,hz,hs⟩ := h.read
  rwa [show w = z from funext fun i => (hw i).unique (hz i)]

theorem specialize_wire (ht : UnitsTo R t) (h : HWire S v t)
    (hs : ∀ w ∈ S, Ready R x U w) : Ready R x U v := by
  rcases h with rfl|⟨w,hw,q,hq,rfl⟩
  · exact ⟨0,fun _ => Specializes.zero,0,.inl rfl,1,by simp⟩
  obtain ⟨a,ha⟩ := Specializes.bounded ht hq
  obtain ⟨u,hu,y,hy,b,hb⟩ := hs w hw
  refine ⟨a • u,fun i => ha.mul (hu i),y,hy,a*b,?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,hb]

theorem UnitsTo.mono {s : ℕ} (ht : UnitsTo R t) (hs : s ≤ t) : UnitsTo R s :=
  fun m hm h => ht m hm (h.trans (Nat.pow_le_pow_right (by decide) hs))

theorem specialize_make (ht : UnitsTo R t) (h : HMake S T n t)
    (hs : ∀ w ∈ S, Ready R x U w) :
    ∃ V, Steps R U (3*n) V ∧ ∀ w ∈ T, Ready R x V w := by
  induction h generalizing U with
  | free f => exact ⟨U,.read Subset.rfl,fun _ h => specialize_wire ht (f _ h) hs⟩
  | add a b =>
    obtain ⟨u,hu,hu'⟩ := (specialize_wire ht a hs).read
    obtain ⟨v,hv,hv'⟩ := (specialize_wire ht b hs).read
    refine ⟨_,hu'.plus hv',?_⟩
    rintro _ rfl
    exact ⟨u+v,fun i => (hu i).add (hv i),_,.inr (mem_singleton _),1,
      by simp [add_smul,Finset.sum_add_distrib]⟩
  | both _ _ ih ig =>
    obtain ⟨V,hv,hV⟩ := ih ht hs
    obtain ⟨W,hw,hW⟩ := ig ht hs
    rw [mul_add]
    exact ⟨_,hv.join hw,fun _ h => Or.elim h (fun g => (hV _ g).mono subset_union_left)
      (fun g => (hW _ g).mono subset_union_right)⟩
  | trans _ _ ih ig =>
    obtain ⟨V,hv,hV⟩ := ih (ht.mono (Nat.le_add_right ..)) hs
    obtain ⟨W,hw,hW⟩ := ig (ht.mono (Nat.le_add_left ..)) hV
    rw [mul_add]
    exact ⟨W,hv.thenDo hw,hW⟩
  | mono _ h ih =>
    obtain ⟨V,hv,hV⟩ := ih ht hs
    exact ⟨V,hv.mono (Nat.mul_le_mul_left _ h),hV⟩
  | grow _ h ih => exact ih (ht.mono h) hs

end CDComplexity.Endpoint
