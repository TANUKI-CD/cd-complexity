import CDComplexity.Walsh.Transit

/-!
# Sharing the transforms on orthogonal rectangles

The only transforms are at the endpoints. In the middle the
permutations, signs and fixed row maps have zero recursive cost.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset
open scoped Kronecker

variable {D V R : Type} [DecidableEq D] [Fintype D] [CommRing R] {m : ℕ}
  (o : D) (b : Fin m) (h : R)

def send (S : Finset D) (A C : Change D) (f : ℕ) :=
  slice h S (Rest b f) f * (pull R (place o b A C b f))ᵀ

theorem fast_send (h2 : IsUnit (2:R)) (S : Finset D) (A C : Change D) :
    Fast (volume (Ordinary o m)) (send o b h S A C) (Fintype.card D*2) := by
  rw [←common_volume o b]
  exact (fast_slice h2 h S (Rest b)).mul
    (.of_free fun f => Run.push _ (place o b A C b f).injective)

theorem fast_send_t (h2 : IsUnit (2:R)) (S : Finset D) (A C : Change D) :
    Fast (volume (Ordinary o m)) (fun f => (send o b h S A C f)ᵀ) (Fintype.card D*2) := by
  rw [←common_volume o b]
  simp only [send,transpose_mul,transpose_transpose,slice_symm]
  have hp : Fast (volume (Common D b)) (fun f => pull R (place o b A C b f)) 0 :=
    .of_free fun f => Run.pull _
  simpa only [zero_add] using hp.mul (fast_slice h2 h S (Rest b))

def middle (S : Finset D) (A : V → Change D) (C : Change D) (f : ℕ) (v w : V) (j : Fin m) :=
  (signsAlong R Sᶜ (motion o b (A w) (dual C) j f))ᵀ *
  signsAlong R S (motion o b (A v) C j f)

theorem fast_middle (S : Finset D) (A : V → Change D) (C : Change D) (v w : V) (j : Fin m)
    (hw : ∀ f, Fixes Sᶜ (motion o b (A w) (dual C) j f)) :
    Fast (volume (Ordinary o m)) (fun f => middle (R := R) o b S A C f v w j) 0 := by
  rw [←common_volume o b]
  exact (Fast.sparse (fun f => signs_sparse_t (R := R) (hw f)) (.base _)).mul
    (.sparse (fun f x => .inr (signs_sparse _ _ x)) (.base _))

theorem factor (S : Finset D) (A : V → Change D) (C : Change D) (f : ℕ) (v w : V) (j : Fin m)
    (hv : Fixes S (motion o b (A v) C j f))
    (hw : Fixes Sᶜ (motion o b (A w) (dual C) j f)) :
    transit o b h A f v w j = (send o b h Sᶜ (A w) (dual C) f)ᵀ *
      middle o b S A C f v w j * send o b h S (A v) C f := by
  have hi := reuse h (place o b (A v) C j f) (place o b (A v) C b f) hv
  have ho := congrArg Matrix.transpose
    (reuse h (place o b (A w) (dual C) j f) (place o b (A w) (dual C) b f) hw)
  simp only [transpose_mul,transpose_transpose,slice_symm] at ho
  rw [transit_basis o b h A C,←slice_mul h S,←Matrix.mul_assoc,Matrix.mul_assoc _ (slice h S _ _),
    hi,ho]
  simp only [middle,send,transpose_mul,transpose_transpose,slice_symm,Matrix.mul_assoc,motion]

theorem transit_shared (h2 : IsUnit (2:R)) (a : V → Vec D) (A : V → Change D)
    (ha : ∀ v x, (A v).symm x o = a v ⬝ᵥ x ∧ (dual (A v)).symm x o = a v ⬝ᵥ x)
    (L T : Finset V) (horth : ∀ v ∈ L, ∀ w ∈ T, a v ⬝ᵥ a w = 0) :
    Shared (Common D b) (transit o b h A) L T (Fintype.card D*2) := by
  obtain ⟨S,C,hl,hr⟩ := separate a L T horth
  have hi (v) (hv : v ∈ L) (j : Fin m) (f : ℕ) :
      Fixes S (motion o b (A v) C j f) := by
    refine fixes_place o b S (A v) C (a v) (ha v) (fun x hx => ?_) j f
    rw [←dual_dot];exact disjoint_dot (hl v hv) hx
  have ho (w) (hw : w ∈ T) (j : Fin m) (f : ℕ) :
      Fixes Sᶜ (motion o b (A w) (dual C) j f) := by
    refine fixes_place o b Sᶜ (A w) (dual C) (a w) (ha w) (fun x hx => ?_) j f
    rw [←dual_inverse];exact disjoint_dot (fun i hi => hr w hw i (mem_compl.mp hi)) hx
  exact ⟨fun f w => (send o b h Sᶜ (A w) (dual C) f)ᵀ,middle o b S A C,
    fun f v => send o b h S (A v) C f,fun _ _ => fast_send_t _ _ _ h2 _ _ _,
    fun v _ w hw j => fast_middle o b S A C v w j (ho w hw j),
    fun _ _ => fast_send _ _ _ h2 _ _ _,
    fun f v hv w hw j => factor o b h S A C f v w j (hi v hv j f) (ho w hw j f)⟩

end CDComplexity.Walsh
