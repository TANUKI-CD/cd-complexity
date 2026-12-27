import CDComplexity.Walsh.Arrange
import CDComplexity.Walsh.Splice
import CDComplexity.Walsh.Transfer

/-!
# A common Fourier transform between the labels

The entry from v to w is a change of input and output coordinates
around a single Fourier transform. For equal labels this recovers
the desired query. On an orthogonal rectangle one can change the
common basis once more, independently of the choice of v and w.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset
open scoped Kronecker

variable {D V : Type} [DecidableEq D] [Fintype D]
  {m f : ℕ} (o : D) (b : Fin m) {R : Type} [CommRing R] (h : R)

def place (A C : Change D) (j : Fin m) (f : ℕ) :
    Ordinary o m f ≃ₗ[Bit] Common D b f :=
  (arrange o b j f).trans ((mix (A.trans C) ((dual A).trans C) f).prodCongr
    (LinearEquiv.refl Bit _))

def transit (A : V → Change D) (f : ℕ) (v w : V) (j : Fin m) :=
  pull R (place o b (A w) (LinearEquiv.refl _ _) j f) *
    whole h D (Rest b f) f * (pull R (place o b (A v) (LinearEquiv.refl _ _) j f))ᵀ

theorem transit_diag (hh : h*2=1) (A : V → Change D) (f : ℕ) (v : V) (j : Fin m) :
    transit o b h A f v v j = (queries hh (Other o) m f).query j := by
  ext x y
  rw [transit,mul_pull,pull_mul,arranged o b j hh]
  simp only [whole,kroneckerMap_apply]
  exact congrArg (· * _) (same_mix h (A v) (arrange o b j f x).1 (arrange o b j f y).1)

theorem transit_basis (A : V → Change D) (C : Change D) (v w : V) (j : Fin m) :
    transit o b h A f v w j =
      pull R (place o b (A w) (dual C) j f) * whole h D (Rest b f) f *
        (pull R (place o b (A v) C j f))ᵀ := by
  ext x y
  rw [transit,mul_pull,pull_mul,mul_pull,pull_mul]
  simp only [whole,kroneckerMap_apply]
  exact congrArg (· * _) (dual_mix h C
    (place o b (A w) (LinearEquiv.refl _ _) j f x).1
    (place o b (A v) (LinearEquiv.refl _ _) j f y).1).symm

theorem transit_charged (h2 : IsUnit (2:R)) (A : V → Change D) :
    Charged (Common D b) (transit o b h A) (Fintype.card D*2) := by
  let p (f : ℕ) (v : V) (j : Fin m) := place o b (A v) (LinearEquiv.refl _ _) j f
  refine ⟨fun f w j => pull R (p f w j),fun f _ => whole h D (Rest b f) f,
    fun f v j => (pull R (p f v j))ᵀ,?_,?_,?_,fun _ _ _ _ => rfl⟩
  · exact fun _ _ => .of_free fun _ => Run.pull _
  · intro j
    rw [←common_volume o b];exact fast_whole h2 h D (Rest b)
  · exact fun v j => .of_free fun f => Run.push _ (p f v j).injective

def motion (A C : Change D) (j : Fin m) (f : ℕ) : Motion D (Rest b f) f :=
  (place o b A C j f).symm.trans (place o b A C b f)

theorem fixes_place (S : Finset D) (A C : Change D) (u : Vec D)
    (ha : ∀ x, A.symm x o = u ⬝ᵥ x ∧ (dual A).symm x o = u ⬝ᵥ x)
    (hc : ∀ x : Vec D, (∀ i ∉ S, x i = 0) → u ⬝ᵥ C.symm x = 0) (j : Fin m) (f : ℕ) :
    Fixes S (motion o b A C j f) := by
  rintro ⟨x,y⟩ ⟨hy,hx⟩
  change y = 0 at hy
  subst y
  let z := (mix (A.trans C) ((dual A).trans C) f).symm x
  have hz : z o = 0 :=
    mix_zero o S (A.trans C) ((dual A).trans C) (fun t ht => (ha (C.symm t)).1.trans (hc t ht)) (fun t ht => (ha (C.symm t)).2.trans (hc t ht)) x hx
  change place o b A C b f ((arrange o b j f).symm (z,0)) = (x,0)
  rw [arrange_aux _ _ j _ hz,←arrange_aux o b b _ hz]
  exact (place o b A C b f).apply_symm_apply (x,0)

omit [DecidableEq D] in
theorem disjoint_dot {u x : Vec D} {S : Finset D}
    (hu : ∀ i ∈ S, u i = 0) (hx : ∀ i ∉ S, x i = 0) : u ⬝ᵥ x = 0 := by
  unfold dotProduct
  exact sum_eq_zero fun i _ => by by_cases hi : i ∈ S <;> simp [*]

end CDComplexity.Walsh
