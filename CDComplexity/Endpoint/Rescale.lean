import CDComplexity.Arithmetic.Fourier
import proofs.«2609.11588».TowerScaling

/-!
# The cost of changing doubling parameters

We use one quadratic algebra for the whole tower. A product of
scalars and scalar multiples of ι, with ι² = −1, has the same form.
Thus each diagonal coordinate change costs at most two operations
per coordinate, independently of the number of levels.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint
open Set MachineProofs.CayleyDickson MachineProofs.LoopAlgebras

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι u v : A} {n : ℕ}

def Simple (R : Type*) [CommRing R] [Algebra R A] (ι u : A) : Prop :=
  ∃ a : R, u = algebraMap R A a ∨ u = algebraMap R A a * ι

theorem Simple.mul (hi : ι^2 = -1) (hu : Simple R ι u) (hv : Simple R ι v) :
    Simple R ι (u*v) := by
  obtain ⟨a,ha|ha⟩ := hu <;> obtain ⟨b,hb|hb⟩ := hv
  · exact ⟨a*b,Or.inl (by rw [map_mul,ha,hb])⟩
  · exact ⟨a*b,Or.inr (by rw [map_mul,ha,hb,mul_assoc])⟩
  · exact ⟨a*b,Or.inr (by rw [map_mul,ha,hb,mul_right_comm])⟩
  · refine ⟨-(a*b),Or.inl ?_⟩
    rw [ha,hb,mul_mul_mul_comm,← sq,hi,map_neg,map_mul,mul_neg_one]

theorem Simple.apply {S : Set A} (h : Simple R ι u) (hi : ι ∈ S) (hv : v ∈ S) :
    Steps R S 2 {u*v} := by
  obtain ⟨a,rfl|rfl⟩ := h
  · exact ((Steps.use hv).scale a).mono (by decide)
  · exact ((Steps.use hi).scale a).times (.use hv)

theorem scales {t : ℕ → A} (hi : ι^2 = -1)
    (ht : ∀ k, 1 ≤ k → k ≤ n → Simple R ι (t k))
    (x : Coordinates A n) (i : Index n) :
    ∃ a, Simple R ι a ∧ rescaleTower t n x i = a * x i := by
  induction n with
  | zero => exact ⟨1,⟨1, Or.inl (map_one _).symm⟩,(one_mul _).symm⟩
  | succ n ih =>
    have hl (k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) := ht k hk (by omega)
    cases i using Fin.consCases with
    | cons b i =>
      cases b
      · obtain ⟨a,ha,h⟩ := ih hl (left x) i
        exact ⟨a,ha,by simpa [rescaleTower,pair,left] using h⟩
      · obtain ⟨a,ha,h⟩ := ih hl (right x) i
        refine ⟨_,Simple.mul hi (ht (n+1) (by omega) le_rfl) ha,?_⟩
        simp [rescaleTower,pair,h,mul_assoc,right]

theorem scale_steps {S : Set A} {t : ℕ → A} (hi : ι^2 = -1) (hr : ι ∈ S)
    (ht : ∀ k, 1 ≤ k → k ≤ n → Simple R ι (t k))
    {x : Coordinates A n} (hx : range x ⊆ S) :
    Steps R S (2^n*2) (range (rescaleTower t n x)) := by
  refine .onWords _ fun i => ?_
  obtain ⟨a,ha,h⟩ := scales hi ht x i
  rw [h]
  exact ha.apply hr (hx (mem_range_self _))

theorem choose_scale (hi : ι^2 = -1) {μ : R} (hu : IsUnit μ)
    (hs : ∃ a : R, a^2 = -μ ∨ a^2 = μ) :
    ∃ t t' : A, Simple R ι t ∧ Simple R ι t' ∧ -1 * (t*t) = algebraMap R A μ ∧ t*t' = 1 := by
  obtain ⟨t,ht,he⟩ : ∃ t : A, Simple R ι t ∧ t*t = -algebraMap R A μ := by
    obtain ⟨a,ha|ha⟩ := hs
    · exact ⟨_,⟨a,Or.inl rfl⟩,by rw [← sq,← map_pow,ha,map_neg]⟩
    · exact ⟨_,⟨a,Or.inr rfl⟩,by rw [← sq,mul_pow,hi,← map_pow,ha,mul_neg_one]⟩
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
  have hb' : Simple R ι (algebraMap R A (-b)) := ⟨_,Or.inl rfl⟩
  exact ⟨t,_,ht,ht.mul hi hb',by rw [he,neg_one_mul,neg_neg],
    by rw [← mul_assoc,he,map_neg,neg_mul_neg,← map_mul,hb,map_one]⟩

theorem choose_scales (hi : ι^2 = -1) {μ : ℕ → R}
    (hu : ∀ k, 1 ≤ k → k ≤ n → IsUnit (μ k))
    (hs : ∀ k, 1 ≤ k → k ≤ n → ∃ a : R, a^2 = -μ k ∨ a^2 = μ k) :
    ∃ t t' : ℕ → A, ∀ k, 1 ≤ k → k ≤ n →
      Simple R ι (t k) ∧ Simple R ι (t' k) ∧ -1 * (t k*t k) = algebraMap R A (μ k) ∧
        t k*t' k = 1 := by
  choose! t t' h using fun k hk hn => choose_scale hi (hu k hk hn) (hs k hk hn)
  exact ⟨t,t',h⟩

end CDComplexity.Endpoint
