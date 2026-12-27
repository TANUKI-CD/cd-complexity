import CDComplexity.LowerReduction
import proofs.«2609.11588».TowerScaling
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Batteries.Tactic.OpenPrivate

/-! # The lower bound with arbitrary unit doubling parameters

We apply the diagonal tower equivalence from the earlier paper over an
algebraic closure of the residue field. Scaling the inputs and reading
scaled outputs costs no gates after passing to linear parts. In particular,
the argument does not require a square root in the coefficient ring.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity

open MachineProofs.CayleyDickson MachineProofs.CayleyDickson.Proofs
open MachineProofs.LoopAlgebras OpenTanuki.StraightLine TrivSqZeroExt MvPolynomial
open private firstJet sign_jet row_jet from CDComplexity.WalshCircuit

universe u v
variable {R : Type u} [CommRing R] {F : Type v} [Field F] {n J m : ℕ}

/-- Independent pairs of inputs with the doubling parameters μ₁ through μₙ.
The wire equalities are identities of formal polynomials. -/
def ComputesParameterized (μ : ℕ → R) (n J : ℕ)
    (P : Program R (J * 2^n + J * 2^n) m) : Prop :=
  ∀ (j : Fin J) (r : Index n), ∃ i : Fin m,
    P.run (X : Fin (J * 2^n + J * 2^n) → MvPolynomial _ R) i =
      multiply (fun k => C (μ k)) n
        (fun p => X (finSumFinEquiv (.inl (batchIndex n J (j,p)))))
        (fun q => X (finSumFinEquiv (.inr (batchIndex n J (j,q))))) r

namespace Parameters

private def pack {A : Type*} [CommRing A] (x y : Fin J → Coordinates A n)
    (i : Fin (J * 2^n + J * 2^n)) : A :=
  (finSumFinEquiv.symm i).elim
    (fun a => Function.uncurry x ((batchIndex n J).symm a))
    (fun a => Function.uncurry y ((batchIndex n J).symm a))

private theorem eval {μ : ℕ → R} {P : Program R (J * 2^n + J * 2^n) m}
    (h : ComputesParameterized μ n J P)
    {A : Type*} [CommRing A] [Algebra R A] (x y : Fin J → Coordinates A n)
    (j : Fin J) (r : Index n) :
    ∃ i, P.run (pack x y) i = multiply (fun k => algebraMap R A (μ k)) n (x j) (y j) r := by
  obtain ⟨i,hi⟩ := h j r
  refine ⟨i, ?_⟩
  let f := aeval (pack x y) (R := R)
  have e := congrArg f hi
  rw [Program.run_algHom, show f ∘ X = pack x y by ext; simp [f]] at e
  rw [e, ← AlgHom.coe_toRingHom]
  have hm := congrFun (map_multiply f.toRingHom (fun k => C (μ k)) n
    (fun p => X (finSumFinEquiv (.inl (batchIndex n J (j,p)))))
    (fun q => X (finSumFinEquiv (.inr (batchIndex n J (j,q)))))) r
  refine hm.trans ?_
  congr 2
  · ext k
    simp [f]
  · funext p
    change aeval (pack x y) (R := R) (X (finSumFinEquiv (.inl (batchIndex n J (j,p))))) = _
    rw [aeval_X]
    simp only [pack, Equiv.symm_apply_apply, Sum.elim_inl, Function.uncurry]
  · funext q
    change aeval (pack x y) (R := R) (X (finSumFinEquiv (.inr (batchIndex n J (j,q))))) = _
    rw [aeval_X]
    simp only [pack, Equiv.symm_apply_apply, Sum.elim_inr, Function.uncurry]

/-- Each diagonal entry acts by a scalar on a row, even when the
entries are taken in an extension of the coefficient ring. -/
private theorem scale_rows {ι : Type} [DecidableEq ι] {s : ℕ} {S : Set (ι → F)}
    (circuit : LinearCircuit F ι s S) (τ : ℕ → F) (x : Coordinates (Jet F ι) n)
    (hx : ∀ r, (x r).snd ∈ S) :
    ∀ r, (rescaleTower (fun k => inl (τ k)) n x r).snd ∈ S := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    intro r
    rw [rescaleTower, pair]
    split
    · rw [Pi.smul_apply, smul_eq_mul, inl_mul_eq_smul, snd_smul]
      exact circuit.scale _ (ih (right x) (fun a => hx (Fin.cons true a)) _)
    · exact ih (left x) (fun a => hx (Fin.cons false a)) _

private theorem roots [Algebra R F] [IsAlgClosed F] {μ : ℕ → R}
    (hu : ∀ k, 1 ≤ k → k ≤ n → IsUnit (μ k)) :
    ∃ τ : ℕ → F, ∀ k, 1 ≤ k → k ≤ n →
      algebraMap R F (μ k) * (τ k * τ k) = -1 ∧ τ k ≠ 0 := by
  choose τ ht using fun k => IsAlgClosed.exists_pow_nat_eq
    (-(algebraMap R F (μ k))⁻¹) (show 0 < 2 by decide)
  refine ⟨τ, fun k hk hn => ?_⟩
  have h := ((hu k hk hn).map (algebraMap R F)).ne_zero
  have he : algebraMap R F (μ k) * (τ k * τ k) = -1 := by
    rw [← sq, ht, mul_neg, mul_inv_cancel₀ h]
  exact ⟨he, fun hz => by simp [hz] at he⟩

/-- The rescaling and its inverse are applied to rows of the linear circuit.
They never add arithmetic instructions to the given program. -/
theorem walsh_circuit (F : Type v) [Field F] [Algebra R F] [IsAlgClosed F]
    {μ : ℕ → R} (hu : ∀ k, 1 ≤ k → k ≤ n+2 → IsUnit (μ k))
    {P : Program R (J * 2^(n+2) + J * 2^(n+2)) m} (h : ComputesParameterized μ (n+2) J P) :
    ∃ s ≤ P.cost Costs.total, ComputesWalsh F n J s := by
  let ι := Fin J × Index n
  let A := Jet F ι
  obtain ⟨τ,ht⟩ := roots (F := F) hu
  let t : ℕ → A := fun k => inl (τ k)
  let ti : ℕ → A := fun k => inl (τ k)⁻¹
  have params (k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n+2) :
      algebraMap R A (μ k) * (t k * t k) = -1 := by
    change inl (algebraMap R F (μ k)) * (inl (τ k) * inl (τ k)) = (-1 : Jet F ι)
    rw [inl_mul_inl, inl_mul_inl, (ht k hk hn).1, inl_neg, inl_one]
  have inv (k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n+2) : t k * ti k = 1 := by
    change (inl (τ k) * inl (τ k)⁻¹ : Jet F ι) = 1
    rw [inl_mul_inl, mul_inv_cancel₀ (ht k hk hn).2, inl_one]
  let x : Fin J → Coordinates A (n+2) := fun j => walshInput (firstJet F j)
  let y : Fin J → Coordinates A (n+2) := fun _ _ => 1
  let u := fun j => rescaleTower t (n+2) (x j)
  let v := fun j => rescaleTower t (n+2) (y j)
  have free (i) : (pack u v i).snd ∈ inputRows F ι := by
    unfold pack
    cases finSumFinEquiv.symm i with
    | inl a =>
      obtain ⟨⟨j,p⟩, rfl⟩ := (batchIndex (n+2) J).surjective a
      simp only [Sum.elim_inl, Function.uncurry, Equiv.symm_apply_apply]
      apply scale_rows .input τ (x j) _ p
      intro q
      simp only [x, walshInput]
      split
      · exact Or.inr ⟨(j, ((tagEquiv n).symm q).1), paritySign F ((tagEquiv n).symm q).1,
          by rw [paritySign, sign_jet, inl_mul_eq_smul, snd_smul]; rfl⟩
      · exact Or.inl rfl
    | inr a =>
      obtain ⟨⟨j,p⟩, rfl⟩ := (batchIndex (n+2) J).surjective a
      simp only [Sum.elim_inr, Function.uncurry, Equiv.symm_apply_apply]
      exact scale_rows .input τ (y j) (fun _ => Or.inl rfl) p
  obtain ⟨s,S,hs,circuit,hrows⟩ := linear_parts P (pack u v) free
  refine ⟨s,hs,S,circuit,?_⟩
  intro j r
  have rows (p : Index (n+2)) :
      (rescaleTower t (n+2) (product (n+2) (x j) (y j)) p).snd ∈ S := by
    obtain ⟨i,hi⟩ := eval h u v j p
    rw [product, rescale_tower_multiply t _ _ _ params]
    exact hi ▸ hrows i
  have hr := scale_rows circuit (fun k => (τ k)⁻¹) _ rows (tag r t3)
  rw [rescale_tower_inverse t ti _ inv] at hr
  change (product (n+2) (walshInput (firstJet F j)) (fun _ => 1) (tag r t3)).snd ∈ S at hr
  rw [walsh_restriction] at hr
  have he := circuit.scale (paritySign F r) hr
  simpa [paritySign, sign_jet, row_jet, smul_smul, parity_sq] using he

end Parameters

/-- Remark 3.5 at batch size J. Only the doubling parameters through
the given level are required to be units. -/
theorem parameter_lower_of_walsh [Nontrivial R] {c : ℝ} (hc : WalshLowerAt.{u} J c)
    (hcpos : 0 < c) (h2 : IsUnit (2 : R)) (hn : 3 ≤ n)
    {μ : ℕ → R} (hu : ∀ k, 1 ≤ k → k ≤ n → IsUnit (μ k))
    {P : Program R (J * 2^n + J * 2^n) m} (h : ComputesParameterized μ n J P) :
    c / (4 * Real.sqrt 3) * J * 2^n * Real.sqrt n ≤ P.cost Costs.total := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  have hk : 1 ≤ k := by omega
  obtain ⟨M,hM⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field M
  let F := AlgebraicClosure (R ⧸ M)
  have hF : (2 : F) ≠ 0 := by
    simpa only [map_ofNat] using (h2.map (algebraMap R F)).ne_zero
  obtain ⟨s,hs,hw⟩ := Parameters.walsh_circuit F hu h
  exact (walsh_dimension_loss hcpos hk).trans ((hc F hF k s hk hw).trans (Nat.cast_le.mpr hs))

end CDComplexity
