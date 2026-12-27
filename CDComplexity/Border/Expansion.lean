import CDComplexity.Border.Moments
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Exact expansions in the motion parameter

AtOrder e f b records a polynomial remainder, so it can be used after
any substitution for δ, including in rings with zero divisors. All
coefficients up to order e are specified, even over finite rings.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Border
open Polynomial
variable {A I : Type*} [CommRing A] {e : ℕ} {f g : A → A} {a b : A}

/-- A polynomial expression in δ. -/
def Poly (f : A → A) := ∃ p : Polynomial A, ∀ δ, f δ = p.eval δ

theorem Poly.const (a : A) : Poly (fun _ => a) := ⟨C a, by simp⟩

theorem Poly.var : Poly (fun δ : A => δ) := ⟨X, by simp⟩

theorem Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun δ => f δ + g δ) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, by simp [hp, hq]⟩

theorem Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun δ => f δ * g δ) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, by simp [hp, hq]⟩

theorem Poly.sum [Fintype I] {F : I → A → A} (h : ∀ i, Poly (F i)) :
    Poly (fun δ => ∑ i, F i δ) := by
  unfold Poly at h
  choose p hp using h
  exact ⟨∑ i, p i, by simp [hp, eval_finsetSum]⟩

/-- The term at order e and the entire remaining polynomial. -/
def AtOrder (e : ℕ) (f : A → A) (b : A) : Prop :=
  ∃ p : Polynomial A, ∀ δ, f δ = δ^e * (b + δ * p.eval δ)

namespace AtOrder
theorem add (hf : AtOrder e f a) (hg : AtOrder e g b) :
    AtOrder e (fun δ => f δ + g δ) (a+b) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, fun δ => by dsimp only; rw [hp, hq, eval_add]; ring⟩

theorem scale (hf : AtOrder e f a) (c : A) :
    AtOrder e (fun δ => c * f δ) (c*a) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨C c*p, fun δ => by dsimp only; rw [hp, eval_mul, eval_C]; ring⟩

theorem shift (hf : AtOrder e f a) (j : ℕ) : AtOrder (j+e) (fun δ => δ^j * f δ) a := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p, fun δ => by dsimp only; rw [hp, pow_add, mul_assoc]⟩

theorem sum [Fintype I] {F : I → A → A} {c : I → A} (h : ∀ i, AtOrder e (F i) (c i)) :
    AtOrder e (fun δ => ∑ i, F i δ) (∑ i, c i) := by
  unfold AtOrder at h
  choose p hp using h
  exact ⟨∑ i, p i, fun δ => by simp only [hp, eval_finsetSum, Finset.mul_sum,
    Finset.sum_add_distrib, mul_add]⟩
end AtOrder

namespace Fractions
variable [Fintype I] [DecidableEq I] (F : Fractions I A) (W D : I → I → A) (half : A)

theorem motion_pair (hh : half*2 = 1) (hw : ∀ i j, W i j = -W j i) {i j : I} (h : i ≠ j) :
    AtOrder 2 (fun δ => F.μ (F.motion W D half i δ * F.motion W D half j δ)) (D i j + D j i) := by
  let P := F.dual (W i)
  let Q := F.dual (W j)
  let U := F.correction W D half i
  let V := F.correction W D half j
  refine ⟨C (F.μ (P*V) + F.μ (U*Q)) + X * C (F.μ (U*V)), fun δ => ?_⟩
  simp only [motion, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
    smul_eq_mul, F.orthogonal h, eval_add, eval_mul, eval_X, eval_C, P, Q, U, V]
  linear_combination δ * F.linear_cancel W hw i j + δ^2 * F.quadratic_cancel W D half hh i j

def perturb (i : I) (δ : A) : Option I → A := F.dual (W i) + δ • F.correction W D half i

theorem perturb_poly (i : I) (x : Option I) : Poly (fun δ => F.perturb W D half i δ x) :=
  (Poly.const _).add (Poly.var.mul (Poly.const _))

theorem μ_poly {f : A → Option I → A} (h : ∀ x, Poly (fun δ => f δ x)) :
    Poly (fun δ => F.μ (f δ)) := by
  conv => arg 1; ext δ; rw [μ_sum]
  exact Poly.sum (fun x => (Poly.const _).mul (h x))

omit [Fintype I] [DecidableEq I] in
/-- A convenient factorization of the higher-order terms. -/
private theorem bump_three (a b c x y z : Option I → A) (δ : A) :
    (a+δ • x)*(b+δ • y)*(c+δ • z) =
      a*b*c + δ • (x*b*c + a*y*c + a*b*z) +
      δ^2 • (x*y*c + x*b*z + a*y*z + δ • (x*y*z)) := by
  funext v
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem motion_triple (hw : ∀ i j, W i j = -W j i) {i j k : I}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    AtOrder 1 (fun δ => F.μ
      (F.motion W D half i δ * F.motion W D half j δ * F.motion W D half k δ))
      (F.diff W i j k + F.diff W j k i + F.diff W k i j) := by
  let T := F.perturb W D half
  let B := F.correction W D half
  let a := F.φ i
  let b := F.φ j
  let c := F.φ k
  let f := fun δ => T i δ * T j δ * c + T i δ * b * T k δ + a * T j δ * T k δ +
      δ • (T i δ * T j δ * T k δ)
  have hpoly : Poly (fun δ => F.μ (f δ)) := by
    apply F.μ_poly
    intro x
    have t (l : I) : Poly (fun δ => T l δ x) := F.perturb_poly W D half l x
    exact (((((t i).mul (t j)).mul (Poly.const (c x))).add
      (((t i).mul (Poly.const (b x))).mul (t k))).add
      (((Poly.const (a x)).mul (t j)).mul (t k))).add
      (Poly.var.mul (((t i).mul (t j)).mul (t k)))
  obtain ⟨p,hp⟩ := hpoly
  refine ⟨C (F.μ (B i*b*c) + F.μ (a*B j*c) + F.μ (a*b*B k)) + p, fun δ => ?_⟩
  have he (l : I) : F.motion W D half l δ = F.φ l + δ • T l δ := by
    simp only [motion, T, perturb, smul_add, smul_smul, sq, add_assoc]
  dsimp only at hp ⊢
  rw [he, he, he, bump_three, map_add, map_add, map_smul, map_smul, F.triple_zero hij hjk hki]
  change 0 + δ • F.μ (T i δ*b*c + a*T j δ*c + a*b*T k δ) + δ^2 • F.μ (f δ) = _
  rw [hp, eval_add, eval_C, ← F.triple_linear W hw hij hjk hki]
  simp only [a, b, c, B, T, perturb, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    map_add, map_smul, smul_eq_mul]
  ring

end Fractions
end CDComplexity.Border
