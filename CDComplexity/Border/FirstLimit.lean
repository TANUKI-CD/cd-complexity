import CDComplexity.Border.TreeIdentity
import CDComplexity.Border.Expansion

/-!
# Polynomial cancellation in the first limit (Proposition 8.4)

The three slots have disjoint sets of poles. Their cyclic order places
one copy of the pairing at each of (0,1), (1,2), (2,0). We orient the
second-order correction forward instead of backward. Only its symmetric
part occurs in the answer.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Border
open MachineProofs.CayleyDickson

variable {n : ℕ} {A : Type*} [CommRing A]

abbrev Slot (n : ℕ) := Fin 3 × Node n
abbrev Samples (n : ℕ) := Option (Slot n)

theorem count_terms (n : ℕ) : Fintype.card (Samples n) + 1 = 3 * 2^n - 1 := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have := Node.card_add_one n
  omega

def skew (T : Node n → Node n → A) (i j : Slot n) : A :=
  (if j.1 = i.1 + 1 then T i.2 j.2 else 0) - (if i.1 = j.1 + 1 then T j.2 i.2 else 0)

theorem skew_swap (T : Node n → Node n → A) (i j : Slot n) : skew T i j = -skew T j i := by
  unfold skew
  rw [neg_sub]

theorem next_ne (m : Fin 3) : m + 1 ≠ m := by revert m; decide
theorem two_ne (m : Fin 3) : m ≠ m + 1 + 1 := by revert m; decide

theorem skew_next (T : Node n → Node n → A) (m : Fin 3) (p q : Node n) :
    skew T (m,p) (m+1,q) = T p q := by simp [skew, two_ne]

def paired (half : A) (i j : Slot n) : A :=
  if j.1 = i.1+1 ∧ j.2 = i.2.opp then -(half^i.2.depth) else 0

variable (F : Fractions (Slot n) A) (T : Node n → Node n → A) (ι half : A)

def signal (m : Fin 3) (x : Coordinates A n) (δ : A) : Samples n → A :=
  ∑ p, g ι p x • F.motion (skew T) (paired half) half (m,p) δ

def factor (m : Fin 3) (x : Coordinates A n) (δ : A) : Samples n → A :=
  realPart x • (1 : Samples n → A) + δ • signal F T ι half m x δ

@[simp] theorem μ_signal (m : Fin 3) (x : Coordinates A n) (δ : A) :
    F.μ (signal F T ι half m x δ) = 0 := by simp [signal, map_sum]

theorem signal_pair (hh : half*2 = 1) (m : Fin 3) (x y : Coordinates A n) :
    AtOrder 2 (fun δ => F.μ (signal F T ι half m x δ * signal F T ι half (m+1) y δ))
      (-pairTree ι half x y) := by
  have h (p q : Node n) := (F.motion_pair (skew T) (paired half) half hh (skew_swap T)
    (show (m,p) ≠ (m+1,q) from fun e => next_ne m (congrArg Prod.fst e.symm))).scale
      (g ι p x * g ι q y)
  have hsum := AtOrder.sum (fun p => AtOrder.sum (h p))
  have hval (p : Node n) :
      ∑ q, g ι p x * g ι q y * (paired half (m,p) (m+1,q) + paired half (m+1,q) (m,p)) =
        -(half^p.depth * g ι p x * g ι p.opp y) := by
    rw [Fintype.sum_eq_single p.opp]
    · simp [paired, two_ne]; ring
    · intro q hq
      simp [paired, hq, two_ne]
  simp only [hval, Finset.sum_neg_distrib] at hsum
  simp only [signal, Finset.sum_mul]
  simpa only [pairTree, Finset.mul_sum, mul_smul_comm, smul_mul_assoc,
    map_sum, map_smul, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hsum

def third (x y z : Coordinates A n) :=
  ∑ p : Node n, ∑ q : Node n, ∑ r : Node n, g ι p x * g ι q y * g ι r z *
    (F.diff (skew T) (0,p) (1,q) (2,r) + F.diff (skew T) (1,q) (2,r) (0,p) +
      F.diff (skew T) (2,r) (0,p) (1,q))

private theorem sum_three {I B : Type*} [Fintype I] [CommRing B] (a b c : I → B) :
    (∑ i, a i) * (∑ i, b i) * (∑ i, c i) = ∑ i, ∑ j, ∑ k, a i * b j * c k := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem signal_triple (x y z : Coordinates A n) :
    AtOrder 1 (fun δ => F.μ
      (signal F T ι half 0 x δ * signal F T ι half 1 y δ * signal F T ι half 2 z δ))
      (third F T ι x y z) := by
  have h (p q r : Node n) := (F.motion_triple (skew T) (paired half) half (skew_swap T)
    (show ((0 : Fin 3),p) ≠ (1,q) by simp)
    (show ((1 : Fin 3),q) ≠ (2,r) by simp)
    (show ((2 : Fin 3),r) ≠ (0,p) by simp)).scale (g ι p x * g ι q y * g ι r z)
  have hsum := AtOrder.sum (fun p => AtOrder.sum (fun q => AtOrder.sum (h p q)))
  simp only [signal, sum_three]
  simpa only [third, mul_smul_comm, smul_mul_assoc,
    map_sum, map_smul, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hsum

private theorem expand_three {V : Type*} (l : (V → A) →ₗ[A] A) (a b c δ : A)
    (x y z : V → A) (h1 : l 1 = 1) (hx : l x = 0) (hy : l y = 0) (hz : l z = 0) :
    l ((a • 1 + δ • x) * (b • 1 + δ • y) * (c • 1 + δ • z)) - a*b*c =
      δ^2 * (c * l (x*y) + a * l (y*z) + b * l (z*x)) + δ^3 * l (x*y*z) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    map_add, map_smul, smul_eq_mul, h1, hx, hy, hz, mul_comm z x]
  ring

def firstValue (x y z : Coordinates A n) :=
  realPart x * realPart y * realPart z -
    (pairTree ι half x y * realPart z + pairTree ι half y z * realPart x +
      pairTree ι half z x * realPart y) + third F T ι x y z

def average (x y z : Coordinates A n) (δ : A) :=
  F.μ (factor F T ι half 0 x δ * factor F T ι half 1 y δ * factor F T ι half 2 z δ)

theorem first_expansion (hh : half*2 = 1) (x y z : Coordinates A n) :
    AtOrder 4 (fun δ => average F T ι half x y z δ - realPart x * realPart y * realPart z)
      (firstValue F T ι half x y z - realPart x * realPart y * realPart z) := by
  have hxy := (signal_pair F T ι half hh 0 x y).scale (realPart z)
  have hyz := (signal_pair F T ι half hh 1 y z).scale (realPart x)
  have hzx := (signal_pair F T ι half hh 2 z x).scale (realPart y)
  have h := (((hxy.add hyz).add hzx).shift 2).add ((signal_triple F T ι half x y z).shift 3)
  have he : firstValue F T ι half x y z - realPart x * realPart y * realPart z =
      realPart z * -pairTree ι half x y + realPart x * -pairTree ι half y z +
      realPart y * -pairTree ι half z x + third F T ι x y z := by unfold firstValue; ring
  rw [he]
  have hex (δ : A) := expand_three F.μ (realPart x) (realPart y) (realPart z) δ
    (signal F T ι half 0 x δ) (signal F T ι half 1 y δ) (signal F T ι half 2 z δ)
    F.μ_one (μ_signal ..) (μ_signal ..) (μ_signal ..)
  simp only [average, factor, hex]
  exact h

end CDComplexity.Border
