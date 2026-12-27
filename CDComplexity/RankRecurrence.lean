import CDComplexity.Cut
import CDComplexity.RankReduction
import Mathlib.Data.Nat.Log

/-!
# From a weighted-cube bound to Theorem C

Only a polynomial in the binary logarithm of the number of directions is
needed in the exponent of the required copy count. The argument below
allows *any* fixed degree. We cut at consecutive tower thresholds instead
of rounding the real-valued cut in the manuscript.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open MachineProofs.LoopAlgebras

def tower : ℕ → ℕ
  | 0 => 1
  | j+1 => 2 ^ tower j

theorem tower_step (j : ℕ) : tower j < tower (j+1) := by
  rw [tower]
  exact Nat.lt_two_pow_self

theorem tower_mono : Monotone tower := (strictMono_nat_of_lt_succ tower_step).monotone

theorem tower_above (j : ℕ) : j < tower j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih => exact Nat.lt_of_le_of_lt ih (tower_step j)

def logStar (k : ℕ) := Nat.find (show ∃ j, k ≤ tower j from ⟨k, (tower_above k).le⟩)

theorem logStar_iff (k j : ℕ) : logStar k ≤ j ↔ k ≤ tower j := by
  have h : ∃ i, k ≤ tower i := ⟨k, (tower_above k).le⟩
  exact ⟨fun e => (Nat.find_spec h).trans (tower_mono e), fun e => Nat.find_min' h e⟩

universe u
/-- The input to the recurrence. Only power-of-two copy counts occur. -/
def CubeRankBound (C D A : ℕ) : Prop :=
  ∀ (R : Type u) [CommRing R] [Nontrivial R],
    ∀ (L m : ℕ), 1 ≤ L → C * (Nat.clog 2 (2*L))^D ≤ m →
      TriRankLE (cube (R := R) (L := L) (I := Index m)) (A * 2^(m+L))

/-- An integer version of the hypothesis of (5.5) for K = 2^m. -/
def CubeRank55 (C A : ℕ) : Prop :=
  ∀ (R : Type u) [CommRing R] [Nontrivial R],
    ∀ (L m : ℕ), 1 ≤ L →
      (let t := Nat.clog 2 (2*L)
       C * t^4 * (Nat.clog 2 (2*t))^3 ≤ m) →
      TriRankLE (cube (R := R) (L := L) (I := Index m)) (A * 2^(m+L))

theorem CubeRank55.weaken {C A : ℕ} (h : CubeRank55.{u} C A) :
    CubeRankBound.{u} C 7 A := by
  intro R _ _ L m hL hm
  apply h R L m hL
  let t := Nat.clog 2 (2*L)
  have ht : 0 < t := Nat.clog_pos (by decide) (by omega)
  have hlog : Nat.clog 2 (2*t) ≤ t := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [hs]
    apply Nat.clog_le_of_le_pow
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  calc
    _ ≤ C * t^4 * t^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog _)
    _ = C * t^7 := by ring
    _ ≤ m := hm

/-- The logarithmic condition for cutting above depth B^(D+1). -/
theorem enough_copies {C D B L : ℕ} (hB : C * (D+2)^D < B)
    (hL : L ≤ (2^B)^(D+1)) :
    C * (Nat.clog 2 (2*L))^D ≤ B^(D+1) := by
  have hc : Nat.clog 2 (2*L) ≤ (D+2) * B := by
    apply Nat.clog_le_of_le_pow
    calc
      _ ≤ 2 * (2^B)^(D+1) := Nat.mul_le_mul_left _ hL
      _ = 2 ^ (1 + B * (D+1)) := by rw [pow_add (2:ℕ) 1, pow_one, pow_mul]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        rw [mul_add, add_mul, mul_one, mul_comm B D]
        omega
  calc
    _ ≤ C * ((D+2)*B)^D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
    _ = (C * (D+2)^D) * B^D := by rw [mul_pow, mul_assoc]
    _ ≤ B * B^D := Nat.mul_le_mul_right _ hB.le
    _ = B^(D+1) := (pow_succ' _ _).symm

variable {R : Type u} [CommRing R] [Nontrivial R] {C D A : ℕ}

/-- One cut, including the normalized arithmetic on the two rank costs. -/
theorem rank_cut_step (h : CubeRankBound.{u} C D A)
    {m L B : ℕ} (hL : 1 ≤ L) (hm : C * (Nat.clog 2 (2*L))^D ≤ m)
    (hb : omegaRank R m ≤ B * 2^m) :
    omegaRank R (m+L) ≤ (B + A) * 2^(m+L) := by
  refine (rank_cut (h R L m hL hm)).trans ?_
  calc
    _ ≤ A * 2^(m+L) + 2^L * (B * 2^m) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
    _ = _ := by rw [pow_add]; ring

theorem rank_at_tower (h : CubeRankBound.{u} C D A)
    (s : ℕ) (hs : C * (D+2)^D ≤ s) (j k : ℕ) (hk : k ≤ tower (s+j) ^ (D+1)) :
    omegaRank R k ≤ (tower s ^ (D+1) + j*A) * 2^k := by
  induction j generalizing k with
  | zero =>
    simp only [Nat.add_zero, zero_mul] at hk ⊢
    exact (omegaRank_naive R k).trans (Nat.mul_le_mul_right _ hk)
  | succ j ih =>
    let B := tower (s+j)
    let m := B^(D+1)
    have hB : C * (D+2)^D < B :=
      lt_of_le_of_lt (hs.trans (Nat.le_add_right _ _)) (tower_above _)
    rw [Nat.succ_mul, ← Nat.add_assoc]
    by_cases hkm : k ≤ m
    · exact (ih k hkm).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hkm)
      refine rank_cut_step h (by omega) (enough_copies hB ?_) (ih m le_rfl)
      rw [← Nat.add_assoc, tower] at hk
      exact le_trans (Nat.le_add_left _ _) hk

/-- The mirror recurrence only uses the bound for the cube.
It never divides by two. -/
theorem mirror_rank_of_cube (h : CubeRankBound.{u} C D A) :
    ∃ B : ℕ, ∀ (R : Type u) [CommRing R] [Nontrivial R],
      ∀ n : ℕ, omegaRank R n ≤ B * (1 + logStar n) * 2^n := by
  let s := C * (D+2)^D
  let M := tower s ^ (D+1)
  refine ⟨M+A, ?_⟩
  intro R _ _ n
  have hk : n ≤ tower (s+logStar n) ^ (D+1) := by
    have hu := (logStar_iff n (logStar n)).mp le_rfl
    exact (hu.trans (tower_mono (Nat.le_add_left _ _))).trans
      (Nat.le_self_pow (by omega) _)
  have hb : omegaRank R n ≤ (M + logStar n * A) * 2^n := rank_at_tower h s le_rfl _ _ hk
  exact hb.trans (by ring_nf; omega)

/-- Theorem C follows by transporting the mirror bound through the
change of basis. This last step needs two to be a unit. -/
theorem theoremC_of_cube (h : CubeRankBound.{u} C D A) :
    ∃ B : ℕ, ∀ (R : Type u) [CommRing R] [Nontrivial R], IsUnit (2 : R) →
      ∀ n : ℕ, omegaRank R n ≤ B * (1 + logStar n) * 2^n ∧
        cdRank R n ≤ B * (1 + logStar n) * 2^n := by
  obtain ⟨B,hB⟩ := mirror_rank_of_cube h
  refine ⟨3 + 9*B, ?_⟩
  intro R _ _ htwo n
  have hb := hB R n
  have hd := Nat.mul_le_mul_left 3 (cost_le_three R)
  have hp := (rank_forward_sharp htwo n).trans (Nat.add_le_add_left (Nat.mul_le_mul hd hb) _)
  exact ⟨hb.trans (by ring_nf; omega), hp.trans (by ring_nf; omega)⟩

end CDComplexity
