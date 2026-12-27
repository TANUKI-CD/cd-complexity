import CDComplexity.Cube.Rank
import CDComplexity.Cube.Support
import CDComplexity.Cube.SecondShift

/-!
# Counting products after two coefficient shifts

The inner invocation handles the d matrices of the truncated algebra,
so only the logarithm of d enters its configuration. The outer
coefficient shift has d = 2a+1, and recovers a+1 independent copies.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace CDComplexity.Cube
open MachineProofs.LoopAlgebras
open scoped Kronecker
open Classical

variable {R : Type*} [CommRing R] [Nontrivial R]
  {L u v d z a : ℕ} {I J K B : Type} [DecidableEq I] [DecidableEq J] [Fintype K] [Fintype B]

theorem Factored.cube_shift
    (h : Factored (atomic (Truncated R a) J (L := L)) (parameter R a ^ a) B)
    (hm : BatchProduct R (Truncated R a) I K) :
    Factored (atomic R (J × (I × Fin (a+1))) (L := L)) 1 (B × K) := by
  have he : Factored (fun w : Weight L =>
      (atomic R J w).map (algebraMap R (Truncated R a))) (parameter R a ^ a) B := by
    refine h.congr (fun w => ?_)
    congr 1
    ext
    simp [atomic]
  obtain ⟨p,q,r,hh⟩ := he.descend hm
  refine ⟨p,fun y => q ((y.1,y.2.1),y.2.2),fun x => r ((x.1,x.2.1),x.2.2),?_⟩
  rintro w ⟨η,k,i⟩ ⟨ξ,j,l⟩
  rw [←hh]
  by_cases h : i=l <;> simp [atomic,h]

namespace Cloud

variable (G : Cloud (Fin L) u) (H : Cloud G.labels v) (Z : Cloud G.Active d)
  (F : Cloud (Fin (degree (pole u v d))) z)

theorem core_pos : 0 < Fintype.card (G.Core H.A) := by
  simp only [Core,Fintype.card_prod]
  exact Nat.mul_pos (Nat.mul_pos G.pos G.pos) H.pos

theorem inside_size : Fintype.card (G.Inside H.B) ≤ 2^19 * Fintype.card (G.Core H.A) := by
  simp only [Inside,Mark,Core,Fintype.card_prod,Fintype.card_sum]
  have h := G.expand
  calc
    _ ≤ 64*Fintype.card G.A * (65*Fintype.card G.A) * (64*Fintype.card H.A) :=
      Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) H.expand
    _ = (64*65*64)*(Fintype.card G.A * Fintype.card G.A * Fintype.card H.A) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem rows_pos : 0 < Fintype.card (G.rows H Z) := by
  unfold rows
  rw [Fintype.card_prod]
  exact Nat.mul_pos (G.core_pos H) Z.pos

theorem rows_size {g h : ℕ} (hg : Fintype.card G.A ≤ 2^g)
    (hh : Fintype.card H.A ≤ 2^h) (hz : Fintype.card Z.A ≤ 2^h) :
    Fintype.card (G.rows H Z) ≤ 2^(2*g+2*h) := by
  simp only [rows,Core,Fintype.card_prod]
  rw [show 2*g+2*h = g+g+h+h by omega,pow_add,pow_add (2:ℕ) (g+g),pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hg hg) hh) hz

theorem pieces_size :
    Fintype.card (G.pieces H Z) ≤ 2^27*2^L*Fintype.card (G.rows H Z) := by
  have h : Fintype.card (G.Inside H.B) + Fintype.card (G.Core H.A) ≤
      2^20 * Fintype.card (G.Core H.A) := by
    have := G.inside_size H
    norm_num at this ⊢
    omega
  unfold pieces
  rw [Fintype.card_sum,← two_mul,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_prod (G.Inside H.B) Z.B,
    Fintype.card_prod (G.Core H.A) Z.B,← Nat.add_mul, show Fintype.card (Index L) = 2^L by simp [Index]]
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul h Z.expand))).trans ?_
  unfold rows
  rw [Fintype.card_prod (G.Core H.A) Z.A]
  exact le_of_eq (by ring)

abbrev columns := G.rows H Z × (F.groups × Fin (pole u v d + 1))

abbrev cost := G.pieces H Z × F.operations

theorem columns_pos : 0 < Fintype.card (G.columns H Z F) := by
  unfold columns
  rw [Fintype.card_prod,Fintype.card_prod F.groups _]
  exact Nat.mul_pos (G.rows_pos H Z) (Nat.mul_pos F.groups_pos Fintype.card_pos)

theorem columns_size {g h b : ℕ} (hg : Fintype.card G.A ≤ 2^g)
    (hh : Fintype.card H.A ≤ 2^h) (hz : Fintype.card Z.A ≤ 2^h)
    (hb : pole u v d + 1 ≤ 2^b) :
    Fintype.card (G.columns H Z F) ≤ 2^(2*g+2*h+(19*z+2+b)) := by
  unfold columns
  rw [Fintype.card_prod,Fintype.card_prod F.groups _,Fintype.card_fin,pow_add,
    pow_add (2:ℕ) (19*z+2)]
  exact Nat.mul_le_mul (G.rows_size H Z hg hh hz) (Nat.mul_le_mul F.groups_size hb)

theorem cost_size :
    Fintype.card (G.cost H Z F) ≤ 2^38*2^L*Fintype.card (G.columns H Z F) := by
  unfold cost columns
  rw [Fintype.card_prod,Fintype.card_prod (G.rows H Z) _,Fintype.card_prod F.groups _,
    Fintype.card_fin (pole u v d+1)]
  refine (Nat.mul_le_mul (G.pieces_size H Z) F.operations_size).trans ?_
  have he : degree (pole u v d) ≤ 2*(pole u v d+1) := by unfold degree;omega
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2^10) he))) ?_
  exact le_of_eq (by ring)

include G H Z F in
theorem rank_bound {T : Type} [Fintype T] [DecidableEq T]
    (hm : Fintype.card (G.columns H Z F) ≤ Fintype.card T) :
    TriRankLE (cube (R := R) (L := L) (I := T)) (2^39 * 2^L * Fintype.card T) := by
  have h := G.scaled_sparse H Z (nilpotent R (pole u v d))
  have hm' := F.multiplier (powers R (pole u v d))
  have hf := h.cube_shift hm'
  exact hf.grouping (G.columns_pos H Z F) hm (G.cost_size H Z F)

end Cloud
end CDComplexity.Cube
