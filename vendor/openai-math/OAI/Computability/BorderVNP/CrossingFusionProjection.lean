-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CrossingFusionFlags
import OAI.Computability.BorderVNP.PackedChoiceMux
import OAI.Computability.VPVNP.VerifierMachineIteration
import OAI.Computability.VPVNP.ParseIncidenceDefs
import OAI.Computability.BorderVNP.TeamNativeNonzeroCongr
import OAI.Computability.VPVNP.VerifierMachineSelector

-- OAI/Computability/BorderVNP/CrossingFusionStageFrames.lean
section

/-!
# Wiring all signed stages to one Boolean input

Every vertex compares the bits of its terminal and mode against the possible
labels. It reads the shared occupation masks directly from the two adjacent
boundaries. The energy tests and local signed verifiers run in parallel.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size)

variable {m d : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

private noncomputable def stageExpr (f : Checkers w left b) (i : Fin d) :
    Query (2^m) (leastEnergy m) (i.val*leastEnergy m) ⊕ Fin (f i).guesses → Expr (Raw f)
  | .inl (.inl x) => OracleBinaryTarget.expr (fun k => .inl (i.rev,k)) x.val
  | .inl (.inr (.inl j)) => OracleBinaryTarget.expr (fun k => .inr (.inl (i.rev,k))) j.val
  | .inl (.inr (.inr (.inl k))) => .input (.inr (.inr (.inl ⟨i.castSucc,k⟩)))
  | .inl (.inr (.inr (.inr k))) =>
    .input (.inr (.inr (.inl ⟨i.succ,k.cast (Nat.succ_mul i.val (leastEnergy m)).symm⟩)))
  | .inr k => .input (.inr (.inr (.inr ⟨i,k⟩)))

/-- The local signed flags read from the shared inputs and the private witness block. -/
noncomputable def stageFrame (f : Checkers w left b) (i : Fin d) : Frame (Raw f) Bool :=
  (f i).frame.subst ((Frame.initial id).step (stageExpr f i))

private theorem stageExpr_encode (f : Checkers w left b) (i : Fin d) (g : Data f) :
    (fun k => (stageExpr f i k).eval (encode f g)) =
      Sum.elim (stageQuery i g.1 g.2.1 g.2.2.1) (g.2.2.2 i) := by
  funext k
  rcases k with (x | j | v | v) | a
  · change (OracleBinaryTarget.expr _ x.val).eval _ = decide (x = g.1 i.rev)
    rw [OracleBinaryTarget.expr_eval (fun k => (.inl (i.rev,k) : Raw f)) x.val
      (g.1 i.rev).val (g.1 i.rev).isLt (encode f g)
      (fun a => (LiveHeader.testBit_wordBits (g.1 i.rev) a).symm)]
    simp [Fin.ext_iff, eq_comm]
  · change (OracleBinaryTarget.expr _ j.val).eval _ = decide (j = g.2.1 i.rev)
    rw [OracleBinaryTarget.expr_eval (fun k => (.inr (.inl (i.rev,k)) : Raw f)) j.val (g.2.1 i.rev).val
      ((g.2.1 i.rev).isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two _)) (encode f g)
      (fun a => (LiveHeader.testBit_wordBits ((g.2.1 i.rev).castLE (Nat.le_pow_clog Nat.one_lt_two _)) a).symm)]
    simp [Fin.ext_iff, eq_comm]
  · exact (stageQuery_old ..).symm
  · exact (stageQuery_next ..).symm
  · rfl

/-- Correctness of the wiring at every canonical guess, before summing local paths. -/
theorem stageFrame_encode (f : Checkers w left b) (i : Fin d) (g : Data f) (sign : Bool) :
    (stageFrame f i).eval (encode f g) sign = stageFlags f g.1 g.2.1 g.2.2.1 g.2.2.2 i sign := by
  have init : (Frame.initial (id : Raw f → Raw f)).eval (encode f g) = encode f g :=
    funext (fun k => Frame.initial_eval id _ k)
  rw [stageFrame, Frame.subst_eval]
  change (f i).frame.eval _ sign = (f i).frame.eval _ sign
  congr 1
  funext k
  rw [Frame.step_eval, init]
  exact congrFun (stageExpr_encode f i g) k

/-- Gate bound for a wired stage, including the input comparators. -/
theorem stageFrame_size (f : Checkers w left b) (i : Fin d) :
    (stageFrame f i).size ≤ (f i).frame.size +
      (2^m + 2*leastEnergy m + i.val*leastEnergy m + (i.val*leastEnergy m + leastEnergy m) +
        (f i).guesses) * (3*(m + Nat.clog 2 (2*leastEnergy m))+2) := by
  have h := Frame.step_size_le (Frame.initial (id : Raw f → Raw f)) (stageExpr f i)
    (3*(m + Nat.clog 2 (2*leastEnergy m))+2) (by
      rintro ((k|k|k|k)|k)
      · have := OracleBinaryTarget.expr_size_le (fun j : Fin m => (Sum.inl (i.rev,j) : Raw f)) k.val
        change (OracleBinaryTarget.expr _ _).size ≤ _
        omega
      · have := OracleBinaryTarget.expr_size_le
          (fun j : Fin (Nat.clog 2 (2*leastEnergy m)) => (Sum.inr (Sum.inl (i.rev,j)) : Raw f)) k.val
        change (OracleBinaryTarget.expr _ _).size ≤ _
        omega
      all_goals change 1 ≤ _; omega)
  simp only [Frame.initial_size, zero_add, Query, Fintype.card_sum, Fintype.card_fin] at h
  rw [stageFrame, Frame.subst_size, add_comm]
  apply Nat.add_le_add_left
  simpa only [Nat.add_assoc] using h

/-- The validity bit is obtained by reusing the occupancy bits for the appropriate boundary. -/
noncomputable def stateFrame (f : Checkers w left b) (i : Fin (d+1)) : Frame (Raw f) Unit :=
  (StateIndex.validFrame (i.val * leastEnergy m)).subst
    (Frame.initial (fun k => .inr (.inr (.inl ⟨i,k⟩))))

@[simp] theorem stateFrame_eval (f : Checkers w left b) (i : Fin (d+1)) (r : Raw f → Bool) :
    (stateFrame f i).eval r () = (StateIndex.validFrame _).eval (readState f r i) () := by
  rw [stateFrame, Frame.subst_eval]
  congr 1
  funext k
  exact Frame.initial_eval _ _ _

@[simp] theorem stateFrame_size (f : Checkers w left b) (i : Fin (d+1)) :
    (stateFrame f i).size = (StateIndex.validFrame (i.val * leastEnergy m)).size := by
  simp [stateFrame]

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFusionAssembly.lean
section

/-!
# Assembling the complete signed side verifier

A terminal or bridge output lights exactly one flag in its group. Each signed
stage supplies a negative flag. The acceptance output combines all the energy
and mode tests with the requirement that each local path has a nonzero sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size Expr.disjoin
  Expr.eval_disjoin_true Expr.size_disjoin_le Expr.not Expr.input)

variable {m d p : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- Output monomial labels, together with the single sign flag for each stage. -/
abbrev Labels (d p m : ℕ) := ((Fin d ⊕ Fin p) × Fin (2^m)) ⊕ Fin d

private abbrev Bus (d p m : ℕ) := FusionFlags.Output d p m ⊕ (Fin d × Bool) ⊕ Fin (d+1)

private def flagSource (f : Checkers w left b) :
    FusionFlags.EncodedInput d m (Nat.clog 2 (2*leastEnergy m)) (d*leastEnergy m) → Raw f
  | .inl pair => .inl pair
  | .inr (.inl pair) => .inr (.inl pair)
  | .inr (.inr k) => .inr (.inr (.inl ⟨Fin.last d,k⟩))

private noncomputable def externalFrame (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) :
    Frame (Raw f) (FusionFlags.Output d p m) := (FusionFlags.frame addr).subst (Frame.initial (flagSource f))

private theorem external_encode (f : Checkers w left b) (g : Data f) :
    (Frame.initial (flagSource f)).eval (encode f g) =
      FusionFlags.encoded g.1 g.2.1 (g.2.2.1 (Fin.last d)) := by
  funext k
  rw [Frame.initial_eval]
  rcases k with ⟨i,j⟩ | ⟨i,j⟩ | j
  · exact (LiveHeader.testBit_wordBits (g.1 i) j).symm
  · exact (LiveHeader.testBit_wordBits ((g.2.1 i).castLE (Nat.le_pow_clog Nat.one_lt_two _)) j).symm
  · rfl

private def allExpr {n : ℕ} {X : Type*} (e : Fin n → Expr X) : Expr X :=
  .not (.disjoin (List.ofFn fun i => .not (e i)))

private theorem allExpr_eval {n : ℕ} {X : Type*} (e : Fin n → Expr X) (x : X → Bool) :
    (allExpr e).eval x = true ↔ ∀ i, (e i).eval x = true := by
  rw [allExpr, Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change (¬ _ = true) ↔ _
  rw [Expr.eval_disjoin_true]
  simp only [List.mem_ofFn, exists_exists_eq_and, not_exists, Expr.eval, Bool.not_eq_true']
  simp

private theorem allExpr_size {n : ℕ} {X : Type*} (e : Fin n → Expr X) (N : ℕ)
    (h : ∀ i, (e i).size ≤ N) : (allExpr e).size ≤ n*(N+2)+2 := by
  have h₁ := Expr.size_disjoin_le (List.ofFn fun i => Expr.not (e i)) (N+1) (by
    rintro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact Nat.add_le_add_right (h i) 1)
  simp only [List.length_ofFn, show N+1+1 = N+2 by omega] at h₁
  change _ + 1 ≤ _
  omega

private def distinctFlags {X : Type*} (a c : X) : Expr X :=
  .or (.and (.input a) (.not (.input c))) (.and (.not (.input a)) (.input c))

private theorem distinct_eval {X : Type*} (a c : X) (x : X → Bool) :
    (distinctFlags a c).eval x = true ↔ x a ≠ x c := by
  cases ha : x a <;> cases hc : x c <;> simp [distinctFlags, Expr.eval, ha, hc]

private def outputExpr : Option (Labels d p m) → Expr (Bus d p m)
  | none => .and (.input (.inl (.inr ()))) (.and
      (allExpr (fun i => .input (.inr (.inr i))))
      (allExpr (fun i => distinctFlags (.inr (.inl (i,false))) (.inr (.inl (i,true))))))
  | some (.inl label) => .input (.inl (.inl label))
  | some (.inr i) => .input (.inr (.inl (i,true)))

private theorem outputExpr_size (t : Option (Labels d p m)) : (outputExpr t).size ≤ 30*(d+2) := by
  rcases t with _ | (label | i)
  · have h₁ := allExpr_size (fun i : Fin (d+1) => Expr.input (.inr (.inr i) : Bus d p m)) 1 (fun _ => le_rfl)
    have h₂ := allExpr_size (fun i : Fin d => distinctFlags (.inr (.inl (i,false)) : Bus d p m)
      (.inr (.inl (i,true)))) 9 (fun _ => le_rfl)
    simp only [outputExpr, Expr.size]
    omega
  · change 1 ≤ _
    omega
  · change 1 ≤ _
    omega

/-- Semantic and size guarantees for the complete Boolean verifier of a side. -/
structure CompleteFrame (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) where
  /-- The sole shared Boolean frame, with acceptance at `none`. -/
  circuit : Frame (Raw f) (Option (Labels d p m))
  /-- Gate count before the standard weighted-CNF compilation. -/
  size_le : circuit.size ≤ (FusionFlags.frame addr).size +
    (1 + ∑ i, (stageFrame f i).size) + (1 + ∑ i, (stateFrame f i).size) +
    (1 + d + (d+p)*2^m)*(30*(d+2))
  /-- Acceptance excludes invalid state or mode encodings and all zero-valued paths. -/
  accepted : ∀ r, circuit.eval r none = true ↔ legal f r ∧
    ∀ i, (stageFrame f i).eval r false ≠ (stageFrame f i).eval r true
  /-- On canonical paths the variable flags report exactly their external word values. -/
  flag : ∀ (g : Data f) i z, circuit.eval (encode f g) (some (.inl (i,z))) =
    decide (Sum.elim g.1 (binaryBridge addr (g.2.1,maskIndex _ (g.2.2.1 (Fin.last d)))) i = z)
  /-- The negative local flags are individually available for the product of signs. -/
  negative : ∀ (g : Data f) i, circuit.eval (encode f g) (some (.inr i)) =
    stageFlags f g.1 g.2.1 g.2.2.1 g.2.2.2 i true

/-- A single finite circuit produces all the weighted flags, including the common
acceptance predicate, with additive cost for the shared stage programs. -/
theorem exists_fullFrame (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) :
    Nonempty (CompleteFrame f addr) := by
  obtain ⟨st, stSize, stEval⟩ := exists_parallelFrames (stageFrame f)
  obtain ⟨vs, vsSize, vsEval⟩ := exists_parallelFrames (stateFrame f)
  let bus := parallelFrame (externalFrame f addr) (parallelFrame
    (st.select (fun k : Fin d × Bool => ⟨k.1,k.2⟩)) (vs.select (fun i => ⟨i,()⟩)))
  let F := bus.step (outputExpr (d := d) (p := p) (m := m))
  have hext r (j : FusionFlags.Output d p m) : bus.eval r (.inl j) =
      (FusionFlags.frame addr).eval ((Frame.initial (flagSource f)).eval r) j := by
    simp [bus, externalFrame]
  have hst r i sign : bus.eval r (.inr (.inl (i,sign))) = (stageFrame f i).eval r sign := by
    simp [bus, stEval]
  have hv r i : bus.eval r (.inr (.inr i)) = (stateFrame f i).eval r () := by
    simp only [bus, parallelFrame_eval_inr, Frame.select_eval, vsEval]
  have hmode r : (FusionFlags.frame addr).eval ((Frame.initial (flagSource f)).eval r) (.inr ()) = true ↔
      ∀ i, (readMode f r i).val < 2*leastEnergy m := by
    rw [FusionFlags.frame_modeValid]
    apply forall_congr'
    intro i
    have eq : (fun k => (Frame.initial (flagSource f)).eval r (.inr (.inl (i,k)))) =
        (fun k => r (.inr (.inl (i,k)))) := funext (fun _ => Frame.initial_eval _ _ _)
    rw [eq]
    rfl
  refine ⟨⟨F, ?_, ?_, ?_, ?_⟩⟩
  · have h := Frame.step_size_le bus outputExpr (30*(d+2)) outputExpr_size
    have hc : Fintype.card (Option (Labels d p m)) = 1+d+(d+p)*2^m := by simp [Labels]; omega
    simp only [bus, externalFrame, parallelFrame_size, Frame.select_size, Frame.subst_size,
      Frame.initial_size, zero_add, hc] at h
    apply h.trans
    omega
  · intro r
    simp only [F, Frame.step_eval, outputExpr, Expr.eval, Bool.and_eq_true, allExpr_eval, distinct_eval,
      hext, hst, hv, stateFrame_eval, hmode, legal]
    exact and_assoc.symm
  · intro g i z
    simp only [F, Frame.step_eval, outputExpr, Expr.eval, hext, external_encode, FusionFlags.frame_flag]
  · intro g i
    simp only [F, Frame.step_eval, outputExpr, Expr.eval, hst, stageFrame_encode]

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFusionBudget.lean
section

/-! # Uniform sizes of the Boolean blocks in an iterated crossing

One envelope bounds the word lengths, cutoffs, and both resources of every
local signed checker. The resulting gate bounds are independent of the
orientations and of the chosen side.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

variable {m d : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- Common bound on the scalar resource of any stage, expressed in the alphabet size. -/
def checkerCap (q : ℕ) : ℕ := (q+2)^420

/-- An envelope for all blocks before combining their Boolean outputs. -/
def blockCap (B : ℕ) : ℕ := 256*(B+1)^5

/-- The polynomial for local resource bounds has absolute degree and coefficient. -/
theorem checkerCap_polynomial : VPVNP.PolynomiallyBounded checkerCap :=
  (VPVNP.PolynomiallyBounded.id.add (.const 2)).pow 420

/-- The local resource envelope is closed under the shared word and state checks. -/
theorem blockCap_polynomial : VPVNP.PolynomiallyBounded blockCap :=
  (VPVNP.PolynomiallyBounded.const 256).mul (VPVNP.PolynomiallyBounded.succ.pow 5)

set_option exponentiation.threshold 512 in
private theorem square_le_cap (q : ℕ) : (q+2)^2 ≤ checkerCap q :=
  @Nat.pow_le_pow_right (q+2) (Nat.zero_lt_succ _) 2 420 (by decide)

/-- All the parameters used in the fusion blocks, in the case of the paper's
polynomial local checkers. -/
theorem checkerCap_dimensions {m d p : ℕ} (hd : d ≤ m) (hp : p ≤ 2^m)
    (hH : 2*leastEnergy m ≤ 2^m) :
    let q := 2^m; let B := checkerCap q
    d ≤ B ∧ p ≤ B ∧ m ≤ B ∧ q ≤ B ∧ 2*leastEnergy m ≤ B ∧
    Nat.clog 2 (2*leastEnergy m) ≤ B ∧ d*leastEnergy m ≤ B := by
  let q := 2^m
  have hm : m ≤ q := Nat.lt_two_pow_self.le
  have hq : q ≤ checkerCap q := by
    refine (Nat.le_add_right q 2).trans ?_
    simpa only [checkerCap, pow_one] using Nat.pow_le_pow_right
      (show 0 < q+2 by omega) (by decide : 1≤420)
  have hlog : Nat.clog 2 (2*leastEnergy m) ≤ 2*leastEnergy m :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  refine ⟨(hd.trans hm).trans hq, hp.trans hq, hm.trans hq, hq, hH.trans hq,
    hlog.trans (hH.trans hq), ?_⟩
  calc
    _ ≤ q*q := Nat.mul_le_mul (hd.trans hm) (by omega)
    _ ≤ (q+2)^2 := by rw [pow_two]; gcongr <;> omega
    _ ≤ checkerCap q := square_le_cap q

/-- Count the physical input bits, including one shared mask per stage boundary. -/
theorem raw_card_le (f : Checkers w left b) (B : ℕ) (hd : d ≤ B) (hm : m ≤ B)
    (hlog : Nat.clog 2 (2*leastEnergy m) ≤ B) (hE : d*leastEnergy m ≤ B)
    (hg : ∀ i, (f i).guesses ≤ B) : Fintype.card (Raw f) ≤ blockCap B := by
  have hstates : ∑ i : Fin (d+1), i.val*leastEnergy m ≤ (d+1)*B := by
    apply le_trans (Finset.sum_le_sum (g := fun _ => B) (fun i _ =>
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)).trans hE))
    simp
  have hgs : ∑ i : Fin d, (f i).guesses ≤ d*B := by
    apply le_trans (Finset.sum_le_sum (g := fun _ => B) (fun i _ => hg i))
    simp
  simp only [Raw, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  calc
    _ ≤ d*m + (d*Nat.clog 2 (2*leastEnergy m) + ((d+1)*B + d*B)) := by gcongr
    _ ≤ B*B + (B*B + ((B+1)*B + B*B)) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Gate bound for one local checker after reading the shared query bits. -/
theorem stage_size_le (f : Checkers w left b) (i : Fin d) (B : ℕ)
    (hq : 2^m ≤ B) (hm : m ≤ B) (hH : 2*leastEnergy m ≤ B)
    (hlog : Nat.clog 2 (2*leastEnergy m) ≤ B) (hE : d*leastEnergy m ≤ B)
    (hs : (f i).frame.size ≤ B) (hg : (f i).guesses ≤ B) :
    (stageFrame f i).size ≤ blockCap B := by
  have h₁ : i.val*leastEnergy m ≤ B :=
    (Nat.mul_le_mul_right _ i.isLt.le).trans hE
  have h₂ : i.val*leastEnergy m + leastEnergy m ≤ B := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ i.isLt).trans hE
  calc
    _ ≤ _ := stageFrame_size f i
    _ ≤ B+(B+B+B+B+B)*(3*(B+B)+2) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Gate bound for one mask validity check. -/
theorem state_size_le (f : Checkers w left b) (i : Fin (d+1)) (B : ℕ)
    (hE : d*leastEnergy m ≤ B) : (stateFrame f i).size ≤ blockCap B := by
  have hi : i.val*leastEnergy m ≤ B :=
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)).trans hE
  rw [stateFrame_size]
  calc
    _ ≤ _ := StateIndex.validFrame_size _
    _ ≤ (B+(2*B+1)*(B+2))*(1+B*(4*B+17)) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Gate bound for the final ranking and all terminal and bridge one-hot flags. -/
theorem flags_size_le {M E p : ℕ} (addr : CutBit d M (stateCountAt E) ↪ Fin p × Fin m)
    (B : ℕ) (hd : d ≤ B) (hp : p ≤ B) (hm : m ≤ B) (hq : 2^m ≤ B)
    (hM : M ≤ B) (hlog : Nat.clog 2 M ≤ B) (hE : E ≤ B) :
    (FusionFlags.frame addr).size ≤ blockCap B := by
  calc
    _ ≤ _ := FusionFlags.frame_size addr
    _ ≤ (B+(2*B+1)*(B+2))*(1+B*(4*B+17)) +
      ((B+B)*B+B*B) + ((B+B)*B+1)*(B*3+2+B*(B*(B*3+3)+3)+2) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Resource allowance for the complete gate frame, including its final acceptance
and output-selection layer. -/
def fullCap (B : ℕ) : ℕ := 1024*(B+2)^7

/-- Source length at which the signed universal family has room for the weighted
Boolean transcript of any crossing orientation. -/
def sourceCap (q : ℕ) : ℕ := 100000000000 * (fullCap (checkerCap q) + 1)^6

/-- The orientation-independent source length is an absolute polynomial in the alphabet size. -/
theorem sourceCap_polynomial : VPVNP.PolynomiallyBounded sourceCap := by
  have h : VPVNP.PolynomiallyBounded fullCap :=
    (VPVNP.PolynomiallyBounded.const 1024).mul ((VPVNP.PolynomiallyBounded.id.add (.const 2)).pow 7)
  exact (VPVNP.PolynomiallyBounded.const 100000000000).mul
    (((h.comp checkerCap_polynomial).add (.const 1)).pow 6)

/-- The gate allowance for one block fits the complete-frame allowance. -/
theorem blockCap_le_fullCap (B : ℕ) : blockCap B ≤ fullCap B := by
  unfold blockCap fullCap
  ring_nf
  omega

/-- The output slots consist of the signed flags and the external one-hot bits. -/
theorem output_count_le_fullCap {B d p q : ℕ} (hd : d ≤ B) (hp : p ≤ B) (hq : q ≤ B) :
    d+(d+p)*q ≤ fullCap B := by
  calc
    _ ≤ B+(B+B)*B := by gcongr
    _ ≤ _ := by unfold fullCap; ring_nf; omega

/-- Sum the actual stage lists and include the cost of the final layer that reads
the shared status and output wires. -/
theorem total_size_le_fullCap {B d p q flags size : ℕ} (stage : Fin d → ℕ)
    (state : Fin (d+1) → ℕ) (hd : d ≤ B) (hp : p ≤ B) (hq : q ≤ B)
    (hf : flags ≤ blockCap B) (hg : ∀ i, stage i ≤ blockCap B)
    (hs : ∀ i, state i ≤ blockCap B)
    (hall : size ≤ flags + (1 + ∑ i, stage i) + (1 + ∑ i, state i) +
      (1+d+(d+p)*q) * (30*(d+2))) : size ≤ fullCap B := by
  have hstage : ∑ i, stage i ≤ d*blockCap B := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => blockCap B) (fun i _ => hg i)
  have hstate : ∑ i, state i ≤ (d+1)*blockCap B := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => blockCap B) (fun i _ => hs i)
  refine hall.trans ?_
  calc
    _ ≤ blockCap B + (1 + d*blockCap B) + (1 + (d+1)*blockCap B) +
      (1+d+(d+p)*q) * (30*(d+2)) := by gcongr
    _ ≤ blockCap B + (1 + B*blockCap B) + (1 + (B+1)*blockCap B) +
      (1+B+(B+B)*B) * (30*(B+2)) := by gcongr
    _ ≤ fullCap B := by unfold blockCap fullCap; ring_nf; omega

/-- The three resource premises of the weighted-frame projection, uniformly over
the crossing's orientation and side. The input is the physical shared-bit layout. -/
theorem side_resources {p size : ℕ} (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (hd : d ≤ m) (hp : p ≤ 2^m) (hH : 2*leastEnergy m ≤ 2^m)
    (locals : ∀ i, (f i).guesses ≤ checkerCap (2^m) ∧ (f i).frame.size ≤ checkerCap (2^m))
    (hall : size ≤ (FusionFlags.frame addr).size +
      (1 + ∑ i, (stageFrame f i).size) + (1 + ∑ i, (stateFrame f i).size) +
      (1+d+(d+p)*2^m) * (30*(d+2))) :
    let B := fullCap (checkerCap (2^m))
    Fintype.card (Raw f) ≤ B ∧ d+(d+p)*2^m ≤ B ∧ size ≤ B := by
  obtain ⟨hd', hp', hm', hq', hH', hlog, hE⟩ := checkerCap_dimensions hd hp hH
  refine ⟨(raw_card_le f _ hd' hm' hlog hE (fun i => (locals i).1)).trans
    (blockCap_le_fullCap _), output_count_le_fullCap hd' hp' hq', ?_⟩
  apply total_size_le_fullCap _ _ hd' hp' hq' _ _ _ hall
  · exact flags_size_le addr _ hd' hp' hm' hq' hH' hlog hE
  · exact fun i => stage_size_le f i _ hq' hm' hH' hlog hE (locals i).2 (locals i).1
  · exact fun i => state_size_le f i _ hE

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFrameCNF.lean
section

/-! # Weighted CNF transcripts for multi-output crossing verifiers

A single gate table computes both the acceptance test and the output flags. For each
weighted occurrence a fresh copy bit is linked to its output reference. This permits
distinct projection weights even for repeated references. The unique transcript of
an accepted input contributes exactly its product of flagged variables and scalars.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FrameCNF

open VPVNP HardnessCNF TranscriptCNF MvPolynomial VerifierNetwork
open scoped Classical

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {g : ℕ}

private abbrev Slots (σ τ : Type*) (g : ℕ) := Bool ⊕ σ ⊕ Fin g ⊕ τ
private abbrev width (σ τ : Type*) [Fintype σ] [Fintype τ] (g : ℕ) := Fintype.card (Slots σ τ g)
private noncomputable abbrev slots := Fintype.equivFin (Slots σ τ g)
private noncomputable abbrev cSlot (b : Bool) : Fin (width σ τ g) := slots (.inl b)
private noncomputable abbrev iSlot (j : σ) : Fin (width σ τ g) := slots (.inr (.inl j))
private noncomputable abbrev gSlot (j : Fin g) : Fin (width σ τ g) := slots (.inr (.inr (.inl j)))
private noncomputable abbrev oSlot (j : τ) : Fin (width σ τ g) := slots (.inr (.inr (.inr j)))
private noncomputable abbrev addr (r : Ref Bool σ g) : Fin (width σ τ g) :=
  address cSlot iSlot gSlot r

private noncomputable def formula (p : BooleanTranscript.Program σ g) (ok : Ref Bool σ g)
    (out : τ → Ref Bool σ g) : CNF (width σ τ g) :=
  [[(cSlot false, false)], [(cSlot true, true)], [(addr ok, true)]] ++
    programClauses cSlot iSlot p gSlot ++
    meetCNF (fun j => matchClauses (oSlot j) (fun _ : Unit => addr (out j)) (fun _ => true))

private noncomputable def copyWeights {R V : Type*} [One R] (w : Projection R τ V) :
    Projection R (Fin (width σ τ g)) V := fun i => match slots.symm i with
  | .inr (.inr (.inr j)) => w j
  | _ => .inr 1

private noncomputable def fill (p : BooleanTranscript.Program σ g) (out : τ → Ref Bool σ g)
    (x : σ → Bool) : Fin (width σ τ g) → Bool := fun i => match slots.symm i with
  | .inl b => b
  | .inr (.inl j) => x j
  | .inr (.inr (.inl j)) => p.run x j
  | .inr (.inr (.inr j)) => (out j).read id x (p.run x)

private theorem satisfied (p : BooleanTranscript.Program σ g) (ok : Ref Bool σ g)
    (out : τ → Ref Bool σ g) (z : Fin (width σ τ g) → Bool) :
    Satisfies (formula p ok out) z ↔
      z = fill p out (z ∘ iSlot) ∧ ok.read id (z ∘ iSlot) (p.run (z ∘ iSlot)) = true := by
  have core : Satisfies (formula p ok out) z ↔
      ((z (cSlot false) = false ∧ z (cSlot true) = true ∧ z (addr ok) = true) ∧
        Satisfies (programClauses cSlot iSlot p gSlot) z) ∧
        ∀ j, z (oSlot j) = z (addr (out j)) := by
    have pins : Satisfies [[(cSlot false, false)], [(cSlot true, true)], [(addr ok, true)]] z ↔
        z (cSlot false) = false ∧ z (cSlot true) = true ∧ z (addr ok) = true := by
      simp [Satisfies]
    have link (j : τ) : Satisfies (matchClauses (oSlot j)
        (fun _ : Unit => addr (out j)) (fun _ => true)) z ↔ z (oSlot j) = z (addr (out j)) := by
      rw [satisfies_matchClauses]
      simp only [forall_const]
      exact Bool.eq_iff_iff.symm
    simp only [formula, satisfies_append, pins, satisfies_meetCNF, link]
  rw [core]
  constructor
  · rintro ⟨⟨⟨hc0, hc1, hok⟩, hgate⟩, hout⟩
    have hc : ∀ b, z (cSlot b) = b := by intro b; cases b <;> assumption
    have hg := (satisfies_programClauses cSlot iSlot p gSlot z hc).mp hgate
    have readAddr (r : Ref Bool σ g) : z (addr r) = r.read id (z ∘ iSlot) (p.run (z ∘ iSlot)) := by
      rw [addr, address_read _ _ _ _ hc, hg]
    refine ⟨?_, (readAddr ok).symm.trans hok⟩
    funext i
    obtain ⟨j, rfl⟩ := slots.surjective i
    rcases j with b | x | v | o
    · simpa only [fill, Equiv.symm_apply_apply] using hc b
    · simp [fill]
    · simpa only [fill, Equiv.symm_apply_apply, Function.comp_apply] using congrFun hg v
    · simpa only [fill, Equiv.symm_apply_apply] using (hout o).trans (readAddr _)
  · rintro ⟨hz, hok⟩
    have val (j : Slots σ τ g) := congrFun hz (slots j)
    have hc (b : Bool) : z (cSlot b) = b := by simpa [fill] using val (.inl b)
    have hg : z ∘ gSlot = p.run (z ∘ iSlot) := by
      funext i
      simpa [fill, Function.comp_def] using val (.inr (.inr (.inl i)))
    have readAddr (r : Ref Bool σ g) : z (addr r) = r.read id (z ∘ iSlot) (p.run (z ∘ iSlot)) := by
      rw [addr, address_read _ _ _ _ hc, hg]
    refine ⟨⟨⟨hc false, hc true, (readAddr ok).trans hok⟩,
      (satisfies_programClauses cSlot iSlot p gSlot z hc).mpr hg⟩, fun j => ?_⟩
    rw [readAddr]
    simpa [fill] using val (.inr (.inr (.inr j)))

private theorem product_fill {R V : Type*} [CommRing R] (p : BooleanTranscript.Program σ g)
    (out : τ → Ref Bool σ g) (w : Projection R τ V) (x : σ → Bool) :
    (∏ i, if fill p out x i then (copyWeights w i).elim X C else 1) =
      ∏ j, if (out j).read id x (p.run x) then (w j).elim X C else 1 := by
  rw [← slots.prod_comp]
  simp [fill, copyWeights, Slots, Fintype.prod_sum_type]

private theorem weighted (p : BooleanTranscript.Program σ g) (ok : Ref Bool σ g)
    (out : τ → Ref Bool σ g) {R V : Type*} [CommRing R] (w : Projection R τ V) :
    weightedCNF (formula p ok out) (fun i => (copyWeights w i).elim X C) =
      ∑ x : σ → Bool, if ok.read id x (p.run x) then
        ∏ j, if (out j).read id x (p.run x) then (w j).elim X C else 1 else 0 := by
  classical
  have inputs (x : σ → Bool) : fill p out x ∘ iSlot = x := by funext j; simp [fill]
  have hinj : Function.Injective (fill p out) := by
    intro x y he
    simpa only [inputs] using congrArg (fun z => z ∘ iSlot) he
  rw [weightedCNF, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fill p out))),
    Finset.sum_image hinj.injOn]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [satisfied, inputs]
    simp [product_fill]
  · intro z _ hmiss
    have h : ¬ Satisfies (formula p ok out) z := by
      intro hz
      exact hmiss (Finset.mem_image.mpr ⟨z ∘ iSlot, Finset.mem_univ _, ((satisfied ..).mp hz).1.symm⟩)
    simp [h]

private theorem same_cast_program {σ : Type*} {n m : ℕ} (h : n=m)
    (p : BooleanTranscript.Program σ n) (r s : Ref Bool σ n) :
    ((h ▸ (⟨p,r⟩ : BooleanTranscript.Circuit σ n) : BooleanTranscript.Circuit σ m).program) =
    ((h ▸ (⟨p,s⟩ : BooleanTranscript.Circuit σ n) : BooleanTranscript.Circuit σ m).program) := by
  cases h
  rfl

private theorem common_program {O : Type*} [Fintype O] (f : Frame σ O) (i j : O) :
    (f.circuit i).program = (f.circuit j).program := by
  unfold Frame.circuit CookCircuit.toTranscriptWith
  apply same_cast_program

/-- Weighted flags on one shared Boolean frame have a parsimonious weighted CNF
with linear width and literal count. Input references and output references can repeat. -/
theorem exists_weightedCNF {O R V : Type*} [Fintype O] [CommRing R] (f : Frame σ O)
    (accept : O) (outputs : τ → O) (w : Projection R τ V) :
    ∃ k ≤ 2 + Fintype.card σ + 4 * f.size + Fintype.card τ,
      ∃ c : CNF k, literalCount c ≤ 3 + 28 * f.size + 4 * Fintype.card τ ∧
      ∃ a : Projection R (Fin k) V,
        weightedCNF c (fun i => (a i).elim X C) =
          ∑ x : σ → Bool, if f.eval x accept then
            ∏ j, if f.eval x (outputs j) then (w j).elim X C else 1 else 0 := by
  let p := (f.circuit accept).program
  let ok := (f.circuit accept).output
  let out (j : τ) : Ref Bool σ (f.circuitSize accept) := (f.circuit (outputs j)).output
  have hsize := f.circuitSize_le accept
  refine ⟨width σ τ (f.circuitSize accept), ?_, formula p ok out, ?_, copyWeights w, ?_⟩
  · simp only [width, Slots, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
    omega
  · have hg := literalCount_programClauses_le cSlot iSlot p (gSlot (τ := τ))
    have hl := literalCount_meetCNF_const
      (fun j => matchClauses (oSlot j) (fun _ : Unit => addr (out j)) (fun _ => true)) 4
      (fun _ => by simp [literalCount_matchClauses])
    unfold formula
    rw [literalCount_append, literalCount_append, hl]
    have hpin : literalCount [[(cSlot false, false)], [(cSlot true, true)],
        [(addr (τ := τ) ok, true)]] = 3 := rfl
    rw [hpin]
    omega
  · rw [weighted]
    have hok (x : σ → Bool) : ok.read id x (p.run x) = f.eval x accept :=
      f.circuit_eval accept x
    have hout (j : τ) (x : σ → Bool) : (out j).read id x (p.run x) = f.eval x (outputs j) := by
      rw [show p = (f.circuit (outputs j)).program from common_program f _ _]
      exact f.circuit_eval (outputs j) x
    simp only [hok, hout]

end Crossing.FrameCNF

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFrameProjection.lean
section

/-! # Specializing the universal signed family to a weighted Boolean frame

The frame arities and number of gates bound its literal CNF linearly. The literal
query compiler then gives one fixed polynomial length bound, and padding supplies
the projection at every greater length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP HardnessCNF MvPolynomial VerifierNetwork
open scoped Classical

private theorem weightedLength_le (B k L : ℕ) (hk : k ≤ 2 + 6*B) (hL : L ≤ 3 + 32*B) :
    1000 * ((L+1)*(2+L)*(k+1)+1)^2+k ≤ 100000000000 * (B+1)^6 := by
  let b := B + 1
  have h1 : L+1 ≤ 33*b := by dsimp [b]; omega
  have h2 : 2+L ≤ 34*b := by dsimp [b]; omega
  have h3 : k+1 ≤ 7*b := by dsimp [b]; omega
  have hp : 1 ≤ b^3 := Nat.pow_pos (by dsimp [b]; omega)
  have hk6 : k ≤ 6 * b^6 := by
    have h := Nat.pow_le_pow_right (show 0 < b by dsimp [b]; omega) (show 1 ≤ 6 by decide)
    simp only [pow_one] at h
    dsimp [b] at *
    omega
  calc
    _ ≤ 1000 * ((33*b)*(34*b)*(7*b) + b^3)^2 + 6*b^6 := by gcongr
    _ ≤ 100000000000 * b^6 := by ring_nf; omega

/-- All sufficiently long signed polynomials project to the weighted Boolean-sum
of the frame, with a degree-six uniform length bound in its dimensions and gate count. -/
theorem frame_projection_at_length {R V σ O τ : Type*} [CommRing R] [Fintype σ]
    [Fintype O] [Fintype τ] (f : Frame σ O) (accept : O) (outputs : τ → O)
    (w : Projection R τ V) (B n : ℕ) (hσ : Fintype.card σ ≤ B) (hτ : Fintype.card τ ≤ B)
    (hf : f.size ≤ B) (hn : 100000000000 * (B+1)^6 ≤ n) :
    ∃ φ : Projection R (Fin n × Bool) V,
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        ∑ x : σ → Bool, if f.eval x accept then
          ∏ j, if f.eval x (outputs j) then (w j).elim X C else 1 else 0 := by
  obtain ⟨k, hk, c, hc, a, ha⟩ := FrameCNF.exists_weightedCNF f accept outputs w
  have h := weightedLength_le B k (literalCount c) (by omega) (by omega)
  obtain ⟨φ, hφ⟩ := weightedCNF_projection_at_length c a n (h.trans hn)
  exact ⟨φ, hφ.trans ha⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFusionProjection.lean
section

/-!
# Specialization to the signed universal path polynomial

The complete Boolean frame emits one variable for each selected external
group label and a scalar `-1` for each negative local path. Its weighted
sum is exactly the side polynomial. A signed weighted-CNF query places
this sum in the universal family by literal projection at all sufficiently
large input lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP MvPolynomial
open scoped Classical

variable {m d p : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- The variable weights of the external flags and the minus-one weight of each signed stage. -/
def labelWeights (R : Type*) [CommRing R] : Projection R (Labels d p m) ((Fin d ⊕ Fin p) × Fin (2^m)) :=
  Sum.elim Sum.inl (fun _ => Sum.inr (-1))

private theorem signProduct {i : Fin d} (s : Fin d → Bool → Bool) (h : s i false ≠ s i true) :
    signValue (s i) = if s i true then -1 else 1 := by
  cases hf : s i false <;> cases ht : s i true <;> simp_all [signValue]

private theorem flag_product (R : Type*) [CommRing R] {f : Checkers w left b}
    {addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m}
    (F : CompleteFrame f addr) (g : Data f) :
    (if F.circuit.eval (encode f g) none then
      ∏ j, if F.circuit.eval (encode f g) (some j) then (labelWeights R j).elim X C else 1 else 0) =
    (pathSign f g.1 g.2.1 g.2.2.1 g.2.2.2 : MvPolynomial _ R) *
      sideMonomial R g.1 (binaryBridge addr (g.2.1,maskIndex _ (g.2.2.1 (Fin.last d)))) := by
  let s := stageFlags f g.1 g.2.1 g.2.2.1 g.2.2.2
  have hlegal : legal f (encode f g) := (legal_iff f _).mpr ⟨g,rfl⟩
  have ha : F.circuit.eval (encode f g) none = true ↔ ∀ i, s i false ≠ s i true := by
    rw [F.accepted, and_iff_right hlegal]
    simp only [s, stageFrame_encode]
  by_cases hs : ∀ i, s i false ≠ s i true
  · rw [ite_eq_left (ha.mpr hs), Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp only [labelWeights, Sum.elim_inl, Sum.elim_inr, F.flag, F.negative, decide_eq_true_eq,
      Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte, map_neg, map_one, Fintype.prod_sum_type,
      sideMonomial]
    rw [mul_comm]
    congr 1
    rw [pathSign, Int.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    change (if s i true then -1 else 1) = (signValue (s i) : MvPolynomial _ R)
    rw [signProduct s (hs i)]
    split_ifs <;> norm_num
  · rw [ite_eq_right (ha.not.mpr hs)]
    obtain ⟨i,hi⟩ := not_forall.mp hs
    have hzero : signValue (s i) = 0 := by simp [signValue, not_not.mp hi]
    have hz : pathSign f g.1 g.2.1 g.2.2.1 g.2.2.2 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    simp [hz]

/-- The weighted Boolean-sum compiled by the signed-CNF machine is the
actual formal polynomial of the side array. -/
theorem fullFrame_polynomial (R : Type*) [CommRing R] {f : Checkers w left b}
    {addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m}
    (F : CompleteFrame f addr) :
    (∑ r : Raw f → Bool, if F.circuit.eval r none then
      ∏ j, if F.circuit.eval r (some j) then (labelWeights R j).elim X C else 1 else 0) =
      sidePolynomial (binarySideTensor R w addr left b) := by
  classical
  rw [polynomial_signed_paths R f addr,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (encode f))),
    Finset.sum_image (encode_injective f).injOn]
  · simp only [flag_product, Data, Fintype.sum_prod_type]
  · intro r _ hr
    have miss : r ∉ Set.range (encode f) := by simpa [Set.mem_range] using hr
    exact ite_eq_right (fun h => miss ((legal_iff f r).1 ((F.accepted r).1 h).1))

/-- Each sufficiently long `Pstar n` has a genuine variable/scalar projection
onto the complete side polynomial, over every coefficient ring. -/
theorem projection_at_length (R : Type*) [CommRing R] (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (F : CompleteFrame f addr) (B n : ℕ) (hr : Fintype.card (Raw f) ≤ B)
    (ht : Fintype.card (Labels d p m) ≤ B) (hF : F.circuit.size ≤ B)
    (hn : 100000000000 * (B+1)^6 ≤ n) :
    ∃ φ : Projection R (Fin n × Bool) ((Fin d ⊕ Fin p) × Fin (2^m)),
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        sidePolynomial (binarySideTensor R w addr left b) := by
  obtain ⟨φ,h⟩ := frame_projection_at_length F.circuit none some (labelWeights R) B n hr ht hF hn
  have allInputs : @Finset.univ (Raw f → Bool) (@Pi.instFintype _ _ (fun a b => Classical.propDecidable (a=b))
      (inferInstance : Fintype (Raw f)) (fun _ => Bool.fintype)) = (Finset.univ : Finset (Raw f → Bool)) := by
    ext a
    simp
  rw [allInputs] at h
  exact ⟨φ,h.trans (fullFrame_polynomial R F)⟩

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI

end
