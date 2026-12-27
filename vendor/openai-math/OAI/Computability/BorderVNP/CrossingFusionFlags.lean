-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.SignedVerifier
import OAI.Computability.BorderVNP.CubeLabelBinOrdinals
import OAI.Computability.BorderVNP.CubeMeanPacked
import OAI.Computability.BorderVNP.TeamNativeNonzeroCongr
import OAI.Computability.VPVNP.VerifierMachineIteration
import OAI.Computability.VPVNP.VerifierMachineSelector

-- OAI/Computability/BorderVNP/CrossingRankFrame.lean
section

/-!
# A polynomial-size Boolean verifier for the occupation-state code

A layer for the next occupied mode updates the rank and validity at every residual
budget. The precomputed selectedValue-or-exclude counts are circuit constants. The circuit
returns the full binary rank as well as the validity bit needed when intermediate
states are guessed instead of decoded.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open Lemmata.FockCircuits (doubledEnergy)

/-- One input bit per available mode. -/
def occupancy {E : ℕ} (x : Fin E → Bool) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin E => x i)).map Fin.valEmbedding

private def inputBit {E : ℕ} (x : Fin E → Bool) (i : ℕ) : Bool :=
  if hi : i < E then x ⟨i,hi⟩ else false

private def prefixMask {E : ℕ} (x : Fin E → Bool) (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun i => inputBit x i)

private theorem prefix_succ {E : ℕ} (x : Fin E → Bool) (t : ℕ) :
    prefixMask x (t+1) = if inputBit x t then insert t (prefixMask x t) else prefixMask x t := by
  simp [prefixMask, Finset.range_add_one, Finset.filter_insert]

private theorem pivot_not_mem {E : ℕ} (x : Fin E → Bool) (t : ℕ) : t ∉ prefixMask x t := by
  simp [prefixMask]

private theorem prefix_full {E : ℕ} (x : Fin E → Bool) : prefixMask x E = occupancy x := by
  ext j
  simp only [prefixMask, occupancy, Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ,
    true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hj, hx⟩
    exact ⟨⟨j,hj⟩, by simpa [inputBit, hj] using hx, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, by simpa [inputBit] using hi⟩

private abbrev Wires (E : ℕ) := Fin E ⊕ Fin (2*E+1) × Option (Fin (E+1))

private def initialExpr (E : ℕ) : Wires E → Expr (Fin E)
  | .inl i => .input i
  | .inr (_, none) => .const true
  | .inr (_, some _) => .const false

private def targetBudget {E : ℕ} (t : ℕ) (b : Fin (2*E+1)) : Fin (2*E+1) :=
  ⟨b.val - (2*t+1), (Nat.sub_le ..).trans_lt b.isLt⟩

private def readBit {E : ℕ} (b : Fin (2*E+1)) (j : ℕ) : Expr (Wires E) :=
  if hj : j < E+1 then .input (.inr (b,some ⟨j,hj⟩)) else .const false

private def layer (E t : ℕ) : Wires E → Expr (Wires E)
  | .inl i => .input (.inl i)
  | .inr (b,j) => if ht : t < E then
      let chosen := Expr.input (.inl ⟨t,ht⟩)
      let selectedValue := match j with
        | none => if 2*t+1 ≤ b.val then .input (.inr (targetBudget t b, none)) else .const false
        | some bit => addConstBit (readBit (targetBudget t b)) (count t b.val) bit.val
      Expr.mux chosen selectedValue (.input (.inr (b,j)))
    else .input (.inr (b,j))

private noncomputable def scan (E t : ℕ) : Frame (Fin E) (Wires E) :=
  ((Frame.initial id).step (initialExpr E)).steps (layer E) t

private theorem scan_eval {E : ℕ} (x : Fin E → Bool) (t : ℕ) (ht : t ≤ E) :
    (∀ i, (scan E t).eval x (.inl i) = x i) ∧
      (∀ b, (scan E t).eval x (.inr (b,none)) = decide (doubledEnergy (prefixMask x t) ≤ b.val)) ∧
      ∀ b j, (scan E t).eval x (.inr (b,some j)) = (rank t b.val (prefixMask x t)).testBit j.val := by
  induction t with
  | zero => simp [scan, initialExpr, prefixMask, doubledEnergy, rank, Expr.eval]
  | succ t ih =>
    have hlt : t < E := by omega
    obtain ⟨hinput, hvalid, hbits⟩ := ih hlt.le
    have hstep : scan E (t+1) = (scan E t).step (layer E t) := rfl
    refine ⟨fun i => by simp [hstep, layer, Expr.eval, hinput], ?_, ?_⟩
    · intro b
      rw [hstep, Frame.step_eval, layer, dite_eq_left hlt, Expr.eval_mux, Expr.eval, hinput, prefix_succ]
      have absent := pivot_not_mem x t
      cases hx : x ⟨t,hlt⟩
      · simpa [inputBit, hlt, hx, Expr.eval] using hvalid b
      · simp only [inputBit, hlt, dite_eq_left, hx, ↓reduceIte]
        rw [show doubledEnergy (insert t (prefixMask x t)) = 2*t+1 + doubledEnergy (prefixMask x t) by
          simp [doubledEnergy, Finset.sum_insert absent]]
        by_cases hb : 2*t+1 ≤ b.val
        · simp only [hb, ite_true, Expr.eval, hvalid, targetBudget]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          omega
        · simp [hb, Expr.eval]
          omega
    · intro b j
      rw [hstep, Frame.step_eval, layer, dite_eq_left hlt, Expr.eval_mux, Expr.eval, hinput, prefix_succ]
      have absent := pivot_not_mem x t
      cases hx : x ⟨t,hlt⟩
      · simpa [inputBit, hlt, hx, rank, absent, Expr.eval] using hbits b j
      · simp only [inputBit, hlt, dite_eq_left, hx, ↓reduceIte, rank, Finset.mem_insert_self,
          Finset.erase_insert absent]
        apply addConstBit_eval
        intro i hij
        have hi : i < E+1 := hij.trans_lt j.isLt
        simpa [readBit, hi, Expr.eval, targetBudget] using hbits (targetBudget t b) ⟨i,hi⟩

/-- The rank bits are little-endian. The additional high bit also tests as zero for every
admissible state since there are at most `2^E` possible masks. -/
noncomputable def rankFrame (E : ℕ) : Frame (Fin E) (Fin (E+1)) :=
  (scan E E).select (fun j => .inr (Fin.last (2*E), some j))

/-- The validity bit detects the energy constraint on guessed occupation masks. -/
noncomputable def validFrame (E : ℕ) : Frame (Fin E) Unit :=
  (scan E E).select (fun _ => .inr (Fin.last (2*E), none))

/-- Every binary rank bit agrees with the canonical indexing from the state table. -/
theorem rankFrame_eval (E : ℕ) (x : Fin E → Bool) (j : Fin (E+1)) :
    (rankFrame E).eval x j = (rank E (2*E) (occupancy x)).testBit j.val := by
  simpa [rankFrame, prefix_full] using (scan_eval x E le_rfl).2.2 (Fin.last (2*E)) j

/-- A guessed mask is accepted exactly when its doubled energy fits the cutoff. -/
theorem validFrame_eval (E : ℕ) (x : Fin E → Bool) :
    (validFrame E).eval x () = decide (doubledEnergy (occupancy x) ≤ 2*E) := by
  simpa [validFrame, prefix_full] using (scan_eval x E le_rfl).2.1 (Fin.last (2*E))

private theorem layer_size (E t : ℕ) (i : Wires E) : (layer E t i).size ≤ 4*E+17 := by
  rcases i with i | ⟨b, _ | j⟩
  · simp [layer, Expr.size]
  · by_cases ht : t < E <;> by_cases hb : 2*t+1 ≤ b.val <;> simp [layer, ht, hb, Expr.mux, Expr.size]
  · by_cases ht : t < E
    · have h := addConstBit_size (readBit (targetBudget t b)) (count t b.val) j.val
          (fun i => by by_cases hi : i < E+1 <;> simp [readBit, hi, Expr.size])
      simp [layer, ht, Expr.mux, Expr.size]
      omega
    · simp [layer, ht, Expr.size]

private theorem scan_size (E : ℕ) :
    (scan E E).size ≤ (E+(2*E+1)*(E+2)) * (1+E*(4*E+17)) := by
  let L := Fintype.card (Wires E)
  have hL : L = E+(2*E+1)*(E+2) := by simp [L, Nat.add_assoc]
  have hi := Frame.step_size_le (Frame.initial (id : Fin E → Fin E)) (initialExpr E) 1
    (fun i => by rcases i with i | ⟨_, _ | _⟩ <;> simp [initialExpr, Expr.size])
  have h := Frame.steps_size_le ((Frame.initial id).step (initialExpr E)) (layer E) E (4*E+17)
    (fun t _ i => layer_size E t i)
  simp only [Frame.initial_size, zero_add, Nat.mul_one] at hi
  change (scan E E).size ≤ _ at h
  calc
    _ ≤ L + E * (L * (4*E+17)) := h.trans (Nat.add_le_add_right hi _)
    _ = _ := by rw [hL]; ring

/-- The rank circuit is polynomial in the largest mode. Its gate bound includes every
residual budget and all of the adder bits, without a table indexed by occupation masks. -/
theorem rankFrame_size (E : ℕ) :
    (rankFrame E).size ≤ (E+(2*E+1)*(E+2)) * (1+E*(4*E+17)) :=
  scan_size E

/-- The validity circuit is a selection from the same bounded gate array. -/
theorem validFrame_size (E : ℕ) :
    (validFrame E).size ≤ (E+(2*E+1)*(E+2)) * (1+E*(4*E+17)) :=
  scan_size E

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingRankMasks.lean
section

/-!
# Unique Boolean encodings of admissible intermediate states

Guessing the occupation bits and checking the energy introduces exactly one witness
per state. The rank outputs of the same circuit use the numbering of the fused cut,
so checking the final rank fixes that state without an additional multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open Lemmata.FockCircuits Lemmata.FockCircuits.Families

/-- Membership in the selected subset is precisely the bit at the corresponding mode. -/
theorem mem_occupancy {E : ℕ} (x : Fin E → Bool) (i : Fin E) :
    i.val ∈ occupancy x ↔ x i = true := by
  simp [occupancy, Finset.mem_map, ← Fin.ext_iff]

private theorem occupancy_indicator {E : ℕ} (S : EnergyState E) :
    occupancy (fun i : Fin E => decide (i.val ∈ S.val)) = S.val := by
  ext j
  by_cases hj : j < E
  · simpa only [decide_eq_true_eq] using
      mem_occupancy (fun i : Fin E => decide (i.val ∈ S.val)) ⟨j,hj⟩
  · have hs := Finset.mem_powerset.mp
        (CrossingCircuit.cutoffEmbedding (E := E) le_rfl S).property
    have hout : j ∉ S.val := fun hin => hj (Finset.mem_range.mp (hs hin))
    simp [occupancy, Finset.mem_map, hout]
    intro i _ hi
    exact hj (hi ▸ i.isLt)

/-- Masks surviving the Boolean verifier. -/
abbrev ValidMask (E : ℕ) := {x : Fin E → Bool // (validFrame E).eval x () = true}

/-- A checked occupation mask and an admissible state are interchangeable, including
at energy zero. No unused or noncanonical mask represents a second copy of a state. -/
noncomputable def validMaskEquiv (E : ℕ) : ValidMask E ≃ EnergyState E where
  toFun x := ⟨occupancy x.val, mem_fullCutoff.mpr
    (by simpa only [validFrame_eval, decide_eq_true_eq] using x.property)⟩
  invFun S := ⟨fun i => decide (i.val ∈ S.val), by
    rw [validFrame_eval, decide_eq_true_eq]
    rw [occupancy_indicator]; exact mem_fullCutoff.mp S.property⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp [mem_occupancy]
  right_inv S := Subtype.ext (occupancy_indicator S)

/-- Rank bits of every surviving guess use the canonical occupation-state ordinal. -/
theorem rankFrame_validMask (E : ℕ) (x : ValidMask E) (j : Fin (E+1)) :
    (rankFrame E).eval x.val j = (energyStateEquiv E (validMaskEquiv E x)).val.testBit j.val :=
  rankFrame_eval E x.val j

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFusionPolynomial.lean
section

/-!
# Expanding a fused side polynomial by its signed local paths

The terminal words, mode labels and intermediate occupation masks may all
be guessed. The monomial selects their terminal words and the bridge word
determined by the modes and the final rank. This form avoids guessing any
unconstrained auxiliary bits on the bridge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.Crossing MvPolynomial

variable {m d p : ℕ}

/-- The external tensor entries with terminal and bridge groups in a single index set. -/
noncomputable def binarySideTensor (R : Type*) [CommRing R] (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (left : Bool) (b : Fin d → Bool) (a : (Fin d ⊕ Fin p) → Fin (2^m)) : R :=
  (binarySide w addr left b (a ∘ Sum.inl) (a ∘ Sum.inr) : R)

/-- Each terminal or bridge word chooses one variable in its own group. -/
noncomputable def sideMonomial (R : Type*) [CommRing R] (x : Fin d → Fin (2^m))
    (u : Fin p → Fin (2^m)) : MvPolynomial ((Fin d ⊕ Fin p) × Fin (2^m)) R :=
  (∏ i, X (Sum.inl i,x i)) * ∏ i, X (Sum.inr i,u i)

private theorem sum_extend_coeff {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
    (e : I ↪ J) (a : I → ℤ) (g : J → R) :
    (∑ j, ((Function.extend e a (fun _ => 0) j : ℤ) : R) * g j) =
      ∑ i, (a i : R) * g (e i) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
    Finset.sum_image e.injective.injOn]
  · simp only [e.injective.extend_apply]
  · intro j _ hj
    have h : ¬ ∃ i, e i = j := by simpa using hj
    simp only [Function.extend_apply' _ _ _ h, Int.cast_zero, zero_mul]

/-- Product of signed local entries for one complete assignment of all the
state cuts, including the state whose rank is transmitted. -/
noncomputable def chainWeight (w : WireStates (leastEnergy m) (2^m)) (left : Bool)
    (b : Fin d → Bool) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (z : (i : Fin (d+1)) → Fin (stateCountAt (i.val * leastEnergy m))) : ℤ :=
  ∏ i : Fin d, sideFactor (numberedStep w rankedStates i.val) left
    (b i.rev) (x i.rev) (j i.rev) (z i.castSucc) (z i.succ)

/-- The fused side polynomial is exactly the sum of signed path weights times
the monomials emitted by those paths. Occupation states remain shared between
adjacent factors. The transmitted state is the last one. -/
theorem binarySide_polynomial (R : Type*) [CommRing R] (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (left : Bool) (b : Fin d → Bool) :
    sidePolynomial (binarySideTensor R w addr left b) =
    ∑ x : Fin d → Fin (2^m), ∑ j : Fin d → Fin (2*leastEnergy m),
      ∑ z : (i : Fin (d+1)) → Fin (stateCountAt (i.val * leastEnergy m)),
        (chainWeight w left b x j z : MvPolynomial _ R) *
          sideMonomial R x (binaryBridge addr (j,z (Fin.last d))) := by
  classical
  rw [sidePolynomial]
  let term (a : (Fin d ⊕ Fin p) → Fin (2^m)) : MvPolynomial _ R :=
    C (binarySideTensor R w addr left b a) * ∏ i, X (i, a i)
  let A := Fin d ⊕ Fin p → Fin (2^m)
  have allInputs : @Finset.univ A (@Pi.instFintype _ _ (fun a b => Classical.propDecidable (a=b))
      (instFintypeSum _ _) (fun _ => Fin.fintype _)) = (Finset.univ : Finset A) := by
    ext a
    simp
  rw [allInputs]
  change ∑ a, term a = _
  rw [← (Equiv.sumArrowEquivProdArrow (Fin d) (Fin p) (Fin (2^m))).symm.sum_comp term,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  let e := Function.Embedding.mk _ (binaryBridge_injective addr)
  have hsum : (∑ u : Fin p → Fin (2^m),
      (binarySide w addr left b x u : MvPolynomial _ R) * sideMonomial R x u) =
      ∑ v, (fusedSide (numberedStep w rankedStates) left d b x v.1 v.2 : MvPolynomial _ R) *
        sideMonomial R x (binaryBridge addr v) :=
    sum_extend_coeff e _ _
  simp only [term, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, binarySideTensor,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, Fintype.prod_sum_type, map_intCast]
  rw [show (∑ u : Fin p → Fin (2^m), (binarySide w addr left b x u : MvPolynomial _ R) *
    ((∏ i, X (Sum.inl i, x i)) * ∏ i, X (Sum.inr i,u i))) = _ from hsum,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [← (Fin.snocEquiv (fun i : Fin (d+1) => Fin (stateCountAt (i.val * leastEnergy m)))).sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [fusedSide_paths, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  simp only [chainWeight, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFusionModeFlags.lean
section

/-! # Checking the range of binary mode fields

The local path indices occupy fixed-width binary fields. This verifier rejects each
unused bit pattern, including all patterns when the label set is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionFlags

open VPVNP
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {σ : Type*} {d M : ℕ}

/-- Decode a little-endian field without restricting it to valid mode labels. -/
noncomputable def decoded {a : ℕ} (bits : Fin a → Bool) : Fin (2^a) :=
  (RAMSerialization.wordBits a).symm bits

/-- The physical bits of a decoded field, including a field of width zero. -/
theorem decoded_bit {a : ℕ} (bits : Fin a → Bool) (b : Fin a) :
    (decoded bits).val.testBit b.val = bits b := by
  rw [LiveHeader.testBit_wordBits, decoded, Equiv.apply_symm_apply]

private def validOne (wire : Fin (Nat.clog 2 M) → σ) : Expr σ :=
  Expr.disjoin (List.ofFn fun j : Fin M => OracleBinaryTarget.expr wire j.val)

private theorem validOne_eval (wire : Fin (Nat.clog 2 M) → σ) (x : σ → Bool) :
    (validOne wire).eval x = true ↔ (decoded (x ∘ wire)).val < M := by
  rw [validOne, Expr.eval_disjoin_true]
  simp only [List.mem_ofFn, exists_exists_eq_and]
  have h (j : Fin M) : (OracleBinaryTarget.expr wire j.val).eval x =
      decide ((decoded (x ∘ wire)).val = j.val) :=
    OracleBinaryTarget.expr_eval wire j.val _ (decoded _).isLt x
      (fun i => (decoded_bit (x ∘ wire) i).symm)
  simp only [h, decide_eq_true_eq]
  exact ⟨fun ⟨j,hj⟩ => hj ▸ j.isLt, fun hj => ⟨⟨_,hj⟩,rfl⟩⟩

private theorem validOne_size (wire : Fin (Nat.clog 2 M) → σ) :
    (validOne wire).size ≤ M * (Nat.clog 2 M * 3 + 3) + 1 := by
  have hs := Expr.size_disjoin_le
    (List.ofFn fun j : Fin M => OracleBinaryTarget.expr wire j.val) (Nat.clog 2 M * 3 + 2)
    (fun e he => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he; exact OracleBinaryTarget.expr_size_le ..)
  simpa only [validOne, List.length_ofFn, Nat.add_assoc] using hs

/-- A range check on all mode indices, expressed in the ordinary shared verifier circuit. -/
def modeValidity (wire : Fin d → Fin (Nat.clog 2 M) → σ) : Expr σ :=
  .not (Expr.disjoin (List.ofFn fun i => .not (validOne (wire i))))

/-- The test accepts exactly the tuples of actual mode labels. -/
theorem modeValidity_eval (wire : Fin d → Fin (Nat.clog 2 M) → σ) (x : σ → Bool) :
    (modeValidity wire).eval x = true ↔ ∀ i, (decoded (x ∘ wire i)).val < M := by
  rw [modeValidity, Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [Expr.eval_disjoin_true]
  simp only [List.mem_ofFn, exists_exists_eq_and, Expr.eval, Bool.not_eq_true', not_exists,
    Bool.not_eq_false, validOne_eval]

/-- The range check is polynomial in the number, width and alphabet of the mode fields. -/
theorem modeValidity_size (wire : Fin d → Fin (Nat.clog 2 M) → σ) :
    (modeValidity wire).size ≤ d * (M * (Nat.clog 2 M * 3 + 3) + 3) + 2 := by
  have hs := Expr.size_disjoin_le
    (List.ofFn fun i => Expr.not (validOne (wire i))) (M * (Nat.clog 2 M * 3 + 3) + 2)
    (fun e he => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact Nat.add_le_add_right (validOne_size _) _)
  simpa only [modeValidity, Expr.size, List.length_ofFn, Nat.add_assoc] using Nat.add_le_add_right hs 1

end Crossing.FusionFlags

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFusionVerifierAPI.lean
section

/-!
# Local input format for the signed crossing verifier

The two signed output flags contribute their difference. The query ports
consist of a one-hot terminal index, a one-hot padded mode, and occupation
masks of the old and new states. Only the private block is summed locally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP.VerifierNetwork

/-- The physical query bits of one crossing table. -/
abbrev Query (q H E : ℕ) := Fin q ⊕ Fin (2*H) ⊕ Fin E ⊕ Fin (E+H)

/-- One-hot terminal/mode indicators and the masks on the adjacent state cuts. -/
def queryBits {q H E : ℕ} (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) : Query q H E → Bool :=
  Sum.elim (fun t => decide (t=x)) (Sum.elim (fun r => decide (r=j))
    (Sum.elim (fun i => decide (i.val ∈ old.val)) (fun i => decide (i.val ∈ next.val))))

/-- Positive paths count once and negative paths count with the opposite sign. -/
def signValue (o : Bool → Bool) : ℤ := (o false).toNat - ((o true).toNat : ℤ)

/-- A verified local signed crossing circuit, including zeroes on all unused mode codes. -/
structure Checker {q H : ℕ} (w : WireStates H q) (E : ℕ) (reverse left : Bool) where
  /-- Number of private witness bits for the local path. -/
  guesses : ℕ
  /-- Two signed output flags on query and private witness bits. -/
  frame : Frame (Query q H E ⊕ Fin guesses) Bool
  /-- The path sum computes the padded integer coefficient of the specified orientation. -/
  correct : ∀ (x : Fin q) (j : Fin (2*H)) (old : EnergyState E) (next : EnergyState (E+H)),
    (∑ a : Fin guesses → Bool, signValue (frame.eval (Sum.elim (queryBits x j old next) a))) =
    if h : j.val < w.weight then w.factors E reverse left (⟨j.val,h⟩,next) x old else 0

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFusionWitnesses.lean
section

/-!
# Product of the local signed crossing verifiers

A global witness contains one path for each crossing. Adjacent verifiers
read the same occupation mask. Their signed weights multiply, and the sum
over their private choices gives the product of the local table entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP.Crossing MvPolynomial

/-- Local verifier for each factor in the orientation and side in question. -/
abbrev Checkers {m d : ℕ} (w : WireStates (leastEnergy m) (2^m)) (left : Bool)
    (b : Fin d → Bool) := ∀ i : Fin d, Checker w (i.val * leastEnergy m) (!(b i.rev))
      (if b i.rev then left else !left)

/-- The ordinal of a checked occupancy mask under the include-or-exclude ranking. -/
noncomputable def maskIndex (E : ℕ) : StateIndex.ValidMask E ≃ Fin (stateCountAt E) :=
  (StateIndex.validMaskEquiv E).trans (StateIndex.energyStateEquiv E)

variable {m d p : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- One occupation mask at each energy boundary, including the last state on the cut. -/
abbrev States (d H : ℕ) := (i : Fin (d+1)) → StateIndex.ValidMask (i.val * H)

/-- All private local guesses, kept in separate bit blocks. -/
abbrev LocalGuesses (f : Checkers w left b) := (i : Fin d) → Fin (f i).guesses → Bool

/-- Query bits for a single stage of the chain. -/
noncomputable def stageQuery (i : Fin d) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (v : States d (leastEnergy m)) : Query (2^m) (leastEnergy m) (i.val * leastEnergy m) → Bool :=
  queryBits (x i.rev) (j i.rev) (StateIndex.validMaskEquiv _ (v i.castSucc))
    (nextState rankedStates i.val (leastEnergy m) (maskIndex _ (v i.succ)))

/-- Signed Boolean outputs of one local path, with shared occupancy inputs. -/
noncomputable def stageFlags (f : Checkers w left b) (x : Fin d → Fin (2^m))
    (j : Fin d → Fin (2*leastEnergy m)) (v : States d (leastEnergy m))
    (a : LocalGuesses f) (i : Fin d) : Bool → Bool :=
  (f i).frame.eval (Sum.elim (stageQuery i x j v) (a i))

/-- The signed value of the whole witness is the product of the local signed values. -/
noncomputable def pathSign (f : Checkers w left b) (x : Fin d → Fin (2^m))
    (j : Fin d → Fin (2*leastEnergy m)) (v : States d (leastEnergy m)) (a : LocalGuesses f) : ℤ :=
  ∏ i, signValue (stageFlags f x j v a i)

private theorem sum_paths (f : Checkers w left b) (x : Fin d → Fin (2^m))
    (j : Fin d → Fin (2*leastEnergy m)) (v : States d (leastEnergy m)) :
    ∑ a : LocalGuesses f, pathSign f x j v a =
      chainWeight w left b x j (fun i => maskIndex _ (v i)) := by
  rw [chainWeight]
  simp only [pathSign, stageFlags]
  rw [← Fintype.prod_sum (fun (i : Fin d) (a : Fin (f i).guesses → Bool) =>
    signValue ((f i).frame.eval (Sum.elim (stageQuery i x j v) a)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [sideFactor_numbered]
  simp only [stageQuery, Checker.correct, rankedStates, maskIndex,
    Fin.val_castSucc, Fin.val_succ, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The fused side polynomial is the weighted sum of the explicitly indexed
terminal words, mode labels, admissible masks and local Boolean witnesses. -/
theorem polynomial_signed_paths (R : Type*) [CommRing R] (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) :
    sidePolynomial (binarySideTensor R w addr left b) =
    ∑ x : Fin d → Fin (2^m), ∑ j : Fin d → Fin (2*leastEnergy m),
      ∑ v : States d (leastEnergy m), ∑ a : LocalGuesses f,
        (pathSign f x j v a : MvPolynomial _ R) *
          sideMonomial R x (binaryBridge addr (j,maskIndex _ (v (Fin.last d)))) := by
  rw [binarySide_polynomial]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  let e := Equiv.piCongrRight (fun i : Fin (d+1) => maskIndex (i.val * leastEnergy m))
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_mul, ← Int.cast_sum, sum_paths]
  rfl

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFusionVerifierInput.lean
section

/-!
# Bit blocks of the full side verifier

There is a block for each terminal word, padded mode code, occupation mask
and private path. The good assignments have a unique encoding. Rejecting
other mode codes or invalid occupation masks therefore preserves the
multiplicity of the full signed path sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP

variable {m d : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- Coordinates of the bit assignment passed to all of the circuit blocks. -/
abbrev Raw (f : Checkers w left b) :=
  (Fin d × Fin m) ⊕ (Fin d × Fin (Nat.clog 2 (2*leastEnergy m))) ⊕
    (Σ i : Fin (d+1), Fin (i.val * leastEnergy m)) ⊕ (Σ i : Fin d, Fin (f i).guesses)

/-- All typed inputs and witnesses of the signed path sum. -/
abbrev Data (f : Checkers w left b) := (Fin d → Fin (2^m)) ×
  (Fin d → Fin (2*leastEnergy m)) × States d (leastEnergy m) × LocalGuesses f

/-- Terminal words, padded mode words, occupation masks and private witnesses written into the shared input. -/
noncomputable def encode (f : Checkers w left b) (g : Data f) : Raw f → Bool :=
  Sum.elim (fun t => RAMSerialization.wordBits m (g.1 t.1) t.2)
    (Sum.elim (fun t => RAMSerialization.wordBits _ ((g.2.1 t.1).castLE (Nat.le_pow_clog Nat.one_lt_two _)) t.2)
      (Sum.elim (fun t => (g.2.2.1 t.1).val t.2) (fun t => g.2.2.2 t.1 t.2)))

/-- Read the terminal words from a supplied bit assignment. -/
noncomputable def readTerm (f : Checkers w left b) (r : Raw f → Bool) (i : Fin d) : Fin (2^m) :=
  (RAMSerialization.wordBits m).symm (fun k => r (.inl (i,k)))

/-- Read the padded mode code. The range test enforces the published mode bound. -/
noncomputable def readMode (f : Checkers w left b) (r : Raw f → Bool) (i : Fin d) :
    Fin (2 ^ Nat.clog 2 (2*leastEnergy m)) :=
  (RAMSerialization.wordBits _).symm (fun k => r (.inr (.inl (i,k))))

/-- The state mask at one boundary of the chain. -/
def readState (f : Checkers w left b) (r : Raw f → Bool) (i : Fin (d+1)) (k : Fin (i.val * leastEnergy m)) :
    Bool := r (.inr (.inr (.inl ⟨i,k⟩)))

/-- Private path bits of one stage. -/
def readPath (f : Checkers w left b) (r : Raw f → Bool) (i : Fin d) (k : Fin (f i).guesses) :
    Bool := r (.inr (.inr (.inr ⟨i,k⟩)))

@[simp] theorem readTerm_encode (f : Checkers w left b) (g : Data f) (i : Fin d) :
    readTerm f (encode f g) i = g.1 i := by simp [readTerm, encode]

@[simp] theorem readMode_encode (f : Checkers w left b) (g : Data f) (i : Fin d) :
    readMode f (encode f g) i = (g.2.1 i).castLE (Nat.le_pow_clog Nat.one_lt_two _) := by
  simp [readMode, encode]

@[simp] theorem readState_encode (f : Checkers w left b) (g : Data f) (i : Fin (d+1)) :
    readState f (encode f g) i = (g.2.2.1 i).val := rfl

@[simp] theorem readPath_encode (f : Checkers w left b) (g : Data f) (i : Fin d) :
    readPath f (encode f g) i = g.2.2.2 i := rfl

/-- No two assignments of the typed tensor path give the same bit pattern. -/
theorem encode_injective (f : Checkers w left b) : Function.Injective (encode f) := by
  intro g g' h
  apply Prod.ext
  · funext i
    simpa using congrArg (fun r => readTerm f r i) h
  apply Prod.ext
  · funext i
    apply Fin.ext
    simpa using congrArg (fun r => (readMode f r i).val) h
  apply Prod.ext
  · funext i
    apply Subtype.ext
    simpa using congrArg (fun r => readState f r i) h
  · funext i
    simpa using congrArg (fun r => readPath f r i) h

/-- Legal raw assignments use valid modes and satisfy every local energy cutoff. -/
def legal (f : Checkers w left b) (r : Raw f → Bool) : Prop :=
  (∀ i, (readMode f r i).val < 2*leastEnergy m) ∧
    ∀ i, (StateIndex.validFrame (i.val * leastEnergy m)).eval (readState f r i) () = true

/-- Testing mode ranges and energies gives precisely the image of the typed encoding. -/
theorem legal_iff (f : Checkers w left b) (r : Raw f → Bool) :
    legal f r ↔ r ∈ Set.range (encode f) := by
  constructor
  · rintro ⟨hm, hs⟩
    let g : Data f := ⟨readTerm f r, fun i => ⟨(readMode f r i).val, hm i⟩,
      fun i => ⟨readState f r i, hs i⟩, readPath f r⟩
    refine ⟨g, ?_⟩
    funext t
    rcases t with ⟨i,k⟩ | ⟨i,k⟩ | ⟨i,k⟩ | ⟨i,k⟩
    · simp [g, encode, readTerm]
    · have e : ((g.2.1 i).castLE (Nat.le_pow_clog Nat.one_lt_two _)) = readMode f r i := Fin.ext rfl
      simp [encode, e, readMode]
    · rfl
    · rfl
  · rintro ⟨g,rfl⟩
    exact ⟨fun i => by simp,
      fun i => by simpa using (g.2.2.1 i).property⟩

private theorem next_occupancy_cast {E E' : ℕ} (h : E = E') (v : StateIndex.ValidMask E) :
    (rankedStates E' (Fin.cast (congrArg stateCountAt h) (maskIndex E v))).val =
      StateIndex.occupancy v.val := by
  cases h
  simp [rankedStates, maskIndex, StateIndex.validMaskEquiv]

/-- Canonical input bits read by the mode verifier at its lower-energy boundary. -/
theorem stageQuery_old (i : Fin d) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (v : States d (leastEnergy m)) (k : Fin (i.val*leastEnergy m)) :
    stageQuery i x j v (.inr (.inr (.inl k))) = (v i.castSucc).val k := by
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (StateIndex.mem_occupancy _ _)

/-- Canonical input bits read by the mode verifier at the shared upper-energy boundary. -/
theorem stageQuery_next (i : Fin d) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (v : States d (leastEnergy m)) (k : Fin (i.val*leastEnergy m + leastEnergy m)) :
    stageQuery i x j v (.inr (.inr (.inr k))) =
      (v i.succ).val (k.cast (Nat.succ_mul i.val (leastEnergy m)).symm) := by
  change decide (k.val ∈ (rankedStates _ (Fin.cast _ (maskIndex _ (v i.succ)))).val) = _
  refine (congrArg (fun S : Finset ℕ => decide (k.val ∈ S))
    (next_occupancy_cast (Nat.succ_mul i.val (leastEnergy m)) (v i.succ))).trans ?_
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (StateIndex.mem_occupancy (v i.succ).val
    (k.cast (Nat.succ_mul i.val (leastEnergy m)).symm))

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFusionFlags.lean
section

/-!
# Physical output flags for a fused crossing side

A shared dynamic-programming circuit ranks the final occupation mask. Fixed wires place
these bits and the mode fields into the bridge blocks, filling unused positions with
zero. A binary equality test for each label gives the actual one-hot output used by the
weighted coefficient verifier. The additional validity flag rejects unused mode codes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionFlags

open VPVNP
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Terminal bit fields, raw mode fields, and the final occupation mask. -/
abbrev EncodedInput (d m a E : ℕ) := (Fin d × Fin m) ⊕ (Fin d × Fin a) ⊕ Fin E

/-- A one-hot indicator for each port value and one check on all mode fields. -/
abbrev Output (d p m : ℕ) := ((Fin d ⊕ Fin p) × Fin (2^m)) ⊕ Unit

variable {d p m M E : ℕ}
local notation "Raw" => EncodedInput d m (Nat.clog 2 M) E
local notation "Ranked" => Raw ⊕ Fin (E+1)
local notation "Bus" => ((Fin d ⊕ Fin p) × Fin m) ⊕ (Fin d × Fin (Nat.clog 2 M))

/-- Physical bit representation of a legal terminal/mode tuple and final mask. -/
def encoded (x : Fin d → Fin (2^m)) (j : Fin d → Fin M) (v : StateIndex.ValidMask E) : Raw → Bool :=
  Sum.elim (fun ib => (x ib.1).val.testBit ib.2.val)
    (Sum.elim (fun ib => (j ib.1).val.testBit ib.2.val) v.val)

private theorem rankWidth (E : ℕ) : Nat.clog 2 (stateCountAt E) ≤ E+1 := by
  apply (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
  rw [stateCountAt, ← StateIndex.count_eq_cutoff]
  exact (StateIndex.count_bound _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

private noncomputable def rankWires : Frame Raw Ranked :=
  ((StateIndex.rankFrame E).subst (Frame.initial (fun k => Sum.inr (Sum.inr k) : Fin E → Raw))).withInput

private def fieldExpr (b : CutBit d M (stateCountAt E)) : Expr Ranked :=
  match b with
  | .inl ib => .input (.inl (.inr (.inl ib)))
  | .inr i => .input (.inr (i.castLE (rankWidth E)))

variable (addr : CutBit d M (stateCountAt E) ↪ Fin p × Fin m)

private noncomputable def busExpr : Bus → Expr Ranked
  | .inl (.inl i, b) => .input (.inl (.inl (i,b)))
  | .inl (.inr i, b) => Function.extend addr fieldExpr (fun _ => .const false) (i,b)
  | .inr ib => .input (.inl (.inr (.inl ib)))

private noncomputable def busFrame : Frame Raw Bus := rankWires.step (busExpr addr)

private def outputExpr : Output d p m → Expr Bus
  | .inl (i,z) => OracleBinaryTarget.expr (fun b => .inl (i,b)) z.val
  | .inr _ => modeValidity (fun i b => .inr (i,b))

/-- The shared frame producing the physical labels for the output monomial. -/
noncomputable def frame : Frame Raw (Output d p m) := (busFrame addr).step outputExpr

private theorem field_eval (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) (b : CutBit d M (stateCountAt E)) :
    (fieldExpr b).eval (rankWires.eval (encoded x j v)) =
      cutValueBit (j,FusionStage.maskIndex E v) b := by
  cases b with
  | inl ib => simp [fieldExpr, rankWires, Expr.eval, encoded, cutValueBit]
  | inr i =>
    have h : (Frame.initial (fun k => Sum.inr (Sum.inr k) : Fin E → Raw)).eval (encoded x j v) =
        v.val := by funext k; simp [encoded]
    simp only [fieldExpr, rankWires, Expr.eval, Frame.withInput_eval_inr, Frame.subst_eval, h,
      StateIndex.rankFrame_validMask, FusionStage.maskIndex, cutValueBit, Equiv.trans_apply, Fin.val_castLE]

private theorem bus_port (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) (i : Fin d ⊕ Fin p) (b : Fin m) :
    (busFrame addr).eval (encoded x j v) (.inl (i,b)) =
      ((Sum.elim x (binaryBridge addr (j,FusionStage.maskIndex E v))) i).val.testBit b.val := by
  cases i with
  | inl i => simp [busFrame, busExpr, rankWires, Expr.eval, encoded]
  | inr i =>
    simp only [busFrame, Frame.step_eval, busExpr, Sum.elim_inr]
    by_cases h : (i,b) ∈ Set.range addr
    · obtain ⟨c,hc⟩ := h
      have hw := binaryBridge_bit addr (j,FusionStage.maskIndex E v) c
      rw [hc] at hw
      rw [← hc, addr.injective.extend_apply, field_eval, hw]
    · rw [Function.extend_apply' _ _ _ h, binaryBridge_unused _ _ _ h]
      rfl

/-- Each legal encoding lights precisely the selected terminal or bridge label. -/
theorem frame_flag (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) (i : Fin d ⊕ Fin p) (z : Fin (2^m)) :
    (frame addr).eval (encoded x j v) (.inl (i,z)) =
      decide (Sum.elim x (binaryBridge addr (j,FusionStage.maskIndex E v)) i = z) := by
  rw [frame, Frame.step_eval, outputExpr]
  let u := Sum.elim x (binaryBridge addr (j,FusionStage.maskIndex E v)) i
  simpa only [Fin.ext_iff] using OracleBinaryTarget.expr_eval (fun b => Sum.inl (i,b)) z.val u.val
    u.isLt ((busFrame addr).eval (encoded x j v)) (bus_port addr x j v i)

/-- The validity output reads the original physical mode fields even on arbitrary masks. -/
theorem frame_modeValid (u : Raw → Bool) :
    (frame addr).eval u (.inr ()) = true ↔
      ∀ i : Fin d, (decoded (fun b => u (.inr (.inl (i,b))))).val < M := by
  rw [frame, Frame.step_eval, outputExpr, modeValidity_eval]
  simp [busFrame, busExpr, rankWires, Function.comp_def, Expr.eval]

/-- Every canonical mode tuple passes the validity output. -/
theorem frame_valid_encoded (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) : (frame addr).eval (encoded x j v) (.inr ()) = true := by
  apply (frame_modeValid addr _).mpr
  intro i
  let y : Fin (2 ^ Nat.clog 2 M) := ⟨(j i).val, (j i).isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two M)⟩
  have he : (fun b : Fin (Nat.clog 2 M) => (j i).val.testBit b.val) = RAMSerialization.wordBits _ y :=
    funext (fun b => LiveHeader.testBit_wordBits y b)
  change (decoded (fun b : Fin (Nat.clog 2 M) => (j i).val.testBit b.val)).val < M
  rw [he, decoded, Equiv.symm_apply_apply]
  exact (j i).isLt

/-- Explicit polynomial gate bound, including the shared state-ranking circuit, the physical
bit wiring, all one-hot equality tests, and the rejection of unused mode codes. -/
theorem frame_size :
    (frame addr).size ≤ (E+(2*E+1)*(E+2)) * (1+E*(4*E+17)) +
      ((d+p)*m + d*Nat.clog 2 M) +
      ((d+p)*2^m+1) * (m*3+2 + d*(M*(Nat.clog 2 M*3+3)+3)+2) := by
  have hwire (i : Bus) : (busExpr addr i).size ≤ 1 := by
    rcases i with ⟨i|i,b⟩ | ib
    · rfl
    · by_cases he : (i,b) ∈ Set.range addr
      · obtain ⟨c,hc⟩ := he
        simp only [busExpr, ← hc, addr.injective.extend_apply]
        cases c <;> rfl
      · simp only [busExpr, Function.extend_apply' _ _ _ he, Expr.size, le_rfl]
    · rfl
  have hbus := Frame.step_size_le rankWires (busExpr addr) 1 hwire
  have hr := StateIndex.rankFrame_size E
  have hsize (i : Output d p m) : (outputExpr (M := M) i).size ≤
      m*3+2 + d*(M*(Nat.clog 2 M*3+3)+3)+2 := by
    rcases i with ⟨i,z⟩ | ⟨⟩
    · exact (OracleBinaryTarget.expr_size_le _ _).trans (by omega)
    · exact (modeValidity_size _).trans (by omega)
  have hout := Frame.step_size_le (busFrame addr) outputExpr _ hsize
  simp only [rankWires, Frame.withInput_size, Frame.subst_size, Frame.initial_size, zero_add,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_one] at hbus
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit] at hout
  exact hout.trans (Nat.add_le_add_right (hbus.trans (Nat.add_le_add_right hr _)) _)

end Crossing.FusionFlags

end BorderVNP
end Computability
end OAI

end
