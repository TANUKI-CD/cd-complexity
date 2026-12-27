-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CrossingWordAmplitude
import OAI.Computability.BorderVNP.CrossingFusionFlags
import OAI.Computability.BorderVNP.CubeLabelISAPassImage

-- OAI/Computability/BorderVNP/CrossingFactorChecker.lean
section

/-!
# Wiring a local Fock-space coefficient verifier to a fused crossing

Terminal selectors decode the chosen wire state from a polynomial-size read-only table.
An old occupation mask is zero-extended to the common Fock space, the orientation fixes
the row and column, and invalid padded mode numbers suppress both output flags. The
reverse marked cut exchanges the two flags when its integral orientation sign is negative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.KernelWrapper

open Signed Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {q H E g : ℕ} (w : WireStates H q)

private abbrev Input (q H E g : ℕ) := FusionStage.Query q H E ⊕ Fin g

private noncomputable def rom (E g : ℕ) (i : Fin (E+H)) : Expr (Input q H E g) :=
  Expr.disjoin (Finset.univ.toList.map fun a : Fin q =>
    if i.val ∈ (w.labels E a).val then .input (.inl (.inl a)) else .const false)

private theorem rom_eval (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) (y : Fin g → Bool) (i : Fin (E+H)) :
    (rom w E g i).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      MaskCounter.mask (w.labels E x) i := by
  apply Bool.eq_iff_iff.mpr
  simp only [rom, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    MaskCounter.mask, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨a,rfl⟩, he⟩
    split_ifs at he with ha
    · have hax : a = x := of_decide_eq_true he
      exact hax ▸ ha
    · contradiction
  · intro h
    refine ⟨_, ⟨x,rfl⟩, ?_⟩
    rw [ite_eq_left h]
    simp [Expr.eval, FusionStage.queryBits]

private def oldBit (q H E g : ℕ) (i : Fin (E+H)) : Expr (Input q H E g) :=
  if h : i.val < E then .input (.inl (.inr (.inr (.inl ⟨i,h⟩)))) else .const false

private def newBit (q H E g : ℕ) (i : Fin (E+H)) : Expr (Input q H E g) :=
  .input (.inl (.inr (.inr (.inr i))))

private theorem oldBit_eval (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) (y : Fin g → Bool) (i : Fin (E+H)) :
    (oldBit q H E g i).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      MaskCounter.mask (cutoffEmbedding (Nat.le_add_right E H) old) i := by
  change _ = decide (i.val ∈ old.val)
  by_cases h : i.val < E
  · simp [oldBit, h, Expr.eval, FusionStage.queryBits]
  · have hs := Finset.mem_powerset.mp (cutoffEmbedding (E := E) le_rfl old).property
    have hn : i.val ∉ old.val := fun hm => h (Finset.mem_range.mp (hs hm))
    simp [oldBit, h, Expr.eval, hn]

private def newIndex (next : EnergyState (E+H)) : Index (E+H) := cutoffEmbedding le_rfl next
private def oldIndex (old : EnergyState E) : Index (E+H) := cutoffEmbedding (Nat.le_add_right E H) old

private noncomputable def inputs (E g : ℕ) (oldFirst : Bool) :
    CoefficientFrame.Query (E+H) w.weight ⊕ Fin g → Expr (Input q H E g)
  | .inr k => .input (.inr k)
  | .inl (.inl r) => .input (.inl (.inr (.inl (Fin.castLE w.weight_le r))))
  | .inl (.inr (.inl i)) => rom w E g i
  | .inl (.inr (.inr (.inl i))) => if oldFirst then oldBit q H E g i else newBit q H E g i
  | .inl (.inr (.inr (.inr i))) => if oldFirst then newBit q H E g i else oldBit q H E g i

private noncomputable def wired (E g : ℕ) (oldFirst : Bool) :
    Frame (Input q H E g) (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) :=
  (Frame.initial id).step (inputs w E g oldFirst)

private theorem wired_eval (oldFirst : Bool) (x : Fin q) (j : Fin (2*H)) (hj : j.val < w.weight)
    (old : EnergyState E) (next : EnergyState (E+H)) (y : Fin g → Bool) :
    (wired w E g oldFirst).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      Sum.elim (CoefficientFrame.query ⟨j,hj⟩ (w.labels E x)
        (if oldFirst then oldIndex old else newIndex next)
        (if oldFirst then newIndex next else oldIndex old)) y := by
  funext v
  have he (z : Input q H E g → Bool) : (Frame.initial id).eval z = z :=
    funext (fun i => Frame.initial_eval id z i)
  simp only [wired, Frame.step_eval, he]
  rcases v with (r | i | i | i) | k
  · simp [inputs, Expr.eval, FusionStage.queryBits, CoefficientFrame.query, Fin.ext_iff, eq_comm]
  · exact rom_eval w x j old next y i
  · cases oldFirst
    · rfl
    · exact oldBit_eval x j old next y i
  · cases oldFirst
    · exact oldBit_eval x j old next y i
    · rfl
  · rfl

private noncomputable def goodMode (E g : ℕ) : Expr (Input q H E g ⊕ Bool) :=
  Expr.disjoin (Finset.univ.toList.map fun r : Fin w.weight =>
    .input (.inl (.inl (.inr (.inl (Fin.castLE w.weight_le r))))))

private theorem goodMode_eval (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) (y : Fin g → Bool) (flags : Bool → Bool) :
    (goodMode w E g).eval (Sum.elim (Sum.elim (FusionStage.queryBits x j old next) y) flags) =
      decide (j.val < w.weight) := by
  apply Bool.eq_iff_iff.mpr
  simp only [goodMode, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨r,rfl⟩, he⟩
    have hr : Fin.castLE w.weight_le r = j := of_decide_eq_true he
    exact hr ▸ r.isLt
  · intro h
    refine ⟨_, ⟨⟨j,h⟩,rfl⟩, ?_⟩
    change decide (Fin.castLE w.weight_le (⟨j,h⟩ : Fin w.weight) = j) = true
    simp

private def orientationSign (W : ℕ) (reverse left : Bool) : ℤ :=
  if reverse && left then -sigma W else 1

private theorem unit_sign (W : ℕ) (reverse left : Bool) :
    orientationSign W reverse left = 1 ∨ orientationSign W reverse left = -1 := by
  have h := sigma_mul_self W
  have h' : sigma W = 1 ∨ sigma W = -1 := by
    have hp : (sigma W - 1) * (sigma W + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with h | h <;> omega
  cases reverse <;> cases left <;> simp [orientationSign]
  omega

private theorem value_swap {z : ℤ} (hz : z = 1 ∨ z = -1) (o : Bool → Bool) :
    FusionStage.signValue (fun b => o (if z = -1 then !b else b)) = z * CoefficientFrame.value o := by
  rcases hz with rfl | rfl <;> simp [FusionStage.signValue, CoefficientFrame.value]

/-- Input decoding, orientation and padded-mode checks around a signed Fock verifier. -/
noncomputable def frame (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool) :
    Frame (Input q H E g) Bool :=
  ((f.subst (wired w E g (reverse == left))).withInput).step fun b =>
    .and (goodMode w E g) (.input (.inr (if orientationSign w.weight reverse left = -1 then !b else b)))

private theorem frame_flags (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool)
    (x : Fin q) (j : Fin (2*H)) (old : EnergyState E) (next : EnergyState (E+H)) (y : Fin g → Bool) :
    (frame w reverse left f).eval (Sum.elim (FusionStage.queryBits x j old next) y) =
      fun b => decide (j.val < w.weight) &&
        (f.subst (wired w E g (reverse == left))).eval (Sum.elim (FusionStage.queryBits x j old next) y)
          (if orientationSign w.weight reverse left = -1 then !b else b) := by
  let z := Sum.elim (FusionStage.queryBits x j old next) y
  let F := f.subst (wired w E g (reverse == left))
  have h : F.withInput.eval z = Sum.elim z (F.eval z) := by
    funext a
    cases a <;> simp
  funext b
  change ((F.withInput.step _).eval z b) = _
  rw [Frame.step_eval, h]
  simp only [Expr.eval, goodMode_eval, Sum.elim_inr, z, F]

/-- The signed sum of the wired verifier is exactly the specified padded coefficient. -/
theorem frame_sum (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool)
    (hf : ∀ (r : Fin w.weight) (A I J : Index (E+H)),
      ∑ y : Fin g → Bool, CoefficientFrame.value (f.eval (Sum.elim (CoefficientFrame.query r A I J) y)) =
        if left then markedMode ℤ (E+H) w.weight r (dualState ℤ (E+H) A.val) I J
        else oppositeMode ℤ (E+H) w.weight r (dualSign A.val • Pi.single A 1) I J)
    (x : Fin q) (j : Fin (2*H)) (old : EnergyState E) (next : EnergyState (E+H)) :
    (∑ y : Fin g → Bool, FusionStage.signValue ((frame w reverse left f).eval
      (Sum.elim (FusionStage.queryBits x j old next) y))) =
      if hj : j.val < w.weight then w.factors E reverse left (⟨j,hj⟩,next) x old else 0 := by
  simp_rw [frame_flags]
  by_cases h : j.val < w.weight
  · simp only [h, decide_true, Bool.true_and, dite_true, Frame.subst_eval, wired_eval w _ _ _ h]
    simp_rw [value_swap (unit_sign ..), ← Finset.mul_sum, hf]
    cases reverse <;> cases left <;> simp [orientationSign, WireStates.factors, oldIndex, newIndex]
    all_goals first | rfl | exact Or.inl rfl
  · simp [h, FusionStage.signValue]

private theorem inputs_size (oldFirst : Bool) (i : CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) :
    (inputs w E g oldFirst i).size ≤ 2*q+1 := by
  rcases i with (r | i | i | i) | k
  · simp [inputs, Expr.size]
  · have hb := Expr.size_disjoin_le (Finset.univ.toList.map fun a : Fin q =>
        if i.val ∈ (w.labels E a).val then Expr.input (.inl (.inl a) : Input q H E g) else .const false)
        1 (by intro e he; obtain ⟨a,_,rfl⟩ := List.mem_map.mp he; split_ifs <;> rfl)
    simpa [inputs, rom, Nat.mul_comm] using hb
  · by_cases hi : i.val < E <;> cases oldFirst <;> simp [inputs, oldBit, newBit, hi, Expr.size]
  · by_cases hi : i.val < E <;> cases oldFirst <;> simp [inputs, oldBit, newBit, hi, Expr.size]
  · simp [inputs, Expr.size]

/-- The ROM and padded-mode check add polynomially many gates to the underlying kernel. -/
theorem frame_size (reverse left : Bool)
    (f : Frame (CoefficientFrame.Query (E+H) w.weight ⊕ Fin g) Bool) :
    (frame w reverse left f).size ≤ f.size + (w.weight+3*(E+H)+g)*(2*q+1) + 2*(2*w.weight+3) := by
  have hi := Frame.step_size_le (Frame.initial (id : Input q H E g → _))
    (inputs w E g (reverse == left)) _ (inputs_size w _)
  have hw : (wired w E g (reverse == left)).size ≤ (w.weight+3*(E+H)+g)*(2*q+1) := by
    change (wired w E g (reverse == left)).size ≤ _ at hi
    simp only [Frame.initial_size, zero_add, CoefficientFrame.Query, Fintype.card_sum, Fintype.card_fin] at hi
    convert hi using 1
    ring
  have hv : (goodMode w E g).size ≤ 2*w.weight+1 := by
    apply (Expr.size_disjoin_le _ 1 (by intro e he; obtain ⟨_,_,rfl⟩ := List.mem_map.mp he; rfl)).trans
    simp [Nat.mul_comm]
  have bound := Frame.step_size_le (f.subst (wired w E g (reverse == left))).withInput
    (fun b : Bool => .and (goodMode w E g) (.input (.inr
      (if orientationSign w.weight reverse left = -1 then !b else b)))) (2*w.weight+3)
      (fun _ => by simp only [Expr.size]; omega)
  change (frame w reverse left f).size ≤ _ at bound
  simp only [Frame.withInput_size, Frame.subst_size, Fintype.card_bool] at bound
  omega

end Crossing.KernelWrapper

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingWordFrame.lean
section

/-!
# Boolean signed verifier for an entire fermionic word

The verifier receives a mask of derivative orders and two endpoint occupation masks.
Each row has a binary packet. Every unused row requires the canonical zero packet.
All local tests are polynomial-size Boolean circuits. Their products and the transitions
on the occupation masks are composed as shared gate fragments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open Lemmata.FockCircuits.FiniteIdentity (Index)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open CoefficientFrame (times times_value times_size)

private def mismatch {L : ℕ} (k : Fin L) : Expr (Inputs L) :=
  let i := Expr.input (.inl (.inr (.inl k)))
  let j := Expr.input (.inl (.inr (.inr k)))
  Expr.mux i (.not j) j

private noncomputable def finish (L : ℕ) : Frame (Inputs L) Bool :=
  (Frame.initial id).step fun neg =>
    if neg then .const false else .not (Expr.disjoin (List.ofFn (mismatch (L := L))))

private theorem finish_value {L : ℕ} (A I J : Index L) (x : Witnesses L → Bool) :
    CoefficientFrame.value ((finish L).eval (pack A.val I.val J.val x)) = if J.val = I.val then 1 else 0 := by
  have hinput : (Frame.initial (id : Inputs L → Inputs L)).eval (pack A.val I.val J.val x) =
      pack A.val I.val J.val x := by ext; simp
  have htest (k : Fin L) : (mismatch k).eval (pack A.val I.val J.val x) = decide ((k.val ∈ I.val) ≠ (k.val ∈ J.val)) := by
    by_cases hi : k.val ∈ I.val <;> by_cases hj : k.val ∈ J.val <;> simp [mismatch, Expr.eval, pack, *]
  have hdis : (Expr.disjoin (List.ofFn (mismatch (L := L)))).eval (pack A.val I.val J.val x) = decide (J.val ≠ I.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and, htest, decide_eq_true_eq]
    constructor
    · rintro ⟨k,hk⟩ he
      exact hk (by rw [he])
    · intro he
      by_contra! hn
      apply he
      ext j
      by_cases hj : j < L
      · exact iff_of_eq (hn ⟨j,hj⟩).symm
      · have hI : j ∉ I.val := fun h => hj (Finset.mem_range.mp (Finset.mem_powerset.mp I.property h))
        have hJ : j ∉ J.val := fun h => hj (Finset.mem_range.mp (Finset.mem_powerset.mp J.property h))
        simp [hI,hJ]
  simp only [CoefficientFrame.value, finish, Frame.step_eval, hinput, ite_true, Bool.false_eq_true,
    ite_false, Expr.eval, hdis, Bool.toNat_false, Nat.cast_zero, sub_zero]
  by_cases he : J.val = I.val <;> simp [he]

private theorem finish_size (L : ℕ) : (finish L).size ≤ 20 * (L+1) := by
  apply (Frame.step_size_le (Frame.initial id) _ (10*(L+1)) ?_).trans (by simp; omega)
  intro neg
  cases neg with
  | true => change 1 ≤ _; omega
  | false =>
    change (Expr.disjoin (List.ofFn (mismatch (L := L)))).size + 1 ≤ _
    have h := Expr.size_disjoin_le (List.ofFn (mismatch (L := L))) 9 (by
      intro e he
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
      simp [mismatch, Expr.mux, Expr.size])
    rw [List.length_ofFn] at h
    omega

private noncomputable def build (dual : Bool) (L : ℕ) : List ℕ → Frame (Inputs L) Bool
  | [] => finish L
  | m :: ms => if h : m < L then
      times (times (phase ⟨m,h⟩ ms.toFinset) (amplitude dual ⟨m,h⟩))
        ((build dual L ms).subst (after ⟨m,h⟩))
    else build dual L ms

/-- The signed field-word verifier. All available derivative orders are scanned in order. -/
noncomputable def frame (dual : Bool) (L : ℕ) : Frame (Inputs L) Bool :=
  build dual L (List.range L)

private theorem value_flags (z : ℤ) (h : z = -1 ∨ z = 0 ∨ z = 1) :
    CoefficientFrame.value (flag z) = z := by rcases h with rfl | rfl | rfl <;> rfl

private theorem sign_cases (n : ℕ) : (-1 : ℤ)^n = -1 ∨ (-1 : ℤ)^n = 1 := by
  rw [neg_one_pow_eq_ite]; split_ifs <;> simp

private theorem phase_cases {L : ℕ} (m : Fin L) (T A I J : Finset ℕ) (g : Padded.Packet L) :
    phaseValue m T A I J g = -1 ∨ phaseValue m T A I J g = 0 ∨ phaseValue m T A I J g = 1 := by
  unfold phaseValue insertionSign
  split_ifs <;> norm_num
  · rw [← pow_add]; exact sign_cases _
  · exact sign_cases _

private theorem amplitude_cases {L : ℕ} (dual : Bool) (m : Fin L) (A I J : Finset ℕ) (g : Padded.Packet L) :
    amplitudeValue dual m A I J g = -1 ∨ amplitudeValue dual m A I J g = 0 ∨ amplitudeValue dual m A I J g = 1 := by
  unfold amplitudeValue
  split_ifs <;> first | exact signedGuess_values _ _ | norm_num

private theorem local_product {L : ℕ} (dual : Bool) (m : Fin L) (ms : List ℕ) (hn : ms.Nodup)
    (A I J : Finset ℕ) (g : Padded.Packet L) :
    phaseValue m ms.toFinset A I J g * amplitudeValue dual m A I J g =
      Padded.localWeight dual (decide (m.val ∈ A)) m (ms.filter (· ∈ A)).length g I J := by
  have hs : A.filter (· ∈ ms.toFinset) = (ms.filter (· ∈ A)).toFinset := by ext; simp [and_comm]
  have hl : remaining ms.toFinset A = (ms.filter (· ∈ A)).length :=
    (congrArg Finset.card hs).trans (List.toFinset_card_of_nodup (hn.filter _))
  by_cases hm : m.val ∈ A <;> simp [phaseValue, amplitudeValue, Padded.localWeight, hm, hl]

private def indexed {L : ℕ} (ms : List ℕ) (h : ∀ m ∈ ms, m < L) (x : Witnesses L → Bool)
    (i : Fin ms.length) : Padded.Packet L := packet x ⟨ms[i], h _ (List.getElem_mem ..)⟩

private theorem build_eval {L : ℕ} (dual : Bool) (ms : List ℕ) (hn : ms.Nodup)
    (h : ∀ m ∈ ms, m < L) (A I J : Index L) (x : Witnesses L → Bool) :
    CoefficientFrame.value ((build dual L ms).eval (pack A.val I.val J.val x)) =
      Padded.value dual A.val ms (indexed ms h x) I.val J.val := by
  induction ms generalizing I J with
  | nil => exact finish_value A I J x
  | cons m ms ih =>
    let j : Fin L := ⟨m,h m List.mem_cons_self⟩
    let g := packet x j
    let ij := Padded.next (decide (m ∈ A.val)) g I.val J.val
    have hs : ij.1 ⊆ I.val ∧ ij.2 ⊆ J.val := by
      dsimp only [ij, Padded.next]
      split_ifs <;> simp [Finset.erase_subset]
    let i' : Index L := ⟨ij.1, Finset.mem_powerset.mpr (hs.1.trans (Finset.mem_powerset.mp I.property))⟩
    let j' : Index L := ⟨ij.2, Finset.mem_powerset.mpr (hs.2.trans (Finset.mem_powerset.mp J.property))⟩
    have htail (a) (ha : a ∈ ms) := h a (List.mem_cons_of_mem _ ha)
    have hr := ih hn.of_cons htail i' j'
    rw [build, dite_eq_left j.isLt, times_value, times_value]
    have hsub : ((build dual L ms).subst (after j)).eval (pack A.val I.val J.val x) =
        (build dual L ms).eval (pack A.val i'.val j'.val x) := by
      funext b
      rw [Frame.subst_eval, after_eval]
    rw [hsub]
    rw [show (phase j ms.toFinset).eval (pack A.val I.val J.val x) =
        flag (phaseValue j ms.toFinset A.val I.val J.val g) from funext (phase_eval j _ A I J x)]
    rw [show (amplitude dual j).eval (pack A.val I.val J.val x) =
        flag (amplitudeValue dual j A.val I.val J.val g) from funext (amplitude_eval dual j _ _ _ x)]
    rw [value_flags _ (phase_cases ..), value_flags _ (amplitude_cases ..), local_product _ _ _ hn.of_cons]
    change _ * CoefficientFrame.value ((build dual L ms).eval (pack A.val i'.val j'.val x)) = _
    rw [hr]
    rfl

private theorem full_word {L : ℕ} (dual : Bool) (A : Index L) :
    Padded.word (L := L) dual A.val (List.range L) = if dual then dualWord A else derivativeWord A := by
  let row := (List.range L).filter (· ∈ A.val)
  have hs : row.toFinset = A.val := by
    ext i
    have hi (h : i ∈ A.val) := Finset.mem_range.mp (Finset.mem_powerset.mp A.property h)
    simpa [row] using hi
  have hr : row = A.val.sort := by
    rw [← hs]
    symm
    exact (List.toFinset_sort _ (List.nodup_range.filter _)).mpr
      (((List.sortedLT_range L).pairwise.imp (fun h => h.le)).filter _)
  cases dual <;> change row.map _ = _ <;> rw [hr] <;> rfl

/-- The fixed-width Boolean verifier sums to the actual operator entry in either flavor. -/
theorem frame_sum {L : ℕ} (dual : Bool) (A I J : Index L) :
    (∑ x : Witnesses L → Bool, CoefficientFrame.value ((frame dual L).eval (pack A.val I.val J.val x))) =
      let s := if dual then dualWord A else derivativeWord A
      ∑ p : ModePath L s.length, modeWeight s p I.val J.val := by
  let e := (packetEquiv L).trans ((finCongr (List.length_range (n := L)).symm).arrowCongr
    (Equiv.refl (Padded.Packet L)))
  let f (gs : Fin (List.range L).length → Padded.Packet L) := Padded.value dual A.val (List.range L) gs I.val J.val
  calc
    _ = ∑ gs, f gs := by
      apply Fintype.sum_equiv e
      intro x
      rw [frame, build_eval dual (List.range L) List.nodup_range (fun _ hm => List.mem_range.mp hm)]
      apply congrArg (fun p => f p)
      funext i
      simp [indexed, e, packetEquiv, Equiv.arrowCongr, packet]
      exact ⟨rfl,rfl,rfl⟩
    _ = _ := (Padded.value_sum dual A.val (List.range L) (fun _ hm => List.mem_range.mp hm) I.val J.val).trans
      (congrArg (fun s : List ((Fin L → ℤ) × (Fin L → ℤ)) =>
        ∑ p : ModePath L s.length, modeWeight s p I.val J.val) (full_word dual A))

private theorem build_size (dual : Bool) (L : ℕ) (ms : List ℕ) :
    (build dual L ms).size ≤ 20 * (L+1) + ms.length * (450 * (L+1)^3) := by
  induction ms with
  | nil => simpa [build] using finish_size L
  | cons m ms ih =>
    rw [build]
    split_ifs with hm
    · let j : Fin L := ⟨m,hm⟩
      have ho := times_size (times (phase j ms.toFinset) (amplitude dual j)) ((build dual L ms).subst (after j))
      have hp := times_size (phase j ms.toFinset) (amplitude dual j)
      have ha := amplitude_size dual j
      have he := phase_size j ms.toFinset
      have hx := after_size j
      rw [Frame.subst_size] at ho
      simp only [Inputs, Masks, Witnesses, Fields, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unit, Padded.width] at hx
      simp only [List.length_cons, Nat.add_mul, one_mul]
      nlinarith
    · simp only [List.length_cons, Nat.add_mul, one_mul]
      omega

/-- A single polynomial gate bound for all source and endpoint masks. -/
theorem frame_size (dual : Bool) (L : ℕ) : (frame dual L).size ≤ (L+2)^20 := by
  have h := build_size dual L (List.range L)
  rw [List.length_range] at h
  apply h.trans
  have h₂ : 2^9 ≤ (L+2)^9 := Nat.pow_le_pow_left (by omega) _
  have h₃ : (L+1)^4 ≤ (L+2)^4 := Nat.pow_le_pow_left (by omega) _
  have hd : (L+2)^13 ≤ (L+2)^20 := Nat.pow_le_pow_right (by omega) (by decide)
  apply le_trans _ hd
  calc
    _ ≤ 470 * (L+1)^4 := by nlinarith
    _ ≤ (L+2)^9 * (L+2)^4 := Nat.mul_le_mul (by norm_num at h₂; omega) h₃
    _ = _ := by rw [← pow_add]

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingKernelFrame.lean
section

/-!
# The signed Boolean verifier for each integral mode entry

The packed normally ordered word circuits, the signed scalar circuit and the bounded
occupation-state guesses together give the path descriptions required by Lemma 4.1.
The hidden variables are numbered as one Boolean word. Size and witness bounds hold for
every pair of mode cutoff and source weight, independently of the coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.KernelFrame

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit
open VPVNP.VerifierNetwork (Frame)
open CoefficientFrame (Query value query)
open scoped BigOperators

/-- Actual local verifier, with one numbered Boolean witness bank. -/
noncomputable def gates (marked : Bool) (L W : ℕ) : Frame (Query L W ⊕ Fin (width marked L W)) Bool :=
  (assemble marked W (WordFrame.frame true L) (WordFrame.frame false L)).subst
    (Frame.initial (Sum.map id (Fintype.equivFin (Hidden marked L W))))

/-- Lemma 4.1's signed path counts for the marked and bare modes, realized by Boolean circuits. -/
theorem gates_sum {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) :
    ∑ y : Fin (width marked L W) → Bool, value ((gates marked L W).eval (Sum.elim (query r A I J) y)) =
      if marked then markedMode ℤ L W r (dualState ℤ L A.val) I J
      else oppositeMode ℤ L W r (dualSign A.val • Pi.single A 1) I J := by
  let e : Hidden marked L W ≃ Fin (width marked L W) := Fintype.equivFin _
  let reindex := e.arrowCongr (Equiv.refl Bool)
  refine (reindex.sum_comp (fun y => value ((gates marked L W).eval (Sum.elim (query r A I J) y)))).symm.trans ?_
  refine Eq.trans (Finset.sum_congr rfl (fun y _ => ?_))
    (assemble_sum marked (WordFrame.frame true L) (WordFrame.frame false L) (WordFrame.frame_sum true) (WordFrame.frame_sum false) r A I J)
  apply congrArg value
  funext out
  rw [gates, Frame.subst_eval]
  congr 1
  funext j
  rw [Frame.initial_eval]
  cases j with
  | inl j => rfl
  | inr j => exact congrArg y (e.symm_apply_apply j)

/-- Polynomial number of shared Boolean gates, including all signs and binary multiplicities. -/
theorem gates_size (marked : Bool) (L W : ℕ) : (gates marked L W).size ≤ (L+W+2)^100 := by
  rw [gates, Frame.subst_size, Frame.initial_size, Nat.zero_add]
  exact assemble_size marked _ _ (WordFrame.frame_size true L) (WordFrame.frame_size false L)

end Crossing.Signed.KernelFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingStageChecker.lean
section

/-!
# Actual signed verifiers for every iterated crossing stage

This instantiates the terminal and mode decoder with the verified normally ordered
fermionic kernel. Both its number of private choices and its gate count are bounded
by one polynomial independently of the selected terminal assignment or orientation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open Signed

/-- The signed local table computation, with its own private choices and formal
sum of integer path signs. -/
noncomputable def checker {q H : ℕ} (w : WireStates H q) (E : ℕ) (reverse left : Bool) :
    Checker w E reverse left where
  guesses := KernelFrame.width left (E+H) w.weight
  frame := KernelWrapper.frame w reverse left (KernelFrame.gates left (E+H) w.weight)
  correct := KernelWrapper.frame_sum w reverse left _ (KernelFrame.gates_sum left)

/-- Uniform polynomial bounds on the two resources of the concrete local checker. -/
theorem checker_budget {q H : ℕ} (w : WireStates H q) (E : ℕ) (reverse left : Bool) :
    (checker w E reverse left).guesses ≤ (q+H+E+2)^210 ∧
      (checker w E reverse left).frame.size ≤ (q+H+E+2)^210 :=
  factorChecker_budget w.weight_le (KernelFrame.gates_size left (E+H) w.weight)
    (KernelFrame.width_le left (E+H) w.weight) (KernelWrapper.frame_size w reverse left _)

/-- A single polynomial in the alphabet cardinality controls every stage of the fusion. -/
theorem checker_stage_budget {q H D m : ℕ} (w : WireStates H q) (E : ℕ) (reverse left : Bool)
    (hD : D ≤ m) (hm : m ≤ q) (hH : 2*H ≤ q) (hE : E ≤ D*H) :
    (checker w E reverse left).guesses ≤ (q+2)^420 ∧
      (checker w E reverse left).frame.size ≤ (q+2)^420 := by
  have h := checker_budget w E reverse left
  exact ⟨factorChecker_stage_budget hD hm hH hE h.1, factorChecker_stage_budget hD hm hH hE h.2⟩

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI

end
