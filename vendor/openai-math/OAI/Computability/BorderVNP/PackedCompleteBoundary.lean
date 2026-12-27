-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.PackedBankBoxOrdinal
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.PackedInheritedWorkSeedBank
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.PackedFrozenLayerTape
import OAI.Computability.BorderVNP.PackedFinalTieTerminal
import OAI.Computability.BorderVNP.PackedFrozenTapePreTransport
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
import OAI.Computability.BorderVNP.PackedSubdivisionCompilerRows
import OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
import OAI.Computability.BorderVNP.PackedFrozenNativeRead
import OAI.Computability.BorderVNP.ShortenPublicPopulationJoint
import OAI.Computability.BorderVNP.PackedCompleteStageCharges
import OAI.Computability.BorderVNP.PackedCompleteInnerHistory
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence

-- OAI/Computability/BorderVNP/PackedFrozenCarryCost.lean
section

/-! # Cost of moving complete immutable tapes through the true history

The batched translation looks up one public owner per reserved prior row.
The slots include every old endpoint, subdivision relay, seed program and
terminal hook in the copy tree. Source widths and payload values never affect
the number of owner translations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Diagonal Filter TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork
open CellPacketGeometry.LiveWords
open private epoch_le_logWidth from OAI.Computability.BorderVNP.PackedResources
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Fresh frozen endpoint/relay rows allocated at an epoch's input. -/
noncomputable def subdividedSlots (start t : ℕ) :=
  let s := epochRows e S.fanIn S.rounds (interiors S) (seedCount S start) (bottom (D := D) start) t
  Fintype.card (Subdivision.Gates.Row s.edges (portSlots S start t 0) (interiors S))

/-- The fixed combining block includes all retained interval candidates,
paid seed templates and terminal hooks before the geometry guard is applied. -/
noncomputable def freshSlots (start t j : ℕ) :=
  let old := (before S start t j).parallel S.fanIn
  Fintype.card (RoundRows e (0,false) (Fin (seedCount S start t j)) old.edges (portSlots S start t (j+1)))

/-- Actual number of reserved earlier record rows in one child of a public combining node. -/
noncomputable def priorSlots (start base t j : ℕ) :=
  let subdiv := subdividedSlots S start
  let fresh := freshSlots S start
  let outer := epochSlots S.fanIn S.rounds subdiv fresh base t
  combineSlots S.fanIn (fresh t) (outer+subdiv t) j

/-- The real cumulative public slots, including all padded candidates, occupy
at most a linear number of physical rows per preceding stage. -/
theorem priorSlots_le (start base C : ℕ) (hb : base ≤ C*physicalRows (bottom (D := D) start))
    (hsub : 2≤C) (hf : roundSlots e (0,false) ≤ C) (t j : ℕ) :
    priorSlots S start base t j ≤ ((t*(S.rounds+1)+j+2)*C)*physicalRows (before S start t j) := by
  have sub (t : ℕ) := (actual_subdivisionSlots S start t).trans (Nat.mul_le_mul_right _ hsub)
  have fresh (t j : ℕ) :=
    ((actual_roundSlots S start t j 0 (Fin (seedCount S start t j)) (Fintype.card_fin _)).1).trans
      (Nat.mul_le_mul_right _ hf)
  exact (historySlots_le S start base C (subdividedSlots S start) (freshSlots S start) hb sub fresh).2 t j

/-- The Batcher owner-key pass costs a cubic logarithmic factor per physical
input or lookup request, for arbitrary payload bits kept in the same frame. -/
theorem lookupCost_cubic (slots queries d d' W : ℕ) (hb : Nat.clog 2 (slots+queries) ≤ W)
    (hd : d ≤ W) (hd' : d' ≤ W) :
    lookupCost slots queries d d' ≤ 1000*(slots+queries+1)*(W+1)^3 := by
  change histogramBudget slots queries d d' ≤ _
  apply (histogram_cubic hb hd hd').trans
  exact (Nat.mul_le_mul_right _ (pow_clog_le (slots+queries))).trans_eq (by ring)

private theorem logRows (slots L C : ℕ) (hL : 1≤L) (fit : slots ≤ C*L*2^(60*L)) :
    Nat.clog 2 slots ≤ (Nat.clog 2 C+61)*L := by
  apply Nat.clog_le_of_le_pow
  have hC : C ≤ 2^(Nat.clog 2 C*L) := (Nat.le_pow_clog (by decide) C).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hL))
  have hL' : L ≤ 2^L := (Nat.lt_two_pow_self (n := L)).le
  exact fit.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hC hL')).trans_eq (by
    rw [←pow_add,←pow_add]; congr 1; ring))

/-- The public numerical lookup cost at every attained height, including all prior row slots. -/
theorem eventually_carry_cost {a x : ℕ} (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : ℕ, base ≤ C₀*physicalRows (bottom (D := D) start) →
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds,
        let shape := before S start t j
        ∀ requests ≤ priorSlots S start base t j,
          1+S.fanIn*lookupCost shape.sites requests w w ≤ rowWork C V (logWidth r n) 4 (shape.parallel S.fanIn) := by
  let C := max C₀ (max 2 (roundSlots e (0,false)))
  let Z := (2*S.rounds+3)*C
  let F := 2*(Z+1)
  let Y := Nat.clog 2 F+62
  let A := 1+1000*(Z+2)*(Y+1)^3*S.fanIn
  refine ⟨A,?_⟩
  have τ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have τ1 : (s.τ:ℝ) ≤ 1 := by linarith [s.tau_small,s.alpha_small]
  filter_upwards [eventually_ranges S s (fun _ => 0) (fun _ => 0),eventually_ge_atTop 1] with n rang hn
  intro r hr start V w base hb t ht j shape requestCount count
  let L := logWidth r n
  let N := physicalRows shape
  let joined := shape.parallel S.fanIn
  have hL : 1 ≤ L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have et : epochs s.τ n ≤ L := by exact_mod_cast epoch_le_logWidth τ τ1 hn hr
  have stage : t*(S.rounds+1)+j.val+2 ≤ (2*S.rounds+3)*L := by
    have hi := Nat.mul_le_mul_right (S.rounds+1) (ht.le.trans et)
    have hj := j.isLt.le.trans (Nat.le_mul_of_pos_right S.rounds hL)
    nlinarith only [hi,hj,hL]
  have hc := priorSlots_le S start base C (hb.trans (Nat.mul_le_mul_right _ (le_max_left ..)))
    ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..)) t j
  have query : requestCount ≤ Z*L*N := count.trans (hc.trans (by
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ stage)).trans_eq (by dsimp only [Z]; ring)))
  have small : shape.sites ≤ N := Nat.le_add_right _ _
  have small' : N ≤ 2*2^(60*L) := by
    have q := (rang r hr).2 t ht j
    have hs := (Nat.le_mul_of_pos_left shape.sites S.positiveFanIn).trans q.words.2.2.2.1
    have he := (Nat.le_mul_of_pos_left shape.edges S.positiveFanIn).trans q.words.2.2.2.2.1
    change shape.sites ≤ 2^(60*L) at hs
    change shape.edges ≤ 2^(60*L) at he
    change shape.sites+shape.edges ≤ _
    omega
  have requests : shape.sites+requestCount ≤ (Z+1)*L*N := by
    have nL := Nat.le_mul_of_pos_left N hL
    nlinarith only [small,query,nL]
  have index : Nat.clog 2 (shape.sites+requestCount) ≤ Y*L := by
    apply (logRows _ L F hL (requests.trans ((Nat.mul_le_mul_left _ small').trans_eq (by dsimp only [F]; ring)))).trans
    exact Nat.mul_le_mul_right L (by dsimp only [Y]; omega)
  have code : w ≤ Y*L := by
    change 60*L ≤ _
    exact Nat.mul_le_mul_right L (by dsimp only [Y]; omega)
  have lookup := lookupCost_cubic shape.sites (requestCount) w w (Y*L) index code code
  have joint : N ≤ joined.volume V := by
    have hr : N ≤ physicalRows joined := (Nat.le_mul_of_pos_left N S.positiveFanIn).trans_eq (parallel_physicalRows shape S.fanIn).symm
    exact hr.trans (by unfold physicalRows Shape.volume; omega)
  have one : 1 ≤ joined.volume V := by unfold Shape.volume; omega
  have req : shape.sites+requestCount+1 ≤ (Z+2)*L*joined.volume V := by
    have r₁ := requests.trans (Nat.mul_le_mul_left _ joint)
    have c := Nat.mul_pos hL one
    nlinarith only [r₁,c]
  have cap : Y*L+1 ≤ (Y+1)*L := by nlinarith only [hL]
  have unit : 1 ≤ joined.volume V*L^4 := Nat.mul_pos one (Nat.one_le_pow _ _ hL)
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left S.fanIn lookup) 1).trans
  change _ ≤ A*joined.volume V*L^4
  calc
    _ ≤ joined.volume V*L^4 + S.fanIn*(1000*((Z+2)*L*joined.volume V)*((Y+1)*L)^3) :=
      Nat.add_le_add unit (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ req) (Nat.pow_le_pow_left cap _)))
    _ = _ := by dsimp only [A]; ring

/-- An actual owner-translation circuit for the complete prior tape. -/
theorem eventually_carry_work {a x : ℕ} (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : ℕ, base ≤ C₀*physicalRows (bottom (D := D) start) →
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds,
        let shape := before S start t j
        ∀ (R B : Type*) [Fintype R] [Fintype B],
          Fintype.card R ≤ priorSlots S start base t j →
          ∀ (old : Fin shape.sites ↪ Fin (2^w)) (next : Fin (S.fanIn*shape.sites) ↪ Fin (2^w)),
            ∃ f : Frame (Fin S.fanIn × Pins R B w) (Fin S.fanIn × Pins R B w),
              Carries old next f ∧ f.size ≤ rowWork C V (logWidth r n) 4 (shape.parallel S.fanIn) := by
  obtain ⟨C,cost⟩ := eventually_carry_cost S s C₀
  refine ⟨C,?_⟩
  filter_upwards [cost] with n hcost
  intro r hr start V w base hb t ht j shape R B instR instB count old next
  obtain ⟨f,hf,correct⟩ := exists_carry (Row := R) (Payload := B) old next
  exact ⟨f,correct,hf.trans (hcost r hr base hb t ht j (Fintype.card R) count)⟩

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryOpaqueSlots.lean
section

/-! # Original description addresses from public terminal geometry

Each original row contributes one description width to a segmented scan keyed by
its terminal site. Two terminal markers delimit the supplied bank in each cell.
The sparse lookup reads that cell's absolute receive base and the final word adder
places the description after all preceding descriptions owned by the same cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing Packing.Inherited.FrozenTape CellAddressCircuit CellAddresses
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork RoutingISA
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private formula eval_formula formula_size from OAI.Computability.BorderVNP.PackedBankProfiles
open private prefix_univ from OAI.Computability.BorderVNP.CellPacketGeometryMarkers

variable {J C k w : ℕ} {σ A : Type*} [Fintype σ] [Fintype A]

private noncomputable def arithmetic (op : Word.Op) (arg : A → Fin w ⊕ Fin w → Expr σ) : Frame σ (A × Fin w) :=
  (Frame.initial id).step fun ij => plugExpr (arg ij.1) (formula w op ij.2)

private theorem arithmetic_value (op : Word.Op) (arg : A → Fin w ⊕ Fin w → Expr σ)
    (x : σ → Bool) (i : A) (a b : ℕ)
    (left : wordValue x (arg i ∘ Sum.inl) = a) (right : wordValue x (arg i ∘ Sum.inr) = b)
    (room : op.apply a b < 2^w) : value (fun j => (arithmetic op arg).eval x (i,j)) = op.apply a b := by
  let v := fun t => (arg i t).eval x
  have ha : value (v ∘ Sum.inl) = a := left
  have hb : value (v ∘ Sum.inr) = b := right
  simp only [arithmetic,Frame.step_eval,show (Frame.initial (id : σ → σ)).eval x = x from funext (Frame.initial_eval id x),plugExpr_eval]
  exact (eval_formula w op v (by rwa [ha,hb])).trans (by rw [ha,hb])

private theorem arithmetic_size (op : Word.Op) (arg : A → Fin w ⊕ Fin w → Expr σ)
    (tiny : ∀ i j, (arg i j).size ≤ 1) : (arithmetic op arg).size ≤ Fintype.card A*w*(100*(w+1)) := by
  unfold arithmetic
  have size (ij : A × Fin w) := (plugExpr_size (arg ij.1) (formula w op ij.2) le_rfl (tiny ij.1)).trans
    (by simpa only [mul_one] using formula_size w op ij.2)
  simpa only [Frame.initial_size,Fintype.card_prod,Fintype.card_fin,zero_add] using Frame.step_size_le (Frame.initial (id : σ → σ)) _ _ size

/-- Raw terminal key per original entry and the two public region markers per cell. -/
abbrev Input (J C k w : ℕ) := (Fin J × Fin k) ⊕ (Fin C × Bool × Fin w)

private def marker (c : Fin C) : Fin w ⊕ Fin w → Expr (Input J C k w)
  | .inl j => .input (.inr (c,true,j))
  | .inr j => .input (.inr (c,false,j))

private noncomputable def cellArg (base : Fin C → ℕ) (c : Fin C) : Fin w ⊕ Fin w → Expr (Fin C × Fin w)
  | .inl j => fixed (Fin.ofNat (2^w) (base c)) j
  | .inr j => .input (c,j)

private noncomputable def starts (base : Fin C → ℕ) : Frame (Input J C k w) (Fin C × Fin w) :=
  (arithmetic .add (cellArg base)).subst (arithmetic .sub marker)

private noncomputable def weights (desc : ℕ) : Frame (Input J C k w) (BankBoxOrdinal.Input J k w) :=
  (Frame.initial id).step fun ij => ij.2.elim (fun j => .input (.inl (ij.1,j))) (fixed (Fin.ofNat (2^w) desc))

private noncomputable def rank (desc : ℕ) : Frame (Input J C k w) (Fin J × Fin w) :=
  (BankBoxOrdinal.frame J k w).subst (weights desc)

private abbrev Pins (J C k w : ℕ) := Input J C k w ⊕ (Fin C × Fin w)

private def request (i : Fin J) (j : Fin k) : Expr (Pins J C k w) := .input (.inl (.inl (i,j)))
private def payload (c : Fin C) (j : Fin w) : Expr (Pins J C k w) := .input (.inr (c,j))

private noncomputable def fetch (codes : Fin C ↪ Fin (2^k)) : Frame (Pins J C k w) (Fin J × Fin w) :=
  PackedLookup.lookup (layout (Fin C) (Fin J)) codes payload request

private def lastArg (i : Fin J) : Fin w ⊕ Fin w → Expr ((Fin J × Fin w) ⊕ (Fin J × Fin w))
  | .inl j => .input (.inl (i,j))
  | .inr j => .input (.inr (i,j))

/-- Batched absolute opaque-pointer column. The cell bases include the fixed gap. -/
noncomputable def frame (codes : Fin C ↪ Fin (2^k)) (base : Fin C → ℕ) (desc : ℕ) :
    Frame (Input J C k w) (Fin J × Fin w) :=
  (arithmetic .add lastArg).subst (parallelFrame ((fetch codes).subst (starts base).withInput) (rank desc))

private def key (x : Input J C k w → Bool) (i : Fin J) := value (fun j => x (.inl (i,j)))
/-- Width between the supplied start and external end markers of the terminal cell. -/
def extent (x : Input J C k w → Bool) (c : Fin C) :=
  value (fun j => x (.inr (c,true,j))) - value (fun j => x (.inr (c,false,j)))

private theorem starts_value (base : Fin C → ℕ) (x : Input J C k w → Bool) (c : Fin C)
    (fit : base c+extent x c < 2^w) : value (fun j => (starts base).eval x (c,j)) = base c+extent x c := by
  have extentFit : extent x c < 2^w := by omega
  have diff := arithmetic_value .sub (marker (J:=J) (C:=C) (k:=k) (w:=w)) x c _ _ rfl rfl extentFit
  let y := (arithmetic .sub marker).eval x
  have a : wordValue y (cellArg base c ∘ Sum.inl) = base c :=
    (fixed_value y (Fin.ofNat (2^w) (base c))).trans (Nat.mod_eq_of_lt (by omega))
  have b : wordValue y (cellArg base c ∘ Sum.inr) = extent x c := diff
  simpa only [starts,y,Word.Op.apply,Frame.subst_eval] using arithmetic_value .add (cellArg base) y c _ _ a b fit

private theorem rank_value (x : Input J C k w → Bool) (desc : ℕ) (hd : desc < 2^w)
    (room : ∀ c : ℕ, (∑ i, if key x i=c then desc else 0) < 2^w) (i : Fin J) :
    value (fun j => (rank desc).eval x (i,j)) = BankBoxOrdinal.base (key x) (fun _ => desc) i := by
  let z := (weights desc).eval x
  have ho (j : Fin J) : BankBoxOrdinal.ownerWord z j = key x j := by
    simp only [z,weights,BankBoxOrdinal.ownerWord,key,Frame.step_eval,Sum.elim_inl,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq]
  have hw (j : Fin J) : BankBoxOrdinal.countWord z j = desc := by
    simp only [z,weights,BankBoxOrdinal.countWord,Frame.step_eval,Sum.elim_inr,fixed,StatementCircuit.Expr.eval,value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt hd]
  have fits (c : ℕ) : (∑ j, if BankBoxOrdinal.ownerWord z j=c then BankBoxOrdinal.countWord z j else 0) < 2^w := by
    simpa only [ho,hw] using room c
  simpa only [rank,Frame.subst_eval,z,funext ho,funext hw] using BankBoxOrdinal.frame_value z fits i

/-- Real decoded cells determine each original row's native ordered prefix even
if the terminal circuit uses nonconsecutive binary keys for the cell names. -/
theorem value_at (codes : Fin C ↪ Fin (2^k)) (base : Fin C → ℕ) (desc : ℕ) (x : Input J C k w → Bool)
    (cell : Fin J → Fin C) (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell i).val)
    (physical : ∀ i, value (fun j => x (.inl (i,j))) = (codes (cell i)).val)
    (hd : desc < 2^w) (room : ∀ c : Fin C, (∑ i : Fin J, if cell i=c then desc else 0) < 2^w)
    (i : Fin J) (fits : base (cell i)+extent x (cell i)+PrivatePlacement.prefixCounts old desc i.val (cell i).val < 2^w) :
    value (fun j => (frame codes base desc).eval x (i,j)) =
      base (cell i)+extent x (cell i)+PrivatePlacement.prefixCounts old desc i.val (cell i).val := by
  have bucket (c : ℕ) : (∑ j, if key x j=c then desc else 0) < 2^w := by
    by_cases used : ∃ u, (codes u).val=c
    · obtain ⟨u,rfl⟩ := used
      simpa only [key,physical,Fin.val_inj,codes.injective.eq_iff] using room u
    · have miss (j : Fin J) : key x j ≠ c := fun h => used ⟨cell j,(physical j).symm.trans h⟩
      simp [miss]
  have agree : BankBoxOrdinal.base (key x) (fun _ => desc) i = PrivatePlacement.prefixCounts old desc i.val (cell i).val := by
    rw [BankBoxOrdinal.base,PrivatePlacement.prefixCounts,prefix_univ i.isLt]
    apply Finset.sum_congr rfl
    intro j _
    rw [owners j]
    simp only [key,physical,Fin.val_inj,codes.injective.eq_iff]
    by_cases h : j < i <;> simp [h,show (j.val < i.val) ↔ j < i from Iff.rfl]
  let y := (starts base).withInput.eval x
  have addr : wordValue y (request i) = (codes (cell i)).val := by
    simpa only [wordValue,request,y,StatementCircuit.Expr.eval,Frame.withInput_eval_inl] using physical i
  have read := PackedLookup.lookup_value (layout (Fin C) (Fin J)) codes payload request y i (cell i) addr
  let up := parallelFrame ((fetch (J:=J) (w:=w) codes).subst (starts base).withInput) (rank desc)
  have a : wordValue (up.eval x) (lastArg i ∘ Sum.inl) = base (cell i)+extent x (cell i) := by
    simp only [wordValue,lastArg,Function.comp_apply,StatementCircuit.Expr.eval,up,parallelFrame_eval_inl,Frame.subst_eval,fetch]
    exact read.trans (by simpa only [wordValue,y,payload,StatementCircuit.Expr.eval,Frame.withInput_eval_inr] using starts_value base x (cell i) (by omega))
  have b : wordValue (up.eval x) (lastArg i ∘ Sum.inr) = PrivatePlacement.prefixCounts old desc i.val (cell i).val := by
    simpa only [wordValue,lastArg,Function.comp_apply,StatementCircuit.Expr.eval,up,parallelFrame_eval_inr] using (rank_value x desc hd bucket i).trans agree
  simpa only [frame,up,Word.Op.apply,Frame.subst_eval] using arithmetic_value .add lastArg (up.eval x) i _ _ a b fits


/-- Total Boolean gates for the scan, lookup and three word operations. The
description length affects the values of fixed pins and contributes zero additional gates. -/
theorem frame_cubic (codes : Fin C ↪ Fin (2^k)) (base : Fin C → ℕ) (desc R W : ℕ)
    (rows : C+J+1 ≤ R) (widths : k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (frame (J:=J) (w:=w) codes base desc).size ≤ 2500*R*(W+1)^3 := by
  obtain ⟨hk,hw,hlog⟩ := widths
  let u := R*(W+1)^3
  have common : w*(100*(w+1)) ≤ 100*(W+1)^3 := by
    calc
      _ ≤ W*(100*(W+1)) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have scaled (r : ℕ) (hr : r≤R) : r*w*(100*(w+1)) ≤ 100*u := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul hr common).trans_eq (by unfold u; ring)
  have s₁ := arithmetic_size .sub (marker (J:=J) (C:=C) (k:=k) (w:=w)) (fun _ t => by cases t <;> rfl)
  have s₂ := arithmetic_size .add (cellArg (w:=w) base) (fun _ t => by cases t <;> rfl)
  have s₃ := arithmetic_size .add (lastArg (J:=J) (w:=w)) (fun _ t => by cases t <;> rfl)
  simp only [Fintype.card_fin] at s₁ s₂ s₃
  have sc := scaled C (by omega)
  have sj := scaled J (by omega)
  have raw := Frame.step_size_le (Frame.initial (id : Input J C k w → _))
    (fun ij : BankBoxOrdinal.Input J k w => ij.2.elim (fun j => .input (.inl (ij.1,j))) (fixed (Fin.ofNat (2^w) desc))) 1
    (fun ⟨_,t⟩ => by cases t <;> rfl)
  have weight : (weights (J:=J) (C:=C) (k:=k) (w:=w) desc).size ≤ J*(k+w) := by
    simpa only [weights,Frame.initial_size,zero_add,BankBoxOrdinal.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,mul_one] using raw
  have small := (Nat.mul_le_mul (show J≤R by omega) (show k+w≤2*(W+1)^3 by nlinarith [Nat.zero_le (W^3),Nat.zero_le (W^2)])).trans_eq
    (show R*(2*(W+1)^3) = 2*u by unfold u; ring)
  have hl := (Nat.clog_mono_right 2 (by omega : J≤R)).trans hlog
  have lane : BankBoxOrdinal.laneCost (Nat.clog 2 J) k w ≤ 500*(W+1)^3 := by
    unfold BankBoxOrdinal.laneCost
    calc
      _ ≤ ((W+W)+1+W)+W^2*(24*((W+W)+1+W)+1)+W*(60*W+40*W+63)+W^2*(24*(W+W)+1) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have scaledLane := (Nat.mul_le_mul (show 2*(J+1)≤2*R by omega) lane).trans_eq
    (show 2*R*(500*(W+1)^3) = 1000*u by unfold u; ring)
  have scan := BankBoxOrdinal.frame_size J k w
  have query := queries_size (layout (Fin C) (Fin J)) (fun c => fixed (σ:=Pins J C k w) (codes c)) payload request
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have get : (fetch (J:=J) (w:=w) codes).size ≤ lookupCost C J k w := by
    simpa only [fetch,PackedLookup.lookup,lookupCost,Fintype.card_fin,mul_one] using query
  have lookup := (lookupCost_cubic C J k w W ((Nat.clog_mono_right 2 (by omega : C+J≤R)).trans hlog) hk hw).trans
    (Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 1000 rows))
  have pos : 1 ≤ u := Nat.mul_le_mul (by omega : 1≤R) (Nat.one_le_pow 3 (W+1) (by omega))
  simp only [frame,Frame.subst_size,parallelFrame_size,Frame.withInput_size,starts,rank]
  change _ ≤ 2500*R*(W+1)^3
  rw [show 2500*R*(W+1)^3 = 2500*u by unfold u; ring]
  rw [show 1000*R*(W+1)^3 = 1000*u by unfold u; ring] at lookup
  omega

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSelectedSchemas.lean
section

/-! # Fixed cumulative record formats for all physical epochs

A child first receives its subdivision records. The subsequent path has one
complete copy of this child format at each of its leaves. Flattening and the
outer return use the format of the path's root without appending another
record. All types are fixed by the public schedule and capacities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicCapacity Cover Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Full old endpoint/relay block installed separately for each child at the start of an epoch. -/
noncomputable def installed (t : ℕ) (prior : Format) : Format :=
  prior.append (Format.subdivision (boundaryShape S start t).edges (portSlots S start t 0) (interiors S) w)

/-- The public template for this epoch, beginning with one already subdivided child. -/
noncomputable def pathFrom (t : ℕ) (prior : Format) (j : ℕ) : Format :=
  inner S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn (fun i => (before S start t i).edges)
    (portSlots S start t 0) w (installed S start w t prior) j

/-- The cumulative format at each actual outer boundary. The root of the complete inner tree
is also the source tape of the flattened outer return. -/
noncomputable def epoch (base : Format) : ℕ → Format
  | 0 => base
  | t+1 => pathFrom S start w t (epoch base t) S.rounds

/-- Actual inner state format of an epoch entered with the full saved previous history. -/
noncomputable def stage (base : Format) (t j : ℕ) : Format :=
  pathFrom S start w t (epoch S start w base t) j

/-- The original bottom frame supplies exactly this initial format. -/
@[simp] theorem epoch_zero (base : Format) : epoch S start w base 0 = base := rfl

/-- Subdivision is the first chronological append in each of the outer fan's true children. -/
theorem stage_zero (base : Format) (t : ℕ) :
    stage S start w base t 0 = installed S start w t (epoch S start w base t) := rfl

/-- Flattening ports and final outer placement reuse the root format of the attained inner path. -/
theorem epoch_next (base : Format) (t : ℕ) :
    epoch S start w base (t+1) = stage S start w base t S.rounds := rfl

/-- The named nested-port capacity equals the row-major exterior port count of the same schedule. -/
theorem stage_ports (t j : ℕ) : Parallel.nestedCapacity S.fanIn (portSlots S start t 0) j = portSlots S start t j := by
  rw [nested_ports]; simp [portSlots]

/-- Real seed cardinality on an attained epoch, before any histogram is read. -/
theorem stage_seeds {T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (i : Fin S.rounds) :
    Fintype.card (Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) i) = seedCount S start t i :=
  stageSeeds_offset S deep ht i

/-- Exact successor format in the physical schedule's child, cable, argument and seed order.
The inherited port count is the named replay's nested capacity, measured by `stage_ports`. -/
theorem stage_next (base : Format) (t : ℕ) (i : Fin S.rounds) :
    stage S start w base t (i.val+1) =
      innerRound S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn
        (fun j => (before S start t j).edges) (portSlots S start t 0) w i
        (stage S start w base t i.val) :=
  inner_next S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn
    (fun j => (before S start t j).edges) (portSlots S start t 0) w
    (installed S start w t (epoch S start w base t)) i

/-- Complete raw public output at a saved outer site/cable boundary. -/
noncomputable abbrev outerPins (base : Format) (t : ℕ) :=
  (epoch S start w base t).Output (EnrichedOuter.Boundary.Pins S start (boundaryShape S start) w t)
    (boundaryShape S start t).sites w w

/-- Complete named inner output, including the two measured per-site widths and all retained records. -/
noncomputable abbrev stagePins (base : Format) (t j : ℕ) :=
  (stage S start w base t j).Output
    (S.source.StatePins S.last (S.high (EnrichedOuter.offset S start t))
      (fun i => (before S start t i).sites) (fun i => (before S start t i).edges) w j)
    (before S start t j).sites w w

/-- Total state dimensions after adding the earlier record chronology to the returned route. -/
theorem outerPins_card (base : Format) (t : ℕ) :
    Fintype.card (outerPins S start w base t) =
      Fintype.card (EnrichedOuter.Boundary.Pins S start (boundaryShape S start) w t) +
      (boundaryShape S start t).sites*(2*w) +
      (Fintype.card (epoch S start w base t).Rows*(1+w)+Fintype.card (epoch S start w base t).Payload) :=
  Format.output_card ..

/-- The actual inputs and outputs of subdivision include all leaves of the inner combining tree. -/
theorem pre_card (base : Format) (t : ℕ) :
    Fintype.card (Fin (EnrichedOuter.fan S) × outerPins S start w base t) =
      S.fanIn^S.rounds * Fintype.card (outerPins S start w base t) ∧
    Fintype.card (Fin (EnrichedOuter.fan S) × stagePins S start w base t 0) =
      S.fanIn^S.rounds * Fintype.card (stagePins S start w base t 0) := by
  simp only [Fintype.card_prod,Fintype.card_fin,EnrichedOuter.fan,true_and]

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSelectedReturn.lean
section

/-! # Returning the complete frozen root tape through a physical epoch

The selected minimizing frame already returns the geometry and the two
site-width columns. Aliasing the full root tape adds no gates and forwards
its row flags, sparse site IDs, and immutable public field bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open VPVNP.VerifierNetwork

variable {k : ℕ} {X Y Z OldTape RootTape : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype OldTape] [Fintype RootTape] (post : Frame ((Fin k × X) ⊕ Y) Z)

/-- Apply the existing return on its geometric and width pins and forward the root's frozen tape. -/
noncomputable def forwardRoot :
    Frame ((Fin k × (X ⊕ OldTape)) ⊕ (Y ⊕ RootTape)) (Z ⊕ RootTape) :=
  let select := Sum.map (fun a : Fin k × X => (a.1,.inl a.2)) (Sum.inl : Y → Y ⊕ RootTape)
  (post.subst (Frame.initial select)).withInput.select (Sum.elim Sum.inr (fun t => .inl (.inr (.inr t))))

/-- The complete tape is forwarded by wiring from the already computed root state. -/
theorem forwardRoot_size : (forwardRoot (OldTape:=OldTape) (RootTape:=RootTape) post).size = post.size := by
  simp [forwardRoot]

variable (x : Fin k × (X ⊕ OldTape) → Bool) (y : Y ⊕ RootTape → Bool)

/-- The computed geometry and widths use the original return's input fields. -/
theorem forwardRoot_post (z : Z) : (forwardRoot post).eval (Sum.elim x y) (.inl z) =
    post.eval (Sum.elim (fun i => x (i.1,.inl i.2)) (y ∘ Sum.inl)) z := by
  have eqn : (Frame.initial (Sum.map (fun a : Fin k × X => (a.1,.inl a.2)) (Sum.inl : Y → Y ⊕ RootTape))).eval
      (Sum.elim x y) = Sum.elim (fun i => x (i.1,.inl i.2)) (y ∘ Sum.inl) := by
    funext a; cases a <;> simp
  simp [forwardRoot,eqn]

/-- Every owner, enable, and scalar pin is read from the attained root with the very same index. -/
theorem forwardRoot_tape (j : RootTape) : (forwardRoot post).eval (Sum.elim x y) (.inr j) = y (.inr j) := by
  simp [forwardRoot]

end Packing.Inherited.FrozenTape.ProgramSchemas

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Packing Inherited FrozenTape
open ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
local notation3 "outer" => ProgramSchemas.outerPins S start w base
local notation3 "stage" => ProgramSchemas.stagePins S start w base t
local notation3 "counts" => Count S start t (fun _ => w)

/-- The actual selected post-frame, preserving the cumulative root schema through the outer return. -/
noncomputable def tapePost : Frame ((Fin (fan S) × outer t) ⊕ stage S.rounds) (outer (t+1)) :=
  forwardRoot (C.atLevel t ht).widthPost

/-- The cost of the complete terminal return is just the existing minimizing geometry pass. -/
theorem tapePost_size : (tapePost C base t ht).size = (C.atLevel t ht).post.size :=
  (forwardRoot_size _).trans (C.atLevel t ht).widthPost_size

variable (pre : Frame (Fin (fan S) × ProgramSchemas.outerPins S start w base t)
      (Fin (fan S) × ProgramSchemas.stagePins S start w base t 0))
    (nodes : Steps S.fanIn S.rounds (ProgramSchemas.stagePins S start w base t) (Count S start t (fun _ => w)))

/-- The batched preparation on all real outer children and the complete inner tree run on the
same histogram. The return then keeps the root tape of this actual epoch. -/
noncomputable def tapeStep : Frame ((Fin (fan S) × outer t) ⊕ Slot S.fanIn counts S.rounds) (Result (outer (t+1))) :=
  wrappedEpoch (k := S.fanIn) (b := S.rounds) (X := Fin (fan S) × outer t) (V := outer (t+1))
    (W := ProgramSchemas.stagePins S start w base t) (G := counts) pre nodes (tapePost C base t ht)

/-- The actual gate lists of the three passes, with zero overhead for passing immutable records. -/
theorem tapeStep_size :
    (tapeStep C base t ht pre nodes).size = pre.size + (flatEpoch nodes).size + (C.atLevel t ht).post.size :=
  (wrappedEpoch_size (k := S.fanIn) (b := S.rounds) (X := Fin (fan S) × outer t) (V := outer (t+1))
    (W := ProgramSchemas.stagePins S start w base t) (G := counts) pre nodes (tapePost C base t ht)).trans (congrArg (_+·) (tapePost_size C base t ht))

variable (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (guess : Slot S.fanIn (Count S start t (fun _ => w)) S.rounds → Bool)

/-- Every public tape pin of the saved boundary is the same pin of the chosen inner root. -/
theorem tapeStep_read (i : FrozenTape.Pins (ProgramSchemas.epoch S start w base (t+1)).Rows
    (ProgramSchemas.epoch S start w base (t+1)).Payload w) :
    (tapeStep C base t ht pre nodes).eval (Sum.elim x guess) (.inl (.inr i)) =
      (flatEpoch nodes).eval (Sum.elim (pre.eval x) guess) (.inl (.inr i)) := by
  have read := congrFun (wrappedEpoch_state (k := S.fanIn) (b := S.rounds) (X := Fin (fan S) × outer t)
    (V := outer (t+1)) (W := ProgramSchemas.stagePins S start w base t) (G := counts)
    pre nodes (tapePost C base t ht) x guess) (.inr i)
  exact read.trans (forwardRoot_tape _ _ _ _)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenHistoryBudget.lean
section

/-! # The complete public tree including frozen records, widths and histogram words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open Inherited FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

local notation3 "word" => 60*logWidth r n
local notation3 "tiles" => CoverScale.sites (Cube D) start

/-- Per-rectangle charges of the actual additional frozen-tape and work/extent
gates. The fixed multiple of the original selected pass allows reading its
old-only population table, routing and saved geometry on this same node. -/
structure TapeCosts {σ : Type} [Fintype σ] (multiplier C exponent : ℕ)
    (R : Compiled bits deep budget cap word) (base : Format)
    (f : Frame σ (outerPins S start word base 0))
    (pre : ∀ t, t<T → Frame (Fin (fan S) × outerPins S start word base t)
      (Fin (fan S) × stagePins S start word base t 0))
    (nodes : ∀ t, t<T → Steps S.fanIn S.rounds (stagePins S start word base t) (Count S start t (fun _ => word))) : Prop where
  /-- The original grouped grid, its two width fields and its immutable birth records. -/
  leaf : f.size+1 ≤ rowWork C tiles (logWidth r n) exponent (bottom (D:=D) start)
  /-- Full batched subdivisions, owner translations and added relay rows. -/
  subdivision : ∀ t ht, (pre t ht).size ≤ multiplier*(R.machine t ht).pre.size+
    rowWork C tiles (logWidth r n) exponent (boundaryShape S start t)
  /-- Actual selected branch on the same pins, including all chronology, delivery and width updates. -/
  round : ∀ t ht i (hi : i<S.rounds), (nodes t ht i hi).size+(2*S.fanIn+4) ≤
    multiplier*((R.machine t ht).step i hi).size+
      rowWork C tiles (logWidth r n) exponent ((before S start t i).parallel S.fanIn)

private theorem work_mono {c c' u u' V L : ℕ} (shape : Shape)
    (hc : c≤c') (hu : u≤u') (hL : 1≤L) : rowWork c V L u shape ≤ rowWork c' V L u' shape :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (Nat.pow_le_pow_right hL hu)

private theorem add_work {k c f u v U V L : ℕ} (shape : Shape) (hu : u≤U) (hv : v≤U) (hL : 1≤L) :
    k*rowWork c V L u shape+rowWork f V L v shape ≤ rowWork (k*c+f) V L U shape := by
  have a := work_mono (V:=V) (L:=L) shape (le_refl c) hu hL
  have b := work_mono (V:=V) (L:=L) shape (le_refl f) hv hL
  exact (Nat.add_le_add (Nat.mul_le_mul_left k a) b).trans_eq (by unfold rowWork; ring)

variable (S) (A a B b J j multiplier fresh extra Q : ℕ)

set_option maxHeartbeats 1500000 in
/-- The complete augmented computation has the same guessed count pins as the
physical source. Each stage reads the public frozen chronology from its actual
predecessors. The seam forwards the root tape without another computation. -/
theorem eventually_tape_budget {p x : ℕ} (scales : EpochScales S p x) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let T := epochs scales.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let w := 60*logWidth r n
      ∀ (P : Type) [Fintype P] (bits : P → ℕ) (deep : S.floor+1+S.drop*T ≤ start)
        (budget : ℕ → ℕ) (cap : ℕ → ℕ → ℕ) (R : Compiled bits deep budget cap w),
        Machine.LocalSizes (r:=r) (n:=n) A a B b J j R.machine → ∀ (base : Format) {σ : Type} [Fintype σ]
        (f : Frame σ (outerPins S start w base 0))
        (pre : ∀ t, t<T → Frame (Fin (fan S) × outerPins S start w base t) (Fin (fan S) × stagePins S start w base t 0))
        (nodes : ∀ t, t<T → Steps S.fanIn S.rounds (stagePins S start w base t) (Count S start t (fun _ => w))),
        TapeCosts (r:=r) (n:=n) multiplier fresh extra R base f pre nodes →
        ((Q*(compile (fun t ht => R.tapeStep base t ht (pre t ht) (nodes t ht)) T le_rfl (repeatLeaf (fan S) f T)).size+
          Fintype.card (Slot (fan S) (Machine.Guess S start (fun _ _ => w)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  obtain ⟨H,h,bounds⟩ := boundary_costs (Cube D) 60 (Fintype.card (Cube D)) (interiors S) A a B b (fan S)
  let c := H+J+(multiplier*H+fresh)+(multiplier*J+fresh)
  let exp := max extra (max h j)
  obtain ⟨ω,hω,fold⟩ := eventually_schedule_history S scales c exp Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [fold,eventually_boundaries S scales,eventually_ge_atTop 1] with n sum available hn
  intro r hr room T start w P fp bits deep budget cap R original base σ _ f pre nodes measured
  let L := logWidth r n
  let V := CoverScale.sites (Cube D) start
  have hL : 1≤L := by
    change 1≤logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have hx : extra≤exp := le_max_left ..
  have hh : h≤exp := (le_max_left h j).trans (le_max_right ..)
  have hj : j≤exp := (le_max_right h j).trans (le_max_right ..)
  apply sum r hr room σ (outerPins S start w base) (stagePins S start w base) (fun t => Count S start t (fun _ => w))
    f nodes pre (fun t ht => R.tapePost base t ht)
  constructor
  · exact measured.leaf.trans (work_mono _ (by dsimp [c]; omega) hx hL)
  · intro t ht
    let shape := boundaryShape S start t
    have high : S.high (offset S start t) ≤ start+1 := by rw [(levels S deep ht).2.2]; dsimp [EnrichedOuter.depth]; omega
    have preRaw := (bounds (r:=r) (n:=n) (z:=start+1) shape hr hn ((available r hr).1 t ht.le) high le_rfl).1
    have preSize := (original.subdivision t ht).trans preRaw
    have total := (measured.subdivision t ht).trans (Nat.add_le_add_right (Nat.mul_le_mul_left multiplier preSize) _)
    exact total.trans ((add_work shape hh hx hL).trans (work_mono shape (by dsimp [c]; omega) le_rfl hL))
  · intro t ht
    let shape := boundaryShape S start (t+1)
    have low : offset S start t ≤ start+1 := by dsimp [offset,EnrichedOuter.depth]; omega
    have postRaw := (bounds (r:=r) (n:=n) (z:=start+1) shape hr hn ((available r hr).1 (t+1) ht) low le_rfl).2
    rw [R.tapePost_size]
    exact (original.terminal t ht).trans (postRaw.trans (work_mono shape (by dsimp [c]; omega) hh hL))
  · intro t ht i hi
    let shape := (before S start t i).parallel S.fanIn
    have old : ((R.machine t ht).step i hi).size ≤ rowWork J V L j shape :=
      (Nat.le_add_right _ _).trans (original.round t ht i hi)
    have sum' := (measured.round t ht i hi).trans (Nat.add_le_add_right (Nat.mul_le_mul_left multiplier old) _)
    exact ⟨sum'.trans ((add_work shape hj hx hL).trans (work_mono shape (by dsimp [c]; omega) le_rfl hL)),
      (original.counts t ht i hi).trans (work_mono shape (by dsimp [c]; omega) hj hL)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSelectedPre.lean
section

/-! # The actual width and frozen-record pre-frame of the selected outer machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing Inherited WorkWords FrozenTape EnrichedOuter
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
local notation3 "shape₀" => boundaryShape S start t
local notation3 "Fmt" => ProgramSchemas.epoch S start w base t
local notation3 "new" => before S start t 0
local notation3 "leafB" => ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)
local notation3 "old" => Boundary.Pins S start (boundaryShape S start) w t
local notation3 "A" => ProductSlots (Fintype.card (Cube D)) (depth S start t+1)
local notation3 (prettyPrint := false) "widths" => (C.atLevel t ht).widthPre
variable (ports : WorkWords.Ports (portSlots S start t 0)) (fit : (before S start t 0).sites ≤ 2^w)

/-- The old route's raw endpoint pins, shared by all child tapes. -/
def priorEndpoints (j : Inputs A (shape₀).sites (shape₀).edges w w) : old := .inr (.inr j)

/-- Compute all subdivided endpoint fields, inherited and fresh records, and work widths on
the same complete tuple of actual outer children. -/
noncomputable def tapePre :
    Frame (Fin (fan S) × ProgramSchemas.outerPins S start w base t)
      (Fin (fan S) × ProgramSchemas.stagePins S start w base t 0) :=
  PrepBatch.batch (s := shape₀) (extra := interiors S) (B := leafB) Fmt (priorEndpoints (S := S) (start := start) (w := w) t)
    ports fit ((widths) rfl ports fit)

/-- Explicit cost of the batch, charged to the original geometric subdivision once.
Each leaf contributes its width directory and its actual old-tape lookup and fresh record rows. -/
theorem tapePre_size : (tapePre C base t ht ports fit).size ≤ (C.atLevel t ht).pre.size +
    4 + fan S * Prep.charge (new).sites (new).edges (portSlots S start t 0) w +
    ∑ i : Fin (fan S), PrepBatch.leafCharge (B := leafB) (s := shape₀) (extra := interiors S) Fmt
      (priorEndpoints (S := S) (start := start) (w := w) t) ports fit i := by
  have batch := PrepBatch.batch_size (s := shape₀) (extra := interiors S) (B := leafB) Fmt
    (priorEndpoints (S := S) (start := start) (w := w) t) ports fit ((widths) rfl ports fit)
  have pre := (C.atLevel t ht).widthPre_size (hv := rfl) ports fit
  let charge := fan S * Prep.charge (new).sites (new).edges (portSlots S start t 0) w
  let leaves := ∑ i : Fin (fan S), PrepBatch.leafCharge (B := leafB) (s := shape₀) (extra := interiors S) Fmt
    (priorEndpoints (S := S) (start := start) (w := w) t) ports fit i
  have prep : ((widths) rfl ports fit).size ≤ (C.atLevel t ht).pre.size+1+charge := pre
  have combined : (tapePre C base t ht ports fit).size ≤ ((widths) rfl ports fit).size+3+leaves := batch
  change _ ≤ (C.atLevel t ht).pre.size+4+charge+leaves
  exact combined.trans ((Nat.add_le_add_right (Nat.add_le_add_right prep 3) leaves).trans (by omega))

variable (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

/-- Both augmented geometry columns come from the very same true width-bearing pre-frame. -/
theorem tapePre_width (i : Fin (fan S)) (j : WithWidths
    (S.source.StatePins S.last (S.high (offset S start t)) (fun z => (before S start t z).sites)
      (fun z => (before S start t z).edges) w 0) (new).sites w) :
    (tapePre C base t ht ports fit).eval x (i,.inl j) =
      ((widths) rfl ports fit).eval (fun z => x (z.1,.inl z.2)) (i,j) :=
  PrepBatch.batch_geo (s := shape₀) (extra := interiors S) (B := leafB) Fmt
    (priorEndpoints (S := S) (start := start) (w := w) t) ports fit ((widths) rfl ports fit) x i j

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSelectedPreRead.lean
section

/-! # Exact sparse program image on every selected physical epoch input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape EnrichedOuter ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

private theorem endpoints_at_names {D l d V E w : ℕ} {P K B : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) l) (p' : PlacedPack D P bits K (Cube D) d)
    (dir : Directory p V E) (dir' : Directory p' V E) (level : l = d) (hp : HEq p p') (hd : HEq dir dir')
    (y : WorkWords.SavedPins B V E w → Bool)
    (ready : PublicEndpoints.Represents p.pack.layout dir.sites dir.cables dir.dummy (fun z => y (.inr (.inr z))))
    (live : ∀ i, y (.inl i) = true ↔ i ∈ Set.range dir.cables) :
    PublicEndpoints.Represents p'.pack.layout dir'.sites dir'.cables dir'.dummy (fun z => y (.inr (.inr z))) ∧
      ∀ i, y (.inl i) = true ↔ i ∈ Set.range dir'.cables := by
  subst d
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hd
  exact ⟨ready,live⟩

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
    (ports : WorkWords.Ports (portSlots S start t 0)) (fit : (before S start t 0).sites ≤ 2^w)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

local notation3 "comp" => C.atLevel t ht
local notation3 (prettyPrint := false) "W" => (comp).widthPre rfl ports fit
local notation3 (prettyPrint := false) "input" => fun z : Fin (fan S) × Boundary.OuterWidthPins S start (boundaryShape S start) w t => x (z.1,.inl z.2)
local notation3 "shape₀" => boundaryShape S start t
local notation3 "Fmt" => ProgramSchemas.epoch S start w base t
local notation3 "outFmt" => ProgramSchemas.stage S start w base t 0
local notation3 "leafB" => ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)

/-- The checked subdividing gate output contains exactly the raw route's occupied hops
and its true new endpoint rows. This identifies the actual leaf with its public source
before the private-program transport at that same leaf. -/
theorem pre_names (geometry : ∀ i, (fun j => x (i,.inl (.inl j))) = (c i).val.words) (i : Fin (fan S)) :
    let p := (c i).val.pack
    let route := routes deep ht c i
    let names := (c i).val.rows.siteRoutes route S.radius
    let y := fun z => (W).eval input (i,.inl z)
    PublicEndpoints.Represents (route.subdivided S.radius).layout names.site names.edge
      (RouteRows.stripeDummy p route (c i).val.rows (c i).val.dummy) (fun z => y (.inr (.inr z))) ∧
      ∀ j, y (.inl j) = true ↔ j ∈ Set.range names.edge := by
  intro p route names y
  let a := (comp).input c
  let z := (a.flat i).val
  have childEq : (fun j : Fin (fan S) × Boundary.Pins S start (boundaryShape S start) w t =>
      x (j.1,.inl (.inl j.2))) = childWords c := funext fun j => congrFun (geometry j.1) j.2
  have same : y = z.words := by
    funext j
    have hj := (comp).widthPre_geo rfl ports fit (fun u v => x (u,.inl v)) i j
    exact hj.trans ((congrArg (fun f => (comp).pre.eval f (i,j)) childEq).trans (congrFun (a.initialWords i) j))
  let original := RouteRows.initialDirectory p route (c i).val.rows (c i).val.dummy S.radius_pos
  have loc := RouteRows.actual_initial S.radius_pos z.placed (a.initialSites i) p route
    (S.start_level (offset S start t)) (a.originalPack i) (a.originalRoutes i)
  have chk := endpoints_at_names z.placed (route.initialPlacedPack S.radius_pos) z.names original
    (S.start_level (offset S start t)) loc (a.names i) z.words
    (a.flat i).property.reads.geometry.names (a.flat i).property.reads.present
  rw [same]; exact chk

variable (port : Port (fan S) P t ↪ Fin (portSlots S start t 0))
    (seedNum : ∀ i : Fin S.rounds, ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
local notation3 (prettyPrint := false) "privateRows" => (comp).program.privateSiteRows port seedNum

/-- Every real named child at the first inner stage receives the complete executable
row sequence of its genuine installed program, with no geometry-specific tape input. -/
theorem tapePre_image (i : Fin (fan S))
    (geometry : ∀ j, (fun z => x (j,.inl (.inl z))) = (c j).val.words)
    (widths : ∀ v b, value (fun j => x (i,.inl (.inr ((c i).val.rows.site v,b,j)))) =
      if b then (old i v).program.size else (old i v).program.work)
    (previous : (Fmt).schema.Image (fun z => x (i,.inr z)) ((c i).val.rows.site.trans Fin.valEmbedding)
      (fun v => (old i v).program))
    (portOK : ports.Reads (c i).val.pack.layout (c i).val.rows.site port)
    (widthFit : ∀ j, ports.width j < 2^w) (one : 1 < 2^w)
    (oldFit : ∀ v, incoming (c i).val.pack.layout v < 2^w)
    (newFit : ∀ z, incoming ((routes deep ht c i).subdivided S.radius).layout z < 2^w)
    (room : ∀ v, (old i v).program.size + incoming ((routes deep ht c i).subdivided S.radius).layout (.inl v) < 2^w) :
    (outFmt).schema.Image (fun z => (tapePre C base t ht ports fit).eval x (i,.inr z))
      ((((comp).epoch.run c).flat i).val.names.sites.trans Fin.valEmbedding)
      (fun v => ((comp).epoch.installedPrivatePrograms privateRows c old i v).program) := by
  let row := (c i).val.rows
  let rt := routes deep ht c i
  let p := (c i).val.pack
  let next := row.siteRoutes rt S.radius
  let raw := priorEndpoints (S := S) (start := start) (w := w) t
  have original : PublicEndpoints.Represents p.layout row.site row.edge (c i).val.dummy
      (fun z => x (i,.inl (.inl (raw z)))) := by
    have read : (fun z => x (i,.inl (.inl (raw z)))) =
        (fun z => (c i).val.words (.inr (.inr z))) := funext fun z => congrFun (geometry i) (raw z)
    rw [read]
    exact (c i).property.ready.names
  obtain ⟨endpoints,alive⟩ := pre_names C base t ht ports fit c x geometry i
  have img := PrepBatch.batch_image (B := leafB) (extra := interiors S) (s := shape₀) Fmt raw ports fit W x i
    p.layout (rt.routes S.radius) row (Rows.route_interior_le rt S.radius) port (c i).val.dummy
    (RouteRows.stripeDummy p rt row (c i).val.dummy) (old i)
    original endpoints alive portOK widthFit (Subdivision.Gates.siteRoutes_length rt S.radius) widths previous oldFit newFit room one
  exact (comp).installedTape_image privateRows c old i rfl (outFmt).schema
    (fun z => (tapePre C base t ht ports fit).eval x (i,.inr z)) img

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNativePreRead.lean
section

/-! # The complete prepared history on the machine's original grouped port numbering

The outer port capacity is recursively flattened in the named run and written
as a power in the frozen schema. The resulting equality of capacities changes
the type of the public header while preserving its numerical coordinates and
the genuine private site programs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Inherited WorkWords FrozenTape EnrichedOuter ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)

variable (p : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start))
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (fit : (before S start t 0).sites ≤ 2^w)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

local notation3 "comp" => C.atLevel t ht
local notation3 "Fmt" => ProgramSchemas.epoch S start w base t
local notation3 "nextFmt" => ProgramSchemas.stage S start w base t 0

private theorem installed_port_cast {n n' : ℕ} (port : Port (fan S) P t ↪ Fin n) (hn : n=n') (i : Fin (fan S)) :
    (comp).epoch.installedPrivatePrograms ((comp).program.privateSiteRows (port.trans (finCongr hn).toEmbedding) (seeds t)) c old i =
      (comp).epoch.installedPrivatePrograms ((comp).program.privateSiteRows port (seeds t)) c old i := by
  subst n'
  have same : (port.trans (finCongr (rfl : n=n)).toEmbedding) = port := DFunLike.ext _ _ fun _ => rfl
  rw [same]

/-- The complete prepared tape, on exactly the `Compiled.privateSiteRows` consumed by the
native history replay. All address guards follow from the actual child capacity and word fit. -/
theorem tapePre_native_image (i : Fin (fan S))
    (read : ∀ j, Boundary.WidthReads (c j).val (old j) (fun z => x (j,.inl z)))
    (previous : (Fmt).schema.Image (fun z => x (i,.inr z)) ((c i).val.rows.site.trans Fin.valEmbedding)
      (fun v => (old i v).program))
    (portOK : (p.outer S start t).Reads (c i).val.pack.layout (c i).val.rows.site (privatePorts S leaf t))
    (portWidth : (PortTable.mk _ leaf p).Widths bits w)
    {B : ℕ} (childCap : ∀ j, SiteCap (c j).val.route (Subdivision.publicProgramData (old j)) true B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (one : 1 < 2^w) :
    (nextFmt).schema.Image (fun z => (tapePre C base t ht (prepHeader (S := S) t p) fit).eval x (i,.inr z))
      ((((comp).epoch.run c).flat i).val.names.sites.trans Fin.valEmbedding)
      (fun v => ((comp).epoch.installedPrivatePrograms (C.privateSiteRows leaf seeds t ht) c old i v).program) := by
  let eqn := input_port_count (S := S) (start := start) t
  let port := privatePorts S leaf t
  let header := prepHeader (S := S) t p
  have portRead := castHeader_reads (c i).val.pack.layout (c i).val.rows.site port eqn (p.outer S start t) portOK
  have width := p.outer_widths leaf S start portWidth t
  have headFit (j) : header.width j < 2^w := width.fit (Fin.cast eqn.symm j)
  have cells := (comp).prep_room (C.privateSiteRows leaf seeds t ht) c old childCap leafFit i
  have both (v b) : value (fun j => x (i,.inl (.inr ((c i).val.rows.site v,b,j)))) =
      if b then (old i v).program.size else (old i v).program.work := by
    simpa only [assignedColumn,Frame.initial_eval] using ((read i).covers b).live v
  have image := tapePre_image C base t ht header fit c old x (port.trans (finCongr eqn).toEmbedding) (seeds t)
    i (fun j => (read j).geometry) both previous portRead headFit one cells.1 cells.2.1 cells.2.2
  rw [installed_port_cast C t ht seeds c old port eqn i] at image
  exact image

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenPreparedLeaf.lean
section

/-! # Complete named read at every actually subdivided leaf

The public geometry and two width columns come from the selected width
preparation. The chronological tape is read at the very same installed
program. The named run uses the original port capacity throughout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Inherited WorkWords FrozenTape EnrichedOuter SourcePath.NamedRun VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : Format) (t : ℕ) (ht : t<T)
variable (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (B : ℕ)

local notation3 (prettyPrint := false) "A" => C.atLevel t ht
local notation3 (prettyPrint := false) "port" => privatePorts S leaf t
local notation3 (prettyPrint := false) "p" => header.outer S start t
local notation3 (prettyPrint := false) "rows" => C.privateSiteRows leaf seeds t ht
local notation3 (prettyPrint := false) "fit" => wr.initial t ht
local notation3 (prettyPrint := false) "pre" => C.tapePre base t ht (prepHeader t header) fit
local notation3 (prettyPrint := false) "oldY" => fun i j => x (i,Sum.inl j)
local notation3 (prettyPrint := false) "flat" => ((A).epoch.run c).flat
local notation3 (prettyPrint := false) "pr" => (A).epoch.installedPrivatePrograms rows c old

private theorem pre_header_cast {np nq : ℕ} (eqn : np=nq) (a : WorkWords.Ports np) :
    (A).widthPre rfl (castHeader eqn a) fit = (A).widthPre rfl a fit := by
  subst nq
  rfl

/-- At inner depth zero both width columns, all physical geometry and the
full frozen tape are evaluated at each real selected child. -/
theorem tapePre_leafRead
    (child : ∀ i, Boundary.WidthReads (c i).val (old i) (fun j => x (i,.inl j)))
    (previous : ∀ i, (ProgramSchemas.epoch S start w base t).schema.Image (fun z => x (i,.inr z))
      ((c i).val.rows.site.trans Fin.valEmbedding) (fun v => (old i v).program))
    (portOK : ∀ i, (p).Reads (c i).val.pack.layout (c i).val.rows.site port)
    (small : (PortTable.mk _ leaf header).Widths bits w)
    (childCap : ∀ i, SiteCap (c i).val.route (old i).bankFields true B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (one : 1 < 2^w) (i : Fin (fan S)) :
    NativeTape.Read p port (widthBudget S B) 0 (ProgramSchemas.stage S start w base t 0)
      (flat i) (pr i) (fun j => (pre).eval x (i,j)) := by
  let initial := (A).widthPre rfl p fit
  have same : (A).widthPre rfl (prepHeader t header) fit = initial :=
    pre_header_cast C t ht wr (input_port_count t) p
  have word : (fun j => (pre).eval x (i,.inl j)) = fun j => initial.eval (Function.uncurry oldY) (i,j) := by
    funext j
    exact (C.tapePre_width base t ht (prepHeader t header) fit x i j).trans
      (congrArg (fun f => Frame.eval f (Function.uncurry oldY) (i,j)) same)
  refine ⟨?_,C.tapePre_native_image base t ht header leaf seeds fit c old x i child (previous i) (portOK i)
    small childCap leafFit one⟩
  change WidthRead p port (widthBudget S B) 0 (flat i) (pr i) (fun j => (pre).eval x (i,.inl j))
  rw [word]
  refine ⟨(A).widthPre_assigned rfl p fit oldY c (fun j => (child j).geometry) i,?_,?_,?_⟩
  · exact fun b => (A).widthPre_covers rfl fit oldY rows c old p (fun j => (child j).geometry)
      (fun j => (child j).covers true) portOK (header.outer_widths leaf S start small t).fit
      ((A).widthPre_room rows c old childCap leafFit) i b
  · exact (A).widthPre_ports rows c p portOK i
  · have capacity := (A).epoch.installedPrivatePrograms_bank_within rows c old true B childCap i
    exact fun tile => (capacity tile).trans (by simp only [widthBudget,pow_zero,one_mul]; rfl)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNativeFrames.lean
section

/-! # Complete physical steps on the original public port coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter SourcePath.NamedRun
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w) (hm : 0 < m)
    (t : ℕ) (ht : t<T)
local notation3 (prettyPrint := false) "beginFmt" => installed S start w t (epoch S start w base t)
local notation3 (prettyPrint := false) "high" => S.high (offset S start t)
local notation3 (prettyPrint := false) "formatAt(" p "," j ")" => inner S.source S.last high S.fanIn (fun i => (before S start t i).edges) p w beginFmt j
local notation3 (prettyPrint := false) "stateAt(" p "," j ")" => (formatAt(p,j)).Output
  (S.source.StatePins S.last high (fun i => (before S start t i).sites) (fun i => (before S start t i).edges) w j)
    (before S start t j).sites w w
local notation3 (prettyPrint := false) "src" => (R.atLevel t ht).program
local notation3 (prettyPrint := false) "native" => NativeTape.steps src beginFmt (header.outer S start t) (privatePorts S leaf t)
  (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm

/-- All chronological record, width, geometry and guard gates of the selected inner
path, with its original flattened port and histogram coordinates. -/
noncomputable def stageSteps : Steps S.fanIn S.rounds (stagePins S start w base t) (Count S start t (fun _ => w)) :=
  resizeSteps (input_port_count (S:=S) (start:=start) t) (fun p j => stateAt(p,j)) (Count S start t (fun _ => w)) native

/-- The exact named kernel used at a physical stage of the actual augmented machine. -/
theorem stageSteps_size (i : Fin S.rounds) :
    (R.stageSteps base header leaf wr hm t ht i.val i.isLt).size =
      (NativeTape.node src i (stage S start w base t i.val) (header.outer S start t) (privatePorts S leaf t)
        (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm).size := by
  apply (resizeSteps_size (input_port_count (S:=S) (start:=start) t)
    (fun p j => stateAt(p,j)) (Count S start t (fun _ => w)) native i).trans
  apply (NativeTape.steps_size src beginFmt (header.outer S start t) (privatePorts S leaf t)
    (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm i).trans
  apply congrArg (fun f : Format => (NativeTape.node src i f (header.outer S start t) (privatePorts S leaf t)
      (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm).size)
  exact congrArg (fun p => formatAt(p,i.val)) (input_port_count (S:=S) (start:=start) t)

/-- The complete actual outer step, including subdivision, the named history tree
and the final flattened route. Each pass forwards the corresponding immutable records. -/
noncomputable def tapeSteps : Steps (fan S) T (outerPins S start w base) (Machine.Guess S start (fun _ _ => w)) :=
  fun t ht => R.tapeStep base t ht (R.tapePre base t ht (prepHeader t header) (wr.initial t ht))
    (R.stageSteps base header leaf wr hm t ht)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNativeInnerProjection.lean
section

/-! # Geometry and guard projection for the selected inner steps

The same histogram bits pass to the named node after forgetting the
immutable tape and width columns. This holds for arbitrary child tables and
arbitrary profile words, including profiles rejected by a child or parent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
local notation3 (prettyPrint := false) "guesses" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin)
  (src.asPath.depth last high) e.count (fun _ => w)

private theorem cast_geometry {F G : Format} (same : F = G) {X : Type} {v w : ℕ} (z : X) :
    cast (congrArg (fun S : Format => S.Output X v w w) same) (.inl (.inl z)) = .inl (.inl z) := by
  cases same
  rfl

private theorem scheduled_projection {k v v' w : ℕ} {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (prior next actual : Format) (same : next = actual) (pin : Y → B)
    (kernel : Frame ((Fin k × prior.Output A v w w) ⊕ Y) (actual.Output X v' w w ⊕ Unit))
    (node : Frame ((Fin k × A) ⊕ Y) (X ⊕ Unit))
    (hnode : ∀ (y : Fin k → prior.Output A v w w → Bool) (g : Y → Bool),
      (∀ z : X, kernel.eval (Sum.elim (fun z => y z.1 z.2) g) (.inl (.inl (.inl z))) =
        node.eval (Sum.elim (fun z => y z.1 (.inl (.inl z.2))) g) (.inl z)) ∧
      kernel.eval (Sum.elim (fun z => y z.1 z.2) g) (.inr ()) =
        node.eval (Sum.elim (fun z => y z.1 (.inl (.inl z.2))) g) (.inr ()))
    (x : (Fin k × prior.Output A v w w) ⊕ B → Bool) (result : X ⊕ Unit) :
    let back := cast (congrArg (fun F : Format => F.Output X v' w w) same)
    (scheduled kernel pin back).eval x (Sum.map (fun z => .inl (.inl z)) id result) =
    (scheduled node pin id).eval (x ∘ Sum.map (Prod.map id (fun z => .inl (.inl z))) id) result := by
  intro back
  let y := fun (a : Fin k) (z : prior.Output A v w w) => x (.inl (a,z))
  let g := fun z : B => x (.inr z)
  let child := fun z : Fin k × A => y z.1 (.inl (.inl z.2))
  have aug := scheduled_eval kernel pin back (fun z : Fin k × prior.Output A v w w => y z.1 z.2) g
  have orig := scheduled_eval node pin id child g
  have xsplit : Sum.elim (fun z : Fin k × prior.Output A v w w => y z.1 z.2) g = x := by funext z; cases z <;> rfl
  have plain : Sum.elim child g = x ∘ Sum.map (Prod.map id (fun z : A => .inl (.inl z))) id := by
    funext z; cases z <;> rfl
  rw [xsplit] at aug
  rw [plain] at orig
  rw [aug, orig]
  cases result with
  | inl z =>
    change kernel.eval _ (.inl (back (.inl (.inl z)))) = node.eval _ (.inl z)
    rw [show back (.inl (.inl z)) = .inl (.inl z) from cast_geometry same z]
    exact (hnode y (g ∘ pin)).1 z
  | inr z =>
    cases z
    exact (hnode y (g ∘ pin)).2

/-- Both geometry and the validity bit of a scheduled inner tape node agree
with the original named kernel for every assignment of its child and count pins. -/
theorem steps_project : StepsProject (fun _ z => .inl (.inl z))
    (steps r base header leaf rect edgeRect fits hm) (src.namedKernels last high V E w nodes) := by
  intro j hj x result
  let i : Fin b := ⟨j,hj⟩
  exact scheduled_projection (fmt j) (fmt (j+1)) _ (ProgramSchemas.inner_next src last high k E np w base i)
    (pinEquiv (I := Cube D) (B := fun t => (src.pattern t).bins.Bin)
      (depth := src.asPath.depth last high) (e := e) (fun _ => w) i)
    (node r i (fmt j) header leaf rect edgeRect fits hm) (nodes i)
    (fun y g => ⟨node_geometry r i (fmt j) header leaf rect edgeRect fits hm y g,
      node_guard r i (fmt j) header leaf rect edgeRect fits hm y g⟩) x result

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter SourcePath.NamedRun
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

private theorem resize_project {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) {V G : ℕ → Type}
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (V i)] [∀ i, Fintype (G i)]
    (pick : ∀ p i, V i → W p i) {f : Steps k b (W a) G} {plain : Steps k b V G}
    (project : StepsProject (pick a) f plain) :
    StepsProject (pick c) (resizeSteps h W G f) plain := by
  subst c
  exact project

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w) (hm : 0 < m)
    (t : ℕ) (ht : t<T)
local notation3 (prettyPrint := false) "high" => S.high (offset S start t)
local notation3 (prettyPrint := false) "beginFmt" => installed S start w t (epoch S start w base t)
local notation3 (prettyPrint := false) "geo" j => S.source.StatePins S.last high (fun i => (before S start t i).sites)
  (fun i => (before S start t i).edges) w j
local notation3 (prettyPrint := false) "fmt(" p "," j ")" => inner S.source S.last high S.fanIn (fun i => (before S start t i).edges) p w beginFmt j
local notation3 (prettyPrint := false) "state(" p "," j ")" => (fmt(p,j)).Output (geo j) (before S start t j).sites w w

/-- The inner tape stages of the selected machine preserve the original
geometric states and guard on every histogram assignment, through the actual
transport to the public port numbering. -/
theorem stageSteps_project :
    StepsProject (fun _ z => .inl (.inl z)) (R.stageSteps base header leaf wr hm t ht)
      (R.machine t ht).step := by
  exact resize_project (input_port_count (S := S) (start := start) t) (fun p j => state(p,j))
    (fun _ _ z => .inl (.inl z))
    (NativeTape.steps_project (R.atLevel t ht).program beginFmt (header.outer S start t) (privatePorts S leaf t)
      (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCompleteBoundary.lean
section

/-! # The actual crossing widths of every returned compiled boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

namespace EnrichedOuter.Boundary

variable {t : ℕ} {shape : ℕ → Shape} {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T}
    {budget V E cap : ℕ → ℕ} {w : ℕ} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (C : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)

/-- The node's input subdivision, each installed motion, and the selected terminal rounding
turn complete incoming routes into an exact outgoing charge mask on this particular histogram. -/
theorem Compilation.exactCrossings (hc : ∀ i, (c i).val.route.CoversCrossings)
    (q : (C.epoch.choice c).Index) : ((C.epoch.choice c).term q).val.route.ExactCrossings := by
  let run := C.epoch.run c
  have leaf (i : Fin (fan S)) : (run.flat i).val.placed.CoversCrossings := by
    let initial := run.initialSites i
    have pre : (routes deep ht c i).CoversCrossings :=
      SiteRoutes.CoversCrossings.reindex _ (hc i) _
    have charge : initial.routes.CoversCrossings :=
      SiteRoutes.CoversCrossings.of_heq (p := (c i).val.pack) (p' := initial.pack) (routes deep ht c i)
        initial.routes (S.start_level _) (run.originalPack i) (run.originalRoutes i) pre
    rw [show (run.flat i).val.placed = initial.routes.initialPlacedPack S.radius_pos from initial.realizes]
    exact initial.routes.initialPlaced_coversCrossings S.radius_pos charge
  have terminal := C.program.terminal_coversCrossings run.flat leaf q
  have mask : (run.output.out q).routes.flatten.ExactCrossings :=
    fun a => run.active_iff_crossing q terminal a
  let s := (run.output.out q).routes.flatten
  have transport {a z : ℕ} {p : Pack D (Port (fan S) P (t+1)) (width bits (fan S) (t+1)) K}
      (eqn : a = z) (r : SiteRoutes p (Cube D) a S.budget) (mask : r.ExactCrossings) :
      (reindexRoutes eqn r).ExactCrossings := by subst z; exact mask
  exact transport (levels S deep ht).2.1 s mask

end EnrichedOuter.Boundary

namespace SelectedSchedule

open EnrichedOuter

variable {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w : ℕ}
    (C : Compiled bits deep budget cap w)
    (bottom : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0)

/-- Every attained boundary of the selected named processor marks exactly its genuine
crossing cables when the original seed uses its physical nonlocal mask. -/
theorem Compiled.history_exactCrossings (seed : bottom.val.route.ExactCrossings) (j : ℕ)
    (q : (packHistory bottom C.machine.epoch j).Index) :
    ((packHistory bottom C.machine.epoch j).term q).val.route.ExactCrossings := by
  refine history_induction bottom C.machine.epoch (fun _ z => z.val.route.ExactCrossings) seed ?_ j q
  intro t c hc
  by_cases ht : t<T
  · rw [show C.machine.epoch t c = (C.atLevel t ht).epoch.choice c from dite_eq_left ht]
    exact (C.atLevel t ht).exactCrossings c (fun i a => (hc i a).2)
  · let empty : ProfileSum (Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
        (shape := boundaryShape S start) (w := w) budget) (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show C.machine.epoch t c = empty from dite_eq_right ht]
    exact fun a => Empty.elim a

/-- The measured nonlocal width in the decay theorem counts every crossing of the actual
flattened terminal layout, exactly once per cable and with its full stored width. -/
theorem Compiled.history_intercellWidth (seed : bottom.val.route.ExactCrossings) (j : ℕ)
    (q : (packHistory bottom C.machine.epoch j).Index) :
    let z := ((packHistory bottom C.machine.epoch j).term q).val
    (Diagonal.ExternalSew.intercellWidth (flattenPack j z.pack).layout
      (fun v => reduceMove (depth S start j) (z.route.origin v)) : ℝ) = z.route.nonlocalWidth :=
  ((packHistory bottom C.machine.epoch j).term q).val.route.intercellWidth_eq (C.history_exactCrossings bottom seed j q)

end SelectedSchedule
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end
