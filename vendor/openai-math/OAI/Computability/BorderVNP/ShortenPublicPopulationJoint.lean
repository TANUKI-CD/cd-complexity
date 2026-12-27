-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedSewnFragmentPairSize
import OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
import OAI.Computability.BorderVNP.CellPacketEncodeRecord
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.CellPacketDispatch
import OAI.Computability.BorderVNP.CubeISALengthScan
import OAI.Computability.BorderVNP.PackedDirectoryLoop
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection

-- OAI/Computability/BorderVNP/PackedBankSiteFactorCheck.lean
section

/-! # Exact field factors checked by the emitted profile-site records

On the arbitrary three-block assignment in each owning cell, the actual
origin and terminal tapes accept exactly when their sewn field factor is one
and the allocated site words are the unique padded physical staging words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell BankPacket BankCircuit BankJoint CellSparse
open scoped Classical

private theorem finite_stages {D ns : ℕ} {C R P : Type} [Fintype R] [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → C) (aux : N.Site → ℕ) (W : CellBanks N cell aux)
    (siteID : N.Site ↪ Fin ns) (v : N.Site) (L : BankLayout R) (data : L.Data)
    (hcap : aux v = Fintype.card R * L.stride) :
    let c := cell v
    Stages L (fun t => W.read v (CellAddresses.siteBase N cell c siteID aux ⟨v,rfl⟩+t)) data ↔
      ∀ i : Fin (aux v), CellAddresses.siteWords N cell c siteID aux (W.staged c) ⟨v,rfl⟩ i =
        paddedBank L data i.val := by
  intro c
  have read (i : Fin (aux v)) := CellAddresses.site_at N cell c aux siteID (W.guessed c) (W.staged c)
    (W.supplied c) ⟨v,rfl⟩ i
  constructor
  · intro h i
    exact (read i).symm.trans (h (Fin.cast hcap i))
  · intro h i
    exact (read (Fin.cast hcap.symm i)).trans (h (Fin.cast hcap.symm i))

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S)
variable {C : Type} (cell : (G e p bin perm positive first q).Site → C)
variable (aux : (G e p bin perm positive first q).Site → ℕ)
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (boxID : TemplateSite e → ℕ)
variable (W : CellBanks (G e p bin perm positive first q) cell aux) (boxes : List (List Factor))
variable (ext : Ports bits)

local notation3 "G₀" => G e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "raw₀" => physicalRaw e p bin perm positive first q a cell aux siteID edgeID portID boxID
local notation3 "v₀" => seedSite e p bin perm positive first q a
local notation3 "pack₀" => output e p bin perm positive first q
local notation3 "y₀" => W.wires edgeID portID

/-- The exact sparse origin check, its unique finite staging vector, and the
actual field factor of the same sewn site. -/
theorem physical_origin_iff
    (hcap : aux (v₀ (.inl ())) = Fintype.card (Fin D × Bool) * (originLayout (Fin D × Bool) j₀ e.count).stride) :
    let v := v₀ (.inl ())
    let y := y₀ v
    let data := fun u i k => finTwoEquiv (selectors e p bin perm positive first q a y u i k)
    (∀ r ∈ emitted e first raw₀ (.inl ()),r.Valid boxes (W.read v)) ↔
      (∀ i : Fin (aux v), CellAddresses.siteWords G₀ cell (cell v) siteID aux (W.staged (cell v)) ⟨v,rfl⟩ i =
        paddedBank (originLayout (Fin D × Bool) j₀ e.count) data i.val) ∧ (G₀).read (pack₀).table y ext v = 1 := by
  intro v y data
  have ht := emitted_origin_accept e raw₀ first j₀ (q a).val (fun _ => rfl) boxes (W.read v)
  dsimp only at ht
  have hs := funext (origin_spoke e p bin perm positive first q a cell aux siteID edgeID portID boxID W)
  let L := originLayout (Fin D × Bool) j₀ e.count
  let actual : L.Data := fun u i k => W.read v ((physicalPort m (originWords e raw₀) (.inl u)).atBit i k)
  have hd : actual = data := by
    funext u i k
    exact (finTwoEquiv.apply_symm_apply _).symm.trans
      (congrArg finTwoEquiv (congrFun (congrFun (congrFun hs u) i) k))
  rw [ht,hs]
  apply and_congr
  · change Stages L _ actual ↔ _
    rw [hd]
    exact finite_stages G₀ cell aux W siteID v L data hcap
  · change _ ↔ (G₀).read (pack₀).table y ext (.inr ⟨a,.inl ()⟩) = 1
    rw [origin_factor e p bin perm positive first q a y ext]
    simp
    rfl

variable (binName : S → ℕ) (siteName : p.layout.Site → ℕ)

/-- The emitted terminal tape and its actual incident hook equalities evaluate
the sewn field factor on its canonical cable bits, with exactly one possible
auxiliary word at every bit of the site's slab. -/
theorem physical_terminal_iff (t : Fin D × Bool)
    (hcap : aux (v₀ (.inr (.inl t))) = Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) *
      (terminalLayout j₀ m (q a).val).stride) :
    let v := v₀ (.inr (.inl t))
    let y := y₀ v
    let gathered := (bundle p.layout bin perm m positive a).gather (cuts e p bin perm positive first q a y) t
    let data := terminalData (q a).val (selectors e p bin perm positive first q a y t)
      (feederBlocks e p bin perm positive first q a y t) gathered
    ((∀ r ∈ emitted e first raw₀ (.inr (.inl t)),r.Valid boxes (W.read v)) ∧
      ∀ d z src, let r := endpointRecord p.layout bin perm m binName siteName positive a d z src
        (d,r.side) = t → (terminalHook e p bin perm positive first q a cell aux siteID edgeID portID binName d z src).Valid
          boxes (W.read v)) ↔
      (∀ i : Fin (aux v), CellAddresses.siteWords G₀ cell (cell v) siteID aux (W.staged (cell v)) ⟨v,rfl⟩ i =
        paddedBank (terminalLayout j₀ m (q a).val) data i.val) ∧ (G₀).read (pack₀).table y ext v = 1 := by
  intro v y gathered data
  have hhooks := terminal_hook_reads e p bin perm positive first q a cell aux siteID edgeID portID boxID W binName siteName t boxes
  dsimp only at hhooks
  rw [hhooks]
  let x := terminalWords e raw₀ t
  have hx : localHeader x = headerWord m (fun i => i.elim j₀ (q a).val) := rfl
  have ht := terminal_accept_iff m j₀ (q a).val x hx boxes (W.read v)
    (profileCounts_total e _ q a) gathered
  dsimp only at ht
  have hs := terminal_spoke e p bin perm positive first q a cell aux siteID edgeID portID boxID W t
  have hf := terminal_feeders e p bin perm positive first q a cell aux siteID edgeID portID boxID W t
  dsimp only at hs hf
  apply ht.trans
  dsimp only [x]
  rw [hs,hf]
  apply and_congr
  · exact finite_stages G₀ cell aux W siteID v _ data hcap
  · change _ ↔ (G₀).read (pack₀).table y ext (.inr ⟨a,.inr (.inl t)⟩) = 1
    rw [terminal_factor e p bin perm positive first q a y ext t]
    simp
    rfl

end Packing.BankSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryAllWordProjection.lean
section

/-! # Projections of compiled history frames on all input and guess words

The retained state and the subtree validity bit agree even when a local
profile or an earlier child's profile fails its guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
open private leafFrames from OAI.Computability.BorderVNP.PackedHistoryRetainedFrame

variable {k b : ℕ} {W V G : ℕ → Type}
    [∀ j, Fintype (W j)] [∀ j, Fintype (V j)] [∀ j, Fintype (G j)]

/-- Every local state projection commutes with the retained word and the validity
wire on arbitrary child states and arbitrary local profile guesses. -/
def StepsProject (pick : ∀ j, V j → W j) (aug : Steps k b W G) (plain : Steps k b V G) : Prop :=
  ∀ j hj (x : LocalPins k (W j) (G j) → Bool) (r : Result (V (j+1))),
    (aug j hj).eval x (Sum.map (pick (j+1)) id r) =
      (plain j hj).eval (x ∘ Sum.map (Prod.map id (pick j)) id) r

/-- Correspondence of two arrays of leaf frames in the original row-major tree. -/
def LeavesProject {U Z : Type*} (rel : U → Z → Prop) : (n : ℕ) → Leaves k U n → Leaves k Z n → Prop
  | 0, u, z => rel u z
  | n+1, u, z => ∀ i, LeavesProject rel n (u i) (z i)

variable {σ τ : Type*} [Fintype σ] [Fintype τ]
    {pick : ∀ j, V j → W j} {aug : Steps k b W G} {plain : Steps k b V G}

/-- The retained output and the physical validity bit of the entire tree
are preserved on every choice string, including malformed ones. The two
initial frames can read different input domains. -/
theorem StepsProject.tree (project : StepsProject pick aug plain) (n : ℕ) (hn : n ≤ b)
    (fs : Leaves k (Frame σ (W 0)) n) (gs : Leaves k (Frame τ (V 0)) n)
    (x : σ → Bool) (y : τ → Bool)
    (leaves : LeavesProject (fun (f : Frame σ (W 0)) (h : Frame τ (V 0)) => f.eval x ∘ pick 0 = h.eval y) n fs gs)
    (g : Slot k G n → Bool) :
    output aug n hn fs x g ∘ pick n = output plain n hn gs y g ∧
      flag aug n hn fs x g = flag plain n hn gs y g := by
  induction n with
  | zero =>
    have initial : (fs : Frame σ (W 0)).eval x ∘ pick 0 = (gs : Frame τ (V 0)).eval y := leaves
    exact ⟨(congrArg (fun f => f ∘ pick 0) (output_zero aug fs x g)).trans
      (initial.trans (output_zero plain gs y g).symm), (flag_zero aug fs x g).trans (flag_zero plain gs y g).symm⟩
  | succ n ih =>
    have children (i : Fin k) := ih (by omega) (fs i) (gs i) (leaves i) (childGuess g i)
    have inputs : localInput aug n hn fs x g ∘ Sum.map (Prod.map id (pick n)) id =
        localInput plain n hn gs y g := by
      funext z
      cases z with
      | inl z => exact congrFun (children z.1).1 z.2
      | inr z => rfl
    have node (r : Result (V (n+1))) :
        (aug n hn).eval (localInput aug n hn fs x g) (Sum.map (pick (n+1)) id r) =
        (plain n hn).eval (localInput plain n hn gs y g) r :=
      (project n hn _ r).trans (congrArg (fun x => (plain n hn).eval x r) inputs)
    constructor
    · funext z
      change output aug (n+1) hn fs x g (pick (n+1) z) = output plain (n+1) hn gs y g z
      rw [output_succ, output_succ]
      exact node (.inl z)
    · apply Bool.eq_iff_iff.mpr
      rw [flag_succ, flag_succ]
      exact and_congr (forall_congr' fun i => iff_of_eq (congrArg (· = true) (children i).2))
        (iff_of_eq (congrArg (· = true) (node (.inr ()))))

/-- In the outer normalized history the same seed initializer is repeated at
every leaf. Its single pointwise input relation suffices on all profiles. -/
theorem StepsProject.repeatLeaf (project : StepsProject pick aug plain) (n : ℕ) (hn : n ≤ b)
    (f : Frame σ (W 0)) (h : Frame τ (V 0)) (x : σ → Bool) (y : τ → Bool)
    (leaf : f.eval x ∘ pick 0 = h.eval y) (g : Slot k G n → Bool) :
    output aug n hn (repeatLeaf k f n) x g ∘ pick n = output plain n hn (repeatLeaf k h n) y g ∧
      flag aug n hn (repeatLeaf k f n) x g = flag plain n hn (repeatLeaf k h n) y g := by
  apply project.tree
  clear g hn
  induction n with
  | zero => exact leaf
  | succ n ih => exact fun _ => ih

/-- Projecting a flattened epoch preserves every compiled state bit and the
flag for every original input, without a precondition on the guess word. -/
theorem StepsProject.flatEpoch (project : StepsProject pick aug plain)
    (x : LocalPins (k^b) (W 0) (Slot k G b) → Bool) (r : Result (V b)) :
    (flatEpoch aug).eval x (Sum.map (pick b) id r) =
      (flatEpoch plain).eval (x ∘ Sum.map (Prod.map id (pick 0)) id) r := by
  let xa : Fin (k^b) × W 0 → Bool := fun j => x (.inl j)
  let xp : Fin (k^b) × V 0 → Bool := fun j => xa (j.1, pick 0 j.2)
  let g : Slot k G b → Bool := fun j => x (.inr j)
  have mapped {U Z : Type} (rel : U → Z → Prop) (t : ℕ)
      (u : Fin (k^t) → U) (z : Fin (k^t) → Z) (all : ∀ i, rel (u i) (z i)) :
      LeavesProject rel t (leavesEquiv k U t u) (leavesEquiv k Z t z) := by
    induction t with
    | zero => exact all 0
    | succ t ih => exact fun i => ih (fun j => u (copyIndex k t (i,j))) (fun j => z (copyIndex k t (i,j))) (fun _ => all _)
  have leaves : LeavesProject (fun (f : Frame (Fin (k^b) × W 0) (W 0)) (h : Frame (Fin (k^b) × V 0) (V 0)) =>
      f.eval xa ∘ pick 0 = h.eval xp) b (leafFrames k b (W 0)) (leafFrames k b (V 0)) := by
    unfold leafFrames
    apply mapped
    intro i
    funext z
    exact (Frame.initial_eval _ xa (pick 0 z)).trans (Frame.initial_eval (fun v : V 0 => (i,v)) xp z).symm
  have all := project.tree b le_rfl _ _ xa xp leaves g
  have left : Sum.elim xa g = x := by funext z; cases z <;> rfl
  have right : Sum.elim xp g = x ∘ Sum.map (Prod.map id (pick 0)) id := by funext z; cases z <;> rfl
  cases r with
  | inl v =>
    have hv := congrFun all.1 v
    simpa only [Function.comp_apply, output, left, right, PackedHistoryCircuit.flatEpoch, Sum.map_inl] using hv
  | inr v =>
    cases v
    simpa only [flag, left, right, PackedHistoryCircuit.flatEpoch, Sum.map_inr, id_eq] using all.2

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryWrappedProjection.lean
section

/-! # Passing an all-word projection through a full prepared and returned epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork

variable {k b : ℕ} {V W G : ℕ → Type} [∀ j,Fintype (V j)] [∀ j,Fintype (W j)] [∀ j,Fintype (G j)]
variable {pick : ∀ j, V j → W j} {aug : Steps k b W G} {plain : Steps k b V G}
variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]

/-- The physical input preparation and final placement may use all child arrays.
When their geometric fields commute on arbitrary valuations and the true inner
kernels do as well, the whole epoch projects on every word and every flag. -/
theorem StepsProject.wrappedEpoch (project : StepsProject pick aug plain) (before : Y → X) (after : U → Z)
    (a : Frame X (Fin (k^b) × W 0)) (v : Frame Y (Fin (k^b) × V 0))
    (endA : Frame (X ⊕ W b) Z) (endV : Frame (Y ⊕ V b) U)
    (prep : ∀ x i j, a.eval x (i,pick 0 j) = v.eval (x ∘ before) (i,j))
    (post : ∀ x y j,endA.eval (Sum.elim x y) (after j) = endV.eval (Sum.elim (x ∘ before) (y ∘ pick b)) j)
    (xg : X ⊕ Slot k G b → Bool) (result : Result U) :
    (PackedHistoryCircuit.wrappedEpoch a aug endA).eval xg (Sum.map after id result) =
      (PackedHistoryCircuit.wrappedEpoch v plain endV).eval (xg ∘ Sum.map before id) result := by
  let x := xg ∘ Sum.inl
  let g := xg ∘ Sum.inr
  have left : xg = Sum.elim x g := by funext z; cases z <;> rfl
  have right : xg ∘ Sum.map before id = Sum.elim (x ∘ before) g := by funext z; cases z <;> rfl
  have mid : Sum.elim (a.eval x) g ∘ Sum.map (Prod.map id (pick 0)) id = Sum.elim (v.eval (x ∘ before)) g := by
    funext z; cases z with
    | inl z => exact prep x z.1 z.2
    | inr z => rfl
  have inside (r : Result (V b)) := (project.flatEpoch (Sum.elim (a.eval x) g) r).trans
    (congrArg (fun y => (PackedHistoryCircuit.flatEpoch plain).eval y r) mid)
  rw [right,left]
  cases result with
  | inr z =>
    cases z
    exact (wrappedEpoch_flag a aug endA x g).trans ((inside (.inr ())).trans (wrappedEpoch_flag v plain endV _ g).symm)
  | inl z =>
    let wa := fun j => (PackedHistoryCircuit.flatEpoch aug).eval (Sum.elim (a.eval x) g) (.inl j)
    let wv := fun j => (PackedHistoryCircuit.flatEpoch plain).eval (Sum.elim (v.eval (x ∘ before)) g) (.inl j)
    have root : wa ∘ pick b = wv := funext fun j => inside (.inl j)
    have terminal := post x wa z
    rw [root] at terminal
    exact (congrFun (wrappedEpoch_state a aug endA x g) (after z)).trans
      (terminal.trans (congrFun (wrappedEpoch_state v plain endV _ g) z).symm)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketSupplementalNative.lean
section

/-! # Inserting records whose count is decoded from the private site sidecars -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement

open VPVNP.BurstRAM DiagonalResidueRAM Packing.Directory.ISA

/-- Public pointers for the post-sidecar cell prepass. The original geometry tail
and two sidecar-produced counters are fetched from team RAM. -/
structure Layout where
  /-- First of the four reserved tail descriptors. -/
  tail : ℕ
  /-- First natural word of the sidecar-derived supplemental record stream. -/
  supplement : ℕ
  /-- Consecutive record-count and word-count cells written by the sidecar reader. -/
  counters : ℕ
  /-- Scratch cell containing the merged public and private row count. -/
  merged : ℕ
  /-- Number of words of the public report section, including its count. -/
  reportWords : ℕ

/-- Concrete runtime record and word counts. These are measurements of stored
arrays, rather than public advice about the original site tables. -/
structure Data where
  /-- Geometry address of the count before its row and report arrays. -/
  geomBase : ℕ
  /-- Number of public geometry records. -/
  geomCount : ℕ
  /-- Public record words following the count, excluding report words. -/
  geomWords : ℕ
  /-- Actual private supplemental record count. -/
  suppCount : ℕ
  /-- Actual private supplemental natural word count. -/
  suppWords : ℕ

/-- The prepass reads six concrete scalar words in the two producer arrays. -/
structure Input (l : Layout) (d : Data) {w : ℕ} (s : Bank w) (m : Memory w) : Prop where
  tail : readings s 2 = l.tail
  source : readings s 3 = l.supplement
  counters : readings s 4 = l.counters
  merged : readings s 5 = l.merged
  report : readings s 6 = l.reportWords
  base : readings m (l.tail+1) = d.geomBase
  tailLen : readings m (l.tail+2) = 1+d.geomWords+l.reportWords
  geomCount : readings m d.geomBase = d.geomCount
  suppCount : readings m l.counters = d.suppCount
  suppWords : readings m (l.counters+1) = d.suppWords

/-- Four actual natural-word source triples replacing the reserved static tail. -/
def descriptors (l : Layout) (d : Data) : List ℕ :=
  [0,l.merged,1,0,d.geomBase+1,d.geomWords,0,l.supplement,d.suppWords,
    0,d.geomBase+1+d.geomWords,l.reportWords]

/-- Compute the row-count sum, the start of the public reports and both stream
lengths. All sidecar-dependent words come from the physical counter bank. -/
def prepare : Code := .block [.constant 0 0,.constant 1 1,
  .binary .add 7 2 1,.load 8 7,.binary .add 7 7 1,.load 9 7,
  .load 10 8,.load 11 4,.binary .add 7 4 1,.load 12 7,
  .binary .add 13 10 11,.binary .add 14 8 1,.binary .sub 15 9 1,
  .binary .sub 15 15 6,.binary .add 16 14 15,.store 5 13,.copy 20 2]

/-- Register sequence for the four triples written by the fixed descriptor emitter. -/
def fields : List Reg := [0,5,1,0,14,15,0,3,12,0,16,6]

/-- Fixed public machine instructions for changing the record count and the
four source intervals. No public instruction varies with the private site data. -/
def code : Code := .seq prepare (pushWords fields)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Actual memory effect of the record-count prepass. -/
def image (l : Layout) (d : Data) (m : Memory w) : Memory w :=
  putWords (Function.update m l.merged (word w (d.geomCount+d.suppCount))) l.tail
    ((descriptors l d).map (word w))

set_option maxRecDepth 3000 in
/-- Execute the native count merge and four descriptor writes. It reads only the
two counters and the existing geometry-tail header, so its cost is constant even
when the supplemental stream contains many sparse records. -/
theorem run (l : Layout) (d : Data) (s : Bank w) (m : Memory w) (input : Input l d s m)
    (tailFit : l.tail+12 < 2^w) (counterFit : l.counters+1 < 2^w)
    (baseFit : d.geomBase+1+d.geomWords < 2^w) (countFit : d.geomCount+d.suppCount < 2^w) :
    BoundedRun pub mac code s m 42 (fun z => z.mem = readings (image l d m)) := by
  have nonzero : w ≠ 0 := by rintro rfl; simp at tailFit
  have oneFit : 1 < 2^w := by omega
  have one : (Fin.ofNat (2^w) 1).val = 1 := Nat.mod_eq_of_lt oneFit
  have safe : prepare.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [prepare,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOpFits,addressOp,NatState.ofWords,input.tail,input.counters,input.report,
      input.base,input.tailLen,input.geomCount,input.suppCount]
    omega
  obtain ⟨es,t,mt,first,cost,he⟩ := prepare.runFixed pub mac s m safe
  have reg := congrArg NatState.reg he
  have memory := congrArg NatState.mem he
  have computed (j : Reg) := congrFun reg j
  have cur : readings t 20 = l.tail := by
    simpa (config := {decide := true}) [prepare,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,input.tail] using computed 20
  have unit : readings t 1 = 1 := by
    simpa (config := {decide := true}) [prepare,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,one] using computed 1
  have vs : fields.map (readings t) = descriptors l d := by
    have equal := congrArg (fun f => fields.map f) reg
    simpa (config := {decide := true}) [fields,descriptors,prepare,Code.block,Code.fixedEval,Code.evalNat,
      NatState.ofWords,addressOp,one,input.tail,input.source,input.merged,input.counters,input.report,
      input.base,input.tailLen,input.geomCount,input.suppCount,input.suppWords,Nat.add_assoc,Nat.add_comm 1] using equal
  have exactMem : mt = Function.update m l.merged (word w (d.geomCount+d.suppCount)) := by
    funext j
    have atJ := congrFun memory j
    apply Fin.ext
    by_cases eq : j=l.merged
    · subst j
      rw [Function.update_self,word_val _ _ countFit]
      change readings mt l.merged = _
      simpa (config := {decide := true}) [prepare,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,
        addressOp,one,input.tail,input.merged,input.counters,input.base,input.geomCount,input.suppCount] using atJ
    · rw [Function.update_of_ne eq]
      change readings mt j = readings m j
      simpa (config := {decide := true}) [prepare,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,
        input.merged,Function.update_of_ne eq] using atJ
  have physical : fields.map t = (descriptors l d).map (word w) := by
    rw [←vs,List.map_map]
    exact List.map_congr_left fun i _ => Fin.ext (Nat.mod_eq_of_lt (t i).isLt).symm
  obtain ⟨fs,write,budget⟩ := pushWords_runs pub mac fields t mt l.tail
    (Fin.ext (cur.trans (word_val _ _ (by omega)).symm)) (Fin.ext (unit.trans one.symm))
    (by simpa [fields] using tailFit) (by decide)
  refine ⟨_,_,_,first.seq write,?_,?_⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..,budget]
    have steps : prepare.slots = 17 := by decide
    rw [steps] at cost
    change traceCost es+(2*12+1) ≤ 42
    omega
  · change readings (putWords mt l.tail (fields.map t)) = readings (image l d m)
    rw [physical,exactMem]; rfl

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExterior.lean
section

/-! # Sparse external inputs for a private call on the dense sewn cell layout

A fragment names its logical position, physical RAM source and the contiguous
bits received there. The private decoder inserts zeros between fragments. The
report tail follows the supplied bank and is transported verbatim, so its last
count words remain available to the independent finite-field scalar read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open RationalHitting.StackLanguage VPVNP.BurstRAM

/-- A true interval of a cell's supplied bank. The native descriptor is exactly
the triple consisting of the relative logical start, physical source and width. -/
structure Span where
  /-- Relative index of the first logical bit. -/
  start : ℕ
  /-- Absolute RAM address at which the received interval begins. -/
  source : ℕ
  /-- The contiguous bit values at the source address. -/
  bits : List Bool
  deriving DecidableEq

/-- Exclusive dense logical endpoint. -/
def Span.stop (s : Span) := s.start+s.bits.length

/-- Three physical scalar words in the chronological source table. -/
def Span.words (s : Span) := [s.start,s.source,s.bits.length]

/-- The dense bank and its physical source agree on every listed bit. -/
def Span.Reads {w : ℕ} (s : Span) (m : Memory w) := CompactWrite.Source m s.source s.bits

/-- All intervals are ordered and disjoint and lie within the logical extent. -/
def Ordered (width : ℕ) : ℕ → List Span → Prop
  | pos,[] => pos ≤ width
  | pos,s::ss => pos ≤ s.start ∧ Ordered width s.stop ss

/-- The compact field uses one marker and two prefix-free words per live
interval. The final marker introduces the trailing zero length and raw report bits. -/
def encode (width : ℕ) (tail : List Bool) : ℕ → List Span → List Bool
  | pos,[] => false :: (codeWord (width-pos).bits ++ tail)
  | pos,s::ss => true :: (codeWord (s.start-pos).bits ++ codeWord s.bits ++ encode width tail s.stop ss)

/-- Private restoration of the supplied slots, in the unchanged logical slot order. -/
def expand (width : ℕ) (tail : List Bool) : ℕ → List Span → List Bool
  | pos,[] => List.replicate (width-pos) false ++ tail
  | pos,s::ss => List.replicate (s.start-pos) false ++ s.bits ++ expand width tail s.stop ss

/-- The zero-filled supplied interval has exactly the declared logical length. -/
theorem expand_length {width pos : ℕ} (tail : List Bool) (ss : List Span) (ordered : Ordered width pos ss) :
    pos+(expand width tail pos ss).length=width+tail.length := by
  induction ss generalizing pos with
  | nil => simp only [expand,List.length_append,List.length_replicate]; change pos ≤ width at ordered; omega
  | cons s ss ih =>
    have h := ih ordered.2
    simp only [expand,List.length_append,List.length_replicate,Span.stop] at h ⊢
    have := ordered.1
    omega

/-- Only addressed live bits, the true report tail and the word-sized interval
boundaries are read or written by the exterior serialization pass. -/
theorem encode_length {w width pos : ℕ} (tail : List Bool) (ss : List Span)
    (ordered : Ordered width pos ss) (fit : width < 2^w) :
    (encode width tail pos ss).length ≤ (2*w+4)*(ss.length+1)+2*(ss.map (fun s => s.bits.length)).sum+tail.length := by
  have finish (p : ℕ) (rows : List Span) (h : Ordered width p rows) : p ≤ width := by
    induction rows generalizing p with
    | nil => exact h
    | cons s ss ih => exact h.1.trans ((Nat.le_add_right ..).trans (ih _ h.2))
  have bitWidth (x : ℕ) (hx : x ≤ width) : x.bits.length ≤ w :=
    Nat.size_eq_bits_len x ▸ Nat.size_le.mpr (hx.trans_lt fit)
  induction ss generalizing pos with
  | nil =>
    have gap := bitWidth (width-pos) (Nat.sub_le ..)
    simp only [encode,List.length_cons,List.length_append,codeWord_length,List.length_nil,List.map_nil,List.sum_nil]
    omega
  | cons s ss ih =>
    have more := ih ordered.2
    have gap := bitWidth (s.start-pos) ((Nat.sub_le ..).trans ((Nat.le_add_right ..).trans (finish _ _ ordered.2)))
    simp only [encode,List.length_cons,List.length_append,codeWord_length,List.map_cons,List.sum_cons]
    rw [Nat.mul_succ]
    omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketLoop.lean
section

/-! # The native scan of a cell's sparse source descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Scan exactly the half-open interval of descriptors for the selected cell. -/
def chunksLoop : Code := .whileLt 2 3 oneChunk

/-- Runtime for the descriptor loop, with one terminal guard and eight non-encoding
ticks per range for reading the descriptor and testing the guard. -/
def chunksCost (w : ℕ) : List Chunk → ℕ
  | [] => 1
  | c::cs => 1+(7+c.work w)+chunksCost w cs

/-- Exact memory effect of the chunk scan. -/
def chunkResult (s : Bank w) (m : Memory w) (cs : List Chunk) (a dst : ℕ) (z : NatState) : Prop :=
  Persistent (readings s) z.reg ∧ z.reg 2 = a+3*cs.length ∧
  z.reg 20 = dst+(tags true (cs.flatMap Chunk.bits)).length ∧
  z.mem = putDigits (readings m) dst (tags true (cs.flatMap Chunk.bits))

/-- Scratch writes preserve a physical descriptor array that ends before the scratch. -/
theorem WordsAt.putDigits {mem : ℕ → ℕ} {a dst : ℕ} {xs : List ℕ} (h : WordsAt mem a xs)
    (bound : a+xs.length ≤ dst) (bs : List Bool) : WordsAt (putDigits mem dst bs) a xs := by
  intro i
  rw [putDigits_outside _ _ _ _ (.inl (by have := i.isLt; omega))]
  exact h i

/-- The physical word machine reads only the descriptors in this cell. Each chunk's
source is taken from memory, with the true length of each private box parsed from its
opaque header. The resulting scratch interval is the concatenated pair-tagged stream. -/
theorem chunks_run (cs : List Chunk) (s : Bank w) (m : Memory w) (a dst : ℕ)
    (hc : Constants (readings s)) (cursor : readings s 2 = a)
    (limit : readings s 3 = a+3*cs.length) (write : readings s 20 = dst)
    (table : WordsAt (readings m) a (descriptors cs))
    (source : ∀ c ∈ cs, c.Stored (readings m))
    (apart : ∀ c ∈ cs, c.endSource ≤ dst) (tableEnd : a+3*cs.length ≤ dst)
    (fit : dst+(tags true (cs.flatMap Chunk.bits)).length < 2^w) :
    BoundedRun pub macros chunksLoop s m (chunksCost w cs) (chunkResult s m cs a dst) := by
  induction cs generalizing s m a dst with
  | nil =>
    have guard : ¬ s 2 < s 3 := show ¬ readings s 2 < readings s 3 by simp [cursor,limit]
    apply loop_done guard
    simpa only [chunkResult,List.length_nil,Nat.mul_zero,Nat.add_zero,List.flatMap_nil,tags_nil,
      putDigits,NatState.ofWords] using
      (show Persistent (readings s) (readings s) ∧ readings s 2 = a ∧ readings s 20 = dst ∧ readings m = readings m
        from ⟨fun _ _ => rfl,cursor,write,rfl⟩)
  | cons c cs ih =>
    let part := tags true c.bits
    let rest := tags true (cs.flatMap Chunk.bits)
    have split : tags true ((c::cs).flatMap Chunk.bits) = part++rest := by
      simp [part,rest]
    have len : c.descriptor.length = 3 := by cases c <;> rfl
    change WordsAt (readings m) a (c.descriptor++descriptors cs) at table
    rw [split,List.length_append] at fit
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at limit tableEnd
    have guard : s 2 < s 3 := show readings s 2 < readings s 3 by omega
    have first := oneChunk_run (pub := pub) (macros := macros) c s m a cursor hc table.left
      (source c (by simp)) (by omega) (write ▸ apart c (by simp)) (by change readings s 20+part.length<2^w; omega)
    apply loop_step guard first
    rintro t mt ⟨per,cur,advance,mem⟩
    change readings t 2 = a+3 at cur
    change readings t 20 = readings s 20 + part.length at advance
    change readings mt = putDigits (readings m) (readings s 20) part at mem
    rw [write] at advance mem
    have end' : readings t 3 = a+3+3*cs.length := by
      change (NatState.ofWords t mt).reg 3 = _
      rw [per 3 (by decide)]; omega
    have table' : WordsAt (readings mt) (a+3) (descriptors cs) := by
      rw [mem]
      apply WordsAt.putDigits
      · simpa only [len] using table.right
      · rw [descriptors_length]; omega
    have source' : ∀ b ∈ cs, b.Stored (readings mt) := by
      intro b hb
      rw [mem]
      exact (source b (List.mem_cons_of_mem _ hb)).putDigits (apart b (List.mem_cons_of_mem _ hb)) part
    have run := ih t mt (a+3) (dst+part.length) (per.constants hc) cur end' advance table' source'
      (fun b hb => (apart b (List.mem_cons_of_mem _ hb)).trans (Nat.le_add_right _ _)) (by omega)
      (by change dst+part.length+rest.length < 2^w; omega)
    apply run.mono le_rfl
    rintro z ⟨fixed,pos,dest,out⟩
    refine ⟨per.trans fixed,?_,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]; omega
    · rw [split,List.length_append]
      change z.reg 20 = dst+part.length+rest.length at dest
      omega
    · rw [split,putDigits_append,←mem]
      exact out

/-- The loop charge is additive in the compact descriptors, even when their encoded
box records specify arbitrary copy multiplicities. -/
theorem chunksCost_eq (w : ℕ) (cs : List Chunk) :
    chunksCost w cs = 1+8*cs.length+(cs.map (Chunk.work w)).sum := by
  induction cs with
  | nil => simp [chunksCost]
  | cons c cs ih =>
    simp only [chunksCost,ih,List.length_cons,Nat.mul_add,Nat.mul_one,List.map_cons,List.sum_cons]
    omega

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAExternalSeedRead.lean
section

/-! # Checked reverse-addressed boundary word reads -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExternalSeed

open VPVNP.BurstRAM DiagonalResidueRAM Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Caller registers preserved across the complete prefix preparation. -/
def Preserved (r : Reg) : Prop := (2 ≤ r.val ∧ r.val ≤ 5) ∨ 10 ≤ r.val

/-- Persistent frame, including the caller's saved store cursor and all untouched registers. -/
structure Frame (initial : Bank w) (src n : ℕ) (z : NatState) : Prop where
  /-- Zero word. -/
  zero : z.reg 0 = 0
  /-- Unit word. -/
  one : z.reg 1 = 1
  /-- Address-ordered external bank. -/
  source : z.reg 3 = src
  /-- Number of external bits. -/
  length : z.reg 4 = n
  /-- Saved caller store cursor. -/
  saved : z.reg 7 = (initial 20).val
  /-- Other stable registers retain their original values. -/
  keep : ∀ r, Preserved r → r ≠ 20 → z.reg r = (initial r).val

/-- These registers are untouched by the checked read. -/
private theorem Frame.transport {initial : Bank w} {src n : ℕ} {z y : NatState}
    (f : Frame initial src n z)
    (keep : ∀ r : Reg, r ≠ 6 → r ≠ 8 → r ≠ 9 → y.reg r = z.reg r) :
    Frame initial src n y := by
  constructor
  · exact (keep 0 (by decide) (by decide) (by decide)).trans f.zero
  · exact (keep 1 (by decide) (by decide) (by decide)).trans f.one
  · exact (keep 3 (by decide) (by decide) (by decide)).trans f.source
  · exact (keep 4 (by decide) (by decide) (by decide)).trans f.length
  · exact (keep 7 (by decide) (by decide) (by decide)).trans f.saved
  · intro r hr h20
    have diff (k : Reg) (hk : ¬ Preserved k) : r ≠ k := fun e => hk (e ▸ hr)
    exact (keep r (diff 6 (by unfold Preserved; decide)) (diff 8 (by unfold Preserved; decide))
      (diff 9 (by unfold Preserved; decide))).trans (f.keep r hr h20)

/-- Read one actual boundary bit, with the checked address and increment evaluated without wrap. -/
theorem read_run {initial s : Bank w} {m : Memory w} {src n i : ℕ} (b : Bool)
    (h : Frame initial src n (.ofWords s m)) (hi : i < n) (index : (s 6).val = i)
    (room : src+n ≤ 2^w) (value : (m (src+(n-i-1))).val = b.toNat) :
    ∃ es t, Runs pub macros read s m es t m ∧ traceCost es ≤ read.slots ∧
      Frame initial src n (.ofWords t m) ∧ (t 6).val = i+1 ∧ t 9 = word w b.toNat ∧ t 20 = s 20 := by
  have hz : readings s 0 = 0 := h.zero
  have ho : readings s 1 = 1 := h.one
  have hs : readings s 3 = src := h.source
  have hn : readings s 4 = n := h.length
  have hi' : readings s 6 = i := index
  have hb : readings m (src+(n-i-1)) = b.toNat := value
  have fit : n < 2^w := hn.symm.trans_lt (s 4).isLt
  let reg := Function.update (Function.update (Function.update (readings s) 8 (src+(n-i-1)))
    9 b.toNat) 6 (i+1)
  have eval : read.evalNat (readings pub) (readings m) (readings s) = reg := by
    cases b <;> simp (config := {decide := true}) [read, requireEq, Code.block, Code.evalNat, addressOp,
      hz, ho, hs, hn, hi', hb, reg]
  have safe : read.safeReadOnly w (readings pub) (readings m) (readings s) := by
    cases b <;> simp (config := {decide := true}) [read, requireEq, Code.block, Code.evalNat, addressOp,
      Code.safeReadOnly, addressOpFits, hz, ho, hs, hn, hi', hb] <;> omega
  obtain ⟨es,t,r,ct,eq⟩ := read.runReadOnly pub macros m s safe
  rw [eval] at eq
  have atReg (j : Reg) : (t j).val = reg j := congrFun eq j
  have keep (j : Reg) (j6 : j ≠ 6) (j8 : j ≠ 8) (j9 : j ≠ 9) : (t j).val = (s j).val := by
    simpa [reg, Function.update_of_ne, j6, j8, j9, readings] using atReg j
  refine ⟨es,t,r,ct,h.transport keep,?_,?_,Fin.ext (keep 20 (by decide) (by decide) (by decide))⟩
  · simpa [reg] using atReg 6
  · apply Fin.ext
    rw [word_val _ _ (value ▸ (m (src+(n-i-1))).isLt)]
    simpa (config := {decide := true}) [reg] using atReg 9

/-- The rejecting guard is enforced by the real word machine: successful reads require
zero or one at the addressed source position. -/
theorem read_binary {initial s : Bank w} {m : Memory w} {src n i : ℕ}
    (h : Frame initial src n (.ofWords s m)) (hi : i < n) (index : (s 6).val = i)
    (room : src+n ≤ 2^w) {es t mt} (r : Runs pub macros read s m es t mt) :
    (m (src+(n-i-1))).val ≤ 1 := by
  have hz : readings s 0 = 0 := h.zero
  have ho : readings s 1 = 1 := h.one
  have hs : readings s 3 = src := h.source
  have hn : readings s 4 = n := h.length
  have hi' : readings s 6 = i := index
  have fit : n < 2^w := hn.symm.trans_lt (s 4).isLt
  by_contra! bad
  have bad' : 1 < readings m (src+(n-i-1)) := bad
  have h0 : readings m (src+(n-i-1)) ≠ 0 := by omega
  have h1 : readings m (src+(n-i-1)) ≠ 1 := by omega
  have safe : read.relaxReject.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [read, requireEq, Code.block, Code.evalNat, addressOp,
      Code.relaxReject, Code.safeReadOnly, addressOpFits, hz, ho, hs, hn, hi', h0, h1]
    omega
  have checked := r.checked (by decide) safe
  simp (config := {decide := true}) [read, requireEq, Code.block, Code.evalNat, addressOp,
    Code.safeReadOnly, addressOpFits, hz, ho, hs, hn, hi', show readings m (src+(n-i-1)) ≠ 0 by omega,
    show readings m (src+(n-i-1)) ≠ 1 by omega] at checked

end RoutingISA.ExternalSeed

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAExternalSeed.lean
section

/-! # Native seed-prefix execution and memory image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExternalSeed

open VPVNP.BurstRAM DiagonalResidueRAM Packing.Directory.ISA CompactMachine

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The physical prefix invariant, measured in processed boundary words. -/
structure At (initial : Bank w) (original : Memory w) (xs : List Bool) (src dst i : ℕ) (z : NatState) : Prop
    extends Frame initial src xs.length z where
  /-- Number of source bits already processed. -/
  index : z.reg 6 = i
  /-- Next free destination address. -/
  cursor : z.reg 20 = dst+12*i
  /-- Exact completed records, with the original memory everywhere else. -/
  memory : z.mem = readings (putWords original dst (recordPrefix w xs i))

/-- The next reverse source read is still the original word, even after the prefix stores. -/
theorem source_unchanged {initial s : Bank w} {m original : Memory w} {src dst i : ℕ}
    {xs : List Bool} (h : At initial original xs src dst i (.ofWords s m)) (hi : i < xs.length)
    (separate : CompactWrite.Disjoint src xs.length dst (12*xs.length)) :
    m (src+(xs.length-i-1)) = original (src+(xs.length-i-1)) := by
  apply Fin.ext
  have e := congrFun h.memory (src+(xs.length-i-1))
  change _ = (putWords original dst (recordPrefix w xs i) _).val at e
  rw [putWords_outside] at e
  · exact e
  · rw [length_prefix xs hi.le]
    rcases separate with left | right <;> omega

/-- One successful native iteration consumes one reverse input bit and appends its actual record. -/
theorem step_run {initial s : Bank w} {m original : Memory w} {src dst i : ℕ} {xs : List Bool}
    (h : At initial original xs src dst i (.ofWords s m)) (hi : i < xs.length)
    (separate : CompactWrite.Disjoint src xs.length dst (12*xs.length))
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+12*xs.length < 2^w)
    (value : (original (src+(xs.length-i-1))).val = xs[xs.length-i-1].toNat) :
    BoundedRun pub macros step s m step.slots (At initial original xs src dst (i+1)) := by
  let bit := xs[xs.length-i-1]
  let a := dst+12*i
  have live : (m (src+(xs.length-i-1))).val = bit.toNat := (source_unchanged h hi separate) ▸ value
  obtain ⟨es,t,readRun,cost,f,index,digit,cursor⟩ :=
    read_run (pub := pub) (macros := macros) bit h.toFrame hi h.index srcFit live
  have hw : 1 < 2^w := f.one.symm.trans_lt (t 1).isLt
  have regOne : t 1 = word w 1 := Fin.ext (f.one.trans (word_val w 1 hw).symm)
  have regZero : t 0 = word w 0 := Fin.ext (f.zero.trans (word_val w 0 (by omega)).symm)
  have address : t 20 = word w a := by
    rw [cursor]
    exact Fin.ext (h.cursor.trans (word_val w a (by dsimp [a]; omega)).symm)
  have fit : a+recordRegs.length < 2^w := by change dst+12*i+12 < 2^w; omega
  obtain ⟨fs,push,cost'⟩ := pushWords_runs pub macros recordRegs t m a address regOne fit (by decide)
  rw [recordRegs_map t bit regZero regOne digit] at push
  have mem : m = putWords original dst (recordPrefix w xs i) := funext fun j => Fin.ext (congrFun h.memory j)
  have updated : putWords m a ((literalRecord bit).map (fun b => word w b.toNat)) =
      putWords original dst (recordPrefix w xs (i+1)) := by
    rw [prefix_succ xs hi, putWords_append, length_prefix xs hi.le, ← mem]
  rw [updated] at push
  refine ⟨_,_,_,readRun.seq push,?_,?_⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append .., cost']
    change traceCost es + 25 ≤ read.slots + 25
    omega
  · have keep (j : Reg) (hj : j ≠ 20) : (Function.update t 20 (word w (a+recordRegs.length)) j).val =
        (t j).val := congrArg Fin.val (Function.update_of_ne hj ..)
    refine ⟨⟨(keep 0 (by decide)).trans f.zero, (keep 1 (by decide)).trans f.one,
      (keep 3 (by decide)).trans f.source, (keep 4 (by decide)).trans f.length,
      (keep 7 (by decide)).trans f.saved, fun j hj hn => (keep j hn).trans (f.keep j hj hn)⟩,
      (keep 6 (by decide)).trans index,?_,rfl⟩
    change (Function.update t 20 (word w (a+recordRegs.length)) 20).val = dst+12*(i+1)
    rw [Function.update_self, word_val _ _ fit]
    change dst+12*i+12 = dst+12*(i+1)
    omega

/-- The fixed entry routine initializes the scan from the caller's three argument registers. -/
theorem setup_run (s : Bank w) (m : Memory w) (xs : List Bool) {src dst : ℕ}
    (hw : 0 < w) (base : (s 3).val = src) (count : (s 4).val = xs.length)
    (dest : (s 5).val = dst) :
    BoundedRun pub macros setup s m setup.slots (At s m xs src dst 0) := by
  have one := Nat.one_lt_two_pow hw.ne'
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.safeReadOnly, one]
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor
    all_goals try simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, readings, base, count]
    intro r hr hn
    have ne (j : Reg) (hj : ¬ Preserved j) : r ≠ j := fun e => hj (e ▸ hr)
    simp [readings, Function.update_of_ne, hn, ne 0 (by unfold Preserved; decide), ne 1 (by unfold Preserved; decide),
      ne 6 (by unfold Preserved; decide), ne 7 (by unfold Preserved; decide)]
  · simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat]
  · simpa (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat, NatState.ofWords,
      readings] using dest
  · rfl

/-- The native writer emits the reverse-chronological external records and restores all
caller registers outside the six documented scratch registers. -/
theorem writer_runs (s : Bank w) (m : Memory w) (xs : List Bool) {src dst : ℕ}
    (hw : 0 < w) (base : (s 3).val = src) (count : (s 4).val = xs.length)
    (dest : (s 5).val = dst) (source : CompactWrite.Source m src xs)
    (separate : CompactWrite.Disjoint src xs.length dst (12*xs.length))
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+12*xs.length < 2^w) :
    ∃ es t, Runs pub macros writer s m es t
      (putWords m dst ((externalRecords xs).map (fun b => word w b.toNat))) ∧
      traceCost es ≤ setup.slots + (step.slots+1)*xs.length + 2 ∧
      ∀ r, Preserved r → t r = s r := by
  obtain ⟨es,u,mu,r,ct,h⟩ := setup_run (pub := pub) (macros := macros) s m xs hw base count dest
  let I := At s m xs src dst
  have loop := run_counted_loop pub macros 6 4 step xs.length step.slots I
    (fun _ _ f => ⟨f.index, f.length⟩)
    (fun i hi _ _ f => step_run f hi separate srcFit dstFit (source _ (by omega)))
    0 (Nat.zero_le _) u mu h
  obtain ⟨fs,t,mt,loop,cost,final⟩ := loop
  let result := Function.update t 20 (t 7)
  have last : Runs pub macros (.copy 20 7) t mt [tick w] result mt := Runs.localStep _ rfl rfl
  have image : mt = putWords m dst ((externalRecords xs).map (fun b => word w b.toNat)) := by
    have all : recordPrefix w xs xs.length = (externalRecords xs).map (fun b => word w b.toNat) := by
      simp [recordPrefix, externalRecords, List.take_of_length_le (show xs.reverse.length ≤ xs.length by simp)]
    apply funext; intro j; apply Fin.ext
    change (NatState.ofWords t mt).mem j = readings (putWords m dst _) j
    rw [← all]
    exact congrFun final.memory j
  rw [← image]
  refine ⟨_,result,r.seq (loop.seq last),?_,?_⟩
  · simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost es + (traceCost fs + 1) ≤ _
    rw [Nat.sub_zero, Nat.mul_comm xs.length] at cost
    omega
  · intro j hj
    by_cases he : j = 20
    · subst j
      exact (Function.update_self ..).trans (Fin.ext final.saved)
    · exact (Function.update_of_ne he ..).trans (Fin.ext (final.keep j hj he))

end RoutingISA.ExternalSeed

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryBroadcastRAM.lean
section

/-! # Reading the dependent outer pack history from the native header copy

The first copied word is the evaluation mode. The reserved profile word begins
one address later, before the declarations and subtotal claims. The physical
bits include the forced zero suffix of the profile reservation. The public
profile equivalence decodes them to the original dependent history index and
its represented final state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.BurstRAM VPVNP.VerifierNetwork Packing TeamContraction JointHeader
open DiagonalResidueRAM (word word_val)
open RoutingISA (readings)

variable {R d w reserve : ℕ}

/-- Read the first auxiliary field of the evaluation header from the actual RAM. -/
def profileRAM (m : Memory w) (base : ℕ) (i : Fin reserve) : Bool :=
  decide ((m (base+1+i.val)).val = 1)

/-- The profile precedes every declaration and subtotal word. The returned machine word
is exactly the Boolean field bit at the specified offset, also when the machine width is zero. -/
theorem profile_word_at {m : Memory w} {base tallyBits : ℕ} (profile : Fin reserve → Bool)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (evaluation (List.ofFn profile ++ declarations) tallyBits claims))
    (i : Fin reserve) : m (base+1+i.val) = word w (profile i).toNat := by
  have tail := FlatAt.right (xs := [true])
    (ys := (List.ofFn profile ++ declarations) ++ (DiagonalTallyRAM.broadcast tallyBits claims).flatten) copy
  have bank : FlatAt m (base+1) (List.ofFn profile) := tail.left.left
  have hi : i.val < (List.ofFn profile).length := by simp
  have h := bank ⟨i.val,hi⟩
  change m (base+1+i.val) = word w (List.ofFn profile)[i.val].toNat at h
  simpa only [List.getElem_ofFn] using h

/-- Optional zero padding of the common physical header leaves each profile read at
the same absolute address. -/
theorem profile_word_at_padded {m : Memory w} {base tallyBits extra : ℕ} (profile : Fin reserve → Bool)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra))
    (i : Fin reserve) : m (base+1+i.val) = word w (profile i).toNat :=
  profile_word_at profile declarations claims copy.left i

/-- At positive width, the natural readings of every copied profile bit are precisely zero or one. -/
theorem profile_reading_at {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (profile : Fin reserve → Bool) (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra))
    (i : Fin reserve) : readings m (base+1+i.val) = (profile i).toNat := by
  change (m _).val = _
  rw [profile_word_at_padded profile declarations claims copy, word_val _ _
    ((Bool.toNat_lt _).trans_le (Nat.one_lt_two_pow hw.ne'))]

/-- Decode the whole fixed-width bank directly from RAM, before consuming declarations
and tally bits. -/
theorem profileRAM_eq_of_copy {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (profile : Fin reserve → Bool) (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra)) :
    profileRAM m base = profile := by
  funext i
  change decide (readings m (base+1+i.val) = 1) = profile i
  rw [profile_reading_at hw profile declarations claims copy i]
  cases profile i <;> rfl

/-- Reading the unpadded header gives the same entire profile bank. -/
theorem profileRAM_eq {m : Memory w} {base tallyBits : ℕ} (hw : 0 < w)
    (profile : Fin reserve → Bool) (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (evaluation (List.ofFn profile ++ declarations) tallyBits claims)) :
    profileRAM m base = profile :=
  profileRAM_eq_of_copy (extra := 0) hw profile declarations claims (by simpa [padded] using copy)

/-- A valid physical profile copy has the zero machine word at every unused
reserved position, independently of any subsequent declaration or claim. -/
theorem profileRAM_padding {α : Type*} {active : ℕ} (order : α ≃ Fin active) (fit : active ≤ reserve)
    (ok : (α → Bool) → Prop) {m : Memory w} {base tallyBits extra : ℕ}
    (profile : Fin reserve → Bool) (valid : validProfile order fit ok profile)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra))
    (i : Fin reserve) (hi : active ≤ i.val) : m (base+1+i.val) = 0 := by
  rw [profile_word_at_padded profile declarations claims copy i,valid.2 i hi]
  rfl

/-- Removing the reserved zero suffix from a broadcast word restores all the bits
of the checked encoder, including encoders whose states carry capacity proofs. -/
theorem readProfile_of_broadcast {I α : Type*} {active : ℕ} (order : α ≃ Fin active)
    (fit : active ≤ reserve) (ok : (α → Bool) → Prop) (checked : I ≃ {g // ok g}) (q : I) :
    readProfile order fit ((acceptedBroadcastOfEquiv order fit ok checked) q).val = (checked q).val := by
  change readProfile order fit (paddedProfile order (checked q).val) = _
  funext i
  simp [readProfile,paddedProfile]

/-- Exact physical readback for any checked outer profile equivalence. The recovered active
bits are the actual encoder output, and its inverse on the full padded bank recovers the index. -/
theorem decodeBroadcastOfEquiv_of_copy {I α : Type*} {active : ℕ} (order : α ≃ Fin active)
    (fit : active ≤ reserve) (ok : (α → Bool) → Prop) (checked : I ≃ {g // ok g}) (q : I)
    {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ) :
    let E := acceptedBroadcastOfEquiv order fit ok checked
    FlatAt m base (padded (evaluation (List.ofFn (E q).val ++ declarations) tallyBits claims) extra) →
    (∃ passed, E.symm ⟨profileRAM m base,passed⟩ = q) ∧
      readProfile order fit (profileRAM m base) = (checked q).val := by
  intro E copy
  have h := profileRAM_eq_of_copy hw (E q).val declarations claims copy
  refine ⟨⟨h ▸ (E q).property, E.injective ((E.apply_symm_apply _).trans (Subtype.ext h))⟩,?_⟩
  rw [h]
  exact readProfile_of_broadcast order fit ok checked q

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
  {σ : Type*} [Fintype σ]
  (bottom : A 0) (epoch : ∀ j, (Fin K → A j) → ProfileSum (A (j+1)))
  (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
  (correct : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (hx : rep 0 (f.eval x) bottom)
  (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) (fit : broadcastWidth K width T ≤ reserve)

/-- The output state computed from a decoded physical profile represents exactly the
corresponding term of the dependent pack history. This also applies to factory histories,
whose term contains the physical pack and its routes. -/
theorem acceptedOuterBroadcast_state (q : (packHistory bottom epoch T).Index) :
    let bank := acceptedOuterBroadcast bottom epoch C rep step correct f x hx width order fit q
    rep T (output step T le_rfl (repeatLeaf K f T) x (readProfile (broadcastOrder K width order T) fit bank.val))
      ((packHistory bottom epoch T).term q) := by
  intro bank
  let Q := outerEquiv bottom epoch T (le_refl T)
  let idx := Q.symm q
  let code := encode C T (le_refl T) (repeatLeaf K bottom T) idx
  have read : readProfile (broadcastOrder K width order T) fit bank.val = code := by
    change readProfile (broadcastOrder K width order T) fit (paddedProfile (broadcastOrder K width order T) code) = code
    funext i
    simp [readProfile,paddedProfile]
  have hl (n : ℕ) : LeafState rep x n (repeatLeaf K bottom n) (repeatLeaf K f n) := by
    induction n with
    | zero => exact hx
    | succ n ih => exact fun _ => ih
  have hs := (semantics C rep step correct T le_rfl _ _ x (hl T) code).2 idx rfl
  rw [read]
  have finalState := outerEquiv_state bottom epoch T (le_refl T) idx
  change (packHistory bottom epoch T).term (Q idx) = _ at finalState
  rw [show Q idx = q from Q.apply_symm_apply q] at finalState
  exact finalState.symm ▸ hs

/-- Decoding from a valid physical RAM word recovers the unique history and its represented
final state. Distinct histories are distinguished even when their final packs agree. -/
theorem decodeOuterRAM {m : Memory w} {base : ℕ}
    (passed : validProfile (broadcastOrder K width order T) fit
      (fun g => flag step T le_rfl (repeatLeaf K f T) x g = true) (profileRAM m base)) :
    let E := acceptedOuterBroadcast bottom epoch C rep step correct f x hx width order fit
    let q := E.symm ⟨profileRAM m base,passed⟩
    (∃! i, (E i).val = profileRAM m base) ∧
      rep T (output step T le_rfl (repeatLeaf K f T) x
        (readProfile (broadcastOrder K width order T) fit (profileRAM m base)))
        ((packHistory bottom epoch T).term q) := by
  intro E q
  have eqv : E q = ⟨profileRAM m base,passed⟩ := E.apply_symm_apply _
  refine ⟨⟨q,congrArg Subtype.val eqv,fun i hi => E.injective (Subtype.ext (hi.trans (congrArg Subtype.val eqv).symm))⟩,?_⟩
  have state := acceptedOuterBroadcast_state bottom epoch C rep step correct f x hx width order fit q
  change rep T (output step T le_rfl (repeatLeaf K f T) x
    (readProfile (broadcastOrder K width order T) fit (E q).val)) ((packHistory bottom epoch T).term q) at state
  rwa [eqv] at state

/-- A genuine history written into the copied evaluation header decodes back to itself.
The subtotal bank, declaration bits and optional header padding may be arbitrary. -/
theorem decodeOuterRAM_of_copy {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (q : (packHistory bottom epoch T).Index) (declarations : List Bool) (claims : Fin R → Fin d → ℕ) :
    let E := acceptedOuterBroadcast bottom epoch C rep step correct f x hx width order fit
    FlatAt m base (padded (evaluation (List.ofFn (E q).val ++ declarations) tallyBits claims) extra) →
    ∃ passed, E.symm ⟨profileRAM m base,passed⟩ = q := by
  intro E copy
  have h := profileRAM_eq_of_copy hw (E q).val declarations claims copy
  refine ⟨h ▸ (E q).property, ?_⟩
  apply E.injective
  exact (E.apply_symm_apply _).trans (Subtype.ext h)

/-- For the capacity-restricted factory encoder, accepted physical bits still
decode to the original unrestricted history index and its actual final routed pack. -/
theorem boundedOuterRAM_state (good : ∀ j, A j → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (leaf : {a // good 0 a}) (code : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (localOK : LocalCorrect code (fun j z a => rep j z a.val) step) (hLeaf : rep 0 (f.eval x) leaf.val)
    {m : Memory w} {base : ℕ} (passed : validProfile (broadcastOrder K width order T) fit
      (fun g => flag step T le_rfl (repeatLeaf K f T) x g = true) (profileRAM m base)) :
    let checked := acceptedOuterBounded epoch good closed leaf code rep step localOK f x hLeaf
    let E := acceptedBroadcastOfEquiv (broadcastOrder K width order T) fit _ checked
    let q := E.symm ⟨profileRAM m base,passed⟩
    rep T (output step T le_rfl (repeatLeaf K f T) x
      (readProfile (broadcastOrder K width order T) fit (profileRAM m base)))
      ((packHistory leaf.val epoch T).term q) := by
  intro checked E q
  have eqv : E q = ⟨profileRAM m base,passed⟩ := E.apply_symm_apply _
  have h := readProfile_of_broadcast (broadcastOrder K width order T) fit _ checked q
  change readProfile (broadcastOrder K width order T) fit (E q).val = (checked q).val at h
  rw [eqv] at h
  rw [h]
  exact acceptedOuterBounded_state epoch good closed leaf code rep step localOK f x hLeaf q

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicMotionBin.lean
section

/-!
# Dispatching the selected whole-pack motion for each charged cable

A finite catalog index specifies the factor permutation and the Hecke words.
The common posttranslation remains a dynamic deck word. One Boolean frame
takes these inputs and reports the moved midpoint address and prepared bin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicMovedBin

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Crossing Framed PackMotions
open BorderVNP.StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {q D n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)

/-- Reading a finite motion index in addition to the relative segment type
and deck words still has a polynomial gate bound in the cover depth. -/
theorem motionBin_frames {M : Type*} [Fintype M] [DecidableEq M]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d →
      ∃ f : Frame (M ⊕ (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n))))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ (a : M) (t : B.types) (b : Cube D → gamma 1) (shift : Cube D → Deck (d+2*n)),
          f.eval (Sum.elim (fun j => decide (j=a)) (rowInput t (shift ∘ enum)
            (fun j => (sourceTile B t b (enum j) : Deck (d+2*n+2*n))))) =
          binWires B enum (sampleBin B t b (perm a) (word a) shift) := by
  choose C k H using fun a => movedBin_frames B enum (perm a) (word a)
  let A := Finset.univ.sup C
  let e := Finset.univ.sup k
  let l : TimeBound := TimeBound.variable + .const (2*n)
  let out : TimeBound := .const (90*q)*l + .const (Fintype.card B.Bin)
  let cost : TimeBound := 1 + .const (Fintype.card M*A)*TimeBound.variable^e +
    out * .const (4*Fintype.card M+1)
  obtain ⟨c,p,_,_,hc⟩ := cost.growth
  refine ⟨c,p,fun d hd => ?_⟩
  choose rows size sem using fun a => H a d hd
  obtain ⟨f,hf,he⟩ := catalogDispatch rows
  refine ⟨f, ?_, fun a t b shift => (he a _).trans (sem a t b shift)⟩
  have hrow (a : M) : (rows a).size ≤ A*(d+1)^e := (size a).trans
    (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ a)) (Nat.pow_le_pow_right (by omega)
      (Finset.le_sup (Finset.mem_univ a))))
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hrow a)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hout : Fintype.card (ProductSlots q (d+2*n) ⊕ B.Bin) = out.eval (d+1) := by
    simp [ProductSlots, Slots, Cover.AddressCircuit.width, out, l, TimeBound.eval_add, TimeBound.eval_mul]
    ring
  have bound := hc (d+1) (by omega)
  simp only [cost,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_pow,
    TimeBound.eval_numeral,TimeBound.eval_variable] at bound
  rw [hout] at hf
  apply hf.trans
  rw [Nat.mul_assoc] at bound
  exact (Nat.add_le_add_right (Nat.add_le_add_left hsum 1) _).trans bound

/-- A dynamic motion choice computes the exact geometric tag of the charged
edge, reading the source tile from its public endpoint row. -/
theorem activeMotionBin_frames {M : Type*} [Fintype M] [DecidableEq M]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d),
      ∃ f : Frame (M ⊕ (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n))))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
          (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (w : Active input active)
          (a : M) (shift : Cube D → Deck (d+2*n)),
          ∃ z : (Cube D → Deck (d+2*n)) × B.Bin,
            B.tag (d := d+2*n) input active L.kind L.lift w.1 (perm a,word a,shift) w.2.val = some z ∧
            f.eval (Sum.elim (fun j => decide (j=a)) (rowInput (L.kind w) (shift ∘ enum)
              (fun j => addressAt _ (by omega) ((sites w.1 ((input w.1).layout.src w.2.val)) (enum j))))) =
              binWires B enum z := by
  obtain ⟨C,k,H⟩ := motionBin_frames B enum perm word
  refine ⟨C,k,fun d hd => ?_⟩
  obtain ⟨f,hs,he⟩ := H d hd
  refine ⟨f,hs,fun input active sites L w a shift =>
    ⟨sampleBin B (L.kind w) (L.lift w) (perm a) (word a) shift,
      sampleBin_eq_tag B input active L.kind L.lift w (perm a,word a,shift), ?_⟩⟩
  rw [label_source_address B enum input active sites L w]
  exact he _ _ _ _

end Shortening.PublicMovedBin

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicPopulationInput.lean
section

/-! # Public operands of the combined moved-bin population

Old rows retain stable cable names. A pack's selected motion and posttranslation
are shared across its rows. Each live cable reads the catalog type selected from
its endpoints, the canonical tile of its source endpoint, and its old width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke
open scoped Classical

/-- Wire references for moved-row dispatch, after the shared endpoint-table join. -/
structure JointPins (T M U σ : Type*) (q l deep w copies : ℕ) where
  /-- Pack owning a reserved row. -/
  home : U → Fin copies
  /-- Active positive segment bit. -/
  live : U → σ
  /-- Binary width of the named cable. -/
  width : U → Fin w → σ
  /-- One-hot oriented relative segment type. -/
  kind : U → T → σ
  /-- Canonical product tile of the source endpoint. -/
  source : U → ProductSlots q deep → σ
  /-- Candidate motion index, one-hot and shared by its whole pack. -/
  choice : Fin copies → M → σ
  /-- Product deck posttranslation, shared by the same pack. -/
  shift : Fin copies → ProductSlots q l → σ

variable {T M U σ : Type*} {q l deep w copies : ℕ}

/-- The row reads its own type and source, and the move and shift of its pack. -/
def JointPins.dispatch (a : JointPins T M U σ q l deep w copies) (u : U) :
    M ⊕ (T ⊕ (ProductSlots q l ⊕ ProductSlots q deep)) → σ :=
  Sum.elim (a.choice (a.home u)) (Sum.elim (a.kind u) (Sum.elim (a.shift (a.home u)) (a.source u)))

variable {D n d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies)
    {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : PreparedBins.Labels B input active sites) (slot : (parallelPacks input).layout.Edge ↪ U)
    [DecidableEq M] (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n))
    (x : σ → Bool)

/-- Values read by occupied cable slots and the per-copy motion bank. -/
structure JointReads (hd : 1 ≤ d) : Prop where
  /-- The stable name retains the original pack number. -/
  owner : ∀ e, a.home (slot e) = e.1
  /-- A positive charged old cable is a live segment. -/
  live : ∀ e, x (a.live (slot e)) = active e.1 e.2
  /-- Padding is inactive. -/
  empty : ∀ u, u ∉ Set.range slot → x (a.live u) = false
  /-- The active row width is the old cable width. -/
  widths : ∀ z : Active input active, ParseBatchSort.value (x ∘ a.width (slot ⟨z.1,z.2.val⟩)) =
    (input z.1).layout.width z.2.val
  /-- Source and destination were classified jointly by this prepared catalog. -/
  kinds : ∀ z : Active input active, x ∘ a.kind (slot ⟨z.1,z.2.val⟩) = fun t => decide (t=L.kind z)
  /-- The site-table join returns the occupied edge's actual source tile. -/
  sources : ∀ z : Active input active, x ∘ a.source (slot ⟨z.1,z.2.val⟩) = productWires _ (fun j =>
    addressAt _ (by omega) ((sites z.1 ((input z.1).layout.src z.2.val)) (enum j)))
  /-- Shared one-hot candidate selected for each input pack. -/
  choices : ∀ i, x ∘ a.choice i = fun m => decide (m = pick i)
  /-- Shared final deck translation selected for each input pack. -/
  shifts : ∀ i, x ∘ a.shift i = productWires _ (shift i ∘ enum)

/-- The complete operand word at an active row is the physical row input
of the finite-motion classifier at exactly the motion selected by its owner. -/
theorem JointReads.dispatch_value {hd : 1 ≤ d}
    (reads : JointReads B enum a input active sites L slot pick shift x hd) (z : Active input active) :
    x ∘ a.dispatch (slot ⟨z.1,z.2.val⟩) =
      Sum.elim (fun j => decide (j = pick z.1)) (rowInput (L.kind z) (shift z.1 ∘ enum)
        (fun j => addressAt _ (by omega) ((sites z.1 ((input z.1).layout.src z.2.val)) (enum j)))) := by
  have ho := reads.owner ⟨z.1,z.2.val⟩
  funext j
  rcases j with j | (j | (j | j))
  · simpa only [Function.comp_apply, JointPins.dispatch, Sum.elim_inl, ho] using congrFun (reads.choices z.1) j
  · exact congrFun (reads.kinds z) j
  · simpa only [Function.comp_apply, JointPins.dispatch, Sum.elim_inr, Sum.elim_inl, ho, rowInput] using
      congrFun (reads.shifts z.1) j
  · exact congrFun (reads.sources z) j

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicPopulationJoint.lean
section

/-! # Whole-pack motions and the actual combined integer populations

At each cover level the single frame below handles any legal vector of
per-pack motion choices and shifts and any widths of the named old cables.
Its output is the true integral `jointBin` population used to allocate pools.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PackMotions Hecke
open ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n d w copies : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    {M U σ : Type*} [Fintype M] [DecidableEq M] [Fintype U] [Fintype σ]
    (perm : M → Equiv.Perm (Cube D)) (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

variable {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : PreparedBins.Labels B input active sites)
    (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n))

/-- Tags of the disjoint-union network under the chosen whole-pack motions. -/
noncomputable def jointTags : (parallelPacks input).layout.Edge → Option ((Cube D → Deck (d+2*n)) × B.Bin) :=
  jointBin input (B.tag (d := d+2*n) input active L.kind L.lift)
    (fun i => (perm (pick i),word (pick i),shift i))

omit [Fintype M] [DecidableEq M] in
/-- The true joint tag is present precisely on a positive charged input cable. -/
theorem jointTags_mask (e : (parallelPacks input).layout.Edge) :
    (jointTags B perm word input active sites L pick shift e).isSome = active e.1 e.2 :=
  sampledBin_mask _ _ _ _ _ _ _ _ _

variable (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies)

/-- A complete population circuit with the already constructed finite-motion row classifier. -/
noncomputable def jointFrame (f : Frame (M ⊕ (↥B.types ⊕
    (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n)))) (ProductSlots q (d+2*n) ⊕ B.Bin)) :
    Frame σ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w) :=
  namedRows (I := Cube D) (U := U) (B := B.Bin) (σ := σ) (q := q) (l := d+2*n)
    (r := Nat.clog 2 (Fintype.card B.Bin)) (w := w) enum (fun u => f.subst (Frame.initial (a.dispatch u))) (binCode B.Bin) a.live a.width

set_option maxHeartbeats 1500000 in
/-- Finite-motion dispatch and sparse accumulation give the exact moved
histogram, with one named row per old cable and one query per legal seed. -/
theorem joint_frames :
    ∃ C p : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (w copies : ℕ) {U σ : Type*} [Fintype U] [Fintype σ]
      (a : JointPins (↥B.types) M U σ q (d+2*n) (d+2*n+2*n) w copies),
      ∃ f : Frame σ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w),
        (let v := Fintype.card U + Fintype.card (Cube D → Deck (d+2*n))*Fintype.card B.Bin
         let r := Nat.clog 2 (Fintype.card B.Bin)
         f.size ≤ 1 + Fintype.card U*(C*(d+1)^p) + (Fintype.card U*r*(2*Fintype.card B.Bin+1) +
           2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q (d+2*n)) w)) ∧
        ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
          (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (slot : (parallelPacks input).layout.Edge ↪ U)
          (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)) (x : σ → Bool),
          JointReads B enum a input active sites L slot pick shift x hd →
          let bin := jointTags B perm word input active sites L pick shift
          (∀ b, SeedIntervals.count (parallelPacks input).layout bin b < 2^w) → ∀ b,
            value (fun j => f.eval x (b,j)) = SeedIntervals.count (parallelPacks input).layout bin b := by
  obtain ⟨C,p,rows⟩ := PublicMovedBin.activeMotionBin_frames B enum perm word
  refine ⟨C,p,?_⟩
  intro d hd w copies U σ instU instσ a
  obtain ⟨g,hg,sem⟩ := rows d hd
  let row (u : U) : Frame σ (ProductSlots q (d+2*n) ⊕ B.Bin) := g.subst (Frame.initial (a.dispatch u))
  refine ⟨jointFrame B enum a g, ?_, ?_⟩
  · have bound := namedRows_size (l := d+2*n) (q := q) (B := B.Bin) enum row (binCode B.Bin) a.live a.width
    have each (u : U) : (row u).size ≤ C*(d+1)^p := by simpa [row] using hg
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => each u)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at sum
    exact bound.trans (Nat.add_le_add_right (Nat.add_le_add_left sum 1) _)
  · intro P bits K input active sites L slot pick shift x reads bin fits b
    let N := (parallelPacks input).layout
    have mask (e : N.Edge) : (bin e).isSome = active e.1 e.2 :=
      jointTags_mask B perm word input active sites L pick shift e
    refine namedRows_count (l := d+2*n) (q := q) (B := B.Bin) N enum row (binCode B.Bin) a.live a.width bin slot x
      (fun e => (reads.live e).trans (mask e).symm) reads.empty ?_ ?_ fits b
    · intro e c hc
      let z : Active input active := ⟨e.1,e.2,by rw [←mask e,hc]; rfl⟩
      obtain ⟨v,hv,he⟩ := sem input active sites L z (pick z.1) (shift z.1)
      have ec : v = c := Option.some.inj (hv.symm.trans hc)
      subst c
      have source : (Frame.initial (a.dispatch (slot e))).eval x = x ∘ a.dispatch (slot e) :=
        funext (Frame.initial_eval _ _)
      have selected := reads.dispatch_value B enum a input active sites L slot pick shift x z
      change x ∘ a.dispatch (slot e) = _ at selected
      funext j
      rw [show row (slot e) = g.subst (Frame.initial (a.dispatch (slot e))) from rfl,
        Frame.subst_eval,source,selected]
      apply (congrFun he j).trans
      rcases j with j | b
      · rfl
      · by_cases equal : b = v.2 <;> simp [PublicMovedBin.binWires,equal]
    · intro e c hc
      exact reads.widths ⟨e.1,e.2,by rw [← mask e,hc]; rfl⟩

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end
