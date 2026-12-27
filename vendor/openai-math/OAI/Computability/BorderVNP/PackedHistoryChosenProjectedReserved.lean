-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBankProfileRowSize
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.RoutingISAFiniteScalarMemory
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields

-- OAI/Computability/BorderVNP/PackedHistoryReservedExecute.lean
section

/-! # Executing a concretely supplied table at its reserved geometry addresses

The profile directory stores the supplied AND/NOT program. The public decoder
reads its actual guard and all its output references. This formulation accepts
a table padded to a fixed gate ceiling without recomputing any addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork DiagonalResidueRAM

variable {reserve o b w : ℕ}

/-- The values of all the gate references actually gathered after executing a
native multi-output table on its public profile. -/
def nativeTableWords (t : Table (Fin reserve ⊕ Fin 0) o b) (word : Fin reserve → Bool) (i : Fin o) : ℕ :=
  let x := Sum.elim word Fin.elim0
  ParseBatchSort.value fun j => (t.bit i j).read id x (t.program.run x)

set_option maxRecDepth 4000 in
/-- Read the true jointly installed table, return exactly its rows, and preserve
all lower input banks. Rejected profiles have no returning path. -/
theorem checked_profile_table_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b) (P : Pins.ProcessorFields L)
    (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w)
    (alloc : ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true
    ((∃ es guesses, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ m guesses = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac bank m fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (nativeTableWords t word) es after result) := by
  let st := Allocation.stripe fresh reserve t.size o b off ell
  let l := Allocation.output fresh reserve t.size o b w
  let packed := Allocation.packed fresh reserve t.size o b w
  let src := profileSources (reserve := reserve) f
  obtain ⟨space,place,input⟩ := profile_geometry_input P f A rp pub m word declarations tally extra claims post
    D head free team boot bootBits strings t fresh off ell old alloc.broadcast alloc.image alloc.extension
    alloc.headerAfter alloc.profileEnd alloc.width alloc.positive alloc.literal alloc.capacity alloc.stop
  have valid := reconstruct_runs pub mac bank m f st L P l fresh packed src t word alloc.broadcast space place input
  have bad := @reconstruct_invalid _ _ _ _ pub mac bank m f st L P l fresh packed src t word alloc.broadcast space place input
  intro ok
  constructor
  · constructor
    · rintro ⟨es,bs,h⟩
      by_contra invalid
      have no : GeometryOutput.validBit t (Sum.elim word Fin.elim0)=false := Bool.eq_false_iff.mpr invalid
      obtain ⟨⟨z,mz,r⟩,_⟩ := (Code.execute_iff_runs (by decide : reconstruct.withoutAccept=true)).mp h
      exact bad no r
    · intro good
      obtain ⟨es,z,mz,run,_,_,_⟩ := valid good
      exact ⟨es,_,run.execute⟩
  · intro good
    obtain ⟨es,z,mz,run,time,choices,image⟩ := valid good
    have plain := plain_return reconstruct (by decide) run
    refine ⟨es,z,mz,run,?_,?_,?_,⟨plain.1,plain.2,choices⟩,?_⟩
    · simpa only [cost,GeometryOutput.stagedTicks,GeometryOutput.packetCount,
        GeometryAdviceRate.ticks,GeometryAdviceRate.packetWords,Nat.add_assoc] using time
    · intro i
      exact (congrArg Fin.val (image.words i)).trans (word_val w _ ((ParseBatchSort.value_lt _).trans_le
        (Nat.pow_le_pow_right (by decide) alloc.width)))
    · intro a below
      have low : a<l.temp ∧ a<l.dest ∧ a<packed ∧ a<st.dense := by
        dsimp [l,packed,st,Allocation.output,Allocation.packed,Allocation.dense,Allocation.dest,Allocation.temp,Allocation.stripe]
        omega
      exact (image.outside a (Or.inl below) (Or.inl low.2.2.1) (Or.inl low.1) (Or.inl low.2.1)).trans
        (st.image_outside m (Or.inl low.2.2.2))
    · intro bs fs
      rw [Code.execute_iff_runs (by decide : reconstruct.withoutAccept=true)]
      constructor
      · rintro ⟨⟨_,_,other⟩,order⟩
        obtain ⟨rfl,_,_⟩ := unique_returns (c:=reconstruct) (by decide) run other
          (tail:=fs.flatMap TeamRAM.Event.choices) (tail':=[]) (by rw [choices]; simp)
        exact ⟨rfl,order.symm⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨⟨z,mz,run⟩,rfl⟩

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active : ℕ}
    (hist : Frame (σ ⊕ S) (V ⊕ Unit)) (ord : S ≃ Fin active) (fit : active≤reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)

/-- Fixed-address table used by the physical profile evaluator. -/
noncomputable def reservedGeometryTable (ceiling : ℕ) := (geometryTable hist ord fit emit x).reserve ceiling

/-- The original lowered table has the recursive guard and the emitter's
actual numerical outputs on the given broadcast. -/
theorem geometry_semantics (word : Fin reserve → Bool) :
    let t := geometryTable hist ord fit emit x
    (GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true ↔ validProfile ord fit
      (fun g => hist.eval (Sum.elim x g) (.inr ())=true) word) ∧
      nativeTableWords t word=emittedWords hist ord fit emit x word := by
  intro t
  constructor
  · change GeometryOutput.validBit (GeometryFrameEncoding.compile _ _) _=true ↔ _
    rw [GeometryOutput.compiled_valid,profilePins_eval]
    exact exportRows_valid hist ord fit emit x word
  · funext i
    unfold nativeTableWords
    apply congrArg ParseBatchSort.value
    funext j
    exact (bit_eval (exportRows hist ord fit emit) (profilePins x) i j (Sum.elim word Fin.elim0)).trans
      ((profilePins_eval x word).symm ▸ exportRows_bit hist ord fit emit x word (i,j))

/-- The reserved table retains the actual geometry guard and the true original
emitter words for every possible physical broadcast. -/
theorem reserved_semantics (ceiling : ℕ) (word : Fin reserve → Bool) :
    let t := reservedGeometryTable hist ord fit emit x ceiling
    (GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true ↔ validProfile ord fit
      (fun g => hist.eval (Sum.elim x g) (.inr ())=true) word) ∧
      nativeTableWords t word=emittedWords hist ord fit emit x word := by
  intro t
  obtain ⟨guard,rows⟩ := geometry_semantics hist ord fit emit x word
  constructor
  · rw [show GeometryOutput.validBit t (Sum.elim word Fin.elim0)=_ from (geometryTable hist ord fit emit x).reserve_valid ..]
    exact guard
  · apply Eq.trans _ rows
    funext i
    unfold nativeTableWords
    apply congrArg ParseBatchSort.value
    exact funext fun j => (geometryTable hist ord fit emit x).reserve_bit ceiling _ i j

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryReservedPaths.lean
section

/-! # Actual pin-to-geometry entry at a fixed circuit reservation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork RoutingISA.Evaluator

variable {reserve o b w : ℕ}

/-- Every actual substituted pin return runs the explicitly supplied geometry
table on the copied public broadcast. -/
theorem pin_geometry_table_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0) = true
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ∃ pins : (Fin L.guessWidth → Bool) ≃ Pins.Return pub mac bank m,
    (∀ g, (pins g).val.2.2 = Pins.preparedMemory L (Pins.extendGuess g) m L.count) ∧ ∀ g,
      let h := pins g
      h.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost h.val.1 ≤ pinSetup.slots + 17*L.count+1 ∧
      ((∃ es choices, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,h.val.2.1⟩ h.val.2.2 choices = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac h.val.2.1 h.val.2.2 fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (nativeTableWords t word) es after result) := by
  intro ok alloc ci cf ch width loops
  obtain ⟨dims,lit,stride⟩ := packet_dimensions post.frame
  have ff := alloc.broadcast
  have fs := ff.frame
  have fe := ff.out
  have fn := ff.input
  have nt := ff.three
  have hp := ff.procs
  have hstr : L.stride < 2^w := by rw [stride]; have := Nat.le_mul_of_pos_left f.stride hp; omega
  have ht : 0 < L.teams := by
    have he := post.frame.pins.teams.symm.trans post.frame.broadcast.2.1; omega
  have hc : L.count < 2^w := by
    change L.processors*L.literal < 2^w
    have lb : f.literal ≤ f.stride := by unfold BroadcastFrame.stride; omega
    rw [dims,lit]; exact (Nat.mul_le_mul_left _ lb).trans_lt (by omega)
  obtain ⟨pins,eff⟩ := Pins.preparePins_exact L pub mac m bank post.frame.pins (by change (pub 0).val+24 < _; omega)
    ht hstr hc width loops
  refine ⟨pins,fun g => (eff g).2.2.2.2,fun g => ?_⟩
  have h := eff g
  have copied := post.prepared (Pins.extendGuess g) ci cf ch
  rw [← h.2.2.2.2] at copied
  have run := checked_profile_table_runs t P f A rp pub mac (pins g).val.2.1 (pins g).val.2.2
    word declarations tally extra claims copied D head free team boot bootBits strings fresh off ell old alloc
  exact ⟨h.1,h.2.1,run⟩

/-- Read the explicitly supplied table through the complete native pin and
geometry path, with its actual private choices and lower-memory image. -/
theorem profile_paths_table {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ProfilePaths pinGeometry L.guessWidth pub mac bank m ok
      ((pinSetup.slots+17*L.count+1)+GeometryAdviceRate.ticks t.size reserve o b w)
      (Allocation.dest fresh reserve t.size o b) (nativeTableWords t word)
      (fun g after => ∀ i < fresh, after i = Pins.preparedMemory L (Pins.extendGuess g) m L.count i) := by
  intro ok alloc ci cf ch width loops
  obtain ⟨pins,pinMem,run₀⟩ := pin_geometry_table_runs t P f A rp pub mac bank m word declarations tally extra
    claims post D head free team boot bootBits strings fresh off ell old alloc ci cf ch width loops
  obtain ⟨accept,paths⟩ := pinGeometry_paths pins ok fresh (Allocation.dest fresh reserve t.size o b)
    (pinSetup.slots+17*L.count+1) (GeometryAdviceRate.ticks t.size reserve o b w)
    (nativeTableWords t word) run₀
  refine ⟨accept,fun valid => ?_,fun z g zg => ?_⟩
  · obtain ⟨E,hE⟩ := paths valid
    exact ⟨E,fun g => ⟨(hE g).1,(hE g).2.1,(hE g).2.2.1,(hE g).2.2.2.1⟩⟩
  · obtain ⟨E,hE⟩ := paths (accept.mp ⟨z⟩)
    obtain ⟨b,rfl⟩ := E.surjective z
    obtain rfl : b = g := List.ofFn_injective ((hE b).1.symm.trans zg)
    exact fun i hi => ((hE b).2.2.2.2 i hi).trans (congrFun (pinMem b) i)

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b w : ℕ}

/-- The fixed gate ceiling determines the physical word bases even when the
packet circuit contains those absolute addresses. Acceptance, original rows,
sign, choices and untouched memory follow through the real pin and geometry
entry point on exactly the original branch. -/
theorem profile_paths_reserved {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (ceiling : ℕ) (gateRoom : (geometryTable history order fit emit x).size ≤ ceiling)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let t := reservedGeometryTable history order fit emit x ceiling
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ProfilePaths pinGeometry L.guessWidth pub mac bank m ok
      ((pinSetup.slots+17*L.count+1)+GeometryAdviceRate.ticks ceiling reserve o b w)
      (Allocation.dest fresh reserve ceiling o b) (emittedWords history order fit emit x word)
      (fun g after => ∀ i < fresh, after i = Pins.preparedMemory L (Pins.extendGuess g) m L.count i) := by
  intro t ok alloc ci cf ch width loops
  have size : t.size=ceiling := (geometryTable history order fit emit x).reserve_size ceiling gateRoom
  obtain ⟨guard,words⟩ := reserved_semantics history order fit emit x ceiling word
  change (GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true ↔ ok) at guard
  change nativeTableWords t word=emittedWords history order fit emit x word at words
  simpa only [size,guard,words] using profile_paths_table t P f A rp pub mac bank m word declarations tally extra claims
    post D head free team boot bootBits strings fresh off ell old alloc ci cf ch width loops

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProfileGeometry.lean
section

/-! # The finite-field wide startup reads the actual adaptive pack profile

The finite prefix carries the branch bit, profile and ordinary public declaration. Its
secondary frame is striped across all processors, including a single-processor batch.
The same true pin and geometry program is then run on the populated memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM VerifierNetwork TeamContraction ProcessorSlots Routing RoutingISA RoutingISA.Pins
open RoutingISA.Evaluator JointHeader GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit

/-- All finite-mode declarations are carried in the auxiliary bit bank. The profile is
immediately after the mode bit, and the unused suffix of the full header is zero. -/
def profileHeader {reserve : ℕ} (profile : Fin reserve → Bool) (decl : List Bool) (extra : ℕ) :=
  padded (true :: (List.ofFn profile ++ decl)) extra

private theorem profileHeader_eval {reserve teams : ℕ} (profile : Fin reserve → Bool) (decl : List Bool) (extra : ℕ) :
    profileHeader profile decl extra =
      padded (evaluation (List.ofFn profile++decl) 0 (fun (_ : Fin teams) (i : Fin 0) => i.elim0)) extra := by
  simp [profileHeader,evaluation,spelling,DiagonalTallyRAM.broadcast]

/-- The verified wide boot and branch copy at the exact state on which profile validation
runs. Resident low words include the actual pin assignment for that very path. -/
def CheckedProfileBoot {R r t d link inner n W o : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (ib hb sb header dst : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (count : ℕ) (extension : Fin 81 → Word W) (bits : List Bool) (ok : Prop) (clock fresh dest : ℕ) (words : Fin o → ℕ) : Prop :=
  let f := G.transferFrame u header dst
  let loc := G.pinLayout u ib hb sb
  ∃ (snap : BootSnapshot G u pin ext ib hb sb header dst wideStartup pub mac bank)
    (events : List (TeamRAM.Event W)) (ready : Bank W) (saved : Memory W),
    traceCost snap.events ≤ wideStartupBudget W count ∧ Runs pub mac readBroadcast snap.registers snap.mem events ready saved ∧
    traceCost events ≤ f.readTicks ∧ f.Stable (readings ready) ∧ (saved dst).val = 1 ∧
    (∀ i : Fin 31, saved ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
    (∀ i : Fin 81, saved ((pub 0).val+31+i.val) = extension i) ∧ JointHeader.FlatAt saved dst bits ∧
    ProfilePaths pinGeometry loc.guessWidth pub mac (Function.update ready 10 (saved dst)) saved ok clock dest words
      (fun guess after => ∀ i < fresh, after i = preparedMemory loc (extendGuess guess) saved loc.count i)

section

variable {reserve o b W : ℕ}
variable {R r literal d link inner n : ℕ} {Edge : Type}
variable (G : Wiring R r literal d link inner n Edge) (L : WireLayout (R+1) r link)
variable (t : Table (Fin reserve ⊕ Fin 0) o b)
variable (profile : Fin reserve → Bool) (decl : List Bool) (extra : ℕ)
local notation "bits" => profileHeader profile decl extra
local notation "table" => t
variable (extBits : Exterior R r link → Bool)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ib hb sb dst : ℕ)
local notation "loc" => G.pinLayout u ib hb sb
local notation "f" => G.transferFrame u L.header dst
local notation "F" => G.processorFields u pin extBits ib hb sb
variable (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (A : AdviceLayout)
variable (pre : List (Word W)) (old : Fin 81 → Word W) (fresh off ell : ℕ)
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extension" => Allocation.fields old fresh reserve (Table.size table) o b off ell
local notation "boot" => FiniteBoot.bootStripe A f (pre.length+81)
local notation "codeBits" => serialized (packet (w := W) fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (profileSources f))
variable (D : Packing.Directory.Layout) (head free : ℕ) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 3500 in
/-- Run the wide boot and common broadcast, then check the actual serialized
geometry table. The result retains all native register, header and low-memory
readbacks, for every returning private pin trace. -/
theorem wide_table_boot (length : (bits).length = L.header)
    (common : ∀ j, (L.exteriorEquiv extBits).broadcast j = headerBits bits length)
    (scalar : PacketFrame loc f A pre.length W (fun _ => 0) (operand pub)) (fit : (f).Fits W (pub 0).val)
    (count : A.count = (pre.length+81)*W) (bootRoom : A.offset+FiniteBoot.width A.count (f).processors ≤ (f).literal)
    (space : ExtendedFrame.Fits W (pub 0).val A.dst pre.length)
    (image : JointImage D head free boot st (serialized (pre++List.ofFn extension)) codeBits strings u.val F)
    (frameEnd : (pub 0).val+112 ≤ dst) (profileEnd : dst+1+reserve ≤ fresh)
    (width : b ≤ W) (positive : 0 < ell) (literalRoom : off+ell ≤ (f).literal)
    (capacity : GeometryOutput.packetCount reserve (table).size o b*W ≤ (f).processors*ell)
    (stop : Allocation.stop fresh reserve (table).size o b W < 2^W)
    (inputClear : PinClear loc 0 (F).header.length) (frameClear : PinClear loc (pub 0).val 112)
    (headerClear : PinClear loc dst (bits).length) (pinWidth : (loc).width ≤ (loc).count) (loopFit : LoopFits W loc) :
    let ok := GeometryOutput.validBit t (Sum.elim profile Fin.elim0)=true
    CheckedProfileBoot G u pin extBits ib hb sb L.header dst pub mac bank A.count extension bits ok
      ((pinSetup.slots+17*(loc).count+1)+GeometryAdviceRate.ticks (table).size reserve o b W) fresh
      (Allocation.dest fresh reserve (table).size o b) (nativeTableWords t profile) := by
  intro ok
  obtain ⟨snap,frame,extAt,coreAt,paid⟩ := wideBootSnapshot_fields G u pin extBits ib hb sb L.header dst pub mac bank A pre extension
    D head free st codeBits strings scalar fit count bootRoom space image
  have hw : 0 < W := by
    have bound : 1 < 2^W := (by omega : 1 ≤ (pub 0).val+112).trans_lt space.frameBound
    by_contra! bad; rw [Nat.eq_zero_of_le_zero bad] at bound; omega
  obtain ⟨events,ready,saved,read,time,stable,copied,values⟩ :=
    JointHeader.native_copy L G u pin extBits bits length common
      ib hb sb dst pub mac snap.registers snap.mem hw snap.input frame.broadcast fit
  have flat := flatAt_of_values hw saved dst bits values
  have mode := values ⟨0,by simp [profileHeader,padded]⟩
  have modeOne : (saved dst).val = 1 := by simpa [profileHeader,padded,NatState.ofWords,readings] using mode
  have keep (i : ℕ) (hi : i < dst) : saved i = snap.mem i := by
    apply Fin.ext
    exact (congrFun copied i).trans ((f).copied_before _ _ _ hi)
  have frameKeep (i : ℕ) (hi : i < 112) : saved ((pub 0).val+i) = snap.mem ((pub 0).val+i) := keep _ (by omega)
  have core (i : Fin 31) : saved ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) :=
    (frameKeep _ (by have := i.isLt; omega)).trans (coreAt i)
  have ext (i : Fin 81) : saved ((pub 0).val+31+i.val) = extension i :=
    (keep _ (by have := i.isLt; omega)).trans (extAt i)
  have seen : (F).ContainsInput saved := by
    have before : (F).header.length ≤ (pub 0).val := by rw [Pins.ProcessorFields.header_length,scalar.input_extent]; exact fit.input
    exact fun a ha => (keep _ (by omega)).trans (snap.input a ha)
  let rp : ReferencePacket W d := ⟨pre,extension,pin⟩
  let claims : Fin (R+1) → Fin 0 → ℕ := fun _ i => i.elim0
  have hp : ProfileOperands F f A rp pub (padded (evaluation (List.ofFn profile++decl) 0 claims) extra) saved := by
    refine ⟨seen,frame.congr (fun i hi => congrArg Fin.val (frameKeep i (by omega))),ext,?_⟩
    exact (profileHeader_eval (teams := R+1) profile decl extra) ▸ flat
  have alloc : ProfileAllocation F f rp pub D head free u.val boot (serialized (pre++List.ofFn extension)) strings table fresh off ell old :=
    ⟨image,rfl,fit,frameEnd,profileEnd,width,positive,literalRoom,capacity,stop⟩
  have headerClear' : PinClear loc dst (padded (evaluation (List.ofFn profile++decl) 0 claims) extra).length :=
    (profileHeader_eval (teams := R+1) profile decl extra) ▸ headerClear
  exact ⟨snap,events,ready,saved,paid,read,time,stable,modeOne,core,ext,flat,
    profile_paths_table t F f A rp pub mac (Function.update ready 10 (saved dst)) saved
      profile decl 0 extra claims hp D head free u.val boot (serialized (pre++List.ofFn extension)) strings
      fresh off ell old alloc inputClear frameClear headerClear' pinWidth loopFit⟩

end

variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V] {active reserve o b W : ℕ}
variable {R r literal d link inner n : ℕ} {Edge : Type}
variable (G : Wiring R r literal d link inner n Edge) (L : WireLayout (R+1) r link)
variable (history : VerifierNetwork.Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fits : active ≤ reserve)
variable (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool)
variable (profile : Fin reserve → Bool) (decl : List Bool) (extra : ℕ)
local notation "bits" => profileHeader profile decl extra
local notation "table" => geometryTable history order fits emit x
variable (extBits : Exterior R r link → Bool)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ib hb sb dst : ℕ)
local notation "loc" => G.pinLayout u ib hb sb
local notation "f" => G.transferFrame u L.header dst
local notation "F" => G.processorFields u pin extBits ib hb sb
variable (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (A : AdviceLayout)
variable (pre : List (Word W)) (old : Fin 81 → Word W) (fresh off ell : ℕ)
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extension" => Allocation.fields old fresh reserve (Table.size table) o b off ell
local notation "boot" => FiniteBoot.bootStripe A f (pre.length+81)
local notation "codeBits" => serialized (packet (w := W) fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (profileSources f))
variable (D : Packing.Directory.Layout) (head free : ℕ) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 3500 in
/-- The real wide boot and broadcast expose the canonical public profile at its physical
address and the exact geometry source words, retaining the original processor input. Every
return of the following actual pin and geometry code is characterized on that state. -/
theorem wide_profile_boot (length : (bits).length = L.header)
    (common : ∀ j, (L.exteriorEquiv extBits).broadcast j = headerBits bits length)
    (scalar : PacketFrame loc f A pre.length W (fun _ => 0) (operand pub)) (fit : (f).Fits W (pub 0).val)
    (count : A.count = (pre.length+81)*W) (bootRoom : A.offset+FiniteBoot.width A.count (f).processors ≤ (f).literal)
    (space : ExtendedFrame.Fits W (pub 0).val A.dst pre.length)
    (image : JointImage D head free boot st (serialized (pre++List.ofFn extension)) codeBits strings u.val F)
    (frameEnd : (pub 0).val+112 ≤ dst) (profileEnd : dst+1+reserve ≤ fresh)
    (width : b ≤ W) (positive : 0 < ell) (literalRoom : off+ell ≤ (f).literal)
    (capacity : GeometryOutput.packetCount reserve (table).size o b*W ≤ (f).processors*ell)
    (stop : Allocation.stop fresh reserve (table).size o b W < 2^W)
    (inputClear : PinClear loc 0 (F).header.length) (frameClear : PinClear loc (pub 0).val 112)
    (headerClear : PinClear loc dst (bits).length) (pinWidth : (loc).width ≤ (loc).count) (loopFit : LoopFits W loc) :
    let ok := validProfile order fits (fun q => history.eval (Sum.elim x q) (.inr ()) = true) profile
    CheckedProfileBoot G u pin extBits ib hb sb L.header dst pub mac bank A.count extension bits ok
      ((pinSetup.slots+17*(loc).count+1)+GeometryAdviceRate.ticks (table).size reserve o b W) fresh
      (Allocation.dest fresh reserve (table).size o b) (emittedWords history order fits emit x profile) := by
  intro ok
  obtain ⟨guard,words⟩ := geometry_semantics history order fits emit x profile
  simpa only [guard,words] using wide_table_boot G L table profile decl extra extBits u pin ib hb sb dst pub mac bank A
    pre old fresh off ell D head free strings length common scalar fit count bootRoom space image frameEnd profileEnd
    width positive literalRoom capacity stop inputClear frameClear headerClear pinWidth loopFit

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryChosenTableGeometry.lean
section

/-! # The chosen timed processor starts its explicitly supplied geometry table

The selected finite-ring reference packet carries the addresses of the history circuit.
The actual team literal installs its gate list, and the real boot prefix copies the trial
profile from the common exterior header. Every returning path of the pin and history
prefix is accounted for, including its private substituted bits, clock and emitted rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable {reserve o b gap : ℕ} (table : Table (Fin reserve ⊕ Fin 0) o b)
local notation "arena" => reader.startupArenaWith (n := n) (reg := reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + gap
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (D : Packing.Directory.Layout) (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {claimsDim : ℕ} (word : Fin reserve → Bool) (decl : List Bool) (countBits extra : ℕ)
variable (claims : Fin (teams+1) → Fin claimsDim → ℕ)
local notation "hdr" => JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) countBits claims) extra

open private sameWiringProgram samePinLayout sameTransferFrame from OAI.Computability.BorderVNP.PackedHistoryEvaluation

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- The real profile interpreter accepts exactly the checked words on any common-header exterior, before route verification. -/
theorem ChosenReader.profile_startupTableCommonWith (length : (hdr).length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits hdr length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve (table).size o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := GeometryOutput.validBit table (Sum.elim word Fin.elim0)=true
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks (table).size reserve o b W))
      (Allocation.dest fresh reserve (table).size o b) (nativeTableWords table word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  intro T B p pub G exterior F f initial ok
  have hdrLen : 1+reserve ≤ L.header := by
    rw [← length]; simp only [JointHeader.padded,List.length_append,JointHeader.evaluation_length,
      List.length_ofFn,List.length_replicate]; omega
  have positive : 0 < L.header := by omega
  have ceiling : (arena).next < 2^W := by
    apply lt_of_le_of_lt _ endFits
    unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp; omega
  have fitsAll := reader.arena_fitsWith physical P S fit valuation entry totals extWords L u positive copies ceiling
  obtain ⟨tr,z,mz,run,tc,_,post,image⟩ := reader.arena_header_startupCommonWith physical P S fit valuation entry totals extWords
    L D boot st bootBits geometryBits strings hdr length wire common u pin mac bank regions positive copies ceiling
  have frame : (pub 0).val = (arena).frame := B.frameBase_word (S.publicWords u) fitsAll.1
  have original : B = (arena).operands u (adviceOffsetWith physical r 32 reg W n) p :=
    reader.siteOperands_arenaWith physical P S fit valuation entry totals extWords L u
  have clear := arena_pin_clear arena u (adviceOffsetWith physical r 32 reg W n) p
  rw [← original] at clear
  let G₀ := wiringWith physical P S indexWidth link n e fit
  have prog : G.program = G₀.program :=
    (sameWiringProgram physical P T indexWidth fit).trans
      (sameWiringProgram physical P S indexWidth fit).symm
  have hl : G.pinLayout u B.layout.ibase B.layout.hbase B.layout.starbase = B.layout :=
    (samePinLayout G G₀ prog u B.layout.ibase B.layout.hbase B.layout.starbase).trans
      (show G₀.pinLayout u B.layout.ibase B.layout.hbase B.layout.starbase = B.layout from rfl)
  have hf : f = B.broadcast :=
    (sameTransferFrame G G₀ prog u L.header B.broadcastBase).trans
      (show G₀.transferFrame u L.header B.broadcastBase = B.broadcast from rfl)
  have cinput : PinClear B.layout 0 F.header.length := by
    rw [F.header_length,hl]
    exact clear.1
  have cframe : PinClear B.layout (pub 0).val 112 := frame ▸ clear.2.1
  have chdr : PinClear B.layout f.dst (hdr).length := length ▸ clear.2.2
  have before : f.dst+1+reserve ≤ (arena).next := by
    change (arena).broadcastBase+1+reserve ≤ (arena).next
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    change _ ≤ (arena).broadcastBase+L.header+(arena).count+(arena).count; omega
  have literal : (arena).literal = D.literal := by
    rw [← regions.literal]
    change entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1+a) = entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1)+a
    simp only [entryLiteral,Nat.add_assoc]
  have hw : 0 < W := by
    have one : 1 < 2^W := (by omega : 1 ≤ B.frameBase+112).trans_lt fitsAll.2.2.2.1.frameBound
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero] at one; omega
  have alloc : ProfileAllocation F f p pub D start a u.val boot (bootBits u) strings table
      fresh off ell (old u) := by
    refine ⟨image,rfl,?_,?_,before.trans (Nat.le_add_right _ _),width,?_,?_,?_,endFits⟩
    · rw [frame,hf]; exact fitsAll.2.1
    · rw [frame]; exact Nat.le_add_right _ _
    · exact lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..)
    · have bounded := regions.geomEnd.trans (Nat.sub_le ..)
      exact bounded.trans_eq literal.symm
    · exact GeometryAdviceRate.stripe_capacity _ fitsAll.2.1.procs
  have mode : (mz f.dst).val ≠ 0 := by
    have core : JointHeader.FlatAt mz f.dst
        (JointHeader.spelling (List.ofFn word++decl) (DiagonalTallyRAM.broadcast countBits claims)) := post.header.left
    have zero := core ⟨0,by simp [JointHeader.spelling]⟩
    have one : mz f.dst = DiagonalResidueRAM.word W 1 := by simpa [JointHeader.spelling] using zero
    rw [one,DiagonalResidueRAM.word_val _ _ (Nat.one_lt_two_pow hw.ne')]; decide
  have inside := profile_paths_table table F f B.advice p pub mac (Function.update z 10 (mz f.dst)) mz
    word decl countBits extra claims (ProfileOperands.from_boot post) D start a u.val boot (bootBits u) strings
    fresh off ell (old u) alloc
    ((congrArg (fun M => PinClear M 0 F.header.length) hl).mpr cinput)
    (by rw [hl]; exact cframe) (by rw [hl]; exact chdr)
    (by rw [hl]; exact fitsAll.2.2.2.2.2.2) (by rw [hl]; exact fitsAll.2.2.2.2.1)
  rw [hl] at inside
  exact ((inside.with_startup f run post.registers mode).mono
    (Nat.add_le_add_right (Nat.add_le_add_right tc _) _)).map_memory (fun _ _ mem =>
      ⟨tr,z,mz,run,post,fun i hi => mem i (hi.trans_le (Nat.le_add_right _ _))⟩)

/-- The complete startup, evaluation-mode dispatch, fresh substituted-index guess and guarded
history reader on the true joint signed site. The geometry is placed above the reserved
`gap` words, which accommodate the seven-word demand records. The statement starts with that site's genuine
RAM input image and accounts for every returning path of this evaluation prefix. -/
theorem ChosenReader.profile_startupTableWith (length : (hdr).length = L.header)
    (payload : Fin (teams+1) → Fin (teams+1) → ℕ → Bool) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve (table).size o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := JointHeader.exterior L hdr length payload
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := GeometryOutput.validBit table (Sum.elim word Fin.elim0)=true
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks (table).size reserve o b W))
      (Allocation.dest fresh reserve (table).size o b) (nativeTableWords table word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  exact reader.profile_startupTableCommonWith physical P S fit valuation entry totals old L table
    D boot bootBits strings word decl countBits extra claims length (JointHeader.exterior L hdr length payload)
    (JointHeader.exterior_header L hdr length payload) u pin mac bank regions copies width endFits

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryChosenReservedGeometry.lean
section

/-! # The chosen timed processor starts the gate-padded geometry circuit

The selected finite-ring reference packet carries the addresses of the history circuit.
The actual team literal installs its gate list, and the real boot prefix copies the trial
profile from the common exterior header. Every returning path of the pin and history
prefix is accounted for, including its private substituted bits, clock and emitted rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V] {active reserve o b gap : ℕ}
variable (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fits : active ≤ reserve)
variable (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool)
variable (gateCeiling : ℕ) (gateFit : (geometryTable history order fits emit x).size ≤ gateCeiling)
local notation "arena" => reader.startupArenaWith (n := n) (reg := reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + gap
local notation "table" => reservedGeometryTable history order fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (D : Packing.Directory.Layout) (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {claimsDim : ℕ} (word : Fin reserve → Bool) (decl : List Bool) (countBits extra : ℕ)
variable (claims : Fin (teams+1) → Fin claimsDim → ℕ)
local notation "hdr" => JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) countBits claims) extra

private theorem profilePaths_eq {w count size : ℕ} {body : Code} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w}
    {resident : (Fin count → Bool) → Memory w → Prop} {p q : Prop} {t t' d d' : ℕ} {f g : Fin size → ℕ}
    (run : ProfilePaths body count pub mac bank mem p t d f resident)
    (guard : p ↔ q) (clock : t=t') (base : d=d') (words : f=g) :
    ProfilePaths body count pub mac bank mem q t' d' g resident := by
  rw [← propext guard,← clock,← base,← words]
  exact run

include gateFit in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- On any exterior carrying this common broadcast, the native pin and geometry
reader returns exactly at the accepted padded words. The other wires are arbitrary. -/
theorem ChosenReader.profile_startupReservedCommonWith (length : (hdr).length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits hdr length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := validProfile order fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks gateCeiling reserve o b W))
      (Allocation.dest fresh reserve gateCeiling o b) (emittedWords history order fits emit x word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  intro T B p pub G exterior F f initial ok
  have size : (table).size=gateCeiling := (geometryTable history order fits emit x).reserve_size gateCeiling gateFit
  have endFits' : Allocation.stop fresh reserve (table).size o b W < 2^W := by rw [size]; exact endFits
  have run := reader.profile_startupTableCommonWith physical P S fit valuation entry totals old L table
    D boot bootBits strings word decl countBits extra claims length wire common u pin mac bank regions copies width endFits'
  obtain ⟨guard,rows⟩ := reserved_semantics history order fits emit x gateCeiling word
  change (GeometryOutput.validBit table (Sum.elim word Fin.elim0)=true ↔ ok) at guard
  exact profilePaths_eq run guard
    (congrArg (fun k => jointBudget p.bits.length W+f.readTicks+2+
      ((pinSetup.slots+17*B.layout.count+1)+GeometryAdviceRate.ticks k reserve o b W)) size)
    (congrArg (fun k => Allocation.dest fresh reserve k o b) size) rows

include gateFit in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- The complete startup, evaluation-mode dispatch, fresh substituted-index guess and guarded
history reader on the true joint signed site. The geometry is placed above the reserved
`gap` words, which accommodate the seven-word demand records. The statement starts with that site's genuine
RAM input image and accounts for every returning path of this evaluation prefix. -/
theorem ChosenReader.profile_startupReservedWith (length : (hdr).length = L.header)
    (payload : Fin (teams+1) → Fin (teams+1) → ℕ → Bool) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := JointHeader.exterior L hdr length payload
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := validProfile order fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks gateCeiling reserve o b W))
      (Allocation.dest fresh reserve gateCeiling o b) (emittedWords history order fits emit x word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  exact reader.profile_startupReservedCommonWith physical P S fit valuation entry totals old L history
    order fits emit x gateCeiling gateFit D boot bootBits strings word decl countBits extra claims length
    (JointHeader.exterior L hdr length payload) (JointHeader.exterior_header L hdr length payload)
    u pin mac bank regions copies width endFits

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryChosenProjectedReserved.lean
section

/-! # Decoding the augmented public program on an arbitrary shared-header exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open Shortening Adaptive Packing Epoch.Round RoutingISA.Evaluator
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open private PinClear.read from OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable [NeZero dim] {sched : Normalized.SiteSchedule paid} {level rounds : ℕ}
    {PortName X : Type} [Fintype PortName] [Fintype X] {bits : PortName → ℕ} {shape : ℕ → Shape}
    {PinsW : ℕ → Type} [∀ j, Fintype (PinsW j)] {deep : sched.floor+1+sched.drop*rounds ≤ level}
    {good : ∀ j, EnrichedOuter.State sched level PortName bits shape PinsW j → Prop}
    {InnerW : ℕ → ℕ → Type} [∀ j i, Fintype (InnerW j i)] {ww : ℕ → ℕ → ℕ}
    (M : EnrichedOuter.Machine deep good InnerW ww)
    (leaf : Admissible good 0) (bottom : Frame X (PinsW 0)) (x : X → Bool) (input : bottom.eval x = leaf.val.words)
    {reserve o b : ℕ} (widths : ℕ → ℕ) (order : ∀ j, EnrichedOuter.Machine.Guess sched level ww j ≃ Fin (widths j))
    (fits : broadcastWidth (fan sched) widths rounds ≤ reserve)
    {A : ℕ → Type} [∀ j, Fintype (A j)] (pick : ∀ j, PinsW j → A j)
    (aug : Steps (fan sched) rounds A (EnrichedOuter.Machine.Guess sched level ww))
    (project : StepsProject pick aug M.steps)
    (front : Frame X (A 0)) (front_eq : front.eval x ∘ pick 0 = bottom.eval x)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ A rounds) (Fin o × Fin b))
variable (D : Packing.Directory.Layout)
local notation "history" => PackedHistoryCircuit.compile aug rounds le_rfl (repeatLeaf (fan sched) front rounds)
local notation "slots" => broadcastOrder (fan sched) widths order rounds
local notation "nativeCode" => M.nativeCode leaf bottom x input widths order fits
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + 7*D.candidates
variable (gateCeiling : ℕ)
local notation "table" => reservedGeometryTable history slots fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {claimsDim : ℕ} (word : Fin reserve → Bool) (decl : List Bool) (countBits extra : ℕ)
variable (claims : Fin (teams+1) → Fin claimsDim → ℕ)
local notation "hdr" => JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) countBits claims) extra

include project front_eq in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- The augmented geometry program accepts precisely the original public history codes,
even on an arbitrary assignment of the other exterior wires. All its physical
pin guesses, retained boot operands and terminal RAM rows belong to the same
history as the one decoded from the common header. -/
theorem ChosenReader.projected_profile_startupReservedCommonWith
    (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling) (length : (hdr).length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits hdr length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let returned := Returns (Evaluator.withStartup pinGeometry) pub mac bank initial
    let time := jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
      GeometryAdviceRate.ticks gateCeiling reserve o b W)
    let dest := Allocation.dest fresh reserve gateCeiling o b
    (Nonempty returned ↔ ∃! q, (nativeCode q).val = word) ∧
    ∀ q, (nativeCode q).val = word → ∃ paths : (Fin B.layout.guessWidth → Bool) ≃ returned, ∀ guess,
      let out := paths guess
      let mem := out.val.2.2
      out.val.1.flatMap TeamRAM.Event.choices = List.ofFn guess ∧ traceCost out.val.1 ≤ time ∧ signedWeight out.val.1 = 1 ∧
      (∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, mem i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) ∧
      JointHeader.FlatAt mem f.dst hdr ∧
      (∃ passed, (nativeCode).symm ⟨profileRAM mem f.dst,passed⟩ = q) ∧
      ∀ i, readings mem (dest+i.val) = ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x word) (output aug rounds le_rfl (repeatLeaf (fan sched) front rounds) x (M.packBits leaf rounds le_rfl q))) (i,j)) := by
  intro T B p pub G exterior F f initial returned time dest
  have program := reader.profile_startupReservedCommonWith (gap := 7*D.candidates) physical P S fit valuation entry totals old L history
    slots fits emit x gateCeiling gateFit D boot bootBits strings word decl countBits extra claims length wire common u pin mac bank regions copies width endFits
  obtain ⟨accept,outputs⟩ := M.projected_native_profile_outputs leaf bottom x input widths order fits pick aug project front front_eq emit word
    (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial time dest program
  refine ⟨accept,fun q eqn => ?_⟩
  obtain ⟨E,hE⟩ := outputs q eqn
  refine ⟨E,fun guess => ?_⟩
  obtain ⟨bitsEq,ticks,sign,post,rows⟩ := hE guess
  obtain ⟨tr,z,saved,run,bootState,memEq⟩ := post
  have original := reader.siteOperands_arenaWith physical P S fit valuation entry totals extWords L u
  have clear := (arena_pin_clear arena u (adviceOffsetWith physical r 32 reg W n) p).2.2
  rw [← original] at clear
  have chdr : PinClear B.layout f.dst (hdr).length := length ▸ clear
  have before : f.dst+(hdr).length ≤ (arena).next := by
    rw [length]
    change (arena).broadcastBase+L.header ≤ (arena).next
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    exact Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)
  have copy : JointHeader.FlatAt (E guess).val.2.2 f.dst hdr := fun i =>
    (memEq (f.dst+i.val) (by have h := i.isLt; omega)).trans
      ((PinClear.read chdr (Pins.extendGuess guess) saved i.val i.isLt).trans (bootState.header i))
  have hw : 0<W := by
    have ceiling : (arena).next < 2^W := by
      apply lt_of_le_of_lt _ endFits
      unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp
      omega
    have one : 1 ≤ (arena).next := by rw [StartupArena.next_eq]; omega
    by_contra! h
    have power := one.trans_lt ceiling
    rw [Nat.eq_zero_of_le_zero h] at power
    omega
  have copyQ := copy
  rw [← eqn] at copyQ
  have decoded := M.copied_profile_RAM leaf bottom x input widths order fits hw q decl claims copyQ
  exact ⟨bitsEq,ticks,sign,⟨tr,z,saved,run,bootState,memEq⟩,copy,decoded.1,rows⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end
