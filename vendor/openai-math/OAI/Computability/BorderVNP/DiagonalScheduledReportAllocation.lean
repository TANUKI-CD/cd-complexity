-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.TransmissionStartupArena
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.CellCQFListMapCost
import OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec
import OAI.Computability.BorderVNP.PackedGridPadding
import OAI.Computability.BorderVNP.PackedHistogramWords
import OAI.Computability.BorderVNP.PackedBankPacket
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection
import OAI.Computability.BorderVNP.PackedBottomGridBank
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

-- OAI/Computability/BorderVNP/DiagonalNativeEvalPacket.lean
section

/-! # The evaluation tag on the genuine joint-packet processor header

After the fixed boot, literal gathering and extended-frame decode, the common tag is
read from the true shared exterior input. A disagreeing broadcast has no native paths.
A common positive tag invokes the evaluation branch with its true remaining clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped BigOperators Classical
open private linked_iff withoutAccept from OAI.Computability.BorderVNP.TransmissionStartupArena
open private copied_pinFrame from OAI.Computability.BorderVNP.DiagonalNativeBroadcastUnit

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- The physical broadcast setup sees the same real exterior words as the initialized
processor header, and every reference word in its prefix is a genuine bit. -/
theorem Wiring.broadcast_input (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (m : Memory w) (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    {base : ℕ} (fit : (G.transferFrame u header dst).Fits w base) :
    let f := G.transferFrame u header dst
    let F := G.processorFields u pin ext ibase hbase starbase
    f.ReferenceBits (readings m) ∧ ∀ v < f.teams, v ≠ f.team → ∀ j < f.capacity,
      readings m (f.addr v j) = readings (processorMemory F w) (f.addr v j) := by
  intro f F
  have hw : 0 < w := by
    by_contra! hz
    obtain rfl := Nat.eq_zero_of_le_zero hz
    have := fit.frame
    have := fit.out
    simp at *; omega
  have hp := f.partner_spec fit.three
  let partner : Fin (R+1) := ⟨f.partner,hp.2⟩
  have ne : u ≠ partner := fun he => hp.1 (congrArg Fin.val he.symm)
  refine ⟨?_,?_⟩
  · intro j hj
    have h := hj.trans_le fit.cap
    let pos : Fin (r*link) := ⟨j,by simpa [Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using h⟩
    exact (G.read_exterior_val hw u partner ne pin ext ibase hbase starbase m physical pos).trans_lt (Bool.toNat_lt _)
  · intro v hv hd j hj
    let v' : Fin (R+1) := ⟨v,hv⟩
    have hne : u ≠ v' := fun he => hd (congrArg Fin.val he.symm)
    let pos : Fin (r*link) := ⟨j,by simpa [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using hj⟩
    exact (G.read_exterior_val hw u v' hne pin ext ibase hbase starbase m physical pos).trans
      (G.read_exterior_val hw u v' hne pin ext ibase hbase starbase (processorMemory F w) (F.containsInput_initial w) pos).symm

namespace ProcessorSlots

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 4000 in
/-- The fully initialized evaluator either rejects a disagreeing physical broadcast or
continues from the actual post-copy state. On tag one, the value is the evaluation
body's finite signed path sum at the exact residual clock. The unchanged physical inputs,
preserved scalar fields and copy of the header are available for that continuation. -/
theorem jointPacket_eval_valueCoreWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 →
    jointBudget A.count w + f.readTicks + 2 ≤ ticks →
    (¬ f.Agrees (readings initial) → value = 0) ∧
    (f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks + 2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        (∀ i : Fin 31, booted ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      value = boundedValue eval pub mac b mb (ticks-used) burst clock) := by
  intro G L F f p initial value scalar fits adv ex off count star one allowance
  obtain ⟨pre,z,mz,start,ct,_,phys,packet,extended,entry,ref,core⟩ := jointPacket_run_coreWith physical P S pack link n e fit u
    pin ext ibase hbase starbase pub mac s f A scalar fits adv ex off count star
  obtain ⟨bits,real⟩ := G.broadcast_input u pin ext ibase hbase starbase header dst mz phys fits
  have partner := f.partner_spec fits.three
  have eq (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (i : ℕ) (hi : i < f.header) :=
    real v hv hd i (hi.trans_le fits.cap)
  have agrees : f.Agrees (readings mz) ↔ f.Agrees (readings initial) :=
    forall_congr' fun v => forall_congr' fun hv => forall_congr' fun hd =>
      forall_congr' fun i => forall_congr' fun hi => by rw [eq v hv hd i hi,eq _ partner.2 partner.1 i hi]
  have test := readBroadcast_test f pub mac z mz packet.broadcast fits bits
  constructor
  · intro bad
    have empty : IsEmpty (NativePath (processorMachine (withStartup eval) pub mac s F) ticks burst clock) := by
      constructor
      intro x
      obtain ⟨⟨b,mb,r⟩,_⟩ := (Code.execute_iff_runs (withoutAccept he)).mp x.property.1
      obtain ⟨_,_,_,_,_,first,tail⟩ := Runs.seq_iff.mp (linked_iff.mp r)
      obtain ⟨_,rfl,rfl⟩ := start.unique_of_deterministic (by decide) first
      obtain ⟨_,_,_,_,_,bc,_⟩ := Runs.seq_iff.mp tail
      exact bad (agrees.mp (test.sound bc).1)
    simp [value,nativeValue]
  · intro good
    obtain ⟨hs,b,mb,bc,cap,stable,copy⟩ := test.complete (agrees.mpr good)
    change readings mb = f.copied (readings mz) f.header at copy
    have dest (j : ℕ) (hj : j < f.header) : readings mb (f.dst+j) = readings initial (f.addr f.partner j) := by
      rw [copy,f.copied_at _ hj,eq _ partner.2 partner.1 j hj]
    have nonzero : (mb f.dst).val ≠ 0 := by
      have h := dest 0 fits.branch
      simpa only [Nat.add_zero,readings] using h.trans_ne one
    have used : pre.length+hs.length+2 ≤ jointBudget A.count w + f.readTicks + 2 := by
      have pLen := start.deterministic_cost (by decide)
      have bLen := bc.deterministic_cost (by decide)
      omega
    have fh : F.header.length ≤ (pub 0).val := by
      rw [F.header_length,scalar.input_extent]
      exact fits.input
    have live : F.ContainsInput mb := by
      intro a ha
      have before : a < f.dst := (ha.trans_le fh).trans_le (by have := fits.frame; omega)
      apply Fin.ext
      change readings mb a = _
      rw [copy,f.copied_before _ _ _ before]
      exact congrArg Fin.val (phys a ha)
    have frame : Frame L (readings pub) (readings mb) := copy ▸ copied_pinFrame f L fits packet.pins
    refine ⟨pre.length+hs.length+2, Function.update b 10 (mb f.dst), mb, used, live, frame, dest,
      ⟨mz,packet,extended,entry,ref,core,copy⟩,?_⟩
    have val := startup_selected_value f eval F s start bc stable he ticks burst clock (used.trans allowance)
    simpa only [selected,ite_eq_right nonzero] using val

/-- The same signed native value with the selected pin and certificate readback. -/
theorem jointPacket_eval_valueWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 →
    jointBudget A.count w + f.readTicks + 2 ≤ ticks →
    (¬ f.Agrees (readings initial) → value = 0) ∧
    (f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks + 2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      value = boundedValue eval pub mac b mb (ticks-used) burst clock) := by
  intro G L F f p initial value scalar fits adv ex off count star one allowance
  have full := jointPacket_eval_valueCoreWith physical P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval he ticks burst clock scalar fits adv ex off count star one allowance
  refine ⟨full.1,fun good => ?_⟩
  obtain ⟨used,b,mb,cap,inp,frame,dest,⟨booted,pf,ef,entry,ref,_,copy⟩,result⟩ := full.2 good
  exact ⟨used,b,mb,cap,inp,frame,dest,⟨booted,pf,ef,entry,ref,copy⟩,result⟩

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem jointPacket_eval_value (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 →
    jointBudget A.count w + f.readTicks + 2 ≤ ticks →
    (¬ f.Agrees (readings initial) → value = 0) ∧
    (f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks + 2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      value = boundedValue eval pub mac b mb (ticks-used) burst clock) :=
  jointPacket_eval_valueWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval he ticks burst clock

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeModes.lean
section

/-! # Agreement of the physical branch tag in the global signed contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator ProcessorSlots
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool)

/-- Original input image at the team, before the common prefix is copied. -/
noncomputable abbrev modeMemory (u : Fin (R+1)) : Memory w :=
  processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w

/-- Tag read from the team's designated reference partner. -/
noncomputable def modeTag (u : Fin (R+1)) : ℕ :=
  let f := G.transferFrame u (args u).header (args u).dst
  readings (modeMemory (w := w) G args pin ext u) (f.addr f.partner 0)

/-- If two teams have both accepted the common-prefix guard, their native
branch instructions necessarily read the same tag on the shared link. -/
theorem modeTag_eq {u v : Fin (R+1)} {bu bv : ℕ}
    (fu : (G.transferFrame u (args u).header (args u).dst).Fits w bu)
    (fv : (G.transferFrame v (args v).header (args v).dst).Fits w bv)
    (hu : (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u)))
    (hv : (G.transferFrame v (args v).header (args v).dst).Agrees (readings (modeMemory (w := w) G args pin ext v))) :
    modeTag (w := w) G args pin ext u = modeTag (w := w) G args pin ext v := by
  by_cases same : u = v
  · exact congrArg (modeTag (w := w) G args pin ext) same
  let zero : Fin (r*link) := ⟨0,Nat.mul_pos fu.procs fu.width⟩
  let A := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let B := G.processorFields v pin ext (args v).ibase (args v).hbase (args v).starbase
  have cross := G.read_exterior_swap u v same pin ext _ _ _ _ _ _
    (processorMemory A w) (processorMemory B w) (A.containsInput_initial w) (B.containsInput_initial w) zero
  exact (hu v v.isLt (fun eq => same (Fin.ext eq.symm)) 0 fu.branch).symm.trans
    ((congrArg Fin.val cross).trans (hv u u.isLt (fun eq => same (Fin.ext eq)) 0 fv.branch))

/-- Every incident block checked by a successful unit computation is zero
at every prefix position, so the broadcast guard has accepted. -/
theorem mode_agrees_of_unit {u : Fin (R+1)} {base : ℕ} (advised : Fin d → Bool)
    (fit : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (unit : LocalUnit u pin advised ext) :
    (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u)) := by
  let f := G.transferFrame u (args u).header (args u).dst
  let F := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  have hw : 0 < w := by
    by_contra! hz
    obtain rfl := Nat.eq_zero_of_le_zero hz
    have := fit.frame
    have := fit.out
    simp at *; omega
  have zero (v j : ℕ) (hv : v < f.teams) (hne : v ≠ f.team) (hj : j < f.header) :
      readings (modeMemory (w := w) G args pin ext u) (f.addr v j) = 0 := by
    let v' : Fin (R+1) := ⟨v,hv⟩
    have ne : u ≠ v' := fun eq => hne (congrArg Fin.val eq.symm)
    let i : Fin (r*link) := ⟨j,by simpa only [BroadcastFrame.capacity,Wiring.transferFrame,Nat.mul_comm] using hj.trans_le fit.cap⟩
    have eq := G.read_exterior_val hw u v' ne pin ext _ _ _ (processorMemory F w) (F.containsInput_initial w) i
    exact eq.trans (by rw [unit.1 v' ne i.divNat i.modNat]; rfl)
  intro v hv ne j hj
  exact (zero v j hv ne hj).trans (zero f.partner j (f.partner_spec fit.three).2 (f.partner_spec fit.three).1 hj).symm

private theorem product_modes (tag : Fin (R+1) → ℕ) (v : Fin (R+1) → ℤ)
    (agree : ∀ i j, v i ≠ 0 → v j ≠ 0 → tag i = tag j) :
    (∏ i, v i) = (∏ i, if tag i = 0 then v i else 0) + (∏ i, if tag i = 0 then 0 else v i) := by
  by_cases zero : ∃ i, v i = 0
  · obtain ⟨i,hi⟩ := zero
    have a : (if tag i = 0 then v i else 0) = 0 := by simp [hi]
    have b : (if tag i = 0 then 0 else v i) = 0 := by simp [hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi,Finset.prod_eq_zero (Finset.mem_univ i) a,
      Finset.prod_eq_zero (Finset.mem_univ i) b,zero_add]
  · have live : ∀ i, v i ≠ 0 := not_exists.mp zero
    have same (i : Fin (R+1)) : tag i = tag 0 := agree i 0 (live i) (live 0)
    by_cases unit : tag 0 = 0
    · simp [same,unit]
    · simp [same,unit]

/-- Split the complete exterior contraction into its all-unit and all-evaluation
products. A mixed tuple has a zero team contribution by the actual link reads,
even when the proposed exterior assignment disagrees between different blocks. -/
theorem sum_mode_products (args : Fin (R+1) → UnitAddresses)
    (base : Fin (R+1) → ℕ) (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (value : (Exterior R r link → Bool) → Fin (R+1) → ℤ)
    (guarded : ∀ ext u, value ext u ≠ 0 →
      (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u))) :
    (∑ ext, ∏ u, value ext u) =
      (∑ ext, ∏ u, if modeTag (w := w) G args pin ext u = 0 then value ext u else 0) +
      (∑ ext, ∏ u, if modeTag (w := w) G args pin ext u = 0 then 0 else value ext u) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ext _
  exact product_modes _ _ fun u v hu hv =>
    modeTag_eq G args pin ext (fit u) (fit v) (guarded ext u hu) (guarded ext v hv)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeRootProduct.lean
section

/-! # The positive common-tag branch on the actual physical signed processor input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open BorderVNP.Cube BorderVNP.Cube.Tally CellMacro.Generator
open scoped BigOperators Classical

variable {dim box lanes selectors symbols R r w a d : ℕ}
variable (physical : Program) (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)

/-- On a common positive exterior tag, the fully initialized signed processor reduces at its
true remaining clock to the product of actual packed cell weights and the staged residue value.
The continuation has the copied common header, both live pin and reference banks, and all
81 extended words available for certifying its actual directory and phase charges. -/
theorem jointPacket_signed_productWith (link n e : ℕ) (fit : fitsWith physical 64 32 r w a R link n e)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (header dst ibase hbase starbase : ℕ) (pub : Arg → Word w) (s : Bank w) (A : AdviceLayout)
    (gen : Fragment IO) (limit burst : ℕ) (hn : 1 ≤ n) (cap : TeamScales.width n (1/2) ≤ burst) :
    let P := (signedProgram id).program
    let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (signedProgram id) pub mac s F) limit burst (n^25)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r 32 64 w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 → jointBudget A.count w + f.readTicks+2 ≤ limit →
    f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks+2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        (∀ i : Fin 31, booted ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      ∀ {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n mac) b mb)
        (window : SignedStageWindow id pub mac gen n b mb pins used limit),
        letI (i : Fin k → Bool) := @Fintype.ofFinite (SignedPreps id pub mac gen n b mb pins i)
          (window.preparationFinite id pub mac gen n b mb pins i)
        ∀ (C : ∀ i (prep : SignedPreps id pub mac gen n b mb pins i), GeneratedCells gen n pub prep.val.2.2),
        (pub 0).val+15 < 2^w →
        (∀ i (prep : SignedPreps id pub mac gen n b mb pins i), let frame := CellDispatch.Frame.ofMemory pub prep.val.2.2
          frame.base+3*frame.count ≤ 2^w) →
        value = ∑ i : Fin k → Bool, ∑ prep : SignedPreps id pub mac gen n b mb pins i,
          pathWeight prep.val.1 * ((C i prep).product * tallyValue pub (install gen n mac)
            (cellBank pub (install gen n mac) prep.val.2.1 prep.val.2.2) prep.val.2.2 signedOccurrences
            signedOccurrences_deterministic) := by
  intro P mac G L F f p initial value scalar physicalRoom advice extended offset count star tag time good
  have result := jointPacket_eval_valueCoreWith physical P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A (signedBody id) (signedBody_withoutAccept id) limit burst (n^25) scalar physicalRoom advice
    extended offset count star tag time
  obtain ⟨used,b,mb,spent,input,frame,copy,boot,valueEq⟩ := result.2 good
  refine ⟨used,b,mb,spent,input,frame,copy,boot,?_⟩
  intro k pins window C hf room
  have macEq : mac = install gen n mac := siteLibrary_installed gen n
  apply valueEq.trans
  conv_lhs => arg 3; rw [macEq]
  exact signedBody_bounded_product id pub mac gen n b mb pins window hn burst cap hf room C

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSparseContinuation.lean
section

/-! # The positive native continuation with physical sparse exterior packets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM CellSparse CellDispatch

/-- Build the true typed source used by the positive branch from stored seven-word
tasks and the private sparse-exterior routine. Each physical burst contains the
supplied intervals and reports. The semantic cell reads the restored zero-filled
logical coordinates throughout its original signed instruction stream. -/
noncomputable def TypedRowsAt.ofSparseRows {w n table count : ℕ} (pub : Arg → Word w) (m : Memory w)
    (tasks : ℕ → TypedBatch.Task) (D : ℕ → Directory) (privateWires : ℕ → ℕ) (external : ℕ → SparseExterior.Field)
    (frame : (pub 0).val+90 < 2^w) (width : (m ((pub 0).val+30)).val=w)
    (base : (m ((pub 0).val+89)).val=table) (len : (m ((pub 0).val+90)).val=count) (space : table+7*count ≤ 2^w)
    (allocated : TypedBatch.Allocated w table count tasks)
    (stored : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (taskRoom : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w)
    (control : TypedBatch.ControlLayout pub m tasks count)
    (directory : let f := Frame.ofMemory pub m
      f.base+3*f.count ≤ 2^w)
    (placed : TypedBatch.PlacedRows pub m tasks count n (fun i => ⟨D i,privateWires i,(external i).bytes⟩))
    (valid : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      (D i).ProfileWidths ∧ SparseExterior.clock w (D i) (privateWires i) (external i) ≤ n^25) :
    TypedRowsAt SparseExterior.driver n pub m where
  table := table
  count := count
  tasks := tasks
  cells i := ⟨D i,privateWires i,(external i).values⟩
  payload i := Packet.input (D i) (privateWires i) (external i).bytes
  frame := frame
  width := width
  base := base
  len := len
  space := space
  allocated := allocated
  stored := stored
  taskRoom := taskRoom
  control := control
  directory := directory
  packed := SparseExterior.packedRows D privateWires external (by
    by_contra! z
    have wz : w=0 := by omega
    have top : 90 < 2^w := by omega
    rw [wz,pow_zero] at top
    omega) placed allocated (fun i hi => (taskRoom i hi).2) control valid

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridFineCapacity.lean
section

/-! # Public per-copy capacity for the initial site's private bank

Each guessed internal or supplied crossing wire has at least one real endpoint at
the cell. A supplied external bit has its own attached vertex. Their combined compact
length is at most three times the number of retained trivalent vertices. Public block
capacities and the fixed route congestion bound therefore suffice for every copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing CellAddresses Finset
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] (N : Network D P (fun _ => 1))
variable {C : Type} (cell : N.Site → C) (c : C)

private abbrev Endpoint := P ⊕ N.Edge × Bool

private def endpoint : Endpoint N → N.Site :=
  Sum.elim N.attach (fun eb => if eb.2 then N.dst eb.1 else N.src eb.1)

private noncomputable def endpointAt :
    N.InsideEdge cell c ⊕ Supplied N cell c → {e : Endpoint N // cell (endpoint N e) = c}
  | .inl e => ⟨.inr (e.val,false),e.property.1⟩
  | .inr (.inl e) =>
    if hs : cell (N.src e.val.val) = c then ⟨.inr (e.val.val,false),hs⟩
    else ⟨.inr (e.val.val,true),e.property.resolve_left hs⟩
  | .inr (.inr p) => ⟨.inl p.val,p.property⟩

omit [Fintype P] in
private theorem endpointAt_inj : Function.Injective (endpointAt N cell c) := by
  let key : Endpoint N → P ⊕ N.Edge := Sum.elim Sum.inl (fun e => Sum.inr e.1)
  have hk (z : N.InsideEdge cell c ⊕ Supplied N cell c) :
      key (endpointAt N cell c z).val = (match z with
        | .inl e => .inr e.val
        | .inr (.inl e) => .inr e.val.val
        | .inr (.inr p) => .inl p.val) := by
    rcases z with z | (z | z)
    · rfl
    · by_cases hs : cell (N.src z.val.val) = c <;> simp [endpointAt,hs,key]
    · rfl
  rintro (a | (a | a)) (b | (b | b)) h <;> have he := congrArg (key ∘ Subtype.val) h <;>
    simp only [Function.comp_apply,hk,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq] at he ⊢
  · exact Subtype.ext he
  · exact False.elim (b.val.property (he ▸ a.property.1.trans a.property.2.symm))
  · exact False.elim (a.val.property (he.symm ▸ b.property.1.trans b.property.2.symm))
  · exact Subtype.ext (Subtype.ext he)
  · exact Subtype.ext he

/-- The fine cell bank stores each guessed and supplied bit at most once per actual
incident endpoint. Thus every trivalent routed cell fits into three words per fine site. -/
theorem stride_le_sites (tri : N.Trivalent) :
    GridBoxes.stride N cell c ≤ 3 * Fintype.card {v : N.Site // cell v = c} := by
  let S := univ.filter fun v => cell v = c
  have hu (p : Supplied N cell c) : suppliedWidth N cell c p = 1 := by
    rcases p with e | p
    · exact tri.1 _
    · rfl
  have hsize : GridBoxes.stride N cell c = Fintype.card (N.InsideEdge cell c ⊕ Supplied N cell c) := by
    simp only [GridBoxes.stride,guessedSize,suppliedSize,tri.1,hu,sum_const,card_univ,nsmul_eq_mul,
      mul_one,Fintype.card_sum,Nat.cast_id]
  rw [hsize]
  apply (Fintype.card_le_of_injective _ (endpointAt_inj N cell c)).trans
  have hf := sum_card_fiberwise_eq_card_filter (univ : Finset (Endpoint N)) S (endpoint N)
  simp only [S,mem_filter,mem_univ,true_and] at hf
  rw [Fintype.card_subtype,← hf]
  have hdeg (v : N.Site) : (univ.filter fun e => endpoint N e = v).card ≤ 3 := tri.2 v
  calc
    _ ≤ ∑ _v ∈ S, 3 := sum_le_sum fun v _ => hdeg v
    _ = _ := by simp [S,Fintype.card_subtype,Nat.mul_comm]

variable {G J : Type} [Group G] [Fintype G] {step : J → G} {invStep : ∀ j, ∃ i, step i = (step j)⁻¹}
    {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots) {s h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N (N.slotPlace input inject order slots fit) step invStep
      (endpointBudget slots s (Fintype.card G)) h)

/-- Uniform public upper bound on the number of actual retained vertices, also an
upper bound on the number of named unary positions in this one-copy cell. -/
def siteCapacity (V slots s h : ℕ) := blockWidth slots V + blockWidth s V +
  (8*(endpointBudget slots s V)*(h+1) + Nat.clog 2 V)

omit [Fintype P] in
/-- Ordered initial placement and all private route choices meet the same integral cap. -/
theorem routed_capacity (hv : Fintype.card N.Site ≤ s) (g : G) :
    Fintype.card {v : (N.subdivide (wireRoutes position r)).Site // GridPlacement.cell position r v = g} ≤
      siteCapacity (Fintype.card G) slots s h := by
  rw [routed_site_count]
  apply Nat.add_le_add (occupancy_slots N input inject order slots fit hv g) (r.visits g)

/-- The complete live per-copy bank fits in this public capacity before private staging
or reported-use suffixes are attached. -/
theorem routed_stride (tri : N.Trivalent) (hv : Fintype.card N.Site ≤ s) (g : G) :
    GridBoxes.stride (N.subdivide (wireRoutes position r)) (GridPlacement.cell position r) g ≤
      3*siteCapacity (Fintype.card G) slots s h :=
  (stride_le_sites _ _ g (N.trivalent_subdivide tri _)).trans (Nat.mul_le_mul_left 3
    (routed_capacity N input inject order slots fit position r hv g))

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridWitnessBudget.lean
section

/-! # Public capacities for the fixed private verifier in every actual seed-grid cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

/-- Uniform capacity for old and inserted fine sites, in terms of the public
deck and batch parameters alone. -/
noncomputable def seedSiteCapacity (n r q depth : ℕ) :=
  siteCapacity (Fintype.card (Fin q → Deck (depth+2))) (r*n) (batchVolume n r) (q*(1+3*depth^3))

namespace WiredWitness

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance witnessBudgetDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- All old verifier vertices and all equality hops stored in the named cell fit
in the published one-copy factor capacity. -/
theorem seed_sites_le (c : Fin q → Deck (depth+2)) :
    Fintype.card {v : ((wiredFine G d D W.trees).subdivide (wireRoutes position W.route)).Site //
      cell position W.route v = c} ≤ seedSiteCapacity n r q depth :=
  routed_capacity (wiredFine G d D W.trees) finProdFinEquiv (wiredLayout G d W.trees).distinct_input_leaves
    order (r*n) _ position W.route ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans W.volume)) c

/-- The actual guessed and supplied per-copy bit lanes of the sparse box fit in
three times the same public capacity, independent of private route choices. -/
theorem seed_stride_le (c : Fin q → Deck (depth+2)) :
    GridBoxes.stride ((wiredFine G d D W.trees).subdivide (wireRoutes position W.route)) (cell position W.route) c ≤
      3*seedSiteCapacity n r q depth :=
  routed_stride (wiredFine G d D W.trees) finProdFinEquiv (wiredLayout G d W.trees).distinct_input_leaves
    order (r*n) _ position W.route (BooleanLayout.trivalent (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d))
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans W.volume)) c

include position in
/-- Distinct live weighted positions in a cell occupy distinct true verifier
vertices even if all their public owner names coincide. -/
theorem seed_report_count (c : Fin q → Deck (depth+2)) :
    Fintype.card {j : WeightSites n g r d // finePlace G d D q depth order W.trees
      (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j) = c} ≤
      seedSiteCapacity n r q depth := by
  let sites := BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)
  let f : {j // finePlace G d D q depth order W.trees (sites j) = c} →
      {v : ((wiredFine G d D W.trees).subdivide (wireRoutes position W.route)).Site // cell position W.route v = c} :=
    fun j => ⟨.inl (sites j.val),j.property⟩
  apply (Fintype.card_le_of_injective f ?_).trans (W.seed_sites_le position c)
  intro a b hab
  apply Subtype.ext
  exact sites.injective (Sum.inl.inj (congrArg Subtype.val hab))

end WiredWitness
end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridTrueReports.lean
section

/-! # Recovering the unique live seed reports from the actual physical unary wires -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse BottomReports Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits} (rules : ∀ v, Rule N v)

/-- Read the underlying selected wire at every unary site, before any claims are supplied. -/
def sourceBit : N.Tables Bool := fun v a x => match rules v with
  | .truth _ => false
  | .unary l _ => readLane v a x l

variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- A cell's genuine report assignment reads each claimed source name at its
actual physical vertex. Absent source names are assigned false. -/
noncomputable def trueReports (c : Cell) (a : {q : Q // src q = c ∨ dst q = c} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) (p : Port) : Bool :=
  if hp : ∃ v : {v : N.Site // cell v = c}, ruleTag (rules v.val) = some p then
    cellRead cell position hidden packing (sourceBit rules) c hp.choose a x else false

variable (unique : ∀ v w p, ruleTag (rules v) = some p → ruleTag (rules w) = some p → v = w)
include unique

/-- Each named live factor gets its own actual physical source bit. -/
theorem trueReports_at (c : Cell) (v : {v : N.Site // cell v = c}) (a x p) (hv : ruleTag (rules v.val) = some p) :
    trueReports rules cell position hidden packing c a x p =
      cellRead cell position hidden packing (sourceBit rules) c v a x := by
  have hp : ∃ u : {v : N.Site // cell v = c}, ruleTag (rules u.val) = some p := ⟨v,hv⟩
  have he : hp.choose = v := Subtype.ext (unique _ _ p hp.choose_spec hv)
  rw [trueReports,dite_eq_left hp,he]

/-- The physically recovered report function passes all actual report comparisons
in its cell, even on private assignments that fail ordinary Boolean checks. -/
theorem trueReports_correct (c : Cell) (v : {v : N.Site // cell v = c}) (a x) :
    cellRead cell position hidden packing
      (reportTable rules (trueReports rules cell position hidden packing c a x)) c v a x = true := by
  change (rules v.val).reportOK _ (trueReports rules cell position hidden packing c a x) = true
  cases hv : rules v.val with
  | truth f => rfl
  | unary l p =>
    rw [Rule.reportOK,trueReports_at rules cell position hidden packing unique c v a x p (by rw [hv]; rfl)]
    unfold cellRead fineFactor sourceBit
    rw [hv]
    exact beq_self_eq_true _

/-- Any assignment passing the comparisons agrees with the physically recovered
reports on every genuinely present source label, without a nonzero-tag hypothesis. -/
theorem trueReports_unique (c : Cell) (v : {v : N.Site // cell v = c}) (a x p)
    (hv : ruleTag (rules v.val) = some p) (use : Port → Bool)
    (ok : cellRead cell position hidden packing (reportTable rules use) c v a x = true) :
    use p = trueReports rules cell position hidden packing c a x p := by
  rw [trueReports_at rules cell position hidden packing unique c v a x p hv]
  change (rules v.val).reportOK _ use = true at ok
  cases hr : rules v.val with
  | truth => simp [hr,ruleTag] at hv
  | unary l p' =>
    have he : p' = p := by simpa only [hr,ruleTag,Option.some.injEq] using hv
    subst p
    rw [hr,Rule.reportOK] at ok
    unfold cellRead fineFactor sourceBit
    rw [hr]
    exact (eq_of_beq ok).symm

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse BottomReports GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (report : WeightSites n g r d → Port)

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance trueReportDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

private theorem original_ruleTag {v : (wiredFine G d D W.trees).Site} {p : Port}
    (h : ruleTag (W.originalRule report v) = some p) :
    ∃ j, BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j = v ∧ report j = p := by
  unfold originalRule verifierRule at h
  split at h
  · rename_i hj
    exact ⟨hj.choose,hj.choose_spec,Option.some.inj h⟩
  · cases h

/-- The named unary slots of the prewired sparse verifier remain unique after
subdivision, with exactly one physical old vertex per published source name. -/
theorem routed_ruleTag_iff (v : (W.routedFine position).Site) (p : Port) :
    ruleTag (W.routedRules position report v) = some p ↔
      ∃ j, W.routedPowerSite position j = v ∧ report j = p := by
  rw [routedRules,routed_tag]
  rcases v with v | hop
  · constructor
    · intro h
      obtain ⟨j,hv,hp⟩ := W.original_ruleTag report h
      exact ⟨j,congrArg Sum.inl hv,hp⟩
    · rintro ⟨j,hv,rfl⟩
      obtain rfl := Sum.inl.inj hv
      have hn : ∃ k, BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) k =
          BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j := ⟨j,rfl⟩
      have he := (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)).injective hn.choose_spec
      simp only [Sum.elim_inl,originalRule,verifierRule,dite_eq_left hn,Rule.inDimension,ruleTag,he]
  · simp [routedPowerSite]

/-- On each hidden and public bit assignment the actual seed's survival is exactly
zero padding and all sparse checks, with the report function computed from its
fine wires and no externally supplied report-correctness hypothesis. -/
theorem seed_alive_trueReports (inject : Function.Injective report) (z : W.Hidden position) (c a x) :
    let uses := trueReports (W.routedRules position report) (cell position W.route) position z
      (routedPacking position W.route (fun _ => le_rfl)) c a x
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔
      padOK (routedPacking position W.route (fun _ => le_rfl)) c a x ∧
      ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
        (guard (W.routedRules position report) uses) c v a x = true := by
  intro uses
  apply W.seed_alive_checked position report z uses c a x
  intro v
  apply trueReports_correct
  intro i k p hi hk
  obtain ⟨j,hj,hjp⟩ := (W.routed_ruleTag_iff position report i p).mp hi
  obtain ⟨l,hl,hlp⟩ := (W.routed_ruleTag_iff position report k p).mp hk
  exact hj.symm.trans ((congrArg (W.routedPowerSite position) (inject (hjp.trans hlp.symm))).trans hl)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridSidecar.lean
section

/-! # Actual physical sidecar ordinals enumerate the owned exponent slots once -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Diagonal.CellEntries TallySidecar

/-- A fixed ordered list with distinct keys and the exact image of a set of
owned source slots indexes those slots bijectively. -/
noncomputable def ordinalEquiv {S K : Type} (ps : List Position) (key : Position → K)
    (name : S ↪ K) (unique : (ps.map key).Nodup)
    (live : ∀ k, k ∈ ps.map key ↔ ∃ s, name s = k) : Fin ps.length ≃ S := by
  have h (i : Fin ps.length) : ∃ s, name s = key (ps.get i) :=
    (live _).mp (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩)
  let f (i : Fin ps.length) := (h i).choose
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    have hk : key (ps.get i) = key (ps.get j) :=
      (h i).choose_spec.symm.trans ((congrArg name hij).trans (h j).choose_spec)
    have ht : Function.Injective (ps.map key).get := List.nodup_iff_injective_get.mp unique
    have he := ht (a₁ := ⟨i.val,by simp⟩) (a₂ := ⟨j.val,by simp⟩) (by
      simpa only [List.get_eq_getElem,List.getElem_map] using hk)
    exact Fin.ext (congrArg (@Fin.val (ps.map key).length) he)
  · intro s
    obtain ⟨p,hp,hps⟩ := List.mem_map.mp ((live (name s)).mpr ⟨s,rfl⟩)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
    exact ⟨i,name.injective ((h i).choose_spec.trans ((congrArg key hi).trans hps))⟩

/-- Decoding each live row recovers exactly its recorded source key. -/
theorem ordinalEquiv_key {S K : Type} (ps : List Position) (key : Position → K) (name : S ↪ K)
    (unique : (ps.map key).Nodup) (live : ∀ k, k ∈ ps.map key ↔ ∃ s, name s = k) (i : Fin ps.length) :
    name (ordinalEquiv ps key name unique live i) = key (ps.get i) :=
  ((live _).mp (List.mem_map.mpr ⟨_,List.get_mem ps i,rfl⟩)).choose_spec

/-- The staged relative address of position i is its compact ordinal plus the
fixed report suffix start. -/
theorem position_lane (next : ℕ) (fs : List CellSparse.Factor) (i : Fin (positions next fs).length) :
    ((positions next fs).get i).stagedReportRel = next+i.val := by
  have h := congrArg (fun xs : List ℕ => xs[i.val]?) (positions_ranks next fs)
  have h1 : i.val < ((positions next fs).map Position.stagedReportRel).length := by simpa using i.isLt
  have h2 : i.val < (List.range' next (count fs)).length := by simpa using i.isLt
  simpa only [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2,List.getElem_map,List.getElem_range',
    Nat.one_mul,Option.some.injEq,List.get_eq_getElem] using h

end Packing.BottomReports

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse BottomReports GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction TallySidecar
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The stored source name and exponent bit place, in the same order as the
formal weighted input of the actual parse verifier. -/
def sidecarReport (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) (j : WeightSites n g r d) : Port :=
  sourceTag (code j.1) j.2.val

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (c : Fin q → Deck (depth+2)) (next : ℕ)

/-- Real named exponent slots whose verifier vertices were assigned to this cell. -/
abbrev OwnedSlot := {j : WeightSites n g r d // cell position W.route (W.routedPowerSite position j) = c}

/-- Positions in the actual sidecar emitted from the ordered sparse bottom factors. -/
noncomputable abbrev sidecarPositions :=
  positions next (factors (W.routedFine position) (cell position W.route) c siteID edgeID portID
    (fun v => W.routedRules position (sidecarReport code) v.val))

private abbrev labelKey (p : Position) := (p.parameter,p.place)

private def ownedKey : W.OwnedSlot position c ↪ ℕ × ℕ where
  toFun j := (code j.val.1,j.val.2.val)
  inj' := by intro i j he; exact Subtype.ext (Prod.ext (code.injective (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))

private theorem sidecarKeys :
    (W.sidecarPositions position code siteID edgeID portID c next).map labelKey =
      (siteList (W.routedFine position) (cell position W.route) c siteID).filterMap
        (fun v => (ruleTag (W.routedRules position (sidecarReport code) v.val)).map (fun p => (p.base,p.copyStride))) :=
  (grid_labels (W.routedFine position) (cell position W.route) c siteID edgeID portID
    (fun v => W.routedRules position (sidecarReport code) v.val) next).trans List.map_filterMap

private theorem rule_key (v : (W.routedFine position).Site) (k : ℕ × ℕ) :
    (ruleTag (W.routedRules position (sidecarReport code) v)).map (fun p => (p.base,p.copyStride)) = some k ↔
      ∃ j, W.routedPowerSite position j = v ∧ (code j.1,j.2.val) = k := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨p,hp,hk⟩
    obtain ⟨j,hv,rfl⟩ := (W.routed_ruleTag_iff position (sidecarReport code) v p).mp hp
    exact ⟨j,hv,hk⟩
  · rintro ⟨j,hv,rfl⟩
    exact ⟨sidecarReport code j,(W.routed_ruleTag_iff position (sidecarReport code) v _).mpr ⟨j,hv,rfl⟩,rfl⟩

private theorem keyProperties :
    ((W.sidecarPositions position code siteID edgeID portID c next).map labelKey).Nodup ∧
      ∀ k, k ∈ (W.sidecarPositions position code siteID edgeID portID c next).map labelKey ↔
        ∃ j : W.OwnedSlot position c, W.ownedKey position code c j = k := by
  rw [sidecarKeys]
  constructor
  · apply List.Nodup.filterMap
    · intro i j key hi hj
      obtain ⟨s,hs,hsk⟩ := (W.rule_key position code i.val key).mp hi
      obtain ⟨u,hu,huk⟩ := (W.rule_key position code j.val key).mp hj
      have eq : s = u := Prod.ext (code.injective (congrArg Prod.fst (hsk.trans huk.symm)))
        (Fin.ext (congrArg Prod.snd (hsk.trans huk.symm)))
      exact Subtype.ext (hs.symm.trans ((congrArg (W.routedPowerSite position) eq).trans hu))
    · unfold siteList
      apply List.nodup_ofFn_ofInjective
      exact Equiv.injective _
  · intro key
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨v,_,hv⟩
      obtain ⟨j,hj,hk⟩ := (W.rule_key position code v.val key).mp hv
      exact ⟨⟨j,(congrArg (cell position W.route) hj).trans v.property⟩,hk⟩
    · rintro ⟨j,hk⟩
      let v := (⟨W.routedPowerSite position j.val,j.property⟩ : {v // cell position W.route v = c})
      exact ⟨v,mem_siteList ..,(W.rule_key position code v.val key).mpr ⟨j.val,rfl,hk⟩⟩

/-- Bijective decoding of the actual one-copy sidecar's ordinal, retaining the
true physical cell and identifying the named formal power slot. -/
noncomputable def sidecarEquiv :
    Fin (W.sidecarPositions position code siteID edgeID portID c next).length ≃ W.OwnedSlot position c :=
  let properties := W.keyProperties position code siteID edgeID portID c next
  ordinalEquiv _ labelKey (W.ownedKey position code c) properties.1 properties.2

/-- Parameter, bit place, and staged report lane of the actual indexed sidecar row. -/
theorem sidecarEquiv_fields (i : Fin (W.sidecarPositions position code siteID edgeID portID c next).length) :
    let j := W.sidecarEquiv position code siteID edgeID portID c next i
    let p := (W.sidecarPositions position code siteID edgeID portID c next).get i
    p.parameter = code j.val.1 ∧ p.place = j.val.2.val ∧ p.stagedReportRel = next+i.val := by
  intro j p
  have hh := ordinalEquiv_key _ labelKey (W.ownedKey position code c)
    (W.keyProperties position code siteID edgeID portID c next).1 (W.keyProperties position code siteID edgeID portID c next).2 i
  exact ⟨(congrArg Prod.fst hh).symm,(congrArg Prod.snd hh).symm,position_lane next _ i⟩

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomReportInventory.lean
section

/-! # Counting the true weighted source inventory after routing and cell partition

Each original weighted vertex gives one private sidecar position. Subdivision
inserts only ordinary checks, and every fine vertex belongs to one cell. Thus
summing the per-cell private sidecar counts recovers the exact source count,
independently of the private route choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse GridBoxes
open scoped Classical

/-- A one-copy source contributes one entry exactly when its original unary factor
carries a named weight. -/
theorem count_eq_sum (fs : List Factor) :
    count fs = (fs.map (fun f => (factorTag f).isSome.toNat)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [count,factorTag,ih,Nat.add_comm]

variable {D : ℕ} {P C : Type} [Fintype P] [Fintype C] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → C)
variable {ne np ns : ℕ} (sites : N.Site ↪ Fin ns) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
variable (rules : ∀ w : N.Site, Rule N w)

omit [Fintype C] in
/-- The one-copy sidecar count in a particular cell counts exactly the original
fine sites whose rule carries a unary source label. -/
theorem grid_count (c : C) :
    count (factors N cell c sites edges ports (fun w => rules w.val)) =
      ∑ w : {u : N.Site // cell u = c}, (ruleTag (rules w.val)).isSome.toNat := by
  let V := {u : N.Site // cell u = c}
  have order : ∃ e : Fin (Fintype.card V) ≃ V, siteList N cell c sites = List.ofFn e := by
    unfold siteList
    exact ⟨_,rfl⟩
  obtain ⟨e,he⟩ := order
  rw [count_eq_sum]
  simp only [factors,he,List.map_ofFn,List.sum_ofFn,Function.comp_def,factorTag_rule]
  exact e.sum_comp (fun w : V => (ruleTag (rules w.val)).isSome.toNat)

/-- The real lists across the whole grid contain exactly the number of original
weighted sites; the upper bound is an equality even when many share a cell. -/
theorem total_grid_count {J : Type} [Fintype J] (weight : J ↪ N.Site)
    (named : ∀ w, (ruleTag (rules w)).isSome = true ↔ w ∈ Set.range weight) :
    (∑ c, count (factors N cell c sites edges ports (fun w => rules w.val))) = Fintype.card J := by
  simp_rw [grid_count]
  rw [Fintype.sum_fiberwise cell (fun w => (ruleTag (rules w)).isSome.toNat)]
  have hc : ∀ w, (ruleTag (rules w)).isSome.toNat = if w ∈ Set.range weight then 1 else 0 := by
    intro w
    cases h : (ruleTag (rules w)).isSome
    · have hn : w ∉ Set.range weight := fun hw => by simpa [h] using (named w).mpr hw
      simp [hn]
    · simp [(named w).mp h]
  simp_rw [hc]
  rw [← Finset.card_filter]
  let e := Equiv.ofInjective weight weight.injective
  exact (Fintype.card_subtype _).symm.trans (Fintype.card_congr e.symm)

open ParseBatch VPVNP.BooleanTranscript

/-- Rewiring and subdivision create no additional named source positions, for
arbitrary one-copy topology, table choices and report labels. -/
theorem routed_verifier_names {X W J R : Type} [Fintype X] [Fintype W] [Fintype J] [CommSemiring R]
    {s : ℕ} (c : Circuit (X ⊕ W) s) (weighted : J → W) (value : J → Bool → R)
    (tag : J → Port) (routes : (BooleanLayout.layout c weighted).network.WireRoutes)
    (w : ((BooleanLayout.layout c weighted).network.subdivide routes).Site) :
    (ruleTag (routedRule (BooleanLayout.layout c weighted).network routes (verifierRule c weighted value tag) w)).isSome =
      true ↔ w ∈ Set.range ((BooleanLayout.weightSite c weighted).trans Function.Embedding.inl) := by
  rw [routed_tag]
  cases w with
  | inr w =>
    change false = true ↔ ∃ j, Sum.inl (BooleanLayout.weightSite c weighted j) = Sum.inr w
    simp
  | inl w =>
    change (ruleTag (verifierRule c weighted value tag w)).isSome = true ↔
      ∃ j, (Sum.inl (BooleanLayout.weightSite c weighted j) : (BooleanLayout.layout c weighted).network.Site ⊕ _) =
        Sum.inl w
    by_cases h : ∃ j, BooleanLayout.weightSite c weighted j = w <;> simp [verifierRule,h,ruleTag]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridSourceInventory.lean
section

/-! # Exact inventory and distinct native tags of the prewired bottom grid

The actual routed original vertex is retained for each parameter and exponent
position. Copies of a bottom bundle consume one bit for each such original
position; subdivision and grouping do not create additional uses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse BottomReports GridBoxes GridPlacement Cover TeamContraction TallySidecar
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar

open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p)
local notation "V" => Fin q → Deck (depth+2)
local notation "rules₀" => W.routedRules position (sidecarReport code)
/-- True original one-copy factors at this routed cell, with the published
parameter and bit-position source names. -/
noncomputable abbrev nativeFactors (c : V) :=
  factors (W.routedFine position) (cell position W.route) c siteID edgeID portID
    (fun v => (rules₀) v.val)
local notation "rows₀" => W.nativeFactors position code siteID edgeID portID

/-- Both immutable scalar labels are retained by the three-field native source tag. -/
theorem sidecarReport_injective : Function.Injective (sidecarReport code (r := r) (d := d)) := by
  intro j k h
  exact Prod.ext (code.injective (congrArg Port.base h)) (Fin.ext (congrArg Port.copyStride h))

/-- One-copy source tags in the original factor order are distinct as typed
ports, before conversion to the private three-field positions. -/
theorem sidecar_tags_nodup (c : V) (next : ℕ) :
    ((sidecar next (rows₀ c)).map Prod.fst).Nodup := by
  apply List.Nodup.of_map (fun p : Port => (p.base,p.copyStride))
  have h := (keyProperties W position code siteID edgeID portID c next).1
  simpa only [sidecarPositions,positions,List.map_map,Function.comp_def,labelKey] using h

set_option maxHeartbeats 1000000 in
/-- The complete native tag at a physical row decodes to the real owned
parameter and exponent index; its remaining field is the fixed zero. -/
theorem sidecar_tag_at (c : V) (next : ℕ) (i : Fin (sidecar next (rows₀ c)).length) :
    ((sidecar next (rows₀ c)).get i).1 = sidecarReport code
      (W.sidecarEquiv position code siteID edgeID portID c next ⟨i.val,by simpa [sidecarPositions,positions] using i.isLt⟩).val := by
  let pos : Fin (W.sidecarPositions position code siteID edgeID portID c next).length :=
    ⟨i.val,by simpa [sidecarPositions,positions] using i.isLt⟩
  let j := W.sidecarEquiv position code siteID edgeID portID c next pos
  let tag := ((sidecar next (rows₀ c)).get i).1
  have hm : tag ∈ (sidecar next (rows₀ c)).map Prod.fst := List.mem_map.mpr ⟨_,List.get_mem _ i,rfl⟩
  rw [sidecar_tags] at hm
  obtain ⟨f,hf,htag⟩ := List.mem_filterMap.mp hm
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
  rw [factorTag_rule] at htag
  obtain ⟨k,_,hk⟩ := (W.routed_ruleTag_iff position (sidecarReport code) u.val tag).mp htag
  have prop := W.sidecarEquiv_fields position code siteID edgeID portID c next pos
  have hfield : tag.base = code j.val.1 ∧ tag.copyStride = j.val.2.val := by
    simpa only [tag,j,sidecarPositions,positions,pos,List.get_eq_getElem,List.getElem_map] using
      And.intro prop.1 prop.2.1
  have hj : k = j.val := Prod.ext (code.injective ((congrArg Port.base hk).trans hfield.1))
    (Fin.ext ((congrArg Port.copyStride hk).trans hfield.2))
  exact hk.symm.trans (congrArg (sidecarReport code) hj)

/-- The exact one-copy use count over all cells is the number of parameter and
exponent pairs in the prewired query. -/
theorem sidecar_total_count :
    (∑ c : V, count (rows₀ c)) = Fintype.card (WeightSites n g r d) := by
  let w : WeightSites n g r d ↪ (W.routedFine position).Site :=
    (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)).trans Function.Embedding.inl
  apply total_grid_count (W.routedFine position) (cell position W.route) siteID edgeID portID
    (rules₀) w
  intro v
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨tag,ht⟩
    obtain ⟨j,hj,_⟩ := (W.routed_ruleTag_iff position (sidecarReport code) v tag).mp ht
    exact ⟨j,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨_,(W.routed_ruleTag_iff position (sidecarReport code) v _).mpr ⟨j,hj,rfl⟩⟩

/-- Across any number of bottom bundles with the prescribed copy count, the
native weighted-use entries are exactly one per parameter, bit place and copy. -/
theorem sidecar_total_copies (bundles copies : ℕ) (next : Fin bundles → V → ℕ) :
    (∑ z : Fin bundles, ∑ c : V,
      (W.sidecarPositions position code siteID edgeID portID c (next z c)).length*copies) =
      bundles*Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n)*Nat.clog 2 (r*(2*d.val+1)+1)*copies := by
  change (∑ z : Fin bundles, ∑ c : V, (positions (next z c) (rows₀ c)).length*copies) = _
  simp only [positions_length,← Finset.sum_mul]
  rw [W.sidecar_total_count position code siteID edgeID portID]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    WeightSites,Fintype.card_prod,Nat.mul_assoc]

/-- Independent private placement choices in distinct bottom bundles have the
same exact source count. The native rows may have different names and orders. -/
theorem sidecar_total_witnesses (bundles copies : ℕ) (wits : Fin bundles → WiredWitness G d D q depth order state)
    (sites : ∀ b, ((wits b).routedFine position).Site ↪ Fin s)
    (edges : ∀ b, ((wits b).routedFine position).Edge ↪ Fin m) (next : Fin bundles → V → ℕ) :
    (∑ b : Fin bundles, ∑ c : V,
      ((wits b).sidecarPositions position code (sites b) (edges b) portID c (next b c)).length*copies) =
      bundles*Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n)*Nat.clog 2 (r*(2*d.val+1)+1)*copies := by
  have hb (b : Fin bundles) : (∑ c : V,
      ((wits b).sidecarPositions position code (sites b) (edges b) portID c (next b c)).length*copies) =
      Fintype.card (WeightSites n g r d)*copies := by
    change (∑ c : V, (positions (next b c) ((wits b).nativeFactors position code (sites b) (edges b) portID c)).length*copies) = _
    simp only [positions_length,← Finset.sum_mul]
    rw [(wits b).sidecar_total_count position code (sites b) (edges b) portID]
  simp only [hb,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    WeightSites,Fintype.card_prod,Nat.mul_assoc]

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedTaskWindows.lean
section

/-! # Explicit length-only allocation of the task producer's output windows

Given a common ceiling on all inputs, use consecutive arenas for the global
three-word calls, compact seven-word task table, unpacked scratch, and retained
bursts. The choice depends on the public dimensions and the worst-case sizes.
Only populated words count toward the execution budget.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM

/-- Place all task-produced outputs after the last input address. -/
def Layout.windows (l : Layout) (limit scratchWidth burstWidth : ℕ) : Layout :=
  { l with
    calls := limit
    tasks := limit+3*l.cells
    scratch := limit+3*l.cells+7*l.cells
    bursts := limit+3*l.cells+7*l.cells+scratchWidth*l.cells
    scratchStride := scratchWidth
    burstStride := burstWidth }

/-- End of the final length-only arena. -/
def Layout.windowsEnd (l : Layout) (limit scratchWidth burstWidth : ℕ) : ℕ :=
  limit+3*l.cells+7*l.cells+scratchWidth*l.cells+burstWidth*l.cells

/-- All read-only geometry, compact extent and header addresses lie in the lower input area. -/
structure Layout.InputBounds (l : Layout) (mem : ℕ → ℕ) (limit : ℕ) : Prop where
  /-- The machine frame and the entire 28-word allocation header fit below the ceiling. -/
  frames : l.frame+112 ≤ limit ∧ l.control+28 ≤ limit
  /-- Actual data arrays fit below the ceiling, and do not use the mutable count word of the frame. -/
  arrays : l.banks+2*l.cells ≤ limit ∧ l.offsets+2*l.cables+l.cells ≤ limit ∧
    l.tails+l.cells ≤ limit ∧ l.sorted+2*l.padded ≤ limit
  /-- The physical arrays begin after the machine frame. -/
  afterFrame : l.frame+112 ≤ l.banks ∧ l.frame+112 ≤ l.offsets ∧ l.frame+112 ≤ l.tails ∧ l.frame+112 ≤ l.sorted
  /-- True first and stop markers are within the returned inverse sort. -/
  markers : l.cells ≤ l.stops ∧ l.stops+l.cells ≤ l.padded
  /-- Physical permutation ranks are bounded by the padded descriptor sort. -/
  ranks : ∀ c < l.cells, mem (l.sorted+l.padded+c) < l.padded ∧
    mem (l.sorted+l.padded+(l.stops+c)) < l.padded
  /-- The transmitted canonical inputs and measured report bits fit the same ceiling. -/
  extents : ∀ c < l.cells, l.owner mem c=l.team → mem (l.offsets+2*l.cables+c)+mem (l.tails+c) ≤ limit

/-- The explicit allocation satisfies every address calculation and memory separation
condition of the real native task producer. -/
theorem windows_room (l : Layout) (mem : ℕ → ℕ) (limit sw bw w : ℕ)
    (h : l.InputBounds mem limit) (word : l.windowsEnd limit sw bw < 2^w) :
    (l.windows limit sw bw).Room mem w := by
  let q := l.windows limit sw bw
  have e := h.extents
  obtain ⟨ff,fc⟩ := h.frames
  obtain ⟨ab,ae,at',as'⟩ := h.arrays
  unfold Layout.windowsEnd at word
  refine ⟨by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,fun c hc own => (e c hc own).trans_lt (by omega),by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,h.markers,h.ranks,by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,?_,by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega⟩
  intro c hc a ha
  change c < l.cells at hc
  change l.inputAt c a at ha
  obtain ⟨lb,le,lt',ls⟩ := h.afterFrame
  have below : a < limit ∧ l.frame+90 < a := by
    rcases ha with h1|h1|h1|h1|h1|h1 <;> subst a <;> have := h.markers <;> omega
  change ¬((limit+3*l.cells ≤ a ∧ a < (limit+3*l.cells)+7*l.cells) ∨
    (∃ v < l.cells, a=limit+3*v) ∨ a=l.frame+90)
  rintro (ht|⟨v,hv,ha⟩|ha) <;> omega

/-- Within the explicit length-only windows the initializer fits, including arbitrary
true supplemental chunks, whenever each live source lies in the input area and its
actual output sizes obey the public stride bounds. -/
theorem windows_arenas (l : Layout) (mem : ℕ → ℕ) (limit sw bw w : ℕ) (tasks : ℕ → TypedBatch.Task)
    (starts : ∀ j < l.before mem l.cells,
      let c := globalCell l mem j
      (tasks j).callRow=limit+3*c ∧ (tasks j).cell.scratchBase=limit+3*l.cells+7*l.cells+sw*c ∧
      (tasks j).cell.burstBase=limit+3*l.cells+7*l.cells+sw*l.cells+bw*c)
    (desc : ∀ j < l.before mem l.cells, (tasks j).cell.descriptorBase+3*(tasks j).cell.chunks.length ≤ limit)
    (ext : ∀ j < l.before mem l.cells, (tasks j).cell.externalBase+(tasks j).cell.external.length ≤ limit)
    (src : ∀ j < l.before mem l.cells, ∀ u ∈ (tasks j).cell.chunks, u.endSource ≤ limit)
    (size : ∀ j < l.before mem l.cells, (tasks j).cell.payload.length ≤ sw ∧
      ((tasks j).cell.burst w).length ≤ bw) :
    (l.windows limit sw bw).Arenas mem w tasks := by
  let q := l.windows limit sw bw
  have before (i : ℕ) : q.before mem i=l.before mem i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Layout.before,ih]; rfl
  have total : q.before mem q.cells=l.before mem l.cells := before l.cells
  have order (j : ℕ) (hj : j < l.before mem l.cells) : globalCell q mem j=globalCell l mem j := by
    obtain ⟨hc,own,rk⟩ := global_spec l mem hj
    have h := global_at q mem (c := globalCell l mem j) hc own
    rw [before,rk] at h
    exact h
  refine ⟨by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,le_rfl,?_,?_,?_,?_,fun j hj => size j (total ▸ hj)⟩
  · intro j hj
    change _ = q.call (globalCell q mem j) ∧ _ = q.scratch+q.scratchStride*globalCell q mem j ∧
      _=q.bursts+q.burstStride*globalCell q mem j
    rw [order j (total ▸ hj)]
    exact starts j (total ▸ hj)
  · intro j hj; have d := desc j (total ▸ hj)
    exact ⟨d.trans (by dsimp [Layout.windows]; omega),Or.inl d⟩
  · intro j hj; have d := ext j (total ▸ hj)
    exact ⟨d.trans (by dsimp [Layout.windows]; omega),Or.inl d⟩
  · intro j hj u hu; have d := src j (total ▸ hj) u hu
    exact ⟨d.trans (by dsimp [Layout.windows]; omega),Or.inl d⟩

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPrepReportAllocation.lean
section

/-! # Native report returns from the original physical allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation
open private tape_map from_cells from_bundles from OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- Construct the finite tape bijection's physical input from the original grouped
headers, incoming private site strings, allocation and published frame words. -/
theorem ReportAllocation.preparedInput (alloc : ReportAllocation pre post banks l cs q)
    (fp : (pub 0).val=l.frame) (seeded : l.seed q cs.length (readings m))
    (data : ReportDirectory.InputData cs w description pre.bound.bundles (readings m))
    (site : SiteIntervals cs description banks.stride) (ctl : l.control+28 ≤ banks.bankStart)
    (privateEnd : ∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w)
    (raw : l.fieldWidth+l.bodyCap < 2^w) (space : post.fresh < 2^w) :
    PreparedReportInput pub m cs q description := by
  have frame := alloc.frameBefore
  have banksBelow := alloc.bankBefore
  have before := alloc.preBefore
  have own := alloc.owned_le
  have low : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
  have high : post.start ≤ post.fresh := by
    simp only [AfterTasks.fresh,AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,
      AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have head : l.headers+6*cs.length ≤ pre.limit := by
    rw [alloc.headers,BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges]
    omega
  exact ⟨fp,alloc.initial ▸ rfl,seeded,by omega,by omega,by omega,raw,
    fun a => alloc.cellInputs_tape w description (readings m) data site ctl privateEnd width coords space a 0⟩

private theorem cell_bitWrite {l : ReportLayout} (cs : List (ReportCell l)) (c : ReportCell l)
    (hc : c∈cs) (q : ReportCursor) :
    ⟨c.external+c.supplied,c.bits.map Bool.toNat⟩ ∈ cellWrites cs q := by
  induction cs generalizing q with
  | nil => simp at hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | tail
    · simp [cellWrites,ReportCell.writes,ReportCell.finalWrites]
    · exact List.mem_append_right _ (ih tail (d.after q))

variable (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w)

include alloc

/-- For every decoded owned cell, the returned memory supplies its actual count digits
and per-copy use flags to the private checker at the assigned physical addresses. -/
theorem reportReturnEquiv_cellBits (tape : ReportTape cs) :
    let mt := (reportReturnEquiv seed mac s tape).val.2.2
    ∀ c ∈ cellsOfTape cs tape,
      (∀ g j, (mt (c.external+c.supplied+g.val*l.countWidth+j.val)).val=(c.counts g j).toNat) ∧
      useBitsAt (readings mt) (c.external+c.supplied+l.gadgets*l.countWidth) c.bundles := by
  have image := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [prepareWrites_image] at image
  have assigned : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  dsimp only
  intro c hc
  apply c.readBits (readings (reportReturnEquiv seed mac s tape).val.2.2)
  unfold literalBitsAt
  rw [image]
  exact writes_readback _ _ assigned.prepareWrites_pairwise _
    (List.mem_append_left _ (cell_bitWrite _ c hc q))

/-- The same returned memory supplies the consecutive five-word descriptor array,
its indirect count and use operands, and the addressed literals consumed by tallying. -/
theorem reportReturnEquiv_supplied (tape : ReportTape cs)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (zero : (m l.zeroAddr).val=0) (wpos : 0<w) (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w) :
    let mt := (reportReturnEquiv seed mac s tape).val.2.2
    let rows := cellsOfTape cs tape
    DiagonalTallyMaterialize.supplied mt (cellEnd rows q) q.descriptors (cellOperands rows q) := by
  have assigned : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  apply assigned.supplied _ _ (reportReturnEquiv_spec seed mac s tape).2.2 zeroLo zeroHi zero wpos dim width
  intro c hc b hb p hp
  obtain ⟨d,hd,j,rfl⟩ := from_cells _ cs 0 hc
  obtain ⟨t,ht,k,rfl⟩ := from_bundles _ d.bundles _ hb
  exact source d hd t ht p hp

omit alloc in
private theorem tapeOriginal (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) :
    originalFields (tapeBundles a p bs)=originalFields bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,originalFields,List.map_cons,List.sum_cons]
    exact congrArg (fun n => 1+b.positions.length+n) (ih _)

omit alloc in
/-- A single clock, computed from the original owner metadata before any guesses,
bounds every report return. It charges the actual expanded marked occurrences. -/
theorem reportReturnEquiv_clock (tape : ReportTape cs) :
    traceCost (reportReturnEquiv seed mac s tape).val.1 ≤
      54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*cs.length+
        129*teamOriginal cs*(l.fieldWidth+1)+131*teamWeighted cs := by
  have clock := (reportReturnEquiv_weight_cost seed mac s tape).2
  let a := fun i => if h : i < (reportBits cs).length then tape ⟨i,h⟩ else false
  change traceCost _ ≤ 54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*(tapeCells a 0 cs).length+
    129*teamOriginal (tapeCells a 0 cs)*(l.fieldWidth+1)+131*teamWeighted (tapeCells a 0 cs) at clock
  simpa only [tapeCells_length,teamOriginal,teamWeighted,
    tape_map a (fun c => originalFields c.bundles) (fun c j => tapeOriginal _ _ _) cs 0,
    tape_map a (fun c => weightedCopies c.bundles)
      (fun c j => by simp [ReportCell.withTape,weightedCopies]) cs 0] using clock

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalScheduledReportAllocation.lean
section

/-! # One physical scanner allocation for all sampled source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyAllocation
open private from_cells from_bundles from OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

/-- A new sample of the same actual cell headers uses the same receiving
banks and the same owned-task output reservations, including for false counts. -/
theorem ReportAllocation.of_same {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {layout : ReportLayout} {cs ds : List (ReportCell layout)} {q : ReportCursor}
    (room : ReportAllocation pre post banks layout cs q) (same : eraseReportBits cs=eraseReportBits ds) :
    ReportAllocation pre post banks layout ds q := by
  let rows : ReportAssignments cs := ⟨ds,same.symm⟩
  let tape := (reportAssignmentEquiv cs).symm rows
  have eq : cellsOfTape cs tape=ds := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  rw [←eq]
  exact room.tape _ _

/-- Every power address read from a resampled report belongs to the original
source bundle. In particular its parameter ordinal and digit place are fixed. -/
theorem report_positions_of_same {layout : ReportLayout} {cs ds : List (ReportCell layout)}
    (same : eraseReportBits cs=eraseReportBits ds) {coordinate wordWidth : ℕ}
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<coordinate ∧ p.place<wordWidth) :
    ∀ c∈ds, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<coordinate ∧ p.place<wordWidth := by
  let rows : ReportAssignments cs := ⟨ds,same.symm⟩
  let tape := (reportAssignmentEquiv cs).symm rows
  have eq : cellsOfTape cs tape=ds := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  rw [←eq]
  intro c hc b hb p hp
  obtain ⟨origin,original,pos,rfl⟩ := from_cells _ cs 0 hc
  obtain ⟨bundle,member,offset,rfl⟩ := from_bundles _ origin.bundles _ hb
  exact source origin original bundle member p hp

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end
