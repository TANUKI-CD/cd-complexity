-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.TeamLocalClockStartupExact
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.ResidueEntryBudgetFamily
import OAI.Computability.BorderVNP.GeometryAdvicePrepareGather
import OAI.Computability.BorderVNP.GeometryFrameEncoding
import OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
import OAI.Computability.VPVNP.RAMTapeWordSimple
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.RoutingISACallInversion
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.PackedResources
import OAI.Computability.BorderVNP.CrossingJunctionCost
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost

-- OAI/Computability/BorderVNP/FiniteWideBootRun.lean
section

/-! # Native installation of the finite-field extended frame at all batch sizes

The boot loader copies the true processor literal bits and installs their decoded
81-word suffix in frame slots 31 through 111. Both phases are deterministic, use
the same addressed memory as the team program, and take linear time in the
number of delivered bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteBoot

open GeometryAdvice RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalTallyBits

/-- Execute the multi-bit loader on the actual initialized frame. -/
theorem read_run {w : ℕ} (a : AdviceLayout) (f : BroadcastFrame) (words : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (frame : f.At (readings pub) (readings m)) (layout : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (hc : 0 < a.count) (count : a.count = words*w)
    (space : (bootStripe a f words).Fits f w (pub 0).val) :
    ∃ es z, Runs pub mac readWideLiteralAdvice s m es z ((bootStripe a f words).image f.stride m a.count) ∧
      traceCost es ≤ setup.slots+a.count*(copyStripeBit.slots+1)+1 := by
  obtain ⟨es,t,first,ct,hone,hoff,hb,hd,hs,hn,hz⟩ := setup_run a f pub mac s m frame layout fit hc
    (by simpa only [count,bootStripe] using space.denseFit)
  obtain ⟨fs,z,last,ft⟩ := copyStripeLoop_runs (bootStripe a f words) f pub mac t m fit space
    hone hoff hb hd hs (hn.trans count) hz
  refine ⟨es++fs,z,?_,?_⟩
  · rw [count]; exact first.seq last
  · rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    change traceCost fs ≤ (words*w)*(copyStripeBit.slots+1)+1 at ft
    rw [count]
    omega

/-- One fixed program loads the wide literal advice and decodes the extended frame. -/
def installFrame : Code := .seq readWideLiteralAdvice ExtendedFrame.install

/-- Dense source slots lie in the occupied part of the serialized field list. -/
private theorem suffixBits {w : ℕ} (a : AdviceLayout) (f : BroadcastFrame)
    (m : Memory w) (preamble : List (Word w)) (fields : Fin 81 → Word w)
    (count : a.count = (preamble.length+81)*w)
    (physical : ∀ i : Fin (serialized (preamble++List.ofFn fields)).length,
      (m ((bootStripe a f (preamble.length+81)).src f.stride i.val)).val =
        (serialized (preamble++List.ofFn fields))[i.val].toNat) :
    WordsAt ((bootStripe a f (preamble.length+81)).image f.stride m a.count)
      (a.dst+preamble.length*w) ((List.ofFn fields).map wordBits) := by
  apply DiagonalResidueRAM.wordsAt_of_flat
  intro i
  have hl : (serialized (preamble++List.ofFn fields)).length = a.count := by
    simp only [serialized_length,List.length_append,List.length_ofFn,count]
  have hs : (((List.ofFn fields).map wordBits).flatten.length) = 81*w :=
    by simpa only [serialized,List.length_ofFn] using serialized_length (List.ofFn fields)
  have hi : preamble.length*w+i.val < a.count := by have h := i.isLt.trans_eq hs; rw [count,Nat.add_mul]; omega
  let j : Fin (serialized (preamble++List.ofFn fields)).length := ⟨preamble.length*w+i.val,hl ▸ hi⟩
  have src := physical j
  rw [Nat.add_assoc]
  change ((bootStripe a f (preamble.length+81)).image f.stride m a.count
    ((bootStripe a f (preamble.length+81)).dense+(preamble.length*w+i.val))).val = _
  rw [Stripe.image_at m hi,src]
  have he : serialized (preamble++List.ofFn fields) = serialized preamble ++ serialized (List.ofFn fields) := by
    simp [serialized]
  dsimp only [j]
  simp only [he]
  rw [List.getElem_append_right (by rw [serialized_length]; omega)]
  apply congrArg Bool.toNat
  apply getElem_congr rfl
  rw [serialized_length,Nat.add_sub_cancel_left]

/-- Physical deterministic execution from frame 0–30, including the case of a
single processor. The input is the real literal stripe installed on the team. -/
theorem initialize_run {w : ℕ} {L : Pins.Layout} (a : AdviceLayout) (f : BroadcastFrame)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (preamble : List (Word w)) (fields : Fin 81 → Word w) (P : Pins.ProcessorFields L)
    (frame : f.At (readings pub) (readings m)) (pin : Pins.Frame L (readings pub) (readings m))
    (layout : a.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (loaded : ExtendedFrame.Loaded (readings pub) (readings m) a.dst preamble.length w)
    (count : a.count = (preamble.length+81)*w)
    (room : a.offset+width a.count f.processors ≤ f.literal)
    (space : ExtendedFrame.Fits w (pub 0).val a.dst preamble.length)
    (literal : ((bootStripe a f (preamble.length+81)).install P (serialized (preamble++List.ofFn fields))).ContainsInput m) :
    let dest := (bootStripe a f (preamble.length+81)).image f.stride m a.count
    ∃ es z, Runs pub mac installFrame s m es z (ExtendedFrame.installed dest (pub 0).val fields) ∧
      traceCost es ≤ setup.slots+a.count*(copyStripeBit.slots+1)+1 +
        (ExtendedFrame.setup.slots+8*81*(w+1)+8) ∧ ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus := by
  intro dest
  let stripe := bootStripe a f (preamble.length+81)
  have hpos : 0 < w := by
    cases w with
    | zero => have h := space.frameBound; simp at h
    | succ k => exact Nat.zero_lt_succ k
  have hc : 0 < a.count := count ▸ Nat.mul_pos (by omega) hpos
  have hs : stripe.Fits f w (pub 0).val := ⟨Nat.zero_lt_succ _,room,count ▸ capacity a.count f.processors fit.procs,
    space.separate,by simpa only [stripe,bootStripe,Nat.add_mul,Nat.add_assoc] using space.inputBound⟩
  obtain ⟨es,t,first,ct⟩ := read_run a f (preamble.length+81) pub mac s m frame layout fit hc count hs
  obtain ⟨_,teams,proc,lit,link,_,_⟩ := frame
  have procs := proc.symm.trans pin.processors
  have lits := lit.symm.trans pin.literal
  have str : f.stride = L.stride := by
    rw [BroadcastFrame.stride,Pins.Layout.stride,Pins.Layout.offset,teams.symm.trans pin.teams,lits,link.symm.trans pin.link]
    omega
  have physical (i : Fin (serialized (preamble++List.ofFn fields)).length) :
      (m (stripe.src f.stride i.val)).val = (serialized (preamble++List.ofFn fields))[i.val].toNat := by
    have cap := capacity a.count f.processors fit.procs
    have hx := stripe.installed_bit P _ m literal hs.positive (lits ▸ room)
      (by simpa only [serialized_length,List.length_append,List.length_ofFn,←count,←procs,stripe,bootStripe] using cap) i
    rw [str,hx]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Bool.toNat_le _) (Nat.one_lt_two_pow hpos.ne'))
  have words := suffixBits a f m preamble fields count physical
  have unchanged (i : ℕ) (hi : i ≤ 30) :
      frameField (readings pub) (readings dest) i = frameField (readings pub) (readings m) i := by
    change (stripe.image f.stride m a.count ((pub 0).val+i)).val = _
    rw [Stripe.image_outside m (Or.inl (by change (pub 0).val+i < a.dst; have := space.separate; omega))]
    rfl
  have hl : ExtendedFrame.Loaded (readings pub) (readings dest) a.dst preamble.length w :=
    ⟨(unchanged 28 (by decide)).trans loaded.1,(unchanged 29 (by decide)).trans loaded.2.1,
      (unchanged 30 (by decide)).trans loaded.2.2⟩
  obtain ⟨fs,z,last,ft, _unsigned⟩ := ExtendedFrame.install_run pub mac t dest a.dst preamble.length fields hl space words
  let run : Runs pub mac installFrame s m (es++fs) z (ExtendedFrame.installed dest (pub 0).val fields) := first.seq last
  exact ⟨es++fs,z,run,(show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..).trans_le
    (Nat.add_le_add ct ft),run.unsigned_events (by decide)⟩

end FiniteBoot

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryOutputModel.lean
section

/-! # Geometry output addresses and word order

Geometry frames name bits from high to low. The literal output directory names the
validity wire first, then all word bits from low to high, as consumed by the packer.
The same gate valuation supplies both the validity check and the complete word array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM GeometryFrameEncoding DiagonalResidueRAM

variable {σ : Type*} {o b w u v : ℕ}

/-- Output references grouped by word, in the order consumed by the RAM packer. -/
private def refChunks (t : Table σ o b) : List (List (Ref Bool σ t.size)) :=
  List.ofFn fun i => (List.ofFn (t.bit i)).reverse

/-- Read a geometry reference after executing the one shared gate program. -/
private def readBit (t : Table σ o b) (x : σ → Bool) (r : Ref Bool σ t.size) : Bool :=
  r.read id x (t.program.run x)

/-- The valid flag read by the native output guard. -/
def validBit (t : Table σ o b) (x : σ → Bool) : Bool := readBit t x t.valid

/-- Actual low-to-high output digits, with a separate list for each word. -/
def chunks (t : Table σ o b) (x : σ → Bool) : List (List Bool) :=
  (refChunks t).map (List.map (readBit t x))

@[simp] theorem chunks_length (t : Table σ o b) (x : σ → Bool) : (chunks t x).length = o := by
  simp [chunks,refChunks]

/-- Each chunk is the reverse of the named geometry wires for that word. -/
theorem chunk_eq (t : Table σ o b) (x : σ → Bool) (i : Fin o) :
    (chunks t x)[i.val]'(by simp) =
      (List.ofFn fun j => (t.bit i j).read id x (t.program.run x)).reverse := by
  simp [chunks,refChunks,readBit,List.map_reverse, List.map_ofFn, Function.comp_def]

/-- All output chunks have the frame's specified bit width, including width zero. -/
theorem chunk_width (t : Table σ o b) (x : σ → Bool) (bits : List Bool)
    (h : bits ∈ chunks t x) : bits.length = b := by
  obtain ⟨_,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  simp

/-- Reversing the named wires changes an MSB-first word into its LSB-first
representation with the identical natural value. -/
theorem value_reverse_ofFn (bits : Fin b → Bool) :
    TapeWord.value (List.ofFn bits).reverse = ParseBatchSort.value bits := by
  induction b with
  | zero => simp [TapeWord.value,ParseBatchSort.value]
  | succ b ih =>
    rw [List.ofFn_succ,List.reverse_cons,TapeWord.value_append,ParseBatchSort.value,ih]
    simp [TapeWord.value, Nat.mul_comm, Nat.add_comm]

/-- The packed RAM word has the same numerical value as the original geometry word. -/
theorem chunk_value (t : Table σ o b) (x : σ → Bool) (i : Fin o) :
    TapeWord.value ((chunks t x)[i.val]'(by simp)) =
      ParseBatchSort.value (fun j => (t.bit i j).read id x (t.program.run x)) := by
  rw [chunk_eq,value_reverse_ofFn]

/-- On a compiled geometry frame this is exactly the validity flag of the original circuit. -/
theorem compiled_valid {τ : Type*} [Fintype σ] (f : VerifierNetwork.Frame σ (Outputs o b))
    (pins : σ → τ ⊕ Bool) (x : τ → Bool) :
    validBit (compile f pins) x = f.eval (fun j => (pins j).elim x id) (.inr ()) :=
  valid_eval f pins x

/-- The packed output of a compiled frame gives its original MSB-first numerical word. -/
theorem compiled_chunk_value {τ : Type*} [Fintype σ] (f : VerifierNetwork.Frame σ (Outputs o b))
    (pins : σ → τ ⊕ Bool) (x : τ → Bool) (i : Fin o) :
    TapeWord.value ((chunks (compile f pins) x)[i.val]'(by simp)) =
      ParseBatchSort.value (fun j => f.eval (fun a => (pins a).elim x id) (.inl (i,j))) := by
  rw [chunk_value]
  exact congrArg ParseBatchSort.value (funext fun j => bit_eval f pins i j x)

/-- Address/bit pairs expected by the native indirect-gather loop, excluding the validity flag. -/
def outputPairs (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) (x : Fin u ⊕ Fin v → Bool) :
    List (ℕ × Bool) :=
  (refChunks t).flatten.map fun r => (address base r, readBit t x r)

/-- Literal address table. Its contents depend only on the compiled circuit and its base. -/
def referenceWords (w base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) : List (Word w) :=
  word w (address base t.valid) :: (refChunks t).flatten.map (word w ∘ address base)

private theorem ref_count (t : Table σ o b) : (refChunks t).flatten.length = o*b := by
  rw [List.length_flatten]
  simp [refChunks, List.map_ofFn, Function.comp_def,List.ofFn_const]

@[simp] theorem referenceWords_length (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) :
    (referenceWords w base t).length = o*b+1 := by simp only [referenceWords,List.length_cons,List.length_map,ref_count]

@[simp] theorem outputPairs_length (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) : (outputPairs base t x).length = o*b := by
  simp only [outputPairs,List.length_map,ref_count]

/-- The bit stream gathered through the directory is the concatenation of the packed chunks. -/
theorem outputPairs_bits (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) (x : Fin u ⊕ Fin v → Bool) :
    (outputPairs base t x).map Prod.snd = (chunks t x).flatten := by
  simp only [outputPairs,List.map_map, Function.comp_def, List.map_flatten, chunks]

/-- Every selected output points into the finite valuation bank, including repeated references. -/
theorem outputPairs_address_lt (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) (p : ℕ × Bool) (hp : p ∈ outputPairs base t x) :
    p.1 < gateBase base u v + t.size := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  exact address_lt base r

/-- The actual literal words and the gate-memory invariant supply the guard operand and
the complete indirect address/bit stream required by the native output reader. -/
theorem references_loaded (base ptr : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (m : Memory w)
    (advice : Words m ptr (referenceWords w base t))
    (run : Knows base x y (t.program.run (Sum.elim x y)) m)
    (fit : gateBase base u v + t.size ≤ 2^w) :
    m ptr = word w (address base t.valid) ∧
      m (address base t.valid) = wordBit w (validBit t (Sum.elim x y)) ∧
      sourcesAt m (ptr+1) (outputPairs base t (Sum.elim x y)) := by
  change Words m ptr ([word w (address base t.valid)] ++ _) at advice
  obtain ⟨first,rest⟩ := advice.append
  refine ⟨by simpa using first ⟨0, by simp⟩,run t.valid,?_⟩
  apply sourcesAt_of_words
  · simpa only [outputPairs,List.map_map,Function.comp_def,List.length_singleton] using rest
  · intro pair hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨(address_lt base r).trans_le fit, run r⟩

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryOutputTable.lean
section

/-! # Native output of a typed geometry table

After the shared gate program has populated its valuation bank, the compiled
reference directory supplies the operands of the guard and the gather. A
valid frame returns its output words and a false validity flag rejects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM RoutingISA GeometryFrameEncoding DiagonalResidueRAM

variable {o b w u v : ℕ}

/-- Exact number of temporary one-word bits written for the complete geometry output. -/
theorem chunks_flatten_length {σ : Type*} (t : Table σ o b) (x : σ → Bool) :
    (chunks t x).flatten.length = o*b := by
  rw [List.length_flatten,
    List.map_eq_replicate_iff.mpr (chunk_width t x), List.sum_replicate_nat, chunks_length]

private theorem base_le_address {k : ℕ} (base : ℕ) (r : Ref Bool (Fin u ⊕ Fin v) k) :
    base ≤ address base r := by
  cases r with
  | const b => simp [address]
  | var i => cases i <;> simp [address] <;> omega
  | gate i => simp [address,gateBase]; omega

/-- Each gathered output is a constant, input or gate inside the shared valuation bank. -/
theorem outputPairs_address_range (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) (p : ℕ × Bool) (hp : p ∈ outputPairs base t x) :
    base ≤ p.1 ∧ p.1 < gateBase base u v + t.size := by
  refine ⟨?_,outputPairs_address_lt base t x p hp⟩
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  exact base_le_address base r

/-- A valid typed table returns the specified packed words after exactly the native output
tick count. Either ordering of the temporary buffer and the valuation bank is allowed. -/
theorem table_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (count : l.count = o) (width : l.width = b)
    (fit : l.Fits w) (loaded : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (advice : Words m l.refs (referenceWords w base t))
    (knows : Knows base x y (t.program.run (Sum.elim x y)) m)
    (bound : gateBase base u v + t.size ≤ 2^w)
    (disjoint : l.temp+o*b ≤ base ∨ gateBase base u v + t.size ≤ l.temp)
    (valid : validBit t (Sum.elim x y) = true) :
    ∃ z, Exact pub mac code s m [] (ticks l.count l.width) z (resultMemory m l (chunks t (Sum.elim x y))) := by
  obtain ⟨ref,bit,src⟩ := references_loaded base l.refs t x y m advice knows bound
  rw [valid] at bit
  refine code_runs pub mac s m l (address base t.valid) (outputPairs base t _) (chunks t _) fit loaded hb
    ((address_lt base t.valid).trans_le bound) ref bit src ?_ (outputPairs_bits ..)
    ((chunks_length ..).trans count.symm) (fun bs h => (chunk_width t _ bs h).trans width.symm)
  intro p hp
  obtain ⟨lo,hi⟩ := outputPairs_address_range base t _ p hp
  rw [count,width]
  exact disjoint.elim (fun h => .inr (h.trans lo)) (fun h => .inl (hi.trans_le h))

/-- If the typed validity reference evaluates to false, the native output interpreter
rejects before either write loop. This holds for every event trace and final state. -/
theorem table_invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (fit : l.Fits w) (loaded : l.loaded pub m)
    (hb : (pub 0).val+108 < 2^w) (advice : Words m l.refs (referenceWords w base t))
    (knows : Knows base x y (t.program.run (Sum.elim x y)) m)
    (bound : gateBase base u v + t.size ≤ 2^w) (invalid : validBit t (Sum.elim x y) = false)
    {es z mz} : ¬ Runs pub mac code s m es z mz := by
  obtain ⟨ref,bit,_⟩ := references_loaded base l.refs t x y m advice knows bound
  rw [invalid] at bit
  have hr := fit.refsEnd
  exact invalid_no_run pub mac s m l (address base t.valid) loaded hb (by omega)
    ((address_lt base t.valid).trans_le bound) ref bit

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryOutputStaged.lean
section

/-! # Complete native geometry frame evaluation

A single literal packet supplies the gate table, input addresses and all output
references. The machine evaluates the shared table once, checks its validity
wire, and packs every selected word. Geometry inputs are public, so the
returning execution is unique even on arbitrary ambient choice tapes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open GeometryFrameEncoding DiagonalResidueRAM

variable {w u o b : ℕ}

/-- Count the words encoding the header, program, input list, and output directory. -/
def packetCount (u k o b : ℕ) : ℕ := 6+3*k+u+(o*b+1)

/-- The whole geometry stage on the ordinary native ISA. -/
def staged : Code := .seq GeometryAdvicePrepare.stage code

/-- Exact cost including unpacking, shared gate evaluation, and output scatter. -/
def stagedTicks (w u k o b : ℕ) : ℕ :=
  GeometryAdvicePrepare.stageTicks u k (packetCount u k o b) w + ticks o b

/-- The instruction bound charges each literal bit, gate, query bit and output bit. -/
theorem stagedTicks_le (w u k o b : ℕ) : stagedTicks w u k o b ≤
    8*packetCount u k o b*(w+1) + 7*u + 14*k + 15*o*(b+1) + 97 := by
  have hp := DiagonalTallyBits.ticks_le (packetCount u k o b) w
  have hs := ticks_le o b
  unfold stagedTicks GeometryAdvicePrepare.stageTicks GeometryAdvicePrepare.prepareTicks
  omega

/-- The concrete placements used by the two stages. -/
structure Placement (pub : Arg → Word w) (l : Layout) (base start dense : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) : Prop where
  /-- All input and program bytes fit the staging layout. -/
  input : GeometryAdvicePrepare.Layout base start dense src t.size w (packetCount u t.size o b)
  /-- Output packing uses a bounded and disjoint workspace. -/
  output : l.Fits w
  /-- One result word for each requested output. -/
  count : l.count = o
  /-- The declared word width is the geometry pin width. -/
  width : l.width = b
  /-- The output references follow the ordinary gate and input packet. -/
  directory : l.refs = start+(6+3*t.size+u)
  /-- The temporary gather cannot overwrite any output source. -/
  temporary : l.temp+o*b ≤ base ∨ gateBase base u 0+t.size ≤ l.temp
  /-- The complete geometry header fits in physical address space. -/
  frameFit : (pub 0).val+108 < 2^w
  /-- Each output header field survives packet materialization and gate evaluation. -/
  frameOutside : ∀ i, 104 ≤ i → i ≤ 108 →
    ((pub 0).val+i < base ∨ gateBase base u 0+t.size ≤ (pub 0).val+i) ∧
    ((pub 0).val+i < start ∨ start+packetCount u t.size o b ≤ (pub 0).val+i)

/-- The packed gate and output advice and the input query exist at real memory addresses. -/
structure Input (pub : Arg → Word w) (m : Memory w) (l : Layout) (base start dense : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) : Prop where
  /-- The first packer reads its four true frame words. -/
  packFrame : GeometryAdvicePrepare.frame98 pub m dense start (packetCount u t.size o b)
  /-- The output processor reads its five true frame words. -/
  outputFrame : l.loaded pub m
  /-- The delivered literal packet holds the gate records and the appended output directory. -/
  bits : DiagonalTallyBits.WordsAt m dense
    ((payload w base start t.circuit src ++ referenceWords w base t).map BurstRAM.wordBits)
  /-- The indirect input list points to the actual query bits. -/
  sources : ∀ i, m (src i) = wordBit w (x i)

/-- The complete output array and all memory outside the four writable intervals. -/
structure Result (m mz : Memory w) (l : Layout) (base start : ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) : Prop where
  /-- Packed word values agree with the original high-to-low geometry bit numbering. -/
  words : ∀ i : Fin o, mz (l.dest+i.val) =
    word w (ParseBatchSort.value fun j => (t.bit i j).read id (Sum.elim x Fin.elim0)
      (t.program.run (Sum.elim x Fin.elim0)))
  /-- Valuations, packet words, gather bits and packed outputs are the sole mutable regions. -/
  outside : ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
    (a < start ∨ start+packetCount u t.size o b ≤ a) →
    (a < l.temp ∨ l.temp+o*b ≤ a) → (a < l.dest ∨ l.dest+o ≤ a) → mz a = m a

private theorem stage_inputs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x) :
    ∃ z mz, Exact pub mac GeometryAdvicePrepare.stage s m []
      (GeometryAdvicePrepare.stageTicks u t.size (packetCount u t.size o b) w) z mz ∧
      l.loaded pub mz ∧ Words mz l.refs (referenceWords w base t) ∧
      Knows base x Fin.elim0 (t.program.run (Sum.elim x Fin.elim0)) mz ∧
      ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
        (a < start ∨ start+packetCount u t.size o b ≤ a) → mz a = m a := by
  obtain ⟨z,mz,r,_,_,known,packet,keep⟩ := GeometryAdvicePrepare.stage_runs pub mac s m base start dense src
    t.circuit x (referenceWords w base t)
    (by simpa [packetCount] using L.input) (by have := L.frameFit; omega)
    (by simpa [packetCount] using h.packFrame) h.bits h.sources
  have keep' : ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
        (a < start ∨ start+packetCount u t.size o b ≤ a) → mz a = m a := by
    simpa only [packetCount,referenceWords_length] using keep
  have field (i : ℕ) (lo : 104 ≤ i) (hi : i ≤ 108) : mz ((pub 0).val+i) = m ((pub 0).val+i) :=
    keep' _ (L.frameOutside i lo hi).1 (L.frameOutside i lo hi).2
  refine ⟨z,mz,by simpa only [packetCount,referenceWords_length] using r,?_,?_,known,keep'⟩
  · unfold Layout.loaded
    simp only [field 104 (by decide) (by decide),field 105 (by decide) (by decide),
      field 106 (by decide) (by decide),field 107 (by decide) (by decide),field 108 (by decide) (by decide)]
    exact h.outputFrame
  · simpa only [L.directory,payload_length] using (Words.append packet).2

/-- All geometrical words are obtained by native execution of the staged literal reader,
with no choices and a single gate scan for all result coordinates. -/
theorem staged_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x)
    (valid : validBit t (Sum.elim x Fin.elim0) = true) :
    ∃ z mz, Exact pub mac staged s m [] (stagedTicks w u t.size o b) z mz ∧ Result m mz l base start t x := by
  obtain ⟨a,ma,pre,frame,refs,knows,keep⟩ := stage_inputs pub mac s m l base start dense src t x L h
  have fit : gateBase base u 0+t.size ≤ 2^w :=
    L.input.valuation.trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) L.input.packed))
  obtain ⟨z,run⟩ := table_runs pub mac a ma l base t x Fin.elim0 L.count L.width L.output frame
    L.frameFit refs knows fit L.temporary valid
  let ys := chunks t (Sum.elim x Fin.elim0)
  refine ⟨z,resultMemory ma l ys,?_,?_⟩
  · simpa only [staged,stagedTicks,L.count,L.width,List.nil_append] using pre.seq run
  · constructor
    · intro i
      exact (resultMemory_word ma l ys ⟨i.val,by simp [ys]⟩).trans
        (congrArg (word w) (chunk_value t _ i))
    · intro j hv hp ht hd
      exact (resultMemory_outside ma l ys j (by simpa [ys] using hd)
        (by simpa only [ys,chunks_flatten_length] using ht)).trans (keep j hv hp)

/-- A false validity bit admits no execution through the complete geometry stage.
The shared gate evaluator consumes zero private guesses on its unique returning path. -/
theorem staged_invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x)
    (invalid : validBit t (Sum.elim x Fin.elim0) = false) {es z mz} :
    ¬ Runs pub mac staged s m es z mz := by
  obtain ⟨a,ma,⟨ds,pre,tr⟩,frame,refs,knows,_⟩ := stage_inputs pub mac s m l base start dense src t x L h
  have fit : gateBase base u 0+t.size ≤ 2^w :=
    L.input.valuation.trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) L.input.packed))
  intro r
  cases r with
  | atom atomic => cases atomic
  | seq first rest =>
    rename_i ds' z' m' fs
    obtain ⟨rfl,rfl,rfl⟩ := unique_returns (c := GeometryAdvicePrepare.stage) (by decide) pre first
      (tail := ds'.flatMap TeamRAM.Event.choices) (tail' := []) (by rw [tr.2.1]; simp)
    exact table_invalid_no_run pub mac _ _ l base t x Fin.elim0 L.output frame
      L.frameFit refs knows fit invalid rest

set_option maxRecDepth 4000 in
/-- On a valid packet, native execution accepts exactly the unique chronological
trace supplied by the returning no-choice path, including the previous value of each store. -/
theorem staged_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es z mz n} (r : Runs pub mac staged s m es z mz) (tr : TraceOK es [] n)
    (tape : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (staged.program.fetch pub mac) ⟨0,s⟩ m tape = some fs ↔
      fs = es ∧ tape = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := staged) (by decide)]
  constructor
  · rintro ⟨⟨_,_,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := unique_returns (c := staged) (by decide) r run
      (tail := fs.flatMap TeamRAM.Event.choices) (tail' := []) (by rw [tr.2.1]; simp)
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨z,mz,r⟩,rfl⟩

/-- A native accepting event stream exists exactly when the circuit's validity
output is true, with all circuit inputs supplied by the shared placement. -/
theorem staged_accepts_iff (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x) :
    (∃ tape es, TeamRAM.execute (staged.program.fetch pub mac) ⟨0,s⟩ m tape = some es) ↔
      validBit t (Sum.elim x Fin.elim0) = true := by
  constructor
  · rintro ⟨_,_,he⟩
    obtain ⟨⟨_,_,run⟩,_⟩ := (Code.execute_iff_runs (c := staged) (by decide)).mp he
    cases hflag : validBit t (Sum.elim x Fin.elim0) with
    | false => exact (staged_invalid_no_run pub mac s m l base start dense src t x L h hflag run).elim
    | true => rfl
  · intro hflag
    obtain ⟨_,_,⟨es,run,_⟩,_⟩ := staged_runs pub mac s m l base start dense src t x L h hflag
    exact ⟨_,es,run.execute⟩

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryAdviceCharge.lean
section

/-! # Accounting for the actual geometry packet and its native instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdviceRate

open VPVNP VPVNP.BurstRAM GeometryFrameEncoding GeometryAdvice
open TeamScales TeamContraction

/-- Packed word count: six operands, three words per gate, query addresses, the
validity reference, and one address per output bit. -/
def packetWords (k u o b : ℕ) := 6+3*k+u+(o*b+1)

/-- The serialized packet length in the actual literal bit representation. -/
theorem bits_length {u o b W : ℕ} (base start : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ) :
    (serialized (DiagonalResidueRAM.payload W base start t.circuit src ++
        GeometryOutput.referenceWords W base t)).length = packetWords t.size u o b*W := by
  simp [serialized_length,DiagonalResidueRAM.payload_length,packetWords]

/-- The combined native charge of literal-stripe reads, packet staging and output gathering. -/
def ticks (k u o b W : ℕ) :=
  beginStripe.slots + packetWords k u o b*W*(copyStripeBit.slots+1)+1 +
    GeometryAdvicePrepare.stageTicks u k (packetWords k u o b) W + GeometryOutput.ticks o b

/-- The live interpreter's cost, including serialization, is linear in the
number of wires times the machine word width. The upper bound permits the
four-gate AND/NOT expansion of each geometry frame gate. -/
theorem charge_le {g k u o b W : ℕ} (hk : k ≤ 4*g) (hb : 1 ≤ b) :
    ticks k u o b W + packetWords k u o b*W ≤ 3072*(g+u+o*b+1)*(W+1) := by
  let words := packetWords k u o b
  have hs := GeometryAdvicePrepare.stageTicks_le u k words W
  have ho := GeometryOutput.ticks_le o b
  have hinit : beginStripe.slots ≤ 100 := by decide
  have hbit : copyStripeBit.slots+1 = 10 := by decide
  have hrow : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have hwords : words ≤ 12*(g+u+o*b+1) := by unfold words packetWords; omega
  have charge : ticks k u o b W + words*W ≤ 256*words*(W+1) := by
    unfold ticks
    change beginStripe.slots + words*W*(copyStripeBit.slots+1)+1 +
      GeometryAdvicePrepare.stageTicks u k words W + GeometryOutput.ticks o b + words*W ≤ _
    rw [hbit]
    have hu : u ≤ words := by unfold words packetWords; omega
    have hk' : k ≤ words := by unfold words packetWords; omega
    have hob : o*b ≤ words := by unfold words packetWords; omega
    have seven : 7 ≤ words := by unfold words packetWords; omega
    nlinarith
  calc
    _ ≤ 256*words*(W+1) := charge
    _ ≤ 256*(12*(g+u+o*b+1))*(W+1) := by gcongr
    _ = _ := by ring

/-- Both compact indices used in the site prefix fit the rounded physical address width. -/
theorem indexWidths {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    1 ≤ logWidth r n ∧ Nat.clog 2 (n+1) ≤ logWidth r n ∧ Nat.clog 2 r ≤ logWidth r n := by
  have he : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [he]
  have hn' := Nat.le_mul_of_pos_right (2*n) hr
  have hr' := Nat.le_mul_of_pos_left r (by omega : 0 < 2*n)
  exact ⟨Nat.clog_pos (by decide) (by omega),
    Nat.clog_mono_right _ (by omega), Nat.clog_mono_right _ hr'⟩

/-- The actual program prefix, two input cuts, three startup fields, site metadata
and the separate residue-advice bit all lie in this initial interval. -/
theorem prefix_le (p : UniversalMachine.Program) (args regs W : ℕ) {r n : ℕ}
    (hr : 1 ≤ r) (hn : 1 ≤ n) :
    entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) ≤
      (UniversalMachine.programPrefix p).length + (args+regs+12)*W + 12*logWidth r n+16 := by
  obtain ⟨_,h₁,h₂⟩ := indexWidths hr hn
  unfold entryLiteral cutWidth setupWidth ProcessorSlots.prefixCapacity TeamContraction.Wires.frameWidth
  nlinarith

end GeometryAdviceRate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryAdviceRate.lean
section

/-! # Literal reserve and running time for the geometry advice

A fixed polynomial in the rounded address length can be absorbed in the
exponent gap between the input charge and the geometry clock. One eighth of
each literal suffices for its stripe, starting at one quarter. The processor
prefix and the private directory tail are both disjoint from this interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdviceRate

open Filter TeamScales VPVNP TeamContraction

/-- Number of reserved geometry bits per processor, with at least one position
so that the stripe reader's Euclidean division is always defined. -/
def stripeWidth (bits r : ℕ) := max 1 (bits ⌈/⌉ r)

/-- Every serialized bit has a processor and an offset in its stripe. -/
theorem stripe_capacity (bits : ℕ) {r : ℕ} (hr : 1 ≤ r) : bits ≤ r*stripeWidth bits r :=
  (ceilDiv_le_iff_le_mul hr).mp (le_max_right ..)

private theorem charge_bound {g k u o b W r n D E : ℕ} {A B σ : ℝ} (hσ : 0 ≤ σ)
    (hr : 1 ≤ r) (hn : 1 ≤ n) (hb : 1 ≤ b) (hk : k ≤ 4*g)
    (hsize : ((g+u+o*b : ℕ) : ℝ) ≤ A*r*(n:ℝ)^σ*(logWidth r n : ℝ)^D)
    (hword : (W : ℝ) ≤ B*(logWidth r n : ℝ)^E) :
    ((ticks k u o b W + packetWords k u o b*W : ℕ) : ℝ) ≤
      r * (3072*(A+1)*(B+1)*(n:ℝ)^σ*(logWidth r n : ℝ)^(D+E)) := by
  let L : ℝ := logWidth r n
  let H := (r : ℝ)*(n:ℝ)^σ*L^D
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast (indexWidths hr hn).1
  have hN : 1 ≤ (n:ℝ)^σ := Real.one_le_rpow (by exact_mod_cast hn) hσ
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) hN) (one_le_pow₀ hL)
  have hS : ((g+u+o*b+1 : ℕ) : ℝ) ≤ (A+1)*H := by
    have hs : ((g+u+o*b : ℕ) : ℝ) ≤ A*H := by simpa [H,L,mul_assoc] using hsize
    rw [Nat.cast_add_one,add_mul,one_mul]
    linarith
  have hW : ((W+1 : ℕ) : ℝ) ≤ (B+1)*L^E := by
    rw [Nat.cast_add_one,add_mul,one_mul]
    exact add_le_add hword (one_le_pow₀ hL)
  have h := charge_le (W := W) (u := u) (o := o) hk hb
  calc
    _ ≤ (3072:ℝ)*((g+u+o*b+1:ℕ):ℝ)*((W+1:ℕ):ℝ) := by exact_mod_cast h
    _ ≤ (3072:ℝ)*((A+1)*H)*((B+1)*L^E) := by
      have nonneg := (Nat.cast_nonneg (g+u+o*b+1)).trans hS
      gcongr
    _ = _ := by simp only [H,L,pow_add]; ring

/-- One team-size exponent suffices for both native time and literal storage,
uniformly for all constants in the fixed polynomial bounds. The input bound uses
the original frame gate count, the query wires, and all output bits. The physical
processor startup uses the actual fixed program, register frame, metadata fields
and the independent residue-advice bit. -/
theorem eventually_fits_exponent (D E : ℕ) {σ γ α : ℝ} (hσ : 0 ≤ σ) (slack : σ < γ) (hα : γ < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ (r g k u o b W : ℕ), 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → k ≤ 4*g →
      ((g+u+o*b : ℕ):ℝ) ≤ A*r*(n:ℝ)^σ*(logWidth r n:ℝ)^D →
      (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      let bits := packetWords k u o b*W
      ticks k u o b W + bits ≤ r*width n γ ∧
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
      bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
      literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 := by
  let δ := (γ-σ)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hγ : 0 < γ := hσ.trans_lt slack
  obtain ⟨ω,hω,hlog⟩ := exists_polylog_budget (D+E+1) hδ
  refine ⟨ω,hω,fun A B hA hB p args regs => ?_⟩
  let C := (3072:ℝ)*(A+1)*(B+1)
  let M : ℝ := (UniversalMachine.programPrefix p).length + (args+regs+12:ℕ)*B + 12 + 16
  have clock := Packing.eventually_le_rounded_width (by dsimp [δ]; linarith : σ+δ<γ)
    hγ (by norm_num : (0:ℝ)<1) C
  have head := Packing.eventually_le_rounded_width (by dsimp [δ]; linarith : δ<γ)
    hγ (by norm_num : (0:ℝ)<1) M
  have room := Packing.eventually_le_rounded_width hα (by linarith) (by norm_num : (0:ℝ)<1) 16
  filter_upwards [hlog,clock,head,room,eventually_ge_atTop 1] with n logN clockN headN roomN hn
  simp only [one_mul] at clockN headN roomN
  intro r g k u o b W hr hrω hb hk hsize hword bits
  let L : ℝ := logWidth r n
  let powN := (n:ℝ)^δ
  let clockWidth := width n γ
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast (indexWidths hr hn).1
  have oneN : 1 ≤ powN := Real.one_le_rpow (by exact_mod_cast hn) hδ.le
  have logPow (i : ℕ) (hi : i ≤ D+E+1) : L^i ≤ powN :=
    (pow_le_pow_right₀ hL hi).trans (logN r hr hrω)
  have hcost : ticks k u o b W + bits ≤ r*clockWidth := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    calc
      _ ≤ (r:ℝ)*(C*(n:ℝ)^σ*L^(D+E)) :=
        charge_bound hσ hr hn hb hk hsize hword
      _ ≤ (r:ℝ)*(C*(n:ℝ)^σ*powN) := by
        have hC : 0 ≤ C := by unfold C; positivity
        gcongr
        exact logPow _ (by omega)
      _ = (r:ℝ)*(C*(n:ℝ)^(σ+δ)) := by
        rw [mul_assoc C, ← Real.rpow_add npos]
      _ ≤ _ := mul_le_mul_of_nonneg_left clockN (by positivity)
  have hpre : entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) ≤ clockWidth := by
    apply (Nat.cast_le (α := ℝ)).mp
    have hp := prefix_le p args regs W hr hn
    have hw := hword.trans (mul_le_mul_of_nonneg_left (logPow E (by omega)) hB)
    have hl : L ≤ powN := by simpa using logPow 1 (by omega)
    calc
      _ ≤ (((UniversalMachine.programPrefix p).length : ℝ) + (args+regs+12:ℕ)*(W:ℝ) + 12*L+16) := by
        dsimp only [L]
        exact_mod_cast hp
      _ ≤ (UniversalMachine.programPrefix p).length*powN + (args+regs+12:ℕ)*(B*powN) + 12*powN+16*powN := by
        gcongr
        · exact (le_mul_of_one_le_right (by positivity) oneN)
        · linarith
      _ = M*powN := by unfold M; ring
      _ ≤ _ := headN
  have hwpos : 1 ≤ clockWidth := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using
      (Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n:ℝ)) hγ.le)
  have scale : 16*clockWidth ≤ literal α n := by
    have hf : (clockWidth:ℝ) ≤ (n:ℝ)^γ := Nat.floor_le (by positivity)
    exact_mod_cast ((mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 16)).trans roomN)
  have hs : stripeWidth bits r ≤ clockWidth := max_le hwpos ((ceilDiv_le_iff_le_mul hr).mpr (by omega))
  exact ⟨hcost,by omega,stripe_capacity bits hr,by omega,by omega⟩

/-- The previously used 0.93-to-0.95 rate follows by specializing the two exponents. -/
theorem eventually_fits (D E : ℕ) {α : ℝ} (hα : (95/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ (r g k u o b W : ℕ), 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → k ≤ 4*g →
      ((g+u+o*b : ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D →
      (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      let bits := packetWords k u o b*W
      ticks k u o b W + bits ≤ r*width n (95/100:ℝ) ∧
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
      bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
      literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 :=
  eventually_fits_exponent D E (by norm_num) (by norm_num) hα

/-- A 0.92 input exponent leaves a strictly smaller than 0.93 native running
time in Proposition 7.2(ii), including the physical packet. -/
theorem eventually_paper_clock (D E : ℕ) {α : ℝ} (hα : (93/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ n : ℕ in atTop,
      ∀ (r g k u o b W : ℕ), 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → k ≤ 4*g →
      ((g+u+o*b : ℕ):ℝ) ≤ A*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^D →
      (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      ((ticks k u o b W+packetWords k u o b*W:ℕ):ℝ) < r*(n:ℝ)^(93/100:ℝ) := by
  obtain ⟨ω,hω,h⟩ := eventually_fits_exponent D E (σ:=92/100) (γ:=37/40) (by norm_num)
    (by norm_num) (lt_trans (by norm_num : (37/40:ℝ)<93/100) hα)
  refine ⟨ω,hω,fun A B hA hB => ?_⟩
  filter_upwards [h A B hA hB UniversalMachine.emptyProgram 0 0,eventually_ge_atTop 2] with n hn hn2
  intro r g k u o b W hr small hb hk size word
  have ct := (hn r g k u o b W hr small hb hk size word).1
  have floor : ((width n (37/40):ℕ):ℝ) ≤ (n:ℝ)^(37/40:ℝ) := Nat.floor_le (by positivity)
  have nr : (1:ℝ) < n := by exact_mod_cast (by omega : 1<n)
  have rr : (0:ℝ) < r := by exact_mod_cast (by omega : 0<r)
  exact (by exact_mod_cast ct : ((ticks k u o b W+packetWords k u o b*W:ℕ):ℝ) ≤
    (r:ℝ)*(width n (37/40):ℝ)).trans_lt (mul_lt_mul_of_pos_left
      (floor.trans_lt (Real.rpow_lt_rpow_of_exponent_lt nr (by norm_num))) rr)

end GeometryAdviceRate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteWideBootScale.lean
section

/-! # Uniform cost and literal space for the finite-field boot

All 81 extended-frame fields are stored after the physical startup prefix
and before the geometry stripe. The team-size exponent precedes the fixed
program and constant word-growth bound. The same estimates cover the full
interval from one processor to the stretched-exponential batch bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteBoot

open GeometryAdvice RoutingISA TeamContraction VPVNP Filter

/-- Start of the independent bootstrap advice after the program, ordinary
public arguments, handoff fields, and the older one-bit advice slot. -/
def offset (p : UniversalMachine.Program) (args regs r W n : ℕ) :=
  entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1)

/-- The actual proven native boot bound at the 81-word finite-field frame. -/
def bootTicks (W : ℕ) := setup.slots + (81*W)*(copyStripeBit.slots+1)+1 +
  (ExtendedFrame.setup.slots+8*81*(W+1)+8)

private theorem ticks_bound (W : ℕ) (hW : 0 < W) : bootTicks W ≤ 4096*W := by
  have h₁ : setup.slots ≤ 100 := by decide
  have h₂ : ExtendedFrame.setup.slots ≤ 100 := by decide
  have h₃ : copyStripeBit.slots+1 = 10 := by decide
  unfold bootTicks
  rw [h₃]
  omega

/-- For every sufficiently large length, every positive batch up to the
chosen upper bound fits both the real processor prefix and the entire
multi-bit boot stripe in the first quarter of the literal. -/
theorem eventually_fits (E : ℕ) {α : ℝ} (hα : (95/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ B : ℝ, 0 ≤ B → ∀ (p : UniversalMachine.Program) (args regs : ℕ),
      ∀ᶠ n : ℕ in atTop, ∀ r W : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ W →
      (W:ℝ) ≤ B*(TeamScales.logWidth r n:ℝ)^E →
      bootTicks W ≤ r*TeamScales.width n (95/100:ℝ) ∧
      offset p args regs r W n + width (81*W) r < TeamScales.literal α n/4 := by
  obtain ⟨ω,hω,all⟩ := GeometryAdviceRate.eventually_fits 0 E hα
  refine ⟨ω,hω,fun B hB p args regs => ?_⟩
  filter_upwards [all 4096 B (by norm_num) hB p (args+81) regs,eventually_ge_atTop 1] with n hn npos
  intro r W hr hbatch hW hword
  have hnreal : (1:ℝ) ≤ n := by exact_mod_cast npos
  have hrreal : (1:ℝ) ≤ r := by exact_mod_cast hr
  have cost : ((0+4096+0*1:ℕ):ℝ) ≤ 4096*r*(n:ℝ)^(93/100:ℝ)*(TeamScales.logWidth r n:ℝ)^0 := by
    simp only [pow_zero,mul_one]
    norm_num
    have one := Real.one_le_rpow hnreal (by norm_num : (0:ℝ) ≤ 93/100)
    nlinarith [mul_le_mul hrreal one (by norm_num : (0:ℝ) ≤ 1) (by positivity : (0:ℝ) ≤ r)]
  have h := hn r 0 0 4096 0 1 W hr hbatch le_rfl (by simp) cost hword
  have charge := h.1
  have room := h.2.1
  have packet : GeometryAdviceRate.packetWords 0 4096 0 1 ≥ 4096 := by decide
  have tw := ticks_bound W hW
  have bits := Nat.mul_le_mul_right W packet
  have stripe : width (81*W) r ≤ 81*W := width_le (by omega) hr (Nat.le_mul_of_pos_left _ hr)
  have hoff : offset p args regs r W n + 81*W =
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r (args+81) regs W n+1) := by
    unfold offset entryLiteral ProcessorSlots.prefixCapacity
    ring
  exact ⟨tw.trans (bits.trans ((Nat.le_add_left ..).trans charge)),(Nat.add_le_add_left stripe _).trans_lt (hoff ▸ room)⟩

end FiniteBoot

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteLiteral.lean
section

/-! # The free literal field at a field-valued processor

The literal address uses the encoded size of the program that actually runs.
After that program, the public decoder, role and handoff fields, and the first
advice bit, every following free position reads exactly its assigned bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA.Pins

variable {pc reg k routines R r w a d : ℕ}

/-- Absolute offset of the first free bit, using the actual field-program length. -/
abbrev freeStartWith (physical : Program) (r k reg w n : ℕ) :=
  FiniteBoot.offset physical k reg r w n

/-- The free literal follows the distributed reference bit of this same physical program. -/
theorem freeStartWith_eq_adviceOffsetWith_succ (physical : Program) (r k reg w n : ℕ) :
    freeStartWith physical r k reg w n = adviceOffsetWith physical r k reg w n + 1 := by
  simp only [freeStartWith,FiniteBoot.offset,adviceOffsetWith,entryLiteral,Nat.add_assoc]

/-- The whole free suffix on the true literal, in its original order. -/
theorem literal_splitWith (physical : Program) (P : TeamOpcode.Program pc reg k routines)
    (S : SiteData R r reg k w a) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    ∃ pref : List Bool, pref.length = freeStartWith physical r k reg w n ∧ F.literal j = pref ++ List.ofFn (S.free u j) := by
  intro G F
  let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let control := sitePrefix (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
  let first := programPrefix physical ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let cap := prefixCapacity r k reg w n
  refine ⟨first ++ control ++ List.replicate (cap-control.length) false ++ [S.advice u j],?_,?_⟩
  · have hc : control.length ≤ cap := sitePrefix_length_le ..
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,first,
      TeamTapeInput.length_parameters,length_setupBits,freeStartWith,FiniteBoot.offset,entryLiteral]
    dsimp only [cap] at *
    unfold cutWidth
    omega
  · change programPrefix physical ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,control,cap,payload,List.append_assoc]

/-- Read a supplied free bit on the same raw input that reaches the field
accumulator and its native row checker. -/
theorem literal_free_getWith (physical : Program) (P : TeamOpcode.Program pc reg k routines)
    (S : SiteData R r reg k w a) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (ibase hbase starbase : ℕ) (z : Fin a) :
    let G := wiringWith physical P S d link n e fit
    ((G.processorFields u pin ext ibase hbase starbase).literal j)[freeStartWith physical r k reg w n+z.val]? =
      some (S.free u j z) := by
  intro G
  obtain ⟨pref,hl,eq⟩ := literal_splitWith physical P S link n e fit u j pin ext ibase hbase starbase
  rw [eq,←hl,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  simp

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionJointProgram.lean
section

/-! # Joint advice for the actual selected field or signed processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Pins
open private literalRow_eq from OAI.Computability.BorderVNP.CrossingJunctionCost

variable {pc reg k routines R r w a d link n e : ℕ}
variable (physical : Program) (P : TeamOpcode.Program pc reg k routines) (S : SiteData R r reg k w a)
variable (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
variable (fit : fitsWith physical reg k r w a R link n e)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ib hb sb : ℕ)

local notation "start" => freeStartWith physical r k reg w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "wired" => wiringWith physical P sites d link n e fit
local notation "fields" => Wiring.processorFields (wired) u pin ext ib hb sb

/-- The real field-valued, or signed, processor with its own program prefix obtains
the same canonical joint image. Its physical prefix length is computed from that program. -/
theorem joint_image_with (room : JointRoom D start a boot geom) :
    JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val (fields) := by
  refine ⟨room, fun j {addr} lo hi => ?_⟩
  have len := room.literal
  let z : Fin a := ⟨addr-start,by omega⟩
  have off : start+z.val = addr := by dsimp only [z]; omega
  have bit := literal_free_getWith physical P sites link n e fit u j pin ext ib hb sb z
  change ((fields).literal j)[start+z.val]? = some (D.literalBit (fun _ =>
    jointHead boot geom (bootBits u) (geomBits u)) strings u.val j.val (start+z.val)) at bit
  rwa [off] at bit

/-- A field processor's private-data directory reads the same literal that contains
the actual weighted program and its signed/field-specific startup parameters. -/
theorem joint_literal_with (room : JointRoom D start a boot geom) (j : Fin r) :
    (fields).literal j = List.ofFn (fun i : Fin D.literal => D.literalBit (wired).literalHead strings u j i) := by
  obtain ⟨pref,len,eq⟩ := literal_splitWith physical P sites link n e fit u j pin ext ib hb sb
  have lf : ((fields).literal j).length = D.literal :=
    (congrArg List.length eq).trans (by rw [List.length_append,List.length_ofFn,len,room.literal])
  apply literalRow_eq (wired) D u j pin ext ib hb sb strings (fields) rfl lf
  intro i hi
  have bs := room.bootStart
  have be := room.bootEnd
  have ge := room.geomEnd
  have im := joint_image_with physical P S D pack boot geom bootBits geomBits strings fit u pin ext ib hb sb room
  exact (im.free j (by omega : start ≤ i.val) i.isLt).trans
    (congrArg some (literalBit_tail D _ _ _ _ _ _ hi))

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPacketWords.lean
section

/-! # Actual packed word banks in the native gathered reference packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA

variable {w d : ℕ}

private theorem word_window {w : ℕ} (mem : Memory w) (base : ℕ)
    (before after : List Bool) (xs : List (List Bool))
    (bits : ∀ j < (before ++ xs.flatten ++ after).length, (mem (base+j)).val =
      ((before ++ xs.flatten ++ after)[j]?.getD false).toNat) :
    DiagonalTallyBits.WordsAt mem (base+before.length) xs := by
  apply DiagonalResidueRAM.wordsAt_of_flat
  intro j
  have hj := j.isLt
  have mid : before.length+j.val < (before ++ xs.flatten).length := by
    simp only [List.length_append]
    omega
  have lt : before.length+j.val < (before ++ xs.flatten ++ after).length := by
    simp only [List.length_append] at mid ⊢
    omega
  have h := bits _ lt
  rw [List.getElem?_append_left mid, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hj, Option.getD_some, ← Nat.add_assoc] at h
  exact h

/-- The contiguous literal packet supplies the exact two decoded word banks and
the trailing reference index, all at their native addresses. -/
theorem ReferencePacket.word_banks (packet : ReferencePacket w d) (mem : Memory w) (dense : ℕ)
    (bitAt : ∀ i < packet.bits.length, (mem (dense+i)).val = (packet.bits[i]?.getD false).toNat) :
    DiagonalTallyBits.WordsAt mem dense (packet.entry.map wordBits) ∧
      DiagonalTallyBits.WordsAt mem (dense+packet.entry.length*w) ((List.ofFn packet.extension).map wordBits) ∧
      ∀ i : Fin d, (mem (dense+packet.offset+i.val)).val = (packet.reference i).toNat := by
  let front := (packet.entry.map wordBits).flatten
  let extension := (List.ofFn packet.extension).map wordBits
  have hfront : front.length = packet.entry.length*w := by
    change (packet.entry.flatMap wordBits).length = _
    simp [List.length_flatMap]
  have split : packet.bits = front ++ extension.flatten ++ List.ofFn packet.reference := by
    simp [ReferencePacket.bits,front,extension,List.flatMap_def]
  constructor
  · have h := word_window mem dense [] (extension.flatten ++ List.ofFn packet.reference) (packet.entry.map wordBits)
    apply (Nat.add_zero dense) ▸ h
    change ∀ i < ([] ++ front ++ (extension.flatten ++ List.ofFn packet.reference)).length, _
    simpa only [List.nil_append,List.append_assoc,split] using bitAt
  constructor
  · rw [← hfront]
    apply word_window mem dense front (List.ofFn packet.reference) extension
    simpa only [split] using bitAt
  · intro i
    have hi : packet.offset+i.val < packet.bits.length := by rw [packet.bits_length]; omega
    have h := bitAt _ hi
    simpa only [packet.reference_at i,Option.getD_some,Nat.add_assoc] using h

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPacketFrame.lean
section

/-! # Public scalar fields of the three-stage literal packet startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The ordinary public parameter at the specified zero-based frame field. -/
def operand {w : ℕ} (pub : Arg → Word w) (i : ℕ) : ℕ := readings pub (Fin.ofNat 32 (i+1))

/-- The joint startup needs only broadcast geometry, pin geometry and the three scalar
fields of each gather/decoder. The same field can occur in two of the shared layouts. -/
structure PacketFrame (L : Layout) (f : BroadcastFrame) (A : AdviceLayout)
    (words w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Physical input and broadcast directory. -/
  broadcast : f.At pub mem
  /-- Physical pin and scratch arrays. -/
  pins : Frame L pub mem
  /-- One bit per processor, with its designated literal position. -/
  advice : A.At pub mem
  /-- Packet base, packed entry-prefix length and word width. -/
  extension : ExtendedFrame.Loaded pub mem A.dst words w

/-- The entire joint startup frame is preserved by agreement on its first 31 cells. -/
theorem PacketFrame.congr {L : Layout} {f : BroadcastFrame} {A : AdviceLayout} {words w : ℕ}
    {pub pub' : Arg → ℕ} {mem mem' : ℕ → ℕ}
    (h : PacketFrame L f A words w pub mem)
    (eq : ∀ i < 31, frameField pub' mem' i = frameField pub mem i) :
    PacketFrame L f A words w pub' mem' := by
  constructor
  · simpa only [BroadcastFrame.At, eq _ (by decide : 0 < 31), eq _ (by decide : 1 < 31),
      eq _ (by decide : 2 < 31), eq _ (by decide : 3 < 31), eq _ (by decide : 4 < 31),
      eq _ (by decide : 5 < 31), eq _ (by decide : 25 < 31)] using h.broadcast
  · obtain ⟨t,ts,p,l,k,ib,hb,width,star⟩ := h.pins
    constructor <;> rw [eq _ (by decide)] <;> assumption
  · simpa only [AdviceLayout.At,eq _ (by decide : 26 < 31),eq _ (by decide : 27 < 31),
      eq _ (by decide : 28 < 31)] using h.advice
  · simpa only [ExtendedFrame.Loaded,eq _ (by decide : 28 < 31),eq _ (by decide : 29 < 31),
      eq _ (by decide : 30 < 31)] using h.extension

/-- Each installed ordinary field is the actual next public scalar operand. -/
theorem boot_field {w : ℕ} (pub : Arg → Word w) (mem : Memory w) (i : ℕ) (hi : i < 31) :
    frameField (readings pub) (readings (bootMemory pub mem 31)) i =
      frameField (fun _ => 0) (operand pub) i := by
  have word : bootMemory pub mem 31 ((pub 0).val+i) = pub (Fin.ofNat 32 (i+1)) := by
    unfold bootMemory
    split
    · apply congrArg pub
      apply Fin.ext
      simp only [Fin.val_ofNat, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega : i+1 < 32)]
    · rename_i h
      exact False.elim (h (by omega))
  simpa only [frameField, Nat.zero_add, operand, readings] using congrArg Fin.val word

/-- The shared stride and number of input sites agree in the broadcast and pin layouts. -/
theorem PacketFrame.input_extent {L : Layout} {f : BroadcastFrame} {A : AdviceLayout}
    {words w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ} (h : PacketFrame L f A words w pub mem) :
    L.processors * L.stride = f.processors * f.stride := by
  obtain ⟨_,ts,p,l,k,_,_⟩ := h.broadcast
  rw [← h.pins.processors,p,Layout.stride,Layout.offset,← h.pins.literal,l,←h.pins.teams,ts,←h.pins.link,k,
    BroadcastFrame.stride]
  congr 1
  omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueReaderRates.lean
section

/-!
# A uniform resource bound for the residue reader

The input dimensions and logarithmic widths may vary with the branch, the
characteristic and the field. Maximizing over the finite box of such
parameters turns the individual polynomial estimates into one global
polynomial that serves all readers. The public board takes two padded pins
and unsigned parameter and gadget tallies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueRates

open VPVNP ResidueEntryBudget ResidueIndex DiagonalResidueRAM

/-- Numerical inputs to the board reader. The nine small inputs are the chart
dimension, chart gate count, gadget count, multiplicity width, padded pin width,
tally width, two finite-field ranks, and native word width. The five possibly
large inputs are the characteristic, extraction power, radius, interpolation
interval and interpolation field cardinality. -/
structure ReaderSizes where
  /-- Number of affine branch coordinates and chart equations. -/
  h : ℕ
  /-- Gate bound for each cleared equation. -/
  chartSize : ℕ
  /-- Number of entries in the multiplicative coefficient table. -/
  labels : ℕ
  /-- Binary exponent width for a coefficient-table entry. -/
  multiplicity : ℕ
  /-- Bits in one field of a padded row or column address. -/
  pin : ℕ
  /-- Binary width of a received unsigned team tally. -/
  tally : ℕ
  /-- Prime-field dimension of the branch constants. -/
  groundRank : ℕ
  /-- Prime-field dimension of the interpolation extension. -/
  gridRank : ℕ
  /-- Word width of the native advice loader. -/
  word : ℕ
  /-- Prime characteristic of the finite fields. -/
  p : ℕ
  /-- Selected Cartier extraction power. -/
  q : ℕ
  /-- Radius of the signed Laurent test box. -/
  H : ℕ
  /-- Degree interval of the powered chart product. -/
  width : ℕ
  /-- Cardinality of the interpolation field. -/
  gridCard : ℕ

/-- Named query wires of the shared residue matrix verifier. -/
def ReaderSizes.namedBits (x : ReaderSizes) :=
  queryWidth (x.h+1) (workWidth x.q x.H x.width) x.groundRank x.labels x.multiplicity

/-- Independent binary guesses of the finite grid and threshold counter. -/
def ReaderSizes.guessBits (x : ReaderSizes) :=
  guessWidth (x.h+1) x.gridRank (Nat.clog 2 x.p+1) (Nat.clog 2 x.p)

/-- Actual board addresses for the two pins and the serialized tally words. -/
def ReaderSizes.publicBits (x : ReaderSizes) :=
  2*((x.h+2)*x.pin)+(x.h+x.labels)*x.tally

/-- Gate bound for the native board, including its input decoder. -/
def ReaderSizes.boardGates (x : ReaderSizes) :=
  let h := x.h+1
  let idx := workWidth x.q x.H x.width
  let dag := gadgetBudget x.h h x.chartSize (x.q-1).size (x.gridCard-1-1).size idx x.labels x.multiplicity
  let gates := jointBudget h idx x.groundRank x.gridRank (Nat.clog 2 x.p+1) x.labels x.multiplicity dag
  boardBudget x.h idx x.groundRank x.multiplicity x.pin (x.namedBits+x.guessBits) gates

/-- Public board inputs, private guesses, actual gates, packed literal bits
and native time, charged together for a circuit with k gates. -/
def ReaderSizes.stagedCharge (x : ReaderSizes) (k : ℕ) :=
  let advice := (6+3*k+x.publicBits)*x.word
  let time := 128*(x.publicBits+x.guessBits+k+x.word+1)^2
  x.namedBits+x.guessBits+k+x.publicBits+advice+time

/-- Full worst-case cost for a single physical matrix-entry program. -/
def readerCharge (x : ReaderSizes) := x.stagedCharge x.boardGates

theorem stagedCharge_le {x : ReaderSizes} {k : ℕ} (hk : k ≤ x.boardGates) :
    x.stagedCharge k ≤ readerCharge x := by
  dsimp only [readerCharge, ReaderSizes.stagedCharge]
  gcongr

private abbrev InputBox (M : ℕ) := (Fin 9 → Fin (M+1)) × (Fin 5 → Fin (2^M+1))

private def sizesOfBox {M : ℕ} (x : InputBox M) : ReaderSizes :=
  ⟨x.1 0,x.1 1,x.1 2,x.1 3,x.1 4,x.1 5,x.1 6,x.1 7,x.1 8,x.2 0,x.2 1,x.2 2,x.2 3,x.2 4⟩

private theorem pred_bits_le {n M : ℕ} (h : n ≤ 2^M) : (n-1).size ≤ M := by
  apply Nat.size_le.mpr
  have := pow_pos (by decide : 0 < 2) M
  omega

private theorem boxCharge_polynomial (f : ∀ n, InputBox n) :
    PolynomiallyBounded (fun n => readerCharge (sizesOfBox (f n))) := by
  let small (j : Fin 9) (n : ℕ) := ((f n).1 j).val
  let large (j : Fin 5) (n : ℕ) := ((f n).2 j).val
  have sm (j) : PolynomiallyBounded (small j) := PolynomiallyBounded.id.of_le
    (fun n => Nat.le_of_lt_succ ((f n).1 j).isLt)
  have big (j) (n) : large j n ≤ 2^n := Nat.le_of_lt_succ ((f n).2 j).isLt
  have lg (j) : PolynomiallyBounded (fun n => Nat.clog 2 (large j n)) :=
    PolynomiallyBounded.id.of_le fun n => Nat.clog_le_of_le_pow (big j n)
  let c := PolynomiallyBounded.const
  have h := (sm 0).add (c 1)
  have idx := polynomiallyBounded_workWidth (lg 1) (lg 2) (lg 3)
  have b := lg 0
  have w := b.add (c 1)
  have named := polynomiallyBounded_queryWidth h idx (sm 6) (sm 2) (sm 3)
  have guess := polynomiallyBounded_guessWidth h (sm 7) w b
  have qbits := PolynomiallyBounded.id.of_le (fun n => pred_bits_le (big 1 n))
  have gridbits := PolynomiallyBounded.id.of_le (fun n =>
    (Nat.size_le_size (Nat.sub_le (large 4 n-1) 1)).trans (pred_bits_le (big 4 n)))
  have dag := polynomiallyBounded_gadgetBudget (sm 0) h (sm 1) qbits gridbits idx (sm 2) (sm 3)
  have gates := polynomiallyBounded_jointBudget h idx (sm 6) (sm 7) w (sm 2) (sm 3) dag
  have routing := (named.add guess).mul ((c 100).mul (((idx.add (sm 3)).add (sm 6).clog).add (c 1)))
  have guard := (c 2).mul (((sm 0).add (c 3)).mul (((c 100).mul (sm 4)).add (c 25)))
  have board := ((gates.add routing).add guard).add (c 2)
  have publicBits := ((c 2).mul (((sm 0).add (c 2)).mul (sm 4))).add (((sm 0).add (sm 2)).mul (sm 5))
  have advice := (((c 6).add ((c 3).mul board)).add publicBits).mul (sm 8)
  have time := (c 128).mul (((((publicBits.add guess).add board).add (sm 8)).add (c 1)).pow 2)
  exact ((((named.add guess).add board).add publicBits).add advice).add time

/-- One absolute polynomial bounds all resource terms of every actual board
reader whose dimensions and logarithmic inputs lie under the stated ceiling. -/
theorem uniform_reader_charge :
    ∃ A C : ℕ, ∀ (x : ReaderSizes) (M : ℕ),
      x.h ≤ M → x.chartSize ≤ M → x.labels ≤ M → x.multiplicity ≤ M →
      x.pin ≤ M → x.tally ≤ M → x.groundRank ≤ M → x.gridRank ≤ M → x.word ≤ M →
      x.p ≤ 2^M → x.q ≤ 2^M → x.H ≤ 2^M → x.width ≤ 2^M → x.gridCard ≤ 2^M →
      readerCharge x ≤ A*(M+1)^C := by
  classical
  have best (M : ℕ) : ∃ a : InputBox M, ∀ b : InputBox M, readerCharge (sizesOfBox b) ≤
      readerCharge (sizesOfBox a) := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun a : InputBox M => readerCharge (sizesOfBox a))
      Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  choose f hf using best
  obtain ⟨A,C,h⟩ := (boxCharge_polynomial f).exists_global_bound
  refine ⟨A,C,?_⟩
  intro x M hh hs hl hm hpin ht hD hd hW hp hq hH hw hN
  let i (n) (h : n ≤ M) : Fin (M+1) := ⟨n,Nat.lt_succ_of_le h⟩
  let j (n) (h : n ≤ 2^M) : Fin (2^M+1) := ⟨n,Nat.lt_succ_of_le h⟩
  let a : InputBox M := (![i _ hh,i _ hs,i _ hl,i _ hm,i _ hpin,i _ ht,i _ hD,i _ hd,i _ hW],
    ![j _ hp,j _ hq,j _ hH,j _ hw,j _ hN])
  exact (hf M a).trans (h M)

end ResidueRates

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryReaderExtension.lean
section

/-! # Choosing a small interpolation field for the common binary entry reader

The circuit uses one field extension for the whole matrix family. Its order is at most
the ground-field order times one more than the width of the interpolation interval.
Only the bit length of this order enters the Boolean circuit and advice bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ExactQuantumFactoring Module ResidueFourier ResidueBox ResiduePins
open ResidueEntryInput ResidueEntryBudget ResidueIndex VPVNP
open scoped BigOperators Classical

universe u

private theorem gridField (E : Type u) [Field E] [Fintype E] (width : ℕ) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : E →+* K),
      width < Nat.card Kˣ ∧ Nat.card K ≤ Fintype.card E * (width + 1) := by
  obtain ⟨K, hfinite, hw, hcard⟩ := exists_interpolation_field E width
  let _ : Fintype K := Fintype.ofFinite K
  exact ⟨↥K, inferInstance, inferInstance, algebraMap E K, hw, hcard⟩

private noncomputable def gridBasis (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod p) K] : Basis (Fin (Module.finrank (ZMod p) K)) (ZMod p) K :=
  Module.finBasis _ _

/-- A bounded interpolation field with a numbered prime-field basis. This same field
can serve either the arbitrary scalar encoding or the gadget-product encoding. -/
theorem exists_bounded_grid_basis {E : Type u} [Field E] [Fintype E] (p : ℕ) [Fact p.Prime]
    [CharP E p] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E) (width : ℕ) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod p) K),
      ∃ (_ : E →ₐ[ZMod p] K) (d : ℕ) (_ : Basis (Fin d) (ZMod p) K),
      width < Fintype.card Kˣ ∧ Fintype.card K ≤ Fintype.card E * (width+1) ∧
      D ≤ Nat.clog 2 (Fintype.card K) ∧ d ≤ Nat.clog 2 (Fintype.card K) ∧ p ≤ Fintype.card K := by
  obtain ⟨K, hK, hfinite, ιK, hwidth', hcard⟩ := gridField E width
  rw [Nat.card_eq_fintype_card] at hwidth' hcard
  let _ : CharP K p := charP_of_injective_ringHom ιK.injective p
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  let φ : E →ₐ[ZMod p] K := { ιK with
    commutes' := DFunLike.congr_fun (RingHom.ext_zmod (ιK.comp (algebraMap _ _)) _) }
  let BK := gridBasis p K
  exact ⟨K, hK, hfinite, inferInstance, φ, _, BK, hwidth', hcard, field_dimensions φ.toRingHom BE BK⟩

/-- A common polynomially bounded binary reader for the multiplicative gadget query
at one scale, with explicit interpolation-field and bit-width bounds. -/
def GadgetEntryReader {σ ι J E : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Field E] [Fintype E]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E)
    (q : ℕ) (hq : 0 < q) (H s : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (m : ℕ) (gadgets : J → E) : Prop :=
    let width := (q-1) * ∑ t, (g t).totalDegree
    let idx := workWidth q H width
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let w := b+1
    ∃ N ≤ Fintype.card E * (width+1), width < N-1 ∧
      ∃ d, D ≤ Nat.clog 2 N ∧ d ≤ Nat.clog 2 N ∧ p ≤ N ∧
      ∃ circuit : BooleanNetwork (Fintype.card (Input σ idx D J m d w b)) 1,
        circuit.net.count ≤ jointBudget h idx D d w (Fintype.card J) m
          (gadgetBudget (Fintype.card ι) h s (q-1).size (N-1-1).size idx (Fintype.card J) m) ∧
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          (∑ guess : Guess σ d w b → Bool, if circuit.eval (number (Sum.elim
            (encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ) guess)) 0 then
              (1 : ZMod p) else 0) =
          weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j

/-- Choose the actual interpolation extension, the limb basis and the common reader
before all basis and box indices. The resulting AND/NOT network has a resource bound
depending only on ground-field, degree, width and circuit-size parameters. -/
theorem exists_reader_over_base {σ ι J E : Type*} [Fintype σ] [Fintype ι] [Fintype J]
    [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]
    {D : ℕ} (BE : Basis (Fin D) (ZMod p) E) (q H s m : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    GadgetEntryReader BE q hq H s g m gadgets := by
  unfold GadgetEntryReader
  intro width idx h b w
  obtain ⟨K, hK, hfinite, hAlgebra, φ, d, BK, hwidth', hcard, hD, hd, hpN⟩ :=
    exists_bounded_grid_basis p BE width
  let N := Fintype.card K
  have hsize : Fintype.card Kˣ = N-1 := Fintype.card_units K
  have hp : p < 2^w := (ResidueEntryField.dimensions_le BK (Nat.le_pow_clog Nat.one_lt_two N)).2.2
  obtain ⟨c, hc, hcount⟩ := exists_reader_network (m := m) BE BK φ hp q H width s hq
    (workWidth_fit q H width) g rfl hwidth' hg gadgets
  refine ⟨N, hcard, hsize ▸ hwidth', _, hD, hd, hpN, c, ?_, hcount⟩
  rw [← hsize]; exact hc

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end
