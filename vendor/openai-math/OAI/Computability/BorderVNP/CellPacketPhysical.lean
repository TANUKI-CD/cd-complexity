-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import OAI.Computability.BorderVNP.CellPrivateProcedure
import OAI.Computability.BorderVNP.RoutingISAPaddingSchedule
import OAI.Computability.BorderVNP.FiniteEvaluatorHistories
import OAI.Computability.BorderVNP.CellScanCost
import OAI.Computability.BorderVNP.CellGeneratorDepth
import OAI.Computability.BorderVNP.CellDirectoryLiteralLoops
import OAI.Computability.BorderVNP.ShortenPublicRelative

-- OAI/Computability/BorderVNP/RoutingISACompactNative.lean
section

/-!
# The private multitape call on compact cell arguments

An installed routine receives precisely the fixed-width bits read by the burst.
Its finite table decodes their framing, runs the sparse generator, reverses its
output and executes the signed cell checks. The length parameter supplies the
published private clock. A malformed or overlong call contributes no extra path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.BurstRAM TeamPrivateTape

/-- The real preparation machine uses the framed-input decoder before the fixed generator. -/
def frontend (generate : Fragment IO) : Fragment IO :=
  prepare (CompactFrame.decode IO.env IO.row) generate

/-- Total stack-clock allowance before simulating with two native transitions per step. -/
def stackClock (n : ℕ) := n^25 / 2

/-- Inclusive private transition limit, with a final fuel tick for observing halt. -/
def nativeClock (n : ℕ) := n^25+1

/-- Successful replay performs at most the paper's stated number of transitions. -/
theorem time_le_of_lt_nativeClock {n t : ℕ} (h : t < nativeClock n) : t ≤ n^25 := Nat.le_of_lt_succ h

/-- The fixed set of tape heads, including generator work stacks. -/
abbrev tapeCount (generate : Fragment IO) := Fintype.card (IO ⊕ (frontend generate).Scratch)

/-- Physical tape numbering of the finite private implementation. -/
noncomputable def tapePorts (generate : Fragment IO) := Fintype.equivFin (IO ⊕ (frontend generate).Scratch)

/-- Finite symbol-level tape table for the complete compact-input machine. -/
noncomputable def tapeTable (generate : Fragment IO) :=
  CellMacro.StackTape.table (tapePorts generate) (program (frontend generate)) (negative (frontend generate))

/-- Initial control of the compiled private routine. -/
def entry (generate : Fragment IO) : CellMacro.StackTape.Control (Label (frontend generate)) (tapeCount generate) :=
  .ready (.inl (frontend generate).body.body.entry)

/-- The runtime bit planes receive the actual concatenation of the burst's little-endian words. -/
noncomputable def inputTracks {w : ℕ} (generate : Fragment IO) (words : List (Word w)) :=
  tracks CellDispatch.PrivateCell.alphabet (input none some (tapePorts generate (.inl .env))
    (TeamPrivateCall.inputBits words))

/-- Clocked replay on the actual private guesses, on the selected signed tape table. -/
noncomputable def execute {w : ℕ} (generate : Fragment IO) (n : ℕ) (words : List (Word w))
    (bits : List Bool) : Option TeamRAM.Sign :=
  (TeamPrivateCall.evaluate (trackTable CellDispatch.PrivateCell.alphabet (tapeTable generate))
    (nativeClock n) (entry generate) (inputTracks generate words) bits).map
    (fun p => TeamPrivateCall.sign p.1)

/-- Install the compact, clocked private cell machine at the directory dispatch entry point. -/
noncomputable def install {w : ℕ} (generate : Fragment IO) (n : ℕ)
    (routines : TeamOpcode.Macros w 8) : TeamOpcode.Macros w 8 :=
  Function.update routines 0 (execute generate n)

private theorem extend_stops {Q : Type} {k : ℕ} (P : Table Q k)
    {fuel more : ℕ} {q : Q} {t : Fin k → Track} (h : TeamPrivateValue.Stops P fuel q t)
    (le : fuel ≤ more) : TeamPrivateValue.Stops P more q t ∧ paths P more q t = paths P fuel q t := by
  induction fuel generalizing more q t with
  | zero => exact h.elim
  | succ f ih =>
    cases more with
    | zero => omega
    | succ g =>
      have fg : f ≤ g := Nat.le_of_succ_le_succ le
      cases op : P q (heads t) with
      | halt a b => simp [TeamPrivateValue.Stops,paths,op]
      | one c =>
        have h' := ih (q := c.next) (t := c.apply t) (by simpa only [TeamPrivateValue.Stops,op] using h) fg
        simpa only [TeamPrivateValue.Stops,paths,op] using h'
      | two l r =>
        obtain ⟨hl,hr⟩ : TeamPrivateValue.Stops P f l.next (l.apply t) ∧ TeamPrivateValue.Stops P f r.next (r.apply t) :=
          by simpa only [TeamPrivateValue.Stops,op] using h
        obtain ⟨sl,vl⟩ := ih hl fg
        obtain ⟨sr,vr⟩ := ih hr fg
        simp only [TeamPrivateValue.Stops,paths,op,sl,sr,vl,vr,and_self]

/-- Native signed evaluation of a packed sparse descriptor. The decoder's budget
depends only on the words read from the burst. Generator work, the private reverse
sweep and the signed instruction stream are charged against the native clock. -/
theorem packed_value {w : ℕ} (generate : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (ops : List CellMacro.Op) {genCost : ℕ}
    (expand : generate.Runs genCost (io payload [] []) (io [] [] (CellMacro.stream ops).reverse))
    (time : 2 * (3*((CompactFrame.pack w payload).length*w) + genCost +
      (2*(CellMacro.stream ops).length+1) + CellMacro.budget ops) ≤ n^25) :
    let table := trackTable CellDispatch.PrivateCell.alphabet (tapeTable generate)
    let startTracks := inputTracks generate (CompactFrame.pack w payload)
    TeamPrivateValue.Stops table (nativeClock n) (entry generate) startTracks ∧
      paths table (nativeClock n) (entry generate) startTracks = CellMacro.value ops ⟨true,false⟩ [] := by
  let words := CompactFrame.pack w payload
  let wire := TeamPrivateCall.inputBits words
  let prep := frontend generate
  obtain ⟨a,ha,parsed⟩ := CompactFrame.decode_packed (src := IO.env) (dst := IO.row) (by decide) hw payload
    (io [] wire []) rfl rfl
  have image : Function.update (Function.update (io [] wire []) IO.env []) IO.row payload = io payload [] [] := by
    funext i; cases i <;> simp [io]
  rw [image] at parsed
  have r := prefix_run (CompactFrame.decode IO.env IO.row) generate parsed expand
  have lim : a + (genCost + (2*(CellMacro.stream ops).length+1)) + CellMacro.budget ops ≤ stackClock n := by
    unfold stackClock
    omega
  have stack := stack_value prep wire ops r lim
  let nativeInput := input (none : Option Bool) some (tapePorts generate (.inl .env)) wire
  have bank : CellMacro.StackTape.values (tapePorts generate) nativeInput = prep.bank (io [] wire []) := by
    rw [CellMacro.StackTape.values_input]
    funext p
    cases p with
    | inl i => cases i <;> simp [Fragment.bank,io]
    | inr j => simp [Fragment.bank]
  have sim := CellMacro.StackTape.simulation (tapePorts generate) (program prep) (negative prep)
    (stackClock n) (.inl prep.body.body.entry) nativeInput
  rw [bank] at sim
  have small := (TeamPrivateValue.track_stops_iff CellDispatch.PrivateCell.alphabet (tapeTable generate) _ (entry generate) nativeInput).2 (sim.1.2 stack.1)
  have extend := extend_stops _ small (show 2*stackClock n ≤ nativeClock n from (Nat.mul_div_le ..).trans (Nat.le_succ _))
  exact ⟨extend.1, extend.2.trans ((track_paths CellDispatch.PrivateCell.alphabet (tapeTable generate) _ (entry generate) nativeInput).trans
      (sim.2.trans stack.2))⟩

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactDirectory.lean
section

/-!
# Compact private computations in the signed directory contraction

The finite family of traces below is exactly the family accepted by the emitted
instruction table. On canonically packed cell descriptors the total signed multiplicity
of these traces equals the product of the local cell values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.BurstRAM TeamPrivateTape CellDispatch

/-- Distinct clocked native outcomes of the full decoder, generator and interpreter. -/
noncomputable def choices {w : ℕ} (gen : Fragment IO) (n : ℕ) (words : List (Word w)) :
    Finset Outcome :=
  TeamPrivateCall.outcomes (trackTable PrivateCell.alphabet (tapeTable gen)) (nativeClock n)
    (entry gen) (inputTracks gen words)

/-- Membership is exact replay of the chosen private path by the installed macro. -/
theorem mem_choices {w : ℕ} (gen : Fragment IO) (n : ℕ) (routines : TeamOpcode.Macros w 8)
    (words : List (Word w)) (o : Outcome) :
    o ∈ choices gen n words ↔ install gen n routines 0 words o.1 = some o.2 := by
  rw [install, Function.update_self]
  exact TeamPrivateCall.mem_outcomes_iff ..

/-- The local signed multiplicity uses only the compact burst and equals its generated
private instruction value. No expanded instruction stream is supplied in the burst. -/
theorem sum_choices_packed {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (ops : List CellMacro.Op) {cost : ℕ}
    (compiled : gen.Runs cost (io payload [] []) (io [] [] (CellMacro.stream ops).reverse))
    (time : 2*(3*((CompactFrame.pack w payload).length*w)+cost+
      (2*(CellMacro.stream ops).length+1)+CellMacro.budget ops) ≤ n^25) :
    ∑ o ∈ choices gen n (CompactFrame.pack w payload), o.2.value = CellMacro.value ops ⟨true,false⟩ [] :=
  (TeamPrivateCall.sum_outcomes ..).trans (packed_value gen n hw payload ops compiled time).2

/-- Actual private argument layout, signed generator computation and legal machine budgets
for all cells belonging to this team. -/
structure PackedRows {w : ℕ} (f : Frame) (m : Memory w) (gen : Fragment IO) (n : ℕ)
    (payload : ℕ → List Bool) (ops : ℕ → List CellMacro.Op) : Prop where
  /-- The word width is positive. -/
  width : 0 < w
  /-- The burst of each owned row is contained in the RAM address space. -/
  span : ∀ i < f.count, (m (f.address i)).val = f.team →
    (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w
  /-- Each owned cell obeys the square-root cap on argument words. -/
  cap : ∀ i < f.count, (m (f.address i)).val = f.team →
    (m (f.address i+2)).val ≤ TeamScales.width n (1/2)
  /-- The live words fetched by the opcode are the canonical compact encoding. -/
  words : ∀ i < f.count, (m (f.address i)).val = f.team →
    TeamRAM.previous m (f.burst m i) = CompactFrame.pack w (payload i)
  /-- The fixed generator returns the complete instruction stream privately within its allowance. -/
  generate : ∀ i < f.count, (m (f.address i)).val = f.team → ∃ t,
    gen.Runs t (io (payload i) [] []) (io [] [] (CellMacro.stream (ops i)).reverse) ∧
    2*(3*((CompactFrame.pack w (payload i)).length*w)+t+
      (2*(CellMacro.stream (ops i)).length+1)+CellMacro.budget (ops i)) ≤ n^25

/-- The declared finite histories consist exactly of the accepting physical executions
using this compact multitape routine at directory entry zero. -/
theorem mem_native_histories {w : ℕ} (gen : Fragment IO) (n : ℕ) (routines : TeamOpcode.Macros w 8)
    {pub : Arg → Word w} {m : Memory w} {s : Bank w} (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (es : List (TeamRAM.Event w)) :
    es ∈ (Frame.ofMemory pub m).histories pub m (choices gen n) ↔
      TeamRAM.execute (callOwnedCells.program.fetch pub (install gen n routines)) ⟨0,s⟩ m
        (es.map TeamRAM.Event.choices) = some es :=
  Frame.mem_histories (mem_choices gen n routines) frameFit room es

/-- Signed sum over all physically distinct directory histories, with every internal
private choice counted once and each unowned cell skipped. -/
theorem sum_directory {w : ℕ} {f : Frame} {m : Memory w} (pub : Arg → Word w)
    (gen : Fragment IO) (n : ℕ) {payload : ℕ → List Bool} {ops : ℕ → List CellMacro.Op}
    (rows : PackedRows f m gen n payload ops) :
    ∑ es ∈ f.histories pub m (choices gen n), (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((f.ownedRows m 0 f.count).map (fun i => CellMacro.value (ops i) ⟨true,false⟩ [])).prod := by
  let routines : TeamOpcode.Macros w 8 := fun _ _ _ => none
  rw [Frame.sum_histories (mem_choices gen n routines)]
  let value (i : ℕ) := CellMacro.value (ops i) ⟨true,false⟩ []
  have row (i : ℕ) (hi : i < f.count) :
      ∑ x ∈ f.rowOptions m (choices gen n) i, outcomeValue x =
        if (m (f.address i)).val = f.team then value i else 1 := by
    by_cases own : (m (f.address i)).val = f.team
    · obtain ⟨t,compiled,time⟩ := rows.generate i hi own
      simp only [Frame.rowOptions,own,ite_true, rows.span i hi own, Finset.sum_map, rows.words i hi own]
      exact sum_choices_packed gen n rows.width (payload i) (ops i) compiled time
    · simp [Frame.rowOptions,own,outcomeValue]
  have product (l : List ℕ) (h : ∀ i ∈ l, i < f.count) :
      (l.map (fun i => ∑ x ∈ f.rowOptions m (choices gen n) i, outcomeValue x)).prod =
      ((l.filter (fun i => decide ((m (f.address i)).val = f.team))).map value).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, row i (h i List.mem_cons_self), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
      by_cases own : (m (f.address i)).val = f.team <;> simp [own]
  exact product (List.range' 0 f.count) (by simp)

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactPath.lean
section

/-!
# Replayable paths of the compact directory machine

An owner supplies the actual words of its directory burst. A result for those
words and a fixed choice string identifies one concrete path of the private
two-tape compiler, including its native time and final tapes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator CellDispatch TeamPrivateTape VPVNP.BurstRAM

variable {w : ℕ}

/-- A path of the private compiler on the tape dimensions of the installed generator. -/
abbrev CompilerPath (generate : Fragment IO) (w : ℕ) :=
  TeamPrivateClock.Path (CellMacro.StackTape.Control (Label (frontend generate)) (tapeCount generate))
    (Option Bool) (tapeCount generate) PrivateCell.symbolWidth w

/-- Exact machine, input and output fields required of a clocked path on a compact burst. -/
structure PathSpec (generate : Fragment IO) (n : ℕ) (words : List (Word w))
    (bits : List Bool) (s : TeamRAM.Sign) (p : CompilerPath generate w) : Prop where
  /-- The private tape symbols have the fixed blank/bit representation. -/
  alphabet : p.alphabet = PrivateCell.alphabet
  /-- Input words are loaded as binary digits. -/
  digit : p.digit = some
  /-- The decoder starts with the burst in the environment stack. -/
  inputTape : p.inputTape = tapePorts generate (.inl .env)
  /-- The fixed program contains the decoder, generator and signed evaluator. -/
  table : p.table = tapeTable generate
  /-- The first instruction enters the decoder. -/
  start : p.start = entry generate
  /-- The path is loaded from the live burst. -/
  inputWords : p.words = words
  /-- The run consumes the complete private choice string. -/
  choices : p.choices = bits
  /-- Rejecting halts have sign zero. -/
  sign : TeamPrivateCall.sign p.sign = s
  /-- One native clock tick remains for the final halt check. -/
  within : p.time < nativeClock n

private theorem spec_unique {generate : Fragment IO} {n words bits s}
    {a b : CompilerPath generate w} (ha : PathSpec generate n words bits s a)
    (hb : PathSpec generate n words bits s b) : a = b := by
  cases a with
  | mk aa ad ai atb ast aw an ab az au ar =>
    cases b with
    | mk ba bd bi btb bst bw bn bb bz bu br =>
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,_⟩ := ha
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,_⟩ := hb
      obtain ⟨rfl,rfl,rfl⟩ := CellDispatch.unique_run ar br
      rfl

/-- The machine returns a sign exactly when there is a unique replayable physical
path on the supplied burst, within the installed native clock. -/
theorem execute_iff_unique_path (generate : Fragment IO) (n : ℕ) (words : List (Word w))
    (bits : List Bool) (s : TeamRAM.Sign) :
    execute generate n words bits = some s ↔
      ∃! p : CompilerPath generate w, PathSpec generate n words bits s p := by
  constructor
  · intro result
    unfold execute at result
    cases ev : TeamPrivateCall.evaluate (trackTable PrivateCell.alphabet (tapeTable generate))
        (nativeClock n) (entry generate) (inputTracks generate words) bits with
    | none => simp [ev] at result
    | some o =>
      obtain ⟨z, u⟩ := o
      have hs : TeamPrivateCall.sign z = s := by simpa only [ev, Option.map_some, Option.some.injEq] using result
      obtain ⟨t, ht, r⟩ := TeamPrivateCall.evaluate_spec ev
      let p : CompilerPath generate w :=
        ⟨PrivateCell.alphabet, some, tapePorts generate (.inl .env), tapeTable generate, entry generate,
          words, t, bits, z, u, r⟩
      have h : PathSpec generate n words bits s p := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hs,ht⟩
      exact ⟨p,h,fun q hq => spec_unique hq h⟩
  · rintro ⟨p,h,_⟩
    have run := p.run
    rw [h.alphabet, h.digit, h.inputTape, h.table, h.start, h.inputWords, h.choices] at run
    have ev := TeamPrivateCall.evaluate_of_run run h.within
    change TeamPrivateCall.evaluate _ _ _ (inputTracks generate words) bits = some _ at ev
    simp only [execute, ev, Option.map_some, h.sign]

/-- Admission of an owned directory result requires its address interval to fit and
determines a unique clocked path on the actual words at that address. -/
theorem valid_owner_iff_unique_path (generate : Fragment IO) (n : ℕ) (f : Frame)
    (m : Memory w) (routines : TeamOpcode.Macros w 8) (i : ℕ)
    (owner : (m (f.address i)).val = f.team) (o : Outcome) :
    f.Valid m (install generate n routines) i (some o) ↔
      (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w ∧
        ∃! p : CompilerPath generate w,
          PathSpec generate n (TeamRAM.previous m (f.burst m i)) o.1 o.2 p := by
  simp [Frame.Valid, owner, install, execute_iff_unique_path]

/-- Compiling a fitting burst uses at most a machine-dependent multiple of the
published twenty-fifth-power bound in elementary stack instructions. -/
theorem PathSpec.cost_le {generate : Fragment IO} {n words bits s}
    {p : CompilerPath generate w} (h : PathSpec generate n words bits s p)
    (hn : 1 ≤ n) (hw : w ≤ n) (hwords : words.length ≤ TeamScales.width n (1/2)) :
    p.cost ≤ TeamPrivateClock.coefficient (tapeCount generate) PrivateCell.symbolWidth * n^25 :=
  p.cost_le hn hw (h.inputWords ▸ hwords) (time_le_of_lt_nativeClock h.within)

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASparseCells.lean
section

/-!
# Exact private contractions from compact cell descriptions

The installed generator is fixed at its syntactic depth. The descriptor stores
the sparse cell program and the true boundary data. The sums over finite native
RAM histories and over internal cell assignments agree over the integers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro CellMacro.Generator CellSparse CellDispatch VPVNP.BurstRAM

/-- Information specific to one call of the fixed sparse generator. -/
structure CellInput where
  /-- Sparse wiring, local table and subtotal declarations. -/
  directory : Directory
  /-- Number of freely chosen internal wire bits. -/
  privateWires : ℕ
  /-- Actual supplied bits in the order of their external wire addresses. -/
  external : List Bool

/-- Fixed literal pushes followed by one guess per private wire and all sparse checks. -/
def CellInput.stmt (c : CellInput) : Stmt := withExternal c.external (c.directory.program c.privateWires)

/-- Complete signed weight of this cell on the supplied external assignment. -/
noncomputable def CellInput.weight (c : CellInput) : ℤ :=
  ∑ x : Fin c.privateWires → Bool, c.directory.weight (lookup (List.ofFn x ++ c.external))

/-- The elementary clock before the private stack-to-multitape simulation. -/
noncomputable def CellInput.allowance (w d : ℕ) (c : CellInput) : ℕ :=
  3*((CompactFrame.pack w (serialized d c.stmt)).length*w) + scanCost (jobs (clocks d) d c.stmt []) +
    (2*(stream (c.stmt.expand [])).length+1) + budget (c.stmt.expand [])

/-- Each supplied bit adds at most 183 elementary ticks to the whole allowance, including
word loading, literal generation, reverse copying and interpretation. The extra word in
this estimate covers the final partial word of the packed input. -/
theorem CellInput.allowance_le (w d : ℕ) (c : CellInput) :
    let s := c.directory.program c.privateWires
    c.allowance w d ≤ 3*(2*(serialized d s).length+1+w) + scanCost (jobs (clocks d) d s []) +
      (2*(stream (s.expand [])).length+1) + budget (s.expand []) + 183*c.external.length := by
  let s := c.directory.program c.privateWires
  have size : (CompactFrame.pack w (serialized d c.stmt)).length*w ≤
      2*(12*c.external.length+(serialized d s).length)+1+w := by
    rw [CompactFrame.length_pack, CellInput.stmt, serialized_withExternal,
      List.length_append, length_externalRecords]
    apply (Nat.div_mul_le_self ..).trans
    dsimp [s]
    omega
  obtain ⟨streamLen,byteBudget⟩ := byteCosts_withExternal c.external s []
  have cost := scanCost_withExternal c.external s (clocks d) d []
  change (stream (c.stmt.expand [])).length = _ at streamLen
  change budget (c.stmt.expand []) = _ at byteBudget
  change scanCost (jobs (clocks d) d c.stmt []) = _ at cost
  dsimp only [allowance]
  change 3*_ + _ + _ + _ ≤ 3*(2*(serialized d s).length+1+w)+scanCost (jobs (clocks d) d s [])+
    (2*(stream (s.expand [])).length+1) + budget (s.expand []) + 183*c.external.length
  omega

/-- At the checked syntax depth the compact frontend generates the required private
stream from the real initially empty bank; this statement includes the external bits. -/
theorem CellInput.compiles (c : CellInput) {d h : ℕ} (hs : (c.directory.program c.privateWires).FitsDepth d h) :
    ∃ t ≤ scanCost (jobs (clocks d) d c.stmt []), (generate d h).Runs t (io (serialized d c.stmt) [] [])
      (io [] [] (stream (c.stmt.expand [])).reverse) := by
  have fits : c.stmt.FitsDepth d h := (fits_withExternal ..).2 hs
  simpa only [List.append_nil, show RationalHitting.StackLanguage.Coding.code ([] : List ℕ) = [] from rfl] using generate_run d h c.stmt [] [] fits

/-- The signed sum over the actual private tape paths on the canonical burst is precisely
the sum over all internal assignments to this sparse cell. -/
theorem CellInput.native_sum (c : CellInput) {w d h n : ℕ} (hw : 0 < w)
    (hs : (c.directory.program c.privateWires).FitsDepth d h) (room : 2*c.allowance w d ≤ n^25) :
    ∑ o ∈ choices (generate d h) n (CompactFrame.pack w (serialized d c.stmt)), o.2.value = c.weight := by
  obtain ⟨t, ht, run⟩ := c.compiles hs
  have bound : 2*(3*((CompactFrame.pack w (serialized d c.stmt)).length*w) + t +
      (2*(stream (c.stmt.expand [])).length+1) + budget (c.stmt.expand [])) ≤ n^25 := by
    unfold allowance at room
    omega
  exact (sum_choices_packed _ n hw _ _ run bound).trans (value_external_directory ..)

/-- The exact signed product of all cells assigned to this team, using the finite
native histories of the sparse compiler and the actual directory arguments. -/
theorem sparse_directory_sum {w d h n : ℕ} {f : Frame} {m : Memory w} (pub : Arg → Word w)
    (cells : ℕ → CellInput) (hw : 0 < w)
    (span : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w)
    (cap : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+2)).val ≤ TeamScales.width n (1/2))
    (words : ∀ i < f.count, (m (f.address i)).val = f.team →
      TeamRAM.previous m (f.burst m i) = CompactFrame.pack w (serialized d (cells i).stmt))
    (depth : ∀ i < f.count, (m (f.address i)).val = f.team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (clock : ∀ i < f.count, (m (f.address i)).val = f.team → 2*(cells i).allowance w d ≤ n^25) :
    ∑ es ∈ f.histories pub m (choices (generate d h) n), (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  let payload (i : ℕ) := serialized d (cells i).stmt
  let ops (i : ℕ) := (cells i).stmt.expand []
  have ok : PackedRows f m (generate d h) n payload ops := by
    refine ⟨hw,span,cap,words,?_⟩
    intro i hi own
    obtain ⟨t, ht, run⟩ := (cells i).compiles (depth i hi own)
    have tm := clock i hi own
    unfold CellInput.allowance at tm
    refine ⟨t,run,?_⟩
    dsimp [payload,ops]
    omega
  rw [sum_directory pub _ n ok]
  congr 1
  apply List.map_congr_left
  intro i _
  exact value_external_directory ..

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactPacket.lean
section

/-!
# Compiling a genuine typed sparse packet entirely inside its private call

The burst carries a single framed metadata packet and an address-ordered list of
external wire values. The private translator consumes the metadata once, preserving
the external values. Literal preparation and sparse command expansion then execute on
the private stacks; neither instruction stream is supplied on the exterior RAM.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator CellSparse VPVNP.RAMTape VPVNP.BurstRAM
open RationalHitting.StackLanguage

private def translatorPorts : IO → Port
  | .row => scratch | .env => row | .out => env

private def generatorPorts : IO → Port
  | .row => env | .env => row | .out => out

private theorem translator_inj : Function.Injective translatorPorts := by
  intro x y h; cases x <;> cases y <;> simp_all [translatorPorts,row,env,scratch]
private theorem generator_inj : Function.Injective generatorPorts := by
  intro x y h; cases x <;> cases y <;> simp_all [generatorPorts,row,env,out]

/-- A fixed driver splits the packet from its external bank, invokes the private
translator, seeds the signed bytecode and expands the translated sparse directory. -/
noncomputable def driver (translate : Fragment IO) (d h : ℕ) : Fragment IO :=
  ((Fragment.split row scratch).seq ((translate.mount translatorPorts).seq
    (seed.seq ((generate d h).mount generatorPorts)))).hide

/-- Cost before the physical word decoder, final reversal and signed bytecode interpreter. -/
noncomputable def generationCost (d : ℕ) (metadata external : List Bool) (body : Stmt)
    (translatorCost : ℕ) :=
  2*(7*metadata.length+10) + translatorCost + (5*external.length+2) +
    scanCost (jobs (clocks d) d body [])

/-- The driver supplies the physical external suffix to its translator, which may
restore a sparse encoding to the logical assignment before seeding the bytecode. -/
theorem driver_run_external (translate : Fragment IO) (d h : ℕ) (metadata physical external : List Bool)
    (body : Stmt) (depth : body.FitsDepth d h) {t : ℕ}
    (compiled : translate.Runs t (io metadata physical []) (io [] external (serialized d body))) :
    ∃ cost ≤ generationCost d metadata external body t, (driver translate d h).Runs cost
      (io (codeWord metadata ++ physical) [] [])
      (io [] [] (stream ((CompactMachine.withExternal external body).expand [])).reverse) := by
  let cmds := serialized d body
  let first := bank (codeWord metadata ++ physical) [] [] []
  obtain ⟨a,ha,split⟩ := Fragment.split_run (src := row) (dst := scratch) (by decide)
    first metadata physical rfl rfl
  have mid : Function.update (Function.update first row physical) scratch metadata = bank physical [] [] metadata := by
    funext i; rcases i with (j|u)
    · cases j <;> rfl
    · cases u; rfl
  rw [mid] at split
  have translation : (translate.mount translatorPorts).Runs t
      (bank physical [] [] metadata) (bank external cmds [] []) := by
    apply translate.runs_mount translator_inj compiled
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|u) hi
      · cases i with
        | row => exact (hi .env rfl).elim
        | env => exact (hi .out rfl).elim
        | out => rfl
      · cases u; exact (hi .row rfl).elim
  let rev := (stream (external.reverse.map Op.literal)).reverse
  have hs : seed.Runs (5*external.length+2) (bank external cmds [] []) (bank [] cmds rev []) := by
    simpa only [List.append_nil] using seed_run external cmds []
  obtain ⟨b,hb,generated⟩ := generate_run d h body [] rev depth
  have gen : ((generate d h).mount generatorPorts).Runs b (bank [] cmds rev [])
      (bank [] [] ((stream (body.expand [])).reverse ++ rev) []) := by
    apply Fragment.runs_mount _ generator_inj generated
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|u) hi
      · cases i with
        | row => rfl
        | env => exact (hi .row rfl).elim
        | out => exact (hi .out rfl).elim
      · rfl
  have target : (stream ((CompactMachine.withExternal external body).expand [])).reverse =
      (stream (body.expand [])).reverse ++ rev := by
    unfold CompactMachine.withExternal
    simp [CompactMachine.expand_push,stream,rev]
  refine ⟨a+(t+((5*external.length+2)+b)),?_,?_⟩
  · unfold generationCost
    omega
  · rw [target]
    exact Fragment.runs_hide (Fragment.runs_seq _ _ split
      (Fragment.runs_seq _ _ translation (Fragment.runs_seq _ _ hs gen)))

/-- The driver preserves every external assignment bit while materializing the true
sparse bytecode on the private output stack. The translator may use its own scratch. -/
theorem driver_run (translate : Fragment IO) (d h : ℕ) (metadata external : List Bool)
    (body : Stmt) (depth : body.FitsDepth d h) {t : ℕ}
    (compiled : translate.Runs t (io metadata external []) (io [] external (serialized d body))) :
    ∃ cost ≤ generationCost d metadata external body t, (driver translate d h).Runs cost
      (io (codeWord metadata ++ external) [] [])
      (io [] [] (stream ((CompactMachine.withExternal external body).expand [])).reverse) :=
  driver_run_external translate d h metadata external external body depth compiled

/-- The finite table installed at slot zero consumes the packed typed packet, runs
the private translator, and counts all internal assignments with their local weights. -/
theorem typed_cell_sum {w n d h : ℕ} (translate : Fragment IO) (D : Directory)
    (k : ℕ) (ext : List Bool) (hw : 0 < w) (depth : (D.program k).FitsDepth d h)
    {t : ℕ} (compiled : translate.Runs t (io (Packet.bits D k) ext [])
      (io [] ext (serialized d (D.program k))))
    (time : let input := Packet.input D k ext
      let ops := (CompactMachine.withExternal ext (D.program k)).expand []
      2*(3*((CompactFrame.pack w input).length*w) + generationCost d (Packet.bits D k) ext (D.program k) t +
        (2*(stream ops).length+1) + budget ops) ≤ n^25) :
    ∑ o ∈ CompactMachine.choices (driver translate d h) n
        (CompactFrame.pack w (Packet.input D k ext)), o.2.value =
      ∑ x : Fin k → Bool, D.weight (lookup (List.ofFn x ++ ext)) := by
  obtain ⟨cost,hc,run⟩ := driver_run translate d h (Packet.bits D k) ext (D.program k) depth compiled
  exact (CompactMachine.sum_choices_packed _ n hw _ _ run (by dsimp only [Packet.input] at time; omega)).trans
    (CompactMachine.value_external_directory ..)

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedDirectory.lean
section

/-!
# Product of private sparse-packet cell values at the assigned directory rows

Only the compact typed packet and the actual external bank travel on the burst.
All sparse-command translation and instruction expansion take place in the
finite private machine at slot zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator CellSparse CellDispatch VPVNP.BurstRAM
open CompactMachine (CellInput)

/-- Stack work on the typed packet, after substituting the actual private translator time. -/
noncomputable def allowance (w d : ℕ) (c : CellInput) (translatorCost : ℕ) :=
  let D := c.directory
  let k := c.privateWires
  let e := c.external
  let ops := c.stmt.expand []
  3*((CompactFrame.pack w (Packet.input D k e)).length*w) +
    generationCost d (Packet.bits D k) e (D.program k) translatorCost + (2*(stream ops).length+1) + budget ops

/-- The explicit cost uses the typed metadata size, the actual translation time, the
unseeded generator costs, and the linear private sweep of the supplied external bits. -/
theorem allowance_eq (w d : ℕ) (c : CellInput) (t : ℕ) :
    let D := c.directory
    let k := c.privateWires
    let e := c.external
    let s := D.program k
    allowance w d c t =
      3*((CompactFrame.pack w (Packet.input D k e)).length*w) +
      (2*(7*(Packet.bits D k).length+10)+t+2) + scanCost (jobs (clocks d) d s []) +
      (2*(stream (s.expand [])).length+1) + budget (s.expand []) + 12*e.length := by
  dsimp only [allowance,generationCost,CellInput.stmt]
  obtain ⟨h,b⟩ := CompactMachine.byteCosts_withExternal c.external (c.directory.program c.privateWires) []
  rw [h,b]
  omega

/-- The concrete finite driver, actual directory bursts and clocked translated
program supply the packed private-machine witness on every owned row. -/
theorem packedRows {w d h n : ℕ} {f : Frame} {m : Memory w}
    (translate : Fragment IO) (cells : ℕ → CellInput) (hw : 0 < w)
    (span : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w)
    (cap : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+2)).val ≤ TeamScales.width n (1/2))
    (words : ∀ i < f.count, (m (f.address i)).val = f.team →
      TeamRAM.previous m (f.burst m i) =
        CompactFrame.pack w (Packet.input (cells i).directory (cells i).privateWires (cells i).external))
    (depth : ∀ i < f.count, (m (f.address i)).val = f.team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (translation : ∀ i < f.count, (m (f.address i)).val = f.team → ∃ t,
      translate.Runs t (io (Packet.bits (cells i).directory (cells i).privateWires) (cells i).external [])
        (io [] (cells i).external (serialized d ((cells i).directory.program (cells i).privateWires))) ∧
      2*allowance w d (cells i) t ≤ n^25) :
    CompactMachine.PackedRows f m (driver translate d h) n
      (fun i => Packet.input (cells i).directory (cells i).privateWires (cells i).external)
      (fun i => (cells i).stmt.expand []) := by
  refine ⟨hw,span,cap,words,?_⟩
  intro i hi own
  obtain ⟨t,trans,clock⟩ := translation i hi own
  obtain ⟨cost,bound,run⟩ := driver_run translate d h _ _ _ (depth i hi own) trans
  refine ⟨cost,run,?_⟩
  dsimp only [allowance] at clock
  omega

/-- A native directory accepting path over the typed-packet macro is fully determined
by the independent private choices at its owned rows. Summing their signs gives the
actual product of the cell contractions on the observed exterior bits. -/
theorem sum_typed_directory {w d h n : ℕ} {f : Frame} {m : Memory w} (pub : Arg → Word w)
    (translate : Fragment IO) (cells : ℕ → CellInput) (hw : 0 < w)
    (span : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w)
    (cap : ∀ i < f.count, (m (f.address i)).val = f.team →
      (m (f.address i+2)).val ≤ TeamScales.width n (1/2))
    (words : ∀ i < f.count, (m (f.address i)).val = f.team →
      TeamRAM.previous m (f.burst m i) =
        CompactFrame.pack w (Packet.input (cells i).directory (cells i).privateWires (cells i).external))
    (depth : ∀ i < f.count, (m (f.address i)).val = f.team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (translation : ∀ i < f.count, (m (f.address i)).val = f.team → ∃ t,
      translate.Runs t (io (Packet.bits (cells i).directory (cells i).privateWires) (cells i).external [])
        (io [] (cells i).external (serialized d ((cells i).directory.program (cells i).privateWires))) ∧
      2*allowance w d (cells i) t ≤ n^25) :
    ∑ es ∈ f.histories pub m (CompactMachine.choices (driver translate d h) n),
        (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  let payload (i : ℕ) := Packet.input (cells i).directory (cells i).privateWires (cells i).external
  let ops (i : ℕ) := (cells i).stmt.expand []
  have packed : CompactMachine.PackedRows f m (driver translate d h) n payload ops :=
    packedRows translate cells hw span cap words depth translation
  rw [CompactMachine.sum_directory pub _ n packed]
  congr 1
  apply List.map_congr_left
  intro i _
  exact CompactMachine.value_external_directory ..

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellDirectoryInputSize.lean
section

/-! # Physical length of the sparse program supplied to a private cell

The cell's local load controls its static syntax mass. A polynomial bound on numeric
fields contributes just one factor of the binary width of the global input length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Generator

/-- Quantitative one-copy description and report bounds at local load scale `M`. -/
structure Directory.StaticBounds (D : Directory) (A M : ℕ) : Prop where
  /-- Wiring and profile descriptors. -/
  records : D.recordMass ≤ A*(M+1)^2
  /-- One-copy box table dimensions for one static sweep. -/
  boxes : D.boxMass ≤ A*(M+1)
  /-- Total binary digits reported for all gadget positions. -/
  digits : D.reportWidth ≤ A*(M+1)^2
  /-- Number of subtotal scans, one per reported position. -/
  reports : D.reportedCounts.length ≤ A*(M+1)

/-- A coefficient independent of the cell size absorbs the additional scans and their
binary-digit comparisons. -/
def directoryMassCoefficient (A : ℕ) : ℕ := A^2 + 2004*A + 1010

/-- Static syntax mass grows quadratically with the physical local load. -/
theorem Directory.program_mass_quadratic (D : Directory) (p : ℕ) {A M : ℕ} (h : D.StaticBounds A M) :
    (D.program p).mass ≤ directoryMassCoefficient A*(M+1)^2 := by
  let X := M+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by simpa [pow_two] using Nat.mul_le_mul_left X hX
  have ha : A*X ≤ A*X^2 := Nat.mul_le_mul_left A hX2
  obtain ⟨hr,hb,hw,hn⟩ := h
  apply (D.program_mass_le p).trans
  unfold Directory.gadgetMass
  calc
    _ ≤ A*X^2 + A*X + ((A*X+1)*(A*X) + 1000*(A*X^2+A*X+1)) + 10 := by
      gcongr
    _ ≤ _ := by
      change _ ≤ directoryMassCoefficient A*X^2
      unfold directoryMassCoefficient
      nlinarith only [ha,hX,hX2,Nat.zero_le (A*X^2)]

/-- Length of the actual framed command stream from an arbitrary polynomial upper bound
on its source fields. The numerical exponent enters only the constant coefficient. -/
theorem Directory.program_serialized_length_le (D : Directory) (p : ℕ) {A M U B j n : ℕ}
    (h : D.StaticBounds A M) (hf : D.CompactFields p U) (hu : U ≤ B*(n+2)^j) :
    (serialized 8 (D.program p)).length ≤
      (16^4*64^9 * directoryMassCoefficient A * ((10000*(B+2)^3).size+3*j+3)) *
        (M+1)^2 * (n.size+1) := by
  let s := D.program p
  have hp : 1 ≤ (n+2)^j := Nat.one_le_pow _ _ (by omega)
  have hu' : U+2 ≤ (B+2)*(n+2)^j := by rw [Nat.add_mul]; omega
  have hfield : s.field ≤ (10000*(B+2)^3)*(n+2)^(3*j) := by
    apply (D.program_field_le p hf).trans
    calc 10000*(U+2)^3 ≤ 10000*((B+2)*(n+2)^j)^3 := by gcongr
         _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm j 3]; ring
  have hsize := size_of_polynomial_field hfield
  have hlex : s.lexical ≤ 2 := D.program_lexical_le p
  have hdigits : 1+s.field.size+s.lexical ≤ ((10000*(B+2)^3).size+3*j+3)*(n.size+1) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at hsize ⊢
    omega
  apply (serialized_length 8 3 s (D.program_fitsDepth p)).trans
  calc
    _ ≤ (16^4*64^9)*(directoryMassCoefficient A*(M+1)^2)*
          (((10000*(B+2)^3).size+3*j+3)*(n.size+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (D.program_mass_quadratic p h)) hdigits
    _ = _ := by ring

/-- The cubic field scale from local and external loads gives one logarithmic factor
in the global length, uniformly over all cells and all private-wire counts. -/
theorem uniform_program_input_size (A : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n M E p : ℕ, ∀ D : Directory, M ≤ n → E ≤ n →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      (D.program p).mass ≤ C*(M+1)^2 ∧
      (serialized 8 (D.program p)).length ≤ C*(M+1)^2*(n.size+1) := by
  let C := 16^4*64^9 * directoryMassCoefficient A * ((10000*((32:ℕ)+2)^3).size+3*3+3)
  refine ⟨C+directoryMassCoefficient A+1, by omega, ?_⟩
  intro n M E p D hM hE hs hf
  have hn : M+E+1 ≤ 2*(n+2) := by omega
  have hu : 4*(M+E+1)^3 ≤ 32*(n+2)^3 := by
    apply (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hn 3)).trans
    rw [mul_pow]; omega
  exact ⟨(D.program_mass_quadratic p hs).trans (Nat.mul_le_mul_right _ (by omega)),
    (D.program_serialized_length_le p hs hf hu).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show C ≤ C+directoryMassCoefficient A+1 by omega)))⟩

end CellSparse

namespace RoutingISA.CompactMachine

open CellSparse CellMacro.Generator CellDispatch

/-- The exact seeded input retains a linear additive charge for external bits. -/
theorem CellInput.serialized_size_le (c : CellInput) {A M U B j n : ℕ}
    (hs : c.directory.StaticBounds A M) (hf : c.directory.CompactFields c.privateWires U)
    (hu : U ≤ B*(n+2)^j) :
    (serialized 8 c.stmt).length ≤ 12*c.external.length +
      (16^4*64^9 * directoryMassCoefficient A * ((10000*(B+2)^3).size+3*j+3)) *
        (M+1)^2 * (n.size+1) := by
  rw [CellInput.stmt,serialized_withExternal,List.length_append,length_externalRecords]
  exact Nat.add_le_add_left (c.directory.program_serialized_length_le _ hs hf hu) _

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketInputSize.lean
section

/-! # Physical length of a typed sparse cell packet

All boxes in the directory contribute, even if no public row uses them. The encoded
words also contain raw IDs and histogram values. Their binary widths are measured
before either the presence checks or the equality tests have been compiled.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open CellMacro.Generator RationalHitting.StackLanguage

/-- Static one-copy factor table mass of all *stored* boxes, including one header
per box, whether or not a public row refers to it. -/
def storedMass (D : Directory) : ℕ :=
  D.boxes.length + (D.boxes.map fun fs => (fs.map Factor.staticMass).sum).sum

private theorem flatMap_le {α β : Type} (xs : List α) (f : α → List β) (w : α → ℕ) (C : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ C*w x) : (xs.flatMap f).length ≤ C*(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (.tail _ hy))

private theorem factor_length_le (f : Factor) : (factor f).length ≤ 5*f.staticMass := by
  cases f with
  | truth ws rs | sign ws rs | gadget ws rs =>
    simp [factor,vector,Factor.staticMass]
    nlinarith [Nat.zero_le (ws.length*rs.length)]
  | unary w p => rfl

private theorem record_length_le (r : Record) : (record r).length ≤ r.guardMassBound := by
  cases r with
  | zero c l p | equal c l p q | box id b c stride => simp [record,port,Record.guardMassBound]
  | profile c p w hist rs =>
    have hr := flatMap_le rs route (fun _ => 1) 8 (fun _ _ => le_rfl)
    simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one] at hr
    simp only [record,Record.guardMassBound,port,vector,fieldList,List.length_cons,List.length_append,List.length_nil]
    nlinarith [Nat.zero_le (w*hist.length),Nat.zero_le (w*rs.length)]

private theorem boxes_words_le (bs : List (List Factor)) :
    (bs.flatMap (fieldList factor)).length ≤
      bs.length + 5*(bs.map fun fs => (fs.map Factor.staticMass).sum).sum := by
  induction bs with
  | nil => simp
  | cons fs bs ih =>
    have h := flatMap_le fs factor Factor.staticMass 5 (fun f _ => factor_length_le f)
    simp only [List.flatMap_cons,List.length_append,fieldList,List.length_cons,List.map_cons,List.sum_cons] at ⊢
    omega

private theorem reports_words (reports : List (List ℕ)) :
    (reports.flatMap vector).length = reports.length + (reports.map List.length).sum := by
  induction reports with
  | nil => rfl
  | cons bs r ih => simp [vector,ih]; omega

/-- Number of transported scalar fields; all emitted private factors and public rows
are charged directly to the input that contains them. -/
theorem words_length_le (D : Directory) (p : ℕ) : (words D p).length ≤
    5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 := by
  have hb := boxes_words_le D.boxes
  have hr := flatMap_le D.records record Record.guardMassBound 1 (fun r _ => by simpa using record_length_le r)
  simp only [Nat.one_mul] at hr
  simp only [words,fieldList,List.length_append,List.length_cons,List.length_nil,
    storedMass,Directory.recordMass,Directory.reportWidth,reports_words]
  omega

private theorem scalar_records_le (ws : List ℕ) {L : ℕ} (h : ∀ x ∈ ws, x.size ≤ L) :
    (records (ws.map Nat.bits)).length ≤ ws.length*(2*L+2) := by
  induction ws with
  | nil => simp [records]
  | cons x ws ih =>
    have ht := ih fun y hy => h y (.tail _ hy)
    have hx := h x List.mem_cons_self
    simp only [List.map_cons,records,List.length_cons,List.length_append,codeWord_length,Nat.size_eq_bits_len]
    rw [Nat.succ_mul ws.length]
    omega

/-- The numerical width factor accounts for uncompiled values of all transported words. -/
theorem bits_length_le (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    (bits D p).length ≤ (5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4) *
      (2*(max 3 U).size+2) :=
  (scalar_records_le _ (fun x hx => Nat.size_le_size (words_bounded D p h x hx))).trans (Nat.mul_le_mul_right _ (words_length_le D p))

/-- A certified scalar count for the raw directory suffices directly; no unused tables
or zero-valued metadata may be omitted from that count. -/
theorem input_length_of_word_count (D : Directory) (p : ℕ) (ext : List Bool) {W U B j n : ℕ}
    (hw : (words D p).length ≤ W) (hwords : ∀ x ∈ words D p, x ≤ U) (hu : U ≤ B*(n+2)^j) :
    (input D p ext).length ≤ 4*W*(B.size+j+1)*(n.size+1) + 1 + ext.length := by
  have hsize := size_of_polynomial_field hu
  have hb : U.size+1 ≤ (B.size+j+1)*(n.size+1) := by
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at hsize ⊢
    omega
  have hd : 2*U.size+2 ≤ 2*((B.size+j+1)*(n.size+1)) := by
    simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left 2 hb
  have hs : (bits D p).length ≤ W*(2*((B.size+j+1)*(n.size+1))) :=
    (scalar_records_le _ (fun x hx => Nat.size_le_size (hwords x hx))).trans (Nat.mul_le_mul hw hd)
  rw [input,List.length_append,codeWord_length]
  calc
    _ ≤ 2*(W*(2*((B.size+j+1)*(n.size+1)))) + 1 + ext.length := by omega
    _ = _ := by ring

/-- Bounding all stored one-copy factors and the public rows bounds the number
of transported scalars quadratically in the local load scale. -/
theorem words_length_from_static (D : Directory) (p : ℕ) {A M : ℕ}
    (hstatic : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) :
    (words D p).length ≤ (8*A+4)*(M+1)^2 := by
  let X := M+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by simpa [pow_two] using Nat.mul_le_mul_left X hX
  have hr := hstatic.records
  have hd := hstatic.digits
  have hl := hstatic.reports.trans (Nat.mul_le_mul_left A hX2)
  have hw : 5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 ≤
      (8*A+4)*X^2 := by
    change storedMass D ≤ A*X^2 at hstore
    change D.recordMass ≤ A*X^2 at hr
    change D.reportWidth ≤ A*X^2 at hd
    nlinarith only [hstore,hr,hd,hl,hX2,hX]
  exact (words_length_le D p).trans hw

/-- The true framed private input includes one copy of every external value. If its
source word fields have polynomial magnitude, their transport costs a single factor
of the binary input width. -/
theorem input_length_le_of_words (D : Directory) (p : ℕ) (ext : List Bool) {A M U B j n : ℕ}
    (hstatic : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2)
    (hwords : ∀ x ∈ words D p, x ≤ U) (hu : U ≤ B*(n+2)^j) :
    (input D p ext).length ≤ (4*(8*A+4)*(B.size+j+1))*(M+1)^2*(n.size+1) + 1 + ext.length := by
  have h := input_length_of_word_count D p ext (words_length_from_static D p hstatic hstore) hwords hu
  apply h.trans_eq
  ring

/-- A source-level proof of the data-field bounds suffices for the physical input estimate. -/
theorem input_length_le (D : Directory) (p : ℕ) (ext : List Bool) {A M U B j n : ℕ}
    (hstatic : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2)
    (hraw : RawFields D p U) (hu : U ≤ B*(n+2)^j) :
    (input D p ext).length ≤ (4*(8*A+4)*((B+3).size+j+1))*(M+1)^2*(n.size+1) + 1 + ext.length := by
  have hn : 1 ≤ (n+2)^j := Nat.one_le_pow _ _ (by omega)
  apply input_length_le_of_words _ _ _ hstatic hstore (words_bounded _ _ hraw)
  rw [Nat.add_mul]; omega

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketBitWidth.lean
section

/-! # Transport cost at the genuine bit width of the global packet fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open RationalHitting.StackLanguage


/-- Each raw numeric field costs at most four bits per binary digit plus four framing
bits. The packet is delimited once before the external Boolean assignment. -/
theorem input_length_of_width (D : Directory) (p : ℕ) (ext : List Bool) {W L : ℕ}
    (hw : (words D p).length ≤ W) (width : ∀ x ∈ words D p, x.size ≤ L) :
    (input D p ext).length ≤ W*(4*L+4) + 1 + ext.length := by
  have hb : (bits D p).length ≤ W*(2*L+2) :=
    (scalar_records_le _ width).trans (Nat.mul_le_mul_right _ hw)
  rw [input, List.length_append, codeWord_length]
  calc
    _ ≤ 2*(W*(2*L+2)) + 1 + ext.length := by omega
    _ = _ := by ring

/-- The one-copy syntax weights determine the word count independently of the numerical
values of global gadget IDs and raw pointers. Only their actual binary width is charged. -/
theorem input_length_from_static (D : Directory) (p : ℕ) (ext : List Bool) {A M L : ℕ}
    (hs : D.StaticBounds A M) (hb : storedMass D ≤ A*(M+1)^2)
    (width : ∀ x ∈ words D p, x.size ≤ L) :
    (input D p ext).length ≤ (8*A+4)*(M+1)^2*(4*L+4) + 1 + ext.length :=
  input_length_of_width D p ext (words_length_from_static D p hs hb) width

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellDirectoryRuntime.lean
section

/-! # Quantitative cost of the actual generator and interpreter on one cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro CellMacro.Generator

/-- Elementary private steps after loading the compact program, including the reversal
that puts the emitted bytecode into the order expected by the interpreter. -/
noncomputable def generatedWork (s : Stmt) :=
  scanCost (jobs (clocks 8) 8 s []) + (2*work s []+1) + budget (s.expand [])

private theorem field_scale (D : Directory) (p M E : ℕ)
    (h : D.CompactFields p (4*(M+E+1)^3)) :
    (D.program p).field ≤ (10000*6^3)*(M+E+1)^9 := by
  let x := M+E+1
  have h1 : 1 ≤ x^3 := Nat.one_le_pow _ _ (by dsimp [x]; omega)
  have hu : 4*x^3+2 ≤ 6*x^3 := by omega
  apply (D.program_field_le p h).trans
  calc 10000*(4*x^3+2)^3 ≤ 10000*(6*x^3)^3 := by gcongr
       _ = _ := by rw [mul_pow,← pow_mul]; exact (Nat.mul_assoc ..).symm

private theorem trip_product (a p x : ℕ) :
    (a*x^9)^3*(p*x^2) = a^3*p*x^29 := by ring

private theorem runtime_product (a b x l : ℕ) :
    1000*(a*(x^2*l))*(b*x^30) = (1000*a*b)*x^32*l := by ring

/-- A fixed power of the binary input width bounds all expression calls. The physical
local load and delivered bits enter with degree at most 32, including private loop scans
and signed interpretation. -/
theorem directory_runtime_polynomial (A : ℕ) :
    ∃ C k : ℕ, 0 < k ∧ ∀ n M E p : ℕ, M ≤ n → E ≤ n → ∀ D : Directory,
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      generatedWork (D.program p) ≤ C*(M+E+1)^32*(n.size+1)^k := by
  let f := 10000*6^3
  let g := f*2^9
  obtain ⟨T,k,_,hk,vis⟩ := visitClock_polynomial_fields 8 3 2 g 9 g 9
  obtain ⟨P,_,syntaxBound⟩ := uniform_program_input_size A
  let V := P+T+7*(g.size+9)+4
  let W := 30000*6^10
  let Z := (f+2)^3*P+W
  refine ⟨1000*V*Z+7*W+3,k,hk,fun n M E p hMn hEn D st hf hr hg => ?_⟩
  let s := D.program p
  let x := M+E+1
  let L := n.size+1
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hL : 1 ≤ L := by dsimp [L]; omega
  have powx (j : ℕ) : 1 ≤ x^j := Nat.one_le_pow j x hx
  have powL : 1 ≤ L^k := Nat.one_le_pow k L hL
  have Lk : L ≤ L^k := by simpa only [pow_one] using Nat.pow_le_pow_right hL hk
  have hfield : s.field ≤ f*x^9 := field_scale D p M E hf
  have hglobal : s.field ≤ g*(n+2)^9 := by
    apply hfield.trans
    have hx' : x ≤ 2*(n+2) := by dsimp [x]; omega
    calc f*x^9 ≤ f*(2*(n+2))^9 := by gcongr
         _ = _ := by rw [mul_pow]; exact (Nat.mul_assoc ..).symm
  have hsize : s.field.size ≤ (g.size+9)*L := by
    have hh := size_of_polynomial_field hglobal
    change s.field.size ≤ g.size+9*L at hh
    rw [Nat.add_mul]
    exact hh.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hL) _)
  have hvisit : (visitClock 8 3).eval (visitWidth s.field s.field s.lexical) ≤ T*L^k := by
    apply ((visitClock 8 3).monotone ?_).trans (vis n s.field s.field hglobal hglobal)
    have hh := D.program_lexical_le p
    change 1+s.field.size+s.field.size+s.lexical ≤ 1+s.field.size+s.field.size+2
    exact Nat.add_le_add_left hh _
  obtain ⟨hm,hs⟩ := syntaxBound n M E p D hMn hEn st hf
  have hxM : M+1 ≤ x := by dsimp [x]; omega
  have hmass : s.mass ≤ P*x^2 := hm.trans (by gcongr)
  let t := x^2*L^k
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le (powx 2) powL
  have hLt : L^k ≤ t := by dsimp [t]; exact Nat.le_mul_of_pos_left _ (powx 2)
  have hser : (serialized 8 s).length ≤ P*t := hs.trans (by dsimp [t]; rw [← Nat.mul_assoc]; gcongr)
  have hvt := hvisit.trans (Nat.mul_le_mul_left T hLt)
  have hst := hsize.trans (Nat.mul_le_mul_left _ (Lk.trans hLt))
  have hunit : visitSize 8 3 s.field s.lexical (serialized 8 s).length ≤ V*t := by
    dsimp only [visitSize,V]
    simp only [Nat.add_mul,Nat.mul_assoc] at hst ⊢
    omega
  have hu : 4*x^3+2 ≤ 6*x^3 := by have := powx 3; omega
  have he : work s [] ≤ W*x^30 := by
    apply (D.program_work_polynomial p [] _ hf hr hg).trans
    calc 30000*(4*x^3+2)^10 ≤ 30000*(6*x^3)^10 := by gcongr
         _ = _ := by rw [mul_pow,← pow_mul]; exact (Nat.mul_assoc ..).symm
  have hf' : s.field+2 ≤ (f+2)*x^9 := by rw [Nat.add_mul]; have := powx 9; omega
  have htrip : (s.field+2)^3*s.mass ≤ (f+2)^3*P*x^30 := by
    calc _ ≤ ((f+2)*x^9)^3*(P*x^2) := Nat.mul_le_mul (Nat.pow_le_pow_left hf' 3) hmass
         _ = (f+2)^3*P*x^29 := trip_product (f+2) P x
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (show 29 ≤ 30 by decide))
  have hchildren : (s.field+2)^3*s.mass+work s [] ≤ Z*x^30 := by
    rw [show Z*x^30 = (f+2)^3*P*x^30 + W*x^30 from Nat.add_mul ..]
    exact Nat.add_le_add htrip he
  have hscan := scanCost_le s 8 3 (D.program_fitsDepth p) (D.program_literalLoops p)
  have hrun : scanCost (jobs (clocks 8) 8 s []) ≤ (1000*V*Z)*x^32*L^k := by
    apply hscan.trans
    calc 1000*visitSize 8 3 s.field s.lexical (serialized 8 s).length*
          ((s.field+2)^3*s.mass+work s []) ≤ 1000*(V*t)*(Z*x^30) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hunit) hchildren
         _ = _ := runtime_product V Z x (L^k)
  let u := x^32*L^k
  have huu : 1 ≤ u := one_le_mul_of_one_le_of_one_le (powx 32) powL
  have he' : work s [] ≤ W*u := he.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hx
    (show 30 ≤ 32 by decide)).trans (Nat.le_mul_of_pos_right _ powL)))
  have hb : budget (s.expand []) ≤ 5*work s []+2 := budget_le _
  change scanCost (jobs (clocks 8) 8 s []) + (2*work s []+1) + budget (s.expand []) ≤
    (1000*V*Z+7*W+3)*x^32*L^k
  rw [Nat.mul_assoc,show x^32*L^k = u from rfl,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 7]
  rw [Nat.mul_assoc _ (x^32) (L^k)] at hrun
  change _ ≤ 1000*V*Z*u at hrun
  omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellDirectoryPhysical.lean
section

/-! # Physical input and tape allowances for a sparse cell contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open Filter TeamScales CellMacro CellMacro.Generator RoutingISA

private theorem width_le_input {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ≤ 1) :
    width n a ≤ n := by
  have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) ha)
  simpa only [width,Real.rpow_one,Nat.floor_natCast] using h

/-- Space and time at the actual word interface for a cell with the given local load.
Any additional private translation uses its own measured clock in this statement. -/
theorem eventually_compiled_load_log (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ D : Directory, D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      ∀ (payload : List Bool) (extra : ℕ),
      payload.length ≤ B*((M+1)^2+E+1)*(logWidth r n+1)^j →
      extra ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
      (CompactFrame.pack w payload).length ≤ width n (1/2) ∧
      2*(3*((CompactFrame.pack w payload).length*w) + generatedWork (D.program p)+extra) ≤ n^25 := by
  obtain ⟨C,k,_,runtime⟩ := directory_runtime_polynomial A
  obtain ⟨ω,hω,room⟩ := eventually_private_budget (max k j)
  refine ⟨ω,hω,?_⟩
  filter_upwards [room (B+C),eventually_ge_atTop 1] with n budget hn
  intro r M E w p hr hrω hM hE hw hwn D st hf hc hg payload extra hlen he
  have hmn := hM.trans (width_le_input hn (by norm_num))
  have hen := hE.trans (width_le_input hn (by norm_num))
  have run := runtime n M E p hmn hen D st hf hc hg
  let L := (logWidth r n+1)^(max k j)
  have hp (d : ℕ) (hd : d ≤ max k j) : (n.size+1)^d ≤ L :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ (size_le_logWidth n r hr)) d).trans
      (Nat.pow_le_pow_right (by omega) hd)
  have hsmall : (logWidth r n+1)^j ≤ L := Nat.pow_le_pow_right (by omega) (le_max_right ..)
  have hbig := hp k (le_max_left ..)
  have hpre := hlen.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right B C)) hsmall)
  let T := (M+E+1)^96*L
  have hclock : generatedWork (D.program p) ≤ C*T := by
    rw [show C*T = C*(M+E+1)^96*L from (Nat.mul_assoc ..).symm]
    exact run.trans (Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (by decide))) hbig)
  have hmore : extra ≤ B*T := by
    rw [show B*T = B*(M+E+1)^96*L from (Nat.mul_assoc ..).symm]
    exact he.trans (Nat.mul_le_mul_left _ hsmall)
  have hwork : generatedWork (D.program p)+extra ≤ (B+C)*(M+E+1)^96*L := by
    rw [Nat.mul_assoc,Nat.add_mul]
    change _ ≤ B*T+C*T; omega
  obtain ⟨hq,ht⟩ := budget r M E w hr hrω hM hE hw hwn payload _ hpre hwork
  exact ⟨hq,by simpa only [Nat.add_assoc] using ht⟩

/-- Specialize the input and translation costs to a polynomial in the binary input length. -/
theorem eventually_compiled_load (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ D : Directory, D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      ∀ (payload : List Bool) (extra : ℕ),
      payload.length ≤ B*((M+1)^2+E+1)*(n.size+1)^j →
      extra ≤ B*(M+E+1)^96*(n.size+1)^j →
      (CompactFrame.pack w payload).length ≤ width n (1/2) ∧
      2*(3*((CompactFrame.pack w payload).length*w) + generatedWork (D.program p)+extra) ≤ n^25 := by
  obtain ⟨ω,hω,hp⟩ := eventually_compiled_load_log A B j
  refine ⟨ω,hω,?_⟩
  filter_upwards [hp] with n hn
  intro r M E w p hr hrω hM hE hw hwn D st hf hc hg payload extra hlen he
  have h := Nat.pow_le_pow_left (Nat.succ_le_succ (size_le_logWidth n r hr)) j
  exact hn r M E w p hr hrω hM hE hw hwn D st hf hc hg payload extra
    (hlen.trans (Nat.mul_le_mul_left _ h)) (he.trans (Nat.mul_le_mul_left _ h))

end CellSparse

namespace RoutingISA.CompactMachine

open Filter TeamScales CellSparse CellMacro CellMacro.Generator

/-- The concrete serialized call with its initial boundary literals meets both machine limits. -/
theorem eventually_serialized_clock (A : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ c : CellInput, c.external.length ≤ E → c.directory.StaticBounds A M →
      c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
      c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
      (CompactFrame.pack w (serialized 8 c.stmt)).length ≤ width n (1/2) ∧ 2*c.allowance w 8 ≤ n^25 := by
  obtain ⟨P,_,syntaxBound⟩ := uniform_program_input_size A
  obtain ⟨ω,hω,hp⟩ := eventually_compiled_load A (P+111) 1
  refine ⟨ω,hω,?_⟩
  filter_upwards [hp,eventually_ge_atTop 1] with n hn hn1
  intro r M E w hr hrω hM hE hw hwn c he st hf hc hg
  let s := c.directory.program c.privateWires
  have hmn := hM.trans (width_le_input hn1 (by norm_num))
  have hen := hE.trans (width_le_input hn1 (by norm_num))
  have hs := (syntaxBound n M E c.privateWires c.directory hmn hen st hf).2
  let Y := (M+1)^2+E+1
  let L := n.size+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hY : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have hEY : E ≤ Y := by dsimp [Y]; omega
  have hEL : c.external.length ≤ Y*L := (he.trans hEY).trans (Nat.le_mul_of_pos_right _ hL)
  have hsize : (serialized 8 c.stmt).length ≤ (P+111)*Y*L^1 := by
    rw [CellInput.stmt,serialized_withExternal,List.length_append,length_externalRecords,pow_one,Nat.mul_assoc,Nat.add_mul]
    have hb := hs.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left P hY))
    rw [Nat.mul_assoc] at hb
    omega
  have hX : 1 ≤ M+E+1 := by omega
  have hX' : M+E+1 ≤ (M+E+1)^96 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hX (show 1 ≤ 96 by decide)
  have he' : c.external.length ≤ (M+E+1)^96*L := (he.trans (show E ≤ M+E+1 by omega)).trans
    (hX'.trans (Nat.le_mul_of_pos_right _ hL))
  have hm : 111*c.external.length ≤ (P+111)*(M+E+1)^96*L^1 := by
    rw [pow_one,Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.le_add_left ..) he'
  obtain ⟨hq,ht⟩ := hn r M E w c.privateWires hr hrω hM hE hw hwn c.directory st hf hc hg _ _ hsize hm
  refine ⟨hq,?_⟩
  have hgen := scanCost_withExternal c.external s (clocks 8) 8 []
  obtain ⟨hslen,hbudget⟩ := byteCosts_withExternal c.external s []
  change scanCost (jobs (clocks 8) 8 c.stmt []) = 104*c.external.length + scanCost _ at hgen
  change (stream (c.stmt.expand [])).length = 2*c.external.length + work s [] at hslen
  change budget (c.stmt.expand []) = 3*c.external.length + budget (s.expand []) at hbudget
  unfold CellInput.allowance
  rw [hgen,hslen,hbudget]
  change 2*(3*((CompactFrame.pack w (serialized 8 c.stmt)).length*w)+generatedWork s+111*c.external.length) ≤ n^25 at ht
  unfold generatedWork at ht
  omega

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketPhysical.lean
section

/-! # The private tape clock with the original cell packet and boundary bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open Filter TeamScales CellSparse CellMacro CellMacro.Generator RationalHitting.StackLanguage

/-- Translation and boundary injection add an exact term to the private validation work. -/
theorem packet_work (d : Directory) (p t : ℕ) (ext : List Bool) :
    let s := d.program p
    let metadata := Packet.bits d p
    let ops := (CompactMachine.withExternal ext s).expand []
    generationCost 8 metadata ext s t + (2*(stream ops).length+1) + budget ops =
      generatedWork s + (t+14*metadata.length+12*ext.length+22) := by
  dsimp only
  obtain ⟨hs,hb⟩ := CompactMachine.byteCosts_withExternal ext (d.program p) []
  rw [hs,hb]
  unfold generationCost generatedWork work
  omega

private theorem packet_envelope {X L M E m : ℕ} (hX : X = M+E+1) (hL : 1 ≤ L)
    (hm : m ≤ E) : m ≤ X^96*L ∧ (M+1)^2+E+1 ≤ 3*X^96 := by
  have hx : 1 ≤ X := by omega
  have hx1 : X ≤ X^96 := by simpa only [pow_one] using Nat.pow_le_pow_right hx (show 1 ≤ 96 by decide)
  have hx2 := Nat.pow_le_pow_right hx (show 2 ≤ 96 by decide)
  have hm2 := (Nat.pow_le_pow_left (show M+1 ≤ X by omega) 2).trans hx2
  have hmul := Nat.le_mul_of_pos_right (X^96) hL
  omega

private theorem packet_reorder (a b c : ℕ) : a*(3*b*c) = 3*a*(b*c) := by ring

/-- Both private-machine resource limits for an original sparse packet. The count and
width assumptions describe its transported data, and the translation parameter is the
actual time of the typed packet reader. -/
theorem eventually_typed_clock (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p t : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ (D : Directory) (ext : List Bool), ext.length ≤ E →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p (B*(n+2)^j) →
      t ≤ B*(M+E+1)^96*(n.size+1)^j →
      (CompactFrame.pack w (Packet.input D p ext)).length ≤ width n (1/2) ∧
      let s := D.program p
      let ops := (CompactMachine.withExternal ext s).expand []
      2*(3*((CompactFrame.pack w (Packet.input D p ext)).length*w)+
        generationCost 8 (Packet.bits D p) ext s t + (2*(stream ops).length+1) + budget ops) ≤ n^25 := by
  let P := 4*(8*A+4)*((B+3).size+j+1)
  let C := B+42*(P+2)+34
  obtain ⟨ω,hω,room⟩ := eventually_compiled_load A C (max j 1)
  refine ⟨ω,hω,?_⟩
  filter_upwards [room] with n hn
  intro r M E w p t hr hrω hM hE hw hwn D ext hExt st hf hc hg hstore hraw ht
  let X := M+E+1
  let Y := (M+1)^2+E+1
  let L := (n.size+1)^(max j 1)
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  have hL₁ : n.size+1 ≤ L := by
    simpa only [pow_one] using Nat.pow_le_pow_right
      (show 1 ≤ n.size+1 by omega) (le_max_right j 1)
  have hLj : (n.size+1)^j ≤ L := Nat.pow_le_pow_right (by omega) (le_max_left ..)
  have hlen := Packet.input_length_le D p ext st hstore hraw le_rfl
  change (Packet.input D p ext).length ≤ P*(M+1)^2*(n.size+1)+1+ext.length at hlen
  have hY : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have hYext : 1+ext.length ≤ Y := by dsimp [Y]; omega
  have hYL := Nat.le_mul_of_pos_right Y hL
  have hp1 : P*(M+1)^2*(n.size+1) ≤ P*(Y*L) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hY) hL₁
  have hbytes : (Packet.input D p ext).length ≤ (P+2)*(Y*L) := by rw [Nat.add_mul]; omega
  have hmeta : (Packet.bits D p).length ≤ (Packet.input D p ext).length := by
    simp [Packet.input,codeWord_length]; omega
  obtain ⟨hext,hY96⟩ := packet_envelope (X := X) rfl hL hExt
  let T := X^96*L
  have hdata : (Packet.bits D p).length ≤ 3*(P+2)*T := by
    apply hmeta.trans (hbytes.trans ?_)
    calc (P+2)*(Y*L) ≤ (P+2)*((3*X^96)*L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hY96)
         _ = _ := packet_reorder (P+2) (X^96) L
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ X (by dsimp [X]; omega)) hL
  have htime : t ≤ B*T := by rw [show B*T = B*X^96*L from (Nat.mul_assoc ..).symm]; exact ht.trans (Nat.mul_le_mul_left _ hLj)
  have hextra : t+14*(Packet.bits D p).length+12*ext.length+22 ≤ C*X^96*L := by
    rw [show C*X^96*L = C*T from Nat.mul_assoc ..]
    dsimp only [C]; simp only [Nat.add_mul,Nat.mul_assoc] at hdata ⊢
    change ext.length ≤ T at hext
    omega
  have hpre := hbytes.trans (Nat.mul_le_mul_right (Y*L) (show P+2 ≤ C by dsimp [C]; omega))
  rw [← Nat.mul_assoc] at hpre
  obtain ⟨hq,hclock⟩ := hn r M E w p hr hrω hM hE hw hwn D st hf hc hg _ _ hpre hextra
  refine ⟨hq,?_⟩
  dsimp only
  have h := packet_work D p t ext
  dsimp only at h
  omega

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end
