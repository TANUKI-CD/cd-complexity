-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.FiniteProductReplay
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import OAI.Computability.VPVNP.RAMSortBlockSlices
import OAI.Computability.BorderVNP.TeamContractionNative
import OAI.Computability.VPVNP.RAMTapeSuccessorFields
import OAI.Computability.BorderVNP.CubeCableChoice

-- OAI/Computability/BorderVNP/TransmissionPinsRead.lean
section

/-! # Native initialization and addressing of the secondary pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

private theorem readFrameSafe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- Pin setup loads the frame and computes every persistent register without wrapping. -/
theorem pinSetup_run {w : ℕ} (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (h : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) :
    ∃ es t, Runs pub macros pinSetup s m es t m ∧ traceCost es ≤ pinSetup.slots ∧ Ready L 0 t := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hframe
  have safe : pinSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [pinSetup, Code.block, Code.safeReadOnly, readFrameSafe,
      readFrameFixed, Code.evalNat, addressOp, addressOpFits, h.teams, h.link, h.literal,
      h.processors]
    unfold Layout.stride Layout.offset at hs
    unfold Layout.count at hc
    omega
  obtain ⟨es, t, run, cost, agree⟩ := pinSetup.runReadOnly pub macros m s safe
  refine ⟨es, t, run, cost, ?_⟩
  constructor <;>
    simp (config := { decide := true }) [agree, pinSetup, Code.block, readFrameFixed, Code.evalNat,
      addressOp, h.team, h.teams, h.processors, h.literal, h.link, h.width, h.ibase, h.hbase,
      h.starbase, Layout.offset, Layout.stride, Layout.count]

/-- The processor stride and pin-field offset give the physical address used by the reader. -/
theorem livePinAddress_layout (L : Layout) (x : ℕ) :
    livePinAddress L.teams L.literal L.link x =
      x / L.literal * L.stride + L.offset + x % L.literal := by
  unfold livePinAddress Layout.stride Layout.offset
  rw [show 2 * L.literal + (L.teams-1)*L.link =
    L.literal + (L.teams-1)*L.link + L.literal by omega]

/-- Every valid flat cursor addresses a word inside the physical processor region. -/
theorem livePinAddress_lt (L : Layout) {x : ℕ} (hx : x < L.count) :
    livePinAddress L.teams L.literal L.link x < L.processors * L.stride := by
  change x < L.processors * L.literal at hx
  have hl : 0 < L.literal := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hx)
  have hq : x / L.literal < L.processors := (Nat.div_lt_iff_lt_mul hl).2 hx
  rw [livePinAddress_layout]
  calc
    _ < x / L.literal * L.stride + L.stride := by
      have hr := Nat.mod_lt x hl
      unfold Layout.stride
      omega
    _ = (x / L.literal + 1) * L.stride := by rw [Nat.add_mul, one_mul]
    _ ≤ L.processors * L.stride := Nat.mul_le_mul_right _ hq

/-- Reading a secondary pin returns the word at its physical address and preserves the cursor. -/
theorem fetchLivePin_run {w : ℕ} (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w) :
    ∃ es t, Runs pub macros fetchLivePin s m es t m ∧ traceCost es ≤ fetchLivePin.slots ∧
      Ready L x t ∧ readings t 14 = readings m (livePinAddress L.teams L.literal L.link x) := by
  rw [livePinAddress_layout] at ha ⊢
  have safe : fetchLivePin.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [fetchLivePin, Code.block, Code.safeReadOnly, Code.evalNat,
      addressOp, addressOpFits, h.cursor, h.literal, h.stride, h.offset, hl]
    omega
  obtain ⟨es, t, run, cost, agree⟩ := fetchLivePin.runReadOnly pub macros m s safe
  refine ⟨es, t, run, cost, h.congr (fun i hi ↦ ?_), ?_⟩
  · rw [agree]
    exact fetchLivePin.evalNat_protected _ _ _ (by decide : fetchLivePin.protects 12 = true) i hi
  · simp (config := { decide := true }) [agree, fetchLivePin, Code.block, Code.evalNat, addressOp,
      h.cursor, h.literal, h.stride, h.offset]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPinsInput.lean
section

/-! # Pin lookup in the initialized memory of the actual processor tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

/-- The three fields extracted from each processor tape by the public input parser. -/
structure ProcessorFields (L : Layout) where
  /-- The whole literal, including its pinned program prefix and length words. -/
  literal : Fin L.processors → List Bool
  /-- The separate exterior bit strings in physical order. -/
  exterior : Fin L.processors → List (List Bool)
  /-- The final, literal-width array carrying the additional pins. -/
  pins : Fin L.processors → List Bool
  /-- Each literal has the publicly specified bit count. -/
  literal_length (i) : (literal i).length = L.literal
  /-- Each processor has an exterior block for every other team. -/
  exterior_count (i) : (exterior i).length = L.teams-1
  /-- Each partner block occupies the public link width. -/
  link_length (i) (bs : List Bool) (h : bs ∈ exterior i) : bs.length = L.link
  /-- The additional pin array has exactly the same width as the literal. -/
  pins_length (i) : (pins i).length = L.literal

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- The exterior fields occupy a consecutive array of link-width blocks. -/
theorem exterior_length (i : Fin L.processors) : (r.exterior i).flatten.length = (L.teams-1) * L.link := by
  have lengths : (r.exterior i).map List.length = (r.exterior i).map (fun _ => L.link) :=
    List.map_congr_left (r.link_length i)
  simp [List.length_flatten, lengths, r.exterior_count]

/-- One complete RAM initialization segment as returned by the processor's input parser. -/
def row (i : Fin L.processors) : List Bool :=
  TeamTapeInput.inputData (r.literal i) (r.exterior i) (r.pins i)

/-- The actual concatenation of the processor segments in memory address order. -/
def header : List Bool := (List.ofFn r.row).flatten

/-- The consecutive additional pins obtained by omitting each literal and exterior block. -/
def pinBits : List Bool := (List.ofFn r.pins).flatten

/-- Every physical processor segment occupies exactly one stride. -/
theorem row_length (i : Fin L.processors) : (r.row i).length = L.stride := by
  simp [row, TeamTapeInput.inputData, r.literal_length, r.exterior_length, r.pins_length,
    Layout.stride, Layout.offset, Nat.add_assoc]

/-- The initialized memory occupies the full declared processor interval. -/
theorem header_length : r.header.length = L.processors * L.stride := by
  simp [header, List.length_flatten, List.map_ofFn, Function.comp_def, r.row_length]

/-- The total flat width of all additional pin blocks. -/
theorem pinBits_length : r.pinBits.length = L.count := by
  simp [pinBits, List.length_flatten, List.map_ofFn, Function.comp_def, r.pins_length, Layout.count]

/-- Read a rectangular array of processor rows at its row-major address. -/
theorem getElem?_rows {α : Type*} {N W : ℕ} (f : Fin N → List α)
    (hw : ∀ i, (f i).length = W) (i : Fin N) (j : ℕ) (hj : j < W) :
    (List.ofFn f).flatten[i.val * W + j]? = (f i)[j]? := by
  apply (RAMSort.getElem?_flatten_rect (rows := List.ofFn f) (W := W) ?_
    (by simp : i.val < (List.ofFn f).length) hj).trans
  · simp only [List.getElem_ofFn, Fin.eta]
  · intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact hw k

/-- Reading an actual live pin address gives the corresponding entry in the
concatenated secondary fields, for every flat index. -/
theorem header_pin (x : ℕ) (hx : x < L.count) :
    r.header[livePinAddress L.teams L.literal L.link x]? = r.pinBits[x]? := by
  change x < L.processors * L.literal at hx
  have hl : 0 < L.literal := Nat.pos_of_ne_zero (by intro h; simp [h] at hx)
  let i : Fin L.processors := ⟨x / L.literal, (Nat.div_lt_iff_lt_mul hl).2 hx⟩
  have hj := Nat.mod_lt x hl
  have hj' : L.offset + x % L.literal < L.stride := by unfold Layout.stride; omega
  have lookup := getElem?_rows r.row r.row_length i (L.offset+x%L.literal) hj'
  have pinsLookup := getElem?_rows r.pins r.pins_length i (x%L.literal) hj
  have hflat : i.val * L.literal + x%L.literal = x := Nat.div_add_mod' x L.literal
  rw [hflat] at pinsLookup
  rw [header, livePinAddress_layout, Nat.add_assoc, lookup, pinBits, pinsLookup]
  unfold row TeamTapeInput.inputData
  have hlen : (r.literal i ++ (r.exterior i).flatten).length = L.offset := by
    simp [Layout.offset, r.literal_length, r.exterior_length]
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]

/-- A literal lookup reads the original program-prefix or free literal bit at its offset. -/
theorem header_literal (i : Fin L.processors) (j : Fin L.literal) :
    r.header[i.val*L.stride+j.val]? = (r.literal i)[j.val]? := by
  have hj : j.val < L.stride := by unfold Layout.stride; omega
  rw [header, getElem?_rows r.row r.row_length i j hj]
  unfold row TeamTapeInput.inputData
  have lit : j.val < (r.literal i).length := by rw [r.literal_length]; exact j.isLt
  rw [List.append_assoc, List.getElem?_append_left lit]

/-- The genuine input segment agrees word for word with the initialized processor tapes. -/
def ContainsInput {w : ℕ} (m : Memory w) : Prop :=
  ∀ a < r.header.length, m a = TeamTapeInputEmit.headerWord w r.header a

/-- The time-zero memory reconstructed from the actual read/write records has the input segment. -/
theorem containsInput_initial (w : ℕ) :
    r.ContainsInput (RAMMemory.initialMemory r.header.length (TeamTapeInputEmit.headerWord w r.header)) :=
  fun _ h ↦ ite_eq_left h

/-- Booting a frame above the input segment preserves every actual processor bit. -/
theorem ContainsInput.boot {w : ℕ} {r : ProcessorFields L} {m : Memory w} (h : r.ContainsInput m)
    (pub : Arg → Word w) (count : ℕ) (above : r.header.length ≤ (pub 0).val) :
    r.ContainsInput (bootMemory pub m count) := by
  intro a ha
  have lt : a < (pub 0).val := ha.trans_le above
  simpa [bootMemory, Nat.not_le.mpr lt] using h a ha

/-- A later store outside the input segment preserves the actual processor words. -/
theorem ContainsInput.store {w : ℕ} {r : ProcessorFields L} {m : Memory w} (h : r.ContainsInput m)
    (a : ℕ) (v : Word w) (above : r.header.length ≤ a) : r.ContainsInput (Function.update m a v) :=
  fun _ hi ↦ (Function.update_of_ne (hi.trans_le above).ne ..).trans (h _ hi)

/-- Every preserved live-word probe decodes the secondary pin at the same flat index. -/
theorem ContainsInput.pin {w : ℕ} {r : ProcessorFields L} {m : Memory w} (h : r.ContainsInput m)
    (x : ℕ) (hx : x < L.count) :
    m (livePinAddress L.teams L.literal L.link x) = TeamTapeInputEmit.headerWord w r.pinBits x := by
  rw [h _ (r.header_length ▸ livePinAddress_lt L hx)]
  simp only [TeamTapeInputEmit.headerWord, r.header_pin x hx]

/-- A preserved literal probe returns the original bit of that processor's literal. -/
theorem ContainsInput.literal {w : ℕ} {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (i : Fin L.processors) (j : Fin L.literal) :
    m (i.val*L.stride+j.val) = TeamTapeInputEmit.headerWord w (r.literal i) j.val := by
  have hj : j.val < L.stride := by unfold Layout.stride; omega
  have ha : i.val * L.stride + j.val < r.header.length := by
    rw [r.header_length]
    exact (Nat.add_lt_add_left hj _).trans_le ((Nat.succ_mul _ _).symm ▸
      Nat.mul_le_mul_right L.stride i.isLt)
  rw [h _ ha]
  simp only [TeamTapeInputEmit.headerWord, r.header_literal]

/-- In the transcript checker's actual time-zero memory, the addressed word encodes
the same bit as the flat index into the collected pin fields. -/
theorem initialized_pin (w x : ℕ) (hx : x < L.count) :
    RAMMemory.initialMemory r.header.length (TeamTapeInputEmit.headerWord w r.header)
        (livePinAddress L.teams L.literal L.link x) =
      TeamTapeInputEmit.headerWord w r.pinBits x :=
  (r.containsInput_initial w).pin x hx

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionExteriorInput.lean
section

/-! # Physical exterior reads from the initialized processor tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

/-- Processor containing a flat bit position of an exterior link. -/
def Layout.exteriorProcessor (L : Layout) (pos : ℕ) (hpos : pos < L.processors * L.link) :
    Fin L.processors :=
  ⟨pos / L.link, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hpos))).2 hpos⟩

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- The processor's exterior string for the designated partner. Its slot in the
input tape skips the calling team. -/
def exteriorBlock (i : Fin L.processors) (partner : ℕ) : List Bool :=
  (r.exterior i)[if partner < L.team then partner else partner - 1]?.getD []

/-- The physical link address selects the intended processor, exterior string
and bit inside that string in the flattened initialization stream. -/
theorem header_exterior (partner pos : ℕ) (ht : L.team < L.teams) (hp : partner < L.teams)
    (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    r.header[physicalBitAddress L.team L.teams L.literal L.link partner pos]? =
      (r.exteriorBlock (L.exteriorProcessor pos hpos) partner)[pos % L.link]? := by
  let i := L.exteriorProcessor pos hpos
  let k := if partner < L.team then partner else partner - 1
  have hk : k < L.teams - 1 := by dsimp [k]; split <;> omega
  have hk' : k < (r.exterior i).length := r.exterior_count i ▸ hk
  have hj : pos % L.link < L.link := Nat.mod_lt _ (by
    by_contra! h
    simp [show L.link = 0 by omega] at hpos)
  let off := k * L.link + pos % L.link
  have hoff : off < (L.teams - 1) * L.link := by
    have h := Nat.mul_le_mul_right L.link (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at h
    dsimp [off]
    omega
  have hrow : L.literal + off < L.stride := by unfold Layout.stride Layout.offset; omega
  have addr : physicalBitAddress L.team L.teams L.literal L.link partner pos =
      i.val * L.stride + (L.literal + off) := by
    simp only [physicalBitAddress, i, Layout.exteriorProcessor, Layout.stride, Layout.offset, off, k]
    ring
  rw [addr, header, getElem?_rows r.row r.row_length i _ hrow, row, TeamTapeInput.inputData]
  have hpre : L.literal + off < (r.literal i ++ (r.exterior i).flatten).length := by
    rw [List.length_append, r.literal_length, r.exterior_length]
    omega
  rw [List.getElem?_append_left hpre,
    List.getElem?_append_right (by rw [r.literal_length]; omega), r.literal_length,
    Nat.add_sub_cancel_left]
  change (r.exterior i).flatten[k * L.link + pos % L.link]? =
    ((r.exterior i)[k]?.getD [])[pos % L.link]?
  rw [RAMSort.getElem?_flatten_rect (r.link_length i) hk' hj, List.getElem?_eq_getElem hk']
  rfl

/-- Every valid exterior address falls inside the complete processor header. -/
theorem exterior_address_lt_header (partner pos : ℕ) (ht : L.team < L.teams)
    (hp : partner < L.teams) (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    physicalBitAddress L.team L.teams L.literal L.link partner pos < r.header.length := by
  have hl : 0 < L.link := Nat.pos_of_ne_zero (by intro h; simp [h] at hpos)
  obtain ⟨hq, _, hu⟩ := physicalBitAddress_bounds (literal := L.literal) ht hp hd hl hpos
  have hs : 2 * L.literal + (L.teams - 1) * L.link = L.stride := by
    unfold Layout.stride Layout.offset
    omega
  have hh := Nat.mul_le_mul_right L.stride (Nat.succ_le_of_lt hq)
  rw [Nat.succ_mul] at hh
  rw [hs] at hu
  rw [r.header_length]
  have : L.literal + (L.teams - 1) * L.link ≤ L.stride := by
    unfold Layout.stride Layout.offset
    omega
  omega

/-- Any memory preserving the initialized processor input reads this exterior word,
including after boot or scratch stores above the header. -/
theorem ContainsInput.exterior {w : ℕ} {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (partner pos : ℕ) (ht : L.team < L.teams)
    (hp : partner < L.teams) (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    m (physicalBitAddress L.team L.teams L.literal L.link partner pos) =
      TeamTapeInputEmit.headerWord w (r.exteriorBlock (L.exteriorProcessor pos hpos) partner)
        (pos % L.link) := by
  rw [h _ (r.exterior_address_lt_header partner pos ht hp hd hpos)]
  simp only [TeamTapeInputEmit.headerWord, r.header_exterior partner pos ht hp hd hpos]

/-- The checker’s actual time-zero memory reads the addressed exterior bit
as the word encoding of the partner string at the link remainder. -/
theorem initialized_exterior (w partner pos : ℕ) (ht : L.team < L.teams)
    (hp : partner < L.teams) (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    RAMMemory.initialMemory r.header.length (TeamTapeInputEmit.headerWord w r.header)
        (physicalBitAddress L.team L.teams L.literal L.link partner pos) =
      TeamTapeInputEmit.headerWord w (r.exteriorBlock (L.exteriorProcessor pos hpos) partner)
        (pos % L.link) :=
  (r.containsInput_initial w).exterior partner pos ht hp hd hpos

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionExteriorSlots.lean
section

/-! # Exterior link arrays in the signed diagonal input layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP BurstRAM

variable {R r link d : ℕ} {Edge : Type}

/-- Exterior input strings of one processor, obtained from the common assignment
to the unordered direct links in the signed contraction. -/
def exteriorRows (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool) :
    List (List Bool) :=
  List.ofFn fun k : Fin R => List.ofFn fun b : Fin link =>
    links (.inr (blockOf u (u.succAbove k) (u.ne_succAbove k), j, b))

/-- The local team is omitted from the partner list. -/
theorem exteriorRows_count (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool) :
    (exteriorRows u j links).length = R := by simp [exteriorRows]

/-- Every partner contributes a link-width string, even for empty link widths. -/
theorem exteriorRows_width (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool)
    (bs : List Bool) (h : bs ∈ exteriorRows u j links) : bs.length = link := by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp h
  simp

/-- Concatenating the exterior strings gives exactly the exterior part of
the evaluated symbolic input tape, in its original order. -/
theorem flatten_exteriorRows (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool)
    (pins : Fin d → Bool) :
    (exteriorRows u j links).flatten =
      (List.ofFn fun off : Fin (R * link) => (exteriorSlot u j off).read pins links) := by
  rw [RAMTape.SuccessorFields.raw_eq_flatten]
  simp only [exteriorRows, exteriorSlot, Equiv.symm_apply_apply, InputSlot.read]

/-- Position of a partner among the teams other than the caller. -/
def partnerRank (u v : Fin (R + 1)) (hd : u ≠ v) : Fin R :=
  ⟨if v.val < u.val then v.val else v.val - 1, by
    have hv := v.isLt
    have hu := u.isLt
    have hn : u.val ≠ v.val := fun h => hd (Fin.ext h)
    split <;> omega⟩

/-- The public skipped-rank formula is the inverse of the input layout's team omission. -/
theorem succAbove_partnerRank (u v : Fin (R + 1)) (hd : u ≠ v) :
    u.succAbove (partnerRank u v hd) = v := by
  have hn : u.val ≠ v.val := fun h => hd (Fin.ext h)
  by_cases hv : v.val < u.val
  · have hs : (partnerRank u v hd).castSucc < u := by
      simpa only [Fin.lt_def, Fin.val_castSucc, partnerRank, ite_eq_left hv] using hv
    rw [Fin.succAbove_of_castSucc_lt _ _ hs]
    exact Fin.ext (by simp [partnerRank, hv])
  · have hs : u ≤ (partnerRank u v hd).castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, partnerRank, ite_eq_right hv]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hs]
    apply Fin.ext
    simp only [Fin.val_succ, partnerRank, ite_eq_right hv]
    omega

/-- An exterior read at the skipped partner rank gives the word for precisely
the wire shared by both endpoints of that physical link. -/
theorem exteriorRows_word (w : ℕ) (u v : Fin (R + 1)) (hd : u ≠ v) (j : Fin r)
    (b : Fin link) (links : Wire R r link Edge → Bool) :
    TeamTapeInputEmit.headerWord w ((exteriorRows u j links)[(partnerRank u v hd).val]?.getD []) b =
      TeamTapeInputEmit.word w (links (.inr (blockOf u v hd, j, b))).toNat := by
  have hr : (partnerRank u v hd).val < (exteriorRows u j links).length :=
    by rw [exteriorRows_count]; exact (partnerRank u v hd).isLt
  rw [List.getElem?_eq_getElem hr]
  simp only [exteriorRows, Option.getD_some, List.getElem_ofFn, Fin.eta, TeamTapeInputEmit.headerWord]
  simp [b.isLt, succAbove_partnerRank u v hd]

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPinSlots.lean
section

/-! # The signed contraction's actual literal, exterior and pin memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA.Pins
open private exteriorBit pinBit from OAI.Computability.BorderVNP.TeamContractionNative

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Dimensions and scratch bases for the pin reader on one team of the signed contraction. -/
def Wiring.pinLayout (u : Fin (R+1)) (ibase hbase starbase : ℕ) : Layout :=
  ⟨u.val, R+1, r, G.program.length+t, link, d, ibase, hbase, starbase⟩

/-- Concrete data read by the processor-tape parser when its symbolic inputs are the
actual contraction slots. The routing stack follows these initialized RAM fields. -/
def Wiring.processorFields (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    ProcessorFields (G.pinLayout u ibase hbase starbase) where
  literal j := G.program ++ List.ofFn (G.literal u j)
  exterior j := exteriorRows u j (assignments ext (fun _ (_ : Edge) => false))
  pins j := List.ofFn (fun a : Fin (G.program.length+t) => pinBit pin u j a)
  literal_length _ := by simp [Wiring.pinLayout]
  exterior_count _ := exteriorRows_count ..
  link_length i := exteriorRows_width u i _
  pins_length _ := List.length_ofFn

/-- Actual bit occupying position `x` of the flattened secondary fields. Only
the first `d` positions of team zero carry a live index bit. -/
def liveBit (u : Fin (R+1)) (pin : Fin d → Bool) (x : ℕ) : Bool :=
  if u = 0 then if h : x < d then pin ⟨x,h⟩ else false else false

/-- Flattening the per-processor pin fields produces exactly the specified live
index and its clamped padding, in the contraction's processor order. -/
theorem Wiring.processorFields_pins (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    (G.processorFields u pin ext ibase hbase starbase).pinBits =
      List.ofFn fun x : Fin (r*(G.program.length+t)) => liveBit u pin x.val := by
  rw [List.ofFn_mul]
  simp only [ProcessorFields.pinBits, Wiring.processorFields, Wiring.pinLayout]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp only [pinBit, liveBit, finProdFinEquiv_apply_val, Nat.mul_comm (G.program.length+t),
    Nat.add_comm j.val]

/-- The complete signed input word splits into the actual parser initialization segment,
interior bits and canonical trailing zero padding. -/
theorem Wiring.word_processorFields (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Edge → Bool) (ibase hbase starbase : ℕ) :
    List.ofFn (G.word pin ext int u j) =
      (G.processorFields u pin ext ibase hbase starbase).row j ++
        List.ofFn (fun i => (G.interior j i).elim false int) ++
        List.replicate (n-(2*(G.program.length+t) + R*link + inner)) false := by
  calc
    _ = G.input pin ext int u j := G.read_bits pin ext (fun _ => int) u j
    _ = _ := ?_
  have he := flatten_exteriorRows u j (assignments ext (fun _ (_ : Edge) => false)) pin
  change (exteriorRows u j (assignments ext (fun _ (_ : Edge) => false))).flatten =
    List.ofFn (exteriorBit ext u j) at he
  simp only [Wiring.input, ProcessorFields.row, Wiring.processorFields, TeamTapeInput.inputData,
    List.append_assoc]
  rw [← he]
  rfl

/-- Reading the true secondary word returns its encoded contraction slot at each
position, both on team zero and on the teams with entirely clamped pin fields. -/
theorem Wiring.read_liveBit {w : ℕ} (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (x : ℕ) (hx : x < r*(G.program.length+t)) :
    m (RoutingISA.livePinAddress (R+1) (G.program.length+t) link x) =
      TeamTapeInputEmit.word w (liveBit u pin x).toNat := by
  calc
    _ = TeamTapeInputEmit.headerWord w (G.processorFields u pin ext ibase hbase starbase).pinBits x :=
      physical.pin x hx
    _ = _ := by rw [G.processorFields_pins]; simp [TeamTapeInputEmit.headerWord, hx]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionInputParser.lean
section

/-! # Parsing the signed processor words into the actual RAM initialization rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine Diagonal.Layout RoutingISA.Pins

variable {R r t d link inner n a : ℕ} {Edge : Type}

/-- Two self-delimiting compact binary public counts, for RAM input and interior routing. -/
def cutWidth (n : ℕ) : ℕ := 4 * Nat.clog 2 (n+1) + 2

/-- The fixed part of the literal tail contains the two real cut lengths. The rest of
the literal is free to hold site descriptions and other processor-specific advice. -/
def cutTail (n size inner : ℕ) (free : Fin a → Bool) : Fin (cutWidth n+a) → Bool :=
  let bits := TeamTapeInput.parameters (TeamTapeInput.digits n size) (TeamTapeInput.digits n inner)
    ++ List.ofFn free
  fun j => bits[j.val]'(by
    simpa [bits, cutWidth, TeamTapeInput.length_parameters] using j.isLt)

/-- Enumerating the pinned literal tail restores the exact length fields and free bits. -/
theorem ofFn_cutTail (n size inner : ℕ) (free : Fin a → Bool) :
    List.ofFn (cutTail n size inner free) =
      TeamTapeInput.parameters (TeamTapeInput.digits n size) (TeamTapeInput.digits n inner)
        ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_append, TeamTapeInput.length_parameters, List.length_ofFn]; rfl
  · intros; simp [cutTail]

/-- A signed-contraction layout with the real public program and compact input
lengths installed in every processor literal. -/
def tapeWiring (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n : ℕ)
    (fit : 2*((programPrefix p).length+(cutWidth n+a))+R*link+inner ≤ n) :
    Wiring R r (cutWidth n+a) d link inner n Edge where
  program := programPrefix p
  literal u j := cutTail n (2*((programPrefix p).length+(cutWidth n+a))+R*link) inner (free u j)
  interior := interior
  fits := fit

/-- On every assignment of the actual contraction wires, the finite tape parser extracts
precisely the processor row and interior bit stream, including the full program prefix
in the RAM data, within its linear clock. -/
theorem tapeWiring_parse (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n : ℕ)
    (fit : 2*((programPrefix p).length+(cutWidth n+a))+R*link+inner ≤ n)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (ibase hbase starbase : ℕ) :
    let G := tapeWiring p free interior d link n fit
    let fields := G.processorFields u pin ext ibase hbase starbase
    let route := List.ofFn (fun i => (interior j i).elim false int)
    let pad := List.replicate (n-(2*((programPrefix p).length+(cutWidth n+a))+R*link+inner)) false
    ∃ k ≤ 46*n+19, TeamTapeInput.program.Runs k
      (TeamTapeInput.initial (List.ofFn (G.word pin ext int u j)))
      (TeamTapeInput.loaded (programPrefix p)
        (List.ofFn (free u j) ++ (fields.exterior j).flatten ++ fields.pins j ++ route ++ pad)
        (fields.row j) route) := by
  intro G fields route pad
  let width := (programPrefix p).length+(cutWidth n+a)
  have he : (fields.exterior j).flatten.length = R*link := by
    simpa only [fields,G,Wiring.pinLayout,tapeWiring,Nat.add_sub_cancel] using fields.exterior_length j
  have hp : (fields.pins j).length = width := fields.pins_length j
  have hr : route.length = inner := List.length_ofFn
  have hs : width+(fields.exterior j).flatten.length+(fields.pins j).length+route.length ≤ n := by
    rw [he,hp,hr]
    dsimp [width] at *
    omega
  have hc : (programPrefix p).length+4*Nat.clog 2 (n+1)+2+(List.ofFn (free u j)).length = width := by
    simp [width,cutWidth,Nat.add_assoc]
  obtain ⟨_,_,k,hk,run⟩ := TeamTapeInput.run_layout p n width (List.ofFn (free u j)) (fields.pins j)
    route (fields.exterior j) hc hs
  have hdata : fields.row j = TeamTapeInput.inputData
      (programPrefix p ++ TeamTapeInput.parameters (TeamTapeInput.digits n (2*width+R*link))
          (TeamTapeInput.digits n inner) ++ List.ofFn (free u j)) (fields.exterior j) (fields.pins j) := by
    unfold ProcessorFields.row
    change TeamTapeInput.inputData (programPrefix p ++ List.ofFn (cutTail _ _ _ _)) _ _ = _
    rw [ofFn_cutTail, List.append_assoc]
  have hraw := G.word_processorFields u j pin ext int ibase hbase starbase
  change List.ofFn (G.word pin ext int u j) = fields.row j ++ route ++ pad at hraw
  rw [he,hp,hr,show width+R*link+width = 2*width+R*link by omega, ← hdata] at run
  exact ⟨k,hk,hraw ▸ run⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionInputRecords.lean
section

/-! # Physical initialization records emitted from the actual signed contraction tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine BurstRAM RAMSerialization RAMTape TeamTapeInput
open private emitPort_inj from OAI.Computability.BorderVNP.FiniteProductReplay

variable {R r a inner : ℕ} {Edge : Type}

/-- Parsing and then emitting at the assigned global starting address gives
the true time-zero read/write halves of this processor's complete row, while
leaving its interior links available for the sorting network. -/
theorem tapeWiring_emit {w H start : ℕ} (hw : 2 ≤ w) (p : UniversalMachine.Program)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (interior : Fin r → Fin inner → Option Edge)
    (d link n : ℕ) (fit : 2*((programPrefix p).length+(cutWidth n+a))+R*link+inner ≤ n)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (ibase hbase starbase : ℕ) (s : Stacks TeamTapeInputEmit.Port)
    (rs : List (WordRecord w)) (ready : TeamTapeInputEmit.Ready hw H start [] rs s) :
    let G := tapeWiring p free interior d link n fit
    let fields := G.processorFields u pin ext ibase hbase starbase
    let data := fields.row j
    let route := List.ofFn (fun i => (interior j i).elim false int)
    2*(start+data.length) ≤ 2^w → rs.length+2*data.length ≤ 4*H →
      ∃ k out, k ≤ 46*n+19+TeamTapeInputEmit.budget w data.length ∧
        parserAndEmitter.Runs k (Sum.elim (initial (List.ofFn (G.word pin ext int u j))) s) out ∧
        TeamTapeInputEmit.Ready hw H (start+data.length) []
          (rs ++ TeamTapeInputEmit.records w start data) (out ∘ emitPort) ∧
        out (.inl (.cut .incident)) = route := by
  intro G fields data route room cap
  obtain ⟨k,hk,read⟩ := tapeWiring_parse p free interior d link n fit u j pin ext int ibase hbase starbase
  let pad := List.replicate (n-(2*((programPrefix p).length+(cutWidth n+a))+R*link+inner)) false
  let post := loaded (programPrefix p)
    (List.ofFn (free u j) ++ (fields.exterior j).flatten ++ fields.pins j ++ route ++ pad) data route
  let mid : Stacks InitPort := Sum.elim post s
  have parse : (program.onPorts Sum.inl).Runs k
      (Sum.elim (initial (List.ofFn (G.word pin ext int u j))) s) mid := by
    apply program.runs_onPorts_framed Sum.inl_injective read
    · exact fun _ => rfl
    · exact fun _ => rfl
    · rintro (i | i) hi
      · exact (hi i rfl).elim
      · rfl
  have stage : TeamTapeInputEmit.Ready hw H start data rs (mid ∘ emitPort) :=
    ⟨rfl,ready.cursor,ready.buffer,ready.fields⟩
  obtain ⟨ticks, next, cost, emit, after⟩ := TeamTapeInputEmit.runs stage room cap
  let out := installStacks emitPort mid next
  have embed := TeamTapeInputEmit.program.runs_onPorts emitPort_inj mid emit
  have source : installStacks emitPort mid (mid ∘ emitPort) = mid :=
    installStacks_eq emitPort_inj mid _ (fun _ => rfl)
  rw [source] at embed
  have same : out ∘ emitPort = next := funext (installStacks_at emitPort_inj mid next)
  exact ⟨_,out,Nat.add_le_add hk cost,parse.followedBy embed,same ▸ after,
    installStacks_outside mid next (fun k => by cases k <;> simp [emitPort])⟩

/-- Public row starts coincide with the processor-stride addresses used in the RAM. -/
theorem processor_rowStart {L : RoutingISA.Pins.Layout} (F : RoutingISA.Pins.ProcessorFields L)
    (i : Fin L.processors) : TeamTapeInputEmit.rowStart F.row i = i.val * L.stride := by
  let rows := (List.ofFn F.row).take i.val
  have widths : rows.map List.length = rows.map (fun _ => L.stride) := by
    apply List.map_congr_left
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hrow)
    exact F.row_length j
  change rows.flatten.length = _
  rw [List.length_flatten, widths, List.map_const']
  simp [rows]

/-- All per-processor records emitted at their assigned row starts give exactly the
chronological initialization of the same header used by the native live-pin proofs. -/
theorem Wiring.records_processorFields {R r t d link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase w : ℕ) :
    let F := G.processorFields u pin ext ibase hbase starbase
    2*F.header.length ≤ 2^w →
      ((List.ofFn fun i : Fin r => TeamTapeInputEmit.records w (i.val * (G.pinLayout u ibase hbase starbase).stride) (F.row i)).flatten).map
        WordRecord.record = (TeamRecords.transcript (fun _ => 0)
          (TeamRecords.initialization F.header.length (TeamTapeInputEmit.headerWord w F.header))).flatMap
            TeamRecords.pair := by
  intro F room
  have result := TeamTapeInputEmit.rows_decode F.row room
  simp only [processor_rowStart] at result
  exact result

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionInputEntry.lean
section

/-! # Pinned processor startup from the signed contraction word and empty workspace -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine BurstRAM RAMSerialization RAMTape TeamTapeInput

/-- Bit count of the tagged row address and bucket capacity. -/
def setupWidth (w n : ℕ) : ℕ := (2*w+1) + (2*Nat.clog 2 (n+1)+1)

/-- Each processor's setup fields have equal length regardless of their encoded values. -/
theorem length_setupBits (w n start H : ℕ) : (Entry.setupBits w n start H).length = setupWidth w n := by
  simp [Entry.setupBits, TeamTapeInput.digits, Evaluator.InputBank.length_fieldBits, setupWidth]

/-- Public record cursor and buffer parameters followed by the remaining arbitrary bits. -/
def entryTail {a : ℕ} (w n start H : ℕ) (free : Fin a → Bool) : Fin (setupWidth w n+a) → Bool :=
  let bits := Entry.setupBits w n start H ++ List.ofFn free
  fun j => bits[j.val]'(by simp [bits, length_setupBits])

/-- Enumerating a site's startup tail gives the precise public parameters and advice bytes. -/
theorem ofFn_entryTail {a : ℕ} (w n start H : ℕ) (free : Fin a → Bool) :
    List.ofFn (entryTail w n start H free) = Entry.setupBits w n start H ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_append,length_setupBits,List.length_ofFn]
  · intros; simp [entryTail]

/-- Literal width including the program, both input cuts, record parameters and free bits. -/
def entryLiteral (p : UniversalMachine.Program) (w n a : ℕ) : ℕ :=
  (programPrefix p).length + (cutWidth n+(setupWidth w n+a))

/-- The actual distance between starts of adjacent RAM initialization rows. -/
def entryStride (p : UniversalMachine.Program) (w n a R link : ℕ) : ℕ :=
  2*entryLiteral p w n a + R*link

variable {R r a inner : ℕ} {Edge : Type}

/-- Wiring from which the real signed processor reads all four initialization parameters,
including its globally addressed row start. -/
def entryWiring (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n w H : ℕ)
    (fit : entryStride p w n a R link + inner ≤ n) :
    Wiring R r (cutWidth n + (setupWidth w n + a)) d link inner n Edge :=
  tapeWiring p (fun u j => entryTail w n (j.val*entryStride p w n a R link) H (free u j))
    interior d link n fit

/-- With every workspace stack empty, the real fixed entry table turns the site's
signed input word into its globally addressed record buffer and retains its actual
interior link bits and remaining literal advice. -/
theorem entryWiring_start_full (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n w H : ℕ) (hw : 2 ≤ w) (hH : H ≤ n)
    (fit : entryStride p w n a R link + inner ≤ n) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (ibase hbase starbase : ℕ) :
    let G := entryWiring p free interior d link n w H fit
    let fields := G.processorFields u pin ext ibase hbase starbase
    let data := fields.row j
    let route := List.ofFn (fun i => (interior j i).elim false int)
    let start := j.val * entryStride p w n a R link
    let pad := List.replicate (n-(entryStride p w n a R link+inner)) false
    2*(start+data.length) ≤ 2^w → 2*data.length ≤ 4*H →
      ∃ k out, k ≤ 46*n+19 + (3*w + 9*Nat.clog 2 (n+1) + 7*H+4) +
          (10*w+20*H+13 + TeamTapeInputEmit.budget w data.length) ∧
        Entry.program.Runs k (Sum.elim (initial (List.ofFn (G.word pin ext int u j))) (fun _ => [])) out ∧
        TeamTapeInputEmit.Ready hw H (start+data.length) [] (TeamTapeInputEmit.records w start data)
          (out ∘ Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧ out (.inl (.cut .incident)) = route ∧
        out (.inr .start) = BurstRAM.wordBits (TeamTapeInputEmit.word w start) ∧
        out (.inl (.peek .input)) = List.ofFn (free u j) ++ (fields.exterior j).flatten ++ fields.pins j ++ route ++ pad ∧
        out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
        out (.inr .bucket) = List.replicate H true := by
  intro G fields data route start pad room cap
  let width := entryLiteral p w n a
  have he : (fields.exterior j).flatten.length = R*link := by
    simpa only [fields,G,entryWiring,Wiring.pinLayout,tapeWiring,Nat.add_sub_cancel] using fields.exterior_length j
  have hp : (fields.pins j).length = width := fields.pins_length j
  have hr : route.length = inner := List.length_ofFn
  have hs : width+(fields.exterior j).flatten.length+(fields.pins j).length+route.length ≤ n := by
    rw [he,hp,hr]
    change 2*width+R*link+inner ≤ n at fit
    omega
  have hc : (programPrefix p).length+4*Nat.clog 2 (n+1)+2+(Entry.setupBits w n start H ++ List.ofFn (free u j)).length = width := by
    simp [width,entryLiteral,cutWidth,length_setupBits,Nat.add_assoc]
  have run := Entry.runs hw p n width start H (List.ofFn (free u j)) (fields.pins j) route (fields.exterior j) hH hc hs
  have hdata : data = TeamTapeInput.inputData
      (programPrefix p ++ parameters (digits n (2*width+R*link)) (digits n inner) ++
        (Entry.setupBits w n start H ++ List.ofFn (free u j))) (fields.exterior j) (fields.pins j) := by
    change TeamTapeInput.inputData (programPrefix p ++ List.ofFn (cutTail _ _ _ _)) _ _ = _
    rw [ofFn_cutTail, ofFn_entryTail, List.append_assoc]
    rfl
  dsimp only at run
  rw [he,hp,hr,show width+R*link+width = 2*width+R*link by omega,←hdata] at run
  obtain ⟨k,out,hk,read,ready,hroute,hstart,hpeek,hbits,hhigh,hscratch,hbucket⟩ := run room cap
  have raw := G.word_processorFields u j pin ext int ibase hbase starbase
  change List.ofFn (G.word pin ext int u j) = data ++ route ++ pad at raw
  exact ⟨k,out,hk,raw ▸ read,ready,hroute,hstart,hpeek,hbits,hhigh,hscratch,hbucket⟩

/-- The record buffer and two remaining input streams after physical startup. -/
theorem entryWiring_start (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n w H : ℕ) (hw : 2 ≤ w) (hH : H ≤ n)
    (fit : entryStride p w n a R link + inner ≤ n) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (ibase hbase starbase : ℕ) :
    let G := entryWiring p free interior d link n w H fit
    let fields := G.processorFields u pin ext ibase hbase starbase
    let data := fields.row j
    let route := List.ofFn (fun i => (interior j i).elim false int)
    let start := j.val * entryStride p w n a R link
    let pad := List.replicate (n-(entryStride p w n a R link+inner)) false
    2*(start+data.length) ≤ 2^w → 2*data.length ≤ 4*H →
      ∃ k out, k ≤ 46*n+19 + (3*w + 9*Nat.clog 2 (n+1) + 7*H+4) +
          (10*w+20*H+13 + TeamTapeInputEmit.budget w data.length) ∧
        Entry.program.Runs k (Sum.elim (initial (List.ofFn (G.word pin ext int u j))) (fun _ => [])) out ∧
        TeamTapeInputEmit.Ready hw H (start+data.length) [] (TeamTapeInputEmit.records w start data)
          (out ∘ Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧ out (.inl (.cut .incident)) = route ∧
        out (.inl (.peek .input)) = List.ofFn (free u j) ++ (fields.exterior j).flatten ++ fields.pins j ++ route ++ pad := by
  intro G fields data route start pad room cap
  obtain ⟨k,out,hk,read,ready,hroute,_,hpeek,_⟩ :=
    entryWiring_start_full p free interior d link n w H hw hH fit u j pin ext int
      ibase hbase starbase room cap
  exact ⟨k,out,hk,read,ready,hroute,hpeek⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewPortIndex.lean
section

/-! # The two physical ends of each exterior field

At each processor the partner fields skip the local team. Sorting the two team
names gives the unordered cable, and the comparison retains which end was read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

variable {R : ℕ}

/-- The low team occupies the false end and the high team occupies the true end. -/
def fieldTeam (b : Routing.Block (R+1)) : Bool → Fin (R+1)
  | false => b.val.1
  | true => b.val.2

/-- Each end is distinct from its partner. -/
theorem fieldTeam_ne (b : Routing.Block (R+1)) (s : Bool) :
    fieldTeam b s ≠ fieldTeam b (!s) := by
  cases s
  · exact b.property.ne
  · exact b.property.ne.symm

/-- The partner's local field rank, skipping the current team. -/
def fieldRank (b : Routing.Block (R+1)) (s : Bool) : Fin R :=
  Layout.partnerRank (fieldTeam b s) (fieldTeam b (!s)) (fieldTeam_ne b s)

/-- Decoding the rank reads the opposite end of the same physical field. -/
theorem succAbove_fieldRank (b : Routing.Block (R+1)) (s : Bool) :
    (fieldTeam b s).succAbove (fieldRank b s) = fieldTeam b (!s) :=
  Layout.succAbove_partnerRank ..

/-- Sorting the teams named by a field end recovers the original unordered block. -/
theorem blockOf_fieldTeam (b : Routing.Block (R+1)) (s : Bool) :
    Layout.blockOf (fieldTeam b s) (fieldTeam b (!s)) (fieldTeam_ne b s) = b := by
  cases s <;> apply Subtype.ext <;> simp [Layout.blockOf,fieldTeam,b.property,not_lt_of_gt b.property]

/-- Ordered cable ends are exactly the fields in the team-local partner order. -/
def endpointEquiv (R : ℕ) : Bool × Routing.Block (R+1) ≃ Fin (R+1) × Fin R where
  toFun x := (fieldTeam x.2 x.1, fieldRank x.2 x.1)
  invFun x :=
    let u := x.1
    let v := u.succAbove x.2
    (decide (v < u), Layout.blockOf u v (u.ne_succAbove x.2))
  left_inv := by
    rintro ⟨s,b⟩
    dsimp only
    simp only [succAbove_fieldRank]
    apply Prod.ext
    · cases s <;> simp [fieldTeam,b.property,not_lt_of_gt b.property]
    · exact blockOf_fieldTeam b s
  right_inv := by
    rintro ⟨u,k⟩
    let v := u.succAbove k
    have hne : u ≠ v := u.ne_succAbove k
    have hr : Layout.partnerRank u v hne = k := by
      apply Fin.succAbove_right_injective
      exact Layout.succAbove_partnerRank ..
    change (fieldTeam (Layout.blockOf u v hne) (decide (v < u)),
      fieldRank (Layout.blockOf u v hne) (decide (v < u))) = (u,k)
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [Layout.blockOf,h,not_lt_of_gt h,fieldTeam,fieldRank] using hr
    · simpa [Layout.blockOf,h,not_lt_of_gt h,fieldTeam,fieldRank] using hr

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionExteriorWire.lean
section

/-! # Physical link reads of the wired signed contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- A surviving processor input in the true RAM image reads exactly the common
summation variable at the queried partner and flat link position. -/
theorem Wiring.read_exterior (u v : Fin (R + 1)) (hd : u ≠ v) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (pos : Fin (r * link)) :
    m (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      TeamTapeInputEmit.word w (ext (blockOf u v hd, pos.divNat, pos.modNat)).toNat := by
  have hn : v.val ≠ u.val := fun h => hd (Fin.ext h.symm)
  exact (physical.exterior v.val pos.val u.isLt v.isLt hn pos.isLt).trans
    (exteriorRows_word w u v hd pos.divNat pos.modNat (assignments ext (fun _ (_ : Edge) => false)))

/-- At every positive machine word width the bit read by the routing ISA is its
ordinary Boolean value, with no modular truncation. -/
theorem Wiring.read_exterior_val (hw : 0 < w) (u v : Fin (R + 1)) (hd : u ≠ v)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (m : Memory w) (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (pos : Fin (r * link)) :
    readings m (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      (ext (blockOf u v hd, pos.divNat, pos.modNat)).toNat := by
  rw [readings, G.read_exterior u v hd pin ext ibase hbase starbase m physical pos]
  change _ % 2 ^ w = _
  apply Nat.mod_eq_of_lt
  have htwo : 1 < 2 ^ w := Nat.one_lt_pow hw.ne' (by decide)
  cases ext (blockOf u v hd, pos.divNat, pos.modNat) with
  | false => exact Nat.two_pow_pos w
  | true => exact htwo

/-- Opposite team memories at the two ends of the same physical link contain
equal words, even with different scratch bases and subsequent scratch states. -/
theorem Wiring.read_exterior_swap (u v : Fin (R + 1)) (hd : u ≠ v) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (iu hu su iv hv sv : ℕ) (mu mv : Memory w)
    (pu : (G.processorFields u pin ext iu hu su).ContainsInput mu)
    (pv : (G.processorFields v pin ext iv hv sv).ContainsInput mv)
    (pos : Fin (r * link)) :
    mu (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      mv (physicalBitAddress v.val (R + 1) (G.program.length + t) link u.val pos.val) := by
  rw [G.read_exterior u v hd pin ext iu hu su mu pu pos,
    G.read_exterior v u hd.symm pin ext iv hv sv mv pv pos, blockOf_swap u v hd]

end TeamContraction

end BorderVNP
end Computability
end OAI

end
