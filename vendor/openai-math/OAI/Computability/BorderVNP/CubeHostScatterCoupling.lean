-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.RoutingISALoops
import OAI.Computability.BorderVNP.TransmissionImageReturns
import OAI.Computability.BorderVNP.CubeSharedRowsEmission
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.CubeFirstMinimum
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.CubeISAOwnedDigits
import OAI.Computability.BorderVNP.TransmissionTableChoices

-- OAI/Computability/BorderVNP/TransmissionLastWrite.lean
section

/-! # Final consumer words after all transmission rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The bank at a bit offset of the selected row, with its cursor in register 16. -/
def Range.bitBank (r : Range w) (team : Word w) (j : ℕ) : Bank w :=
  Function.update (r.bank team) 16 (Fin.ofNat _ j)

/-- Memory just before the bit handler reads its source, after all preceding rows
and the already processed slots of the current row. -/
def bitMemory (rows : ℕ → Range w) (team : Word w) (pub : Arg → Word w) (m : Memory w)
    (bits : ℕ → ℕ → Bool) (i : ℕ) (mode : Role) (j : ℕ) : Memory w :=
  rangeMemory mode pub ((rows i).bank team) (tableMemory rows team pub m bits i) (bits i) j

/-- A bit is the last physical writer of one consumer address in a table prefix. -/
structure LastWrite (rows : ℕ → Range w) (team : Word w) (count i : ℕ)
    (mode : Role) (j a : ℕ) : Prop where
  /-- The nominated writer belongs to the executed prefix. -/
  row_lt : i < count
  /-- The nominated offset is processed by its row. -/
  slot_lt : j < (rows i).width.val
  /-- The nominated role is the one selected on the executing team. -/
  selected : (rows i).selected team = some (some mode)
  /-- The nominated handler writes this address. -/
  hit : mode.writes ((rows i).bitBank team j) a
  /-- Later offsets of this row leave the address alone. -/
  laterBits : ∀ k, j < k → k < (rows i).width.val → ¬mode.writes ((rows i).bitBank team k) a
  /-- No selected role in any remaining row writes the address. -/
  laterRows : ∀ later, i < later → later < count → ∀ nextMode,
    (rows later).selected team = some (some nextMode) → ∀ k < (rows later).width.val,
      ¬nextMode.writes ((rows later).bitBank team k) a

private theorem row_preserves (r : Range w) (team : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → Bool) (a : ℕ)
    (apart : ∀ mode, r.selected team = some (some mode) → ∀ j < r.width.val,
      ¬mode.writes (r.bitBank team j) a) : r.apply team pub m bits a = m a := by
  unfold Range.apply
  cases sel : r.selected team with
  | none => rfl
  | some role =>
    cases role with
    | none => rfl
    | some mode =>
      have keep (k : ℕ) (hk : k ≤ r.width.val) : rangeMemory mode pub (r.bank team) m bits k a = m a := by
        induction k with
        | zero => rfl
        | succ k ih =>
          have miss := apart mode sel k hk
          unfold Range.bitBank at miss
          rw [rangeMemory,Role.output_at,ite_eq_right miss]
          exact ih (Nat.le_of_succ_le hk)
      exact keep r.width.val le_rfl

/-- The final consumer word equals the payload read by its last writer from the
true intermediate memory of that physical row and bit. -/
theorem LastWrite.readback {rows : ℕ → Range w} {team : Word w} {count i : ℕ}
    {mode : Role} {j a : ℕ} (h : LastWrite rows team count i mode j a) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) :
    tableMemory rows team pub m bits count a =
      mode.payload pub ((rows i).bitBank team j) (bitMemory rows team pub m bits i mode j) (bits i j) := by
  have after (t : ℕ) (ht : i < t) (endAt : t ≤ count) :
      tableMemory rows team pub m bits t a =
        mode.payload pub ((rows i).bitBank team j) (bitMemory rows team pub m bits i mode j) (bits i j) := by
    induction t with
    | zero => omega
    | succ k ih =>
      rw [tableMemory]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with earlier | rfl
      · rw [row_preserves (rows k) team pub _ (bits k) a (h.laterRows k earlier endAt)]
        exact ih earlier (Nat.le_of_succ_le endAt)
      · exact (rows i).readback team pub _ _ h.selected h.slot_lt h.hit h.laterBits
  exact after count h.row_lt le_rfl

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionHistoryReadback.lean
section

/-! # The values seen by the cells after transmission

The scheduler correspondence associates each returning history with its unique
permitted local word. A remote delivery compares the source in the sender's prefix
memory with the physically routed link word. A remote shared interval has two
receiving endpoints. A co-located interval makes one guess for both writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- The inputs, native return and corresponding finite local choice word on one team.
The readback rules for two teams can thus use distinct memories and actual registers. -/
structure TeamHistory (w : ℕ) where
  /-- The directory popped by this team. -/
  rows : ℕ → Range w
  /-- Native public arguments. -/
  pub : Arg → Word w
  /-- Private routines of the surrounding processor. -/
  macros : TeamOpcode.Macros w 8
  /-- Memory at the start of transmission. -/
  initial : Memory w
  /-- Initial native registers. -/
  start : Bank w
  /-- The concrete returning trace, register bank and final memory. -/
  history : TableReturn pub macros start initial
  /-- The locally guessed word recovered from the return. -/
  word : SenderWords rows pub initial
  /-- The word is the return's actual chronological stream of guesses. -/
  stream : history.val.1.flatMap TeamRAM.Event.choices = List.ofFn word.val
  /-- The final memory is the checked directory fold. -/
  output : history.val.2.2 = tableMemory rows (directoryFrame pub initial 0) pub initial
    (decodeChoices rows (directoryFrame pub initial 0) (List.ofFn word.val)) (directoryFrame pub initial 13).val

namespace TeamHistory

variable {w : ℕ}

/-- Associate any native return with its word, using the checked scheduled equivalence
and its effect equations. In particular the equivalence may be the one supplied by
`image_sender_equiv` on the actual scheduler output. -/
def ofEquiv (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (E : SenderWords rows pub m ≃ TableReturn pub macros s m)
    (effects : ∀ b, (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
      (E b).val.2.2 = tableMemory rows (directoryFrame pub m 0) pub m
        (decodeChoices rows (directoryFrame pub m 0) (List.ofFn b.val)) (directoryFrame pub m 13).val)
    (z : TableReturn pub macros s m) : TeamHistory w where
  rows := rows
  pub := pub
  macros := macros
  initial := m
  start := s
  history := z
  word := E.symm z
  stream := by simpa using (effects (E.symm z)).1
  output := by simpa using (effects (E.symm z)).2

/-- The executing team as loaded from the physical frame. -/
abbrev team (h : TeamHistory w) := directoryFrame h.pub h.initial 0

/-- Number of rows the native loop actually scans. -/
abbrev count (h : TeamHistory w) := (directoryFrame h.pub h.initial 13).val

/-- Row and slot-indexed bits of the finite locally shared assignment. -/
abbrev bits (h : TeamHistory w) := decodeChoices h.rows h.team (List.ofFn h.word.val)

/-- Physical memory on entry to the indicated range. -/
abbrev before (h : TeamHistory w) (i : ℕ) := tableMemory h.rows h.team h.pub h.initial h.bits i

/-- The endpoint word at an actual bit-handling load, using the prefix memory after
all earlier rows and all earlier offsets of the current range. -/
def linkWord (h : TeamHistory w) (i : ℕ) (mode : Role) (peer : Reg) (j : ℕ) : Word w :=
  let mem := bitMemory h.rows h.team h.pub h.initial h.bits i mode j
  mem (endpointNat peer h.pub ((h.rows i).bitBank h.team j) mem)

/-- Read a consumer input in the actual final memory at its last addressed write. -/
theorem readback (h : TeamHistory w) {i mode j a}
    (write : LastWrite h.rows h.team h.count i mode j a) :
    h.history.val.2.2 a = mode.payload h.pub ((h.rows i).bitBank h.team j)
      (bitMemory h.rows h.team h.pub h.initial h.bits i mode j) (h.bits i j) := by
  rw [h.output]
  exact write.readback h.pub h.initial h.bits

/-- Local data delivery copies its live source directly to the final consumer slot. -/
theorem local_data (h : TeamHistory w) {i j a}
    (write : LastWrite h.rows h.team h.count i .dataHere j a) :
    let mem := bitMemory h.rows h.team h.pub h.initial h.bits i .dataHere j
    h.history.val.2.2 a = mem ((h.rows i).source + Fin.ofNat _ j).val :=
  h.readback write

/-- Both consumers of a co-located shared wire receive the one guessed bit at its
offset. The two destination addresses may coincide. -/
theorem local_shared (h : TeamHistory w) {i j a b}
    (left : LastWrite h.rows h.team h.count i .sharedHere j a)
    (right : LastWrite h.rows h.team h.count i .sharedHere j b) :
    h.history.val.2.2 a = (if h.bits i j then 1 else 0) ∧
      h.history.val.2.2 b = (if h.bits i j then 1 else 0) :=
  ⟨h.readback left, h.readback right⟩

/-- For a remote data row, the physical comparison on the sender forces equality
with its prescribed source. Equality of the two relay endpoints transfers the value
to the receiving cell's actual final slot. -/
theorem remote_data (sender receiver : TeamHistory w) {i j dst}
    (senderRow : i < sender.count) (senderBit : j < (sender.rows i).width.val)
    (sending : (sender.rows i).selected sender.team = some (some .sendData))
    (received : LastWrite receiver.rows receiver.team receiver.count i .receiveB j dst)
    (wire : sender.before i ((sender.rows i).senderAddress sender.pub (sender.before i) j) =
      receiver.linkWord i .receiveB 9 j) :
    receiver.history.val.2.2 dst = sender.before i ((sender.rows i).source.val+j) := by
  have check := sender.word.property i senderRow sending j senderBit
  calc
    _ = receiver.linkWord i .receiveB 9 j := receiver.readback received
    _ = _ := wire.symm.trans check.symm

/-- The two remote receiving cells of a shared wire read equal final inputs
when their true physical link words agree. -/
theorem remote_shared (left right : TeamHistory w) {i j a b}
    (toA : LastWrite left.rows left.team left.count i .receiveA j a)
    (toB : LastWrite right.rows right.team right.count i .receiveB j b)
    (wire : left.linkWord i .receiveA 10 j = right.linkWord i .receiveB 9 j) :
    left.history.val.2.2 a = right.history.val.2.2 b :=
  (left.readback toA).trans (wire.trans (right.readback toB).symm)

end TeamHistory
end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionLastWriteLayout.lean
section

/-! # Last writers from disjoint allocated destination intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
open private dest_ne_cursor from OAI.Computability.BorderVNP.RoutingISALoops

variable {w : ℕ}

private theorem writes_iff_mem (mode : Role) (s : Bank w) (a : ℕ) :
    mode.writes s a ↔ ∃ d ∈ mode.destinations, a = (s d + s 16).val := by
  cases mode <;> simp [Role.writes,Role.destinations,or_and_right,exists_or]

/-- For a fitted slot, the actual write set is the list of selected destination bases
translated by the ordinary natural offset. -/
theorem Role.writes_bitBank_iff (mode : Role) (r : Range w) (team : Word w) {k a : ℕ}
    (hk : k < r.width.val)
    (fit : ∀ d ∈ mode.destinations, (r.bank team d).val + r.width.val ≤ 2^w) :
    mode.writes (r.bitBank team k) a ↔ ∃ d ∈ mode.destinations, a = (r.bank team d).val + k := by
  rw [writes_iff_mem]
  have addr (d : Reg) (hd : d ∈ mode.destinations) :
      (r.bitBank team k d + r.bitBank team k 16).val = (r.bank team d).val + k := by
    have room := fit d hd
    simp only [Range.bitBank,Function.update_of_ne (dest_ne_cursor hd),Function.update_self,
      Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt (hk.trans r.width.isLt),Nat.mod_eq_of_lt (by omega :
        (r.bank team d).val + k < 2^w)]
  exact ⟨fun ⟨d,hd,h⟩ => ⟨d,hd,h.trans (addr d hd)⟩,
    fun ⟨d,hd,h⟩ => ⟨d,hd,h.trans (addr d hd).symm⟩⟩

/-- An allocated read-only cell is absent from every selected in-range bit handler's
physical write set. -/
theorem Range.protectsCell.not_writes {r : Range w} {team : Word w} {a k : ℕ}
    (protect : r.protectsCell team a) {mode : Role} (sel : r.selected team = some (some mode))
    (hk : k < r.width.val) : ¬mode.writes (r.bitBank team k) a := by
  rw [mode.writes_bitBank_iff r team hk (fun d hd => (protect mode sel d hd).1)]
  rintro ⟨d,hd,h⟩
  have := (protect mode sel d hd).2
  omega

/-- Natural interval layout certifies the last writer of a consumer slot. A co-located
wire may use exactly the same base for its two destinations. Every other destination in
the row must be disjoint from the nominated span, and subsequent rows must protect the slot. -/
theorem LastWrite.of_intervals {rows : ℕ → Range w} {team : Word w} {count i : ℕ}
    {mode : Role} {j a : ℕ} (row_lt : i < count) (slot_lt : j < (rows i).width.val)
    (sel : (rows i).selected team = some (some mode)) (d : Reg) (hd : d ∈ mode.destinations)
    (address : a = ((rows i).bank team d).val + j)
    (fit : ∀ e ∈ mode.destinations, ((rows i).bank team e).val + (rows i).width.val ≤ 2^w)
    (apart : ∀ e ∈ mode.destinations,
      ((rows i).bank team e).val = ((rows i).bank team d).val ∨
      ((rows i).bank team e).val + (rows i).width.val ≤ ((rows i).bank team d).val ∨
      ((rows i).bank team d).val + (rows i).width.val ≤ ((rows i).bank team e).val)
    (later : ∀ n, i < n → n < count → (rows n).protectsCell team a) :
    LastWrite rows team count i mode j a := by
  refine ⟨row_lt,slot_lt,sel,(mode.writes_bitBank_iff (rows i) team slot_lt fit).mpr ⟨d,hd,address⟩,?_,?_⟩
  · intro k hjk hk
    rw [mode.writes_bitBank_iff (rows i) team hk fit]
    rintro ⟨e,he,ha⟩
    have := apart e he
    omega
  · intro n hin hn next hnext k hk
    exact (later n hin hn).not_writes hnext hk

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSharedLastWrite.lean
section

/-! # Last writes to the two ordered banks of each shared symbol pair -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA RoutingISA.Transmission VPVNP.BurstRAM
open private square_key from OAI.Computability.BorderVNP.CubeSharedRowsEmission
open private addFieldVal cursorVal from OAI.Computability.BorderVNP.TransmissionImageReturns

variable {w : ℕ}

/-- The physical ranges carry the shared writer's ordered endpoint banks, with each
declared shared width bounded by their common stride. -/
structure Layout.LastWriteFields (l : Layout) (rows : ℕ → Range w) : Prop where
  /-- First endpoint of the original pair. -/
  first : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).dstA.val = l.view s t
  /-- Second endpoint in the reverse bank. -/
  second : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).dstB.val = l.view t s
  /-- The stride covers the complete shared payload, including selectors. -/
  width : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).width.val ≤ l.stride

/-- All shared descriptor columns survive the scheduler. This applies directly to
the emitted record words after the count update and also to the image before it. -/
theorem Layout.shared_range_fields (l : Layout) {tab : TableLayout} {row : ℕ → TableRow}
    {src before : ℕ → ℕ} {m : Memory w} (image : tab.Image row before (readings m))
    (al : tab.Allocated w) (recordBase : tab.records = l.records)
    (count : tab.count = l.dataCount + l.groups.choose 2)
    (records : ∀ t < l.groups, ∀ s < t, ∀ j : Fin 7,
      before (l.address (l.rowIndex s t)+j.val) = l.row src s t j)
    {s t : ℕ} (hs : s < t) (ht : t < l.groups) :
    let r := tableRange tab m (l.rowIndex s t)
    r.kind.val = 0 ∧ r.teamA.val = src (l.owners+s) ∧ r.teamB.val = src (l.owners+t) ∧
      r.width.val = l.selectors+l.crossWidth src s t ∧ r.source.val = 0 ∧
      r.dstA.val = l.view s t ∧ r.dstB.val = l.view t s := by
  let i := l.rowIndex s t
  have hi : i < tab.count := count ▸ l.index_lt hs ht
  let base := cursorAt (Fin.ofNat _ tab.records : Word w) 7 i
  have cap := al.address (tab.contains_record hi (by decide : 6 < 7))
  have bv : base.val = tab.records+i*7 := cursorVal tab.records 7 i (by omega)
  have column (j : Fin 7) : readings m (base + Fin.ofNat _ j.val).val = l.row src s t j := by
    have inside := tab.contains_record hi j.isLt
    rw [addFieldVal _ _ (by have := j.isLt; omega), bv,
      show tab.records+i*7+j.val = 7*i+tab.records+j.val by omega,
      image.outside _ (al.separate .records .widths _ (by decide) inside)
        (al.separate .records .ordinals _ (by decide) inside)
        (al.separate .records .offsets _ (by decide) inside)
        (al.separate .records .used _ (by decide) inside)]
    simpa only [Layout.address,← recordBase,Nat.add_comm (7*i) tab.records] using records t ht s hs j
  refine ⟨?_,column 1,column 2,column 3,column 4,column 5,column 6⟩
  change readings m base.val = 0
  simpa [Layout.row] using column 0

/-- The actual scheduler image and the shared emitter's exact seven-word rows supply
all fields needed for last-writer reconstruction. -/
theorem Layout.LastWriteFields.of_scheduled {l : Layout} {tab : TableLayout} {row : ℕ → TableRow}
    {src before : ℕ → ℕ} {m : Memory w} (image : tab.Image row before (readings m))
    (al : tab.Allocated w) (fit : l.Fits w src) (recordBase : tab.records = l.records)
    (count : tab.count = l.dataCount + l.groups.choose 2)
    (records : ∀ t < l.groups, ∀ s < t, ∀ j : Fin 7,
      before (l.address (l.rowIndex s t)+j.val) = l.row src s t j) :
    l.LastWriteFields (tableRange tab m) := by
  have cols t ht s hs := l.shared_range_fields image al recordBase count records (s := s) (t := t) hs ht
  exact ⟨fun t ht s hs => (cols t ht s hs).2.2.2.2.2.1,
    fun t ht s hs => (cols t ht s hs).2.2.2.2.2.2,
    fun t ht s hs => (cols t ht s hs).2.2.2.1 ▸ fit.widthFit t ht s hs⟩

/-- The shared pass's completed image supplies all recorded columns for the scheduler. -/
theorem Layout.LastWriteFields.of_image {l : Layout} {tab : TableLayout} {row : ℕ → TableRow}
    {src before : ℕ → ℕ} {m : Memory w} (shared : l.Image src (l.dataCount+l.groups.choose 2) before)
    (image : tab.Image row before (readings m)) (al : tab.Allocated w) (fit : l.Fits w src)
    (recordBase : tab.records = l.records) (count : tab.count = l.dataCount+l.groups.choose 2) :
    l.LastWriteFields (tableRange tab m) :=
  of_scheduled image al fit recordBase count (fun t ht s hs => shared.rows t ht s hs (l.index_lt hs ht))

private theorem index_covered (l : Layout) {i : ℕ} (hi : l.dataCount ≤ i)
    (endAt : i < l.dataCount+l.groups.choose 2) : ∃ t < l.groups, ∃ s < t, i = l.rowIndex s t := by
  have find (n : ℕ) (lt : i < l.dataCount+n.choose 2) : ∃ t < n, ∃ s < t, i = l.rowIndex s t := by
    induction n with
    | zero => simp at lt; omega
    | succ n ih =>
      by_cases prior : i < l.dataCount+n.choose 2
      · obtain ⟨t,ht,s,hs,eq⟩ := ih prior
        exact ⟨t,ht.trans n.lt_succ_self,s,hs,eq⟩
      · rw [choose_succ_two] at lt
        exact ⟨n,n.lt_succ_self,i-(l.dataCount+n.choose 2),by omega,by dsimp [Layout.rowIndex]; omega⟩
  exact find l.groups endAt

private theorem key_inj {g u v x y : ℕ} (hv : v < g) (hy : y < g) (eq : u*g+v = x*g+y) :
    u = x ∧ v = y := by
  have hdiv := congrArg (· / g) eq
  rw [Nat.mul_comm u g,Nat.mul_comm x g] at hdiv
  have hmod := congrArg (· % g) eq
  have hg : 0 < g := Nat.zero_lt_of_lt hv
  simpa only [Nat.mul_add_div hg, Nat.div_eq_of_lt hv,Nat.div_eq_of_lt hy,Nat.add_zero,
    Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hy] using And.intro hdiv hmod

private theorem destination_key {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (team : Word w) {s t : ℕ} (hs : s < t) (ht : t < l.groups) {mode : Role} {d : Reg}
    (hd : d ∈ mode.destinations) : ∃ k < l.groups^2,
    ((rows (l.rowIndex s t)).bank team d).val = l.banks+l.stride*k ∧
      (k = s*l.groups+t ∨ k = t*l.groups+s) := by
  have cases : d = 13 ∨ d = 14 := by cases mode <;> simp_all [Role.destinations]
  rcases cases with rfl | rfl
  · exact ⟨_,square_key (hs.trans ht) ht,fields.first t ht s hs,Or.inl rfl⟩
  · exact ⟨_,square_key ht (hs.trans ht),fields.second t ht s hs,Or.inr rfl⟩

private theorem ordered_span {l : Layout} {a b : ℕ} (h : a < b) :
    l.banks+l.stride*a+l.stride ≤ l.banks+l.stride*b := by
  have n := Nat.mul_le_mul_left l.stride h
  rw [Nat.mul_succ] at n
  omega

/-- Every selected destination of the pair has this bit as its last writer. This applies
to both local shared stores and the single store of either remote receiving role. -/
theorem Layout.shared_lastWrite {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (room : l.banks+l.stride*l.groups^2 ≤ 2^w) (team : Word w) {s t j : ℕ}
    (hs : s < t) (ht : t < l.groups) {mode : Role}
    (sel : (rows (l.rowIndex s t)).selected team = some (some mode))
    (hj : j < (rows (l.rowIndex s t)).width.val) (d : Reg) (hd : d ∈ mode.destinations) :
    LastWrite rows team (l.dataCount+l.groups.choose 2) (l.rowIndex s t) mode j
      (((rows (l.rowIndex s t)).bank team d).val+j) := by
  obtain ⟨k,hk,bk,orient⟩ := destination_key fields team hs ht hd
  have width := fields.width t ht s hs
  apply LastWrite.of_intervals (l.index_lt hs ht) hj sel d hd rfl
  · intro e he
    obtain ⟨v,hv,be,_⟩ := destination_key fields team hs ht he
    have before := ordered_span (l := l) hv
    omega
  · intro e he
    obtain ⟨v,hv,be,_⟩ := destination_key fields team hs ht he
    rcases lt_trichotomy v k with h | h | h
    · have before := ordered_span (l := l) h
      omega
    · rw [be,bk,h]
      exact Or.inl rfl
    · have before := ordered_span (l := l) h
      omega
  · intro n hin hn next hnsel e he
    have begins : l.dataCount ≤ l.rowIndex s t := by dsimp [Layout.rowIndex]; omega
    obtain ⟨t',ht',s',hs',rfl⟩ := index_covered l (begins.trans hin.le) hn
    obtain ⟨v,hv,be,orient'⟩ := destination_key fields team hs' ht' he
    have w' := fields.width t' ht' s' hs'
    have endFit := ordered_span (l := l) hv
    refine ⟨by omega,?_⟩
    have ne : k ≠ v := by
      intro eq
      rcases orient with hk' | hk' <;> rcases orient' with hv' | hv' <;> rw [hk',hv'] at eq
      · obtain ⟨rfl,rfl⟩ := key_inj ht ht' eq
        exact Nat.lt_irrefl _ hin
      · have ⟨_,_⟩ := key_inj ht (hs'.trans ht') eq
        omega
      · have ⟨_,_⟩ := key_inj (hs.trans ht) ht' eq
        omega
      · obtain ⟨rfl,rfl⟩ := key_inj (hs.trans ht) (hs'.trans ht') eq
        exact Nat.lt_irrefl _ hin
    rcases Nat.lt_or_gt_of_ne ne with h | h <;> have := ordered_span (l := l) h <;> omega


/-- The first endpoint's actual store is final at the forward ordered view. -/
theorem Layout.shared_lastWrite_A {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (room : l.banks+l.stride*l.groups^2 ≤ 2^w) (team : Word w) {s t j : ℕ}
    (hs : s < t) (ht : t < l.groups) {mode : Role}
    (sel : (rows (l.rowIndex s t)).selected team = some (some mode))
    (hj : j < (rows (l.rowIndex s t)).width.val) (writesA : 13 ∈ mode.destinations) :
    LastWrite rows team (l.dataCount+l.groups.choose 2) (l.rowIndex s t) mode j (l.view s t+j) := by
  rw [← fields.first t ht s hs]
  exact shared_lastWrite fields room team hs ht sel hj 13 writesA

/-- The second endpoint's actual store is final at the reverse ordered view. -/
theorem Layout.shared_lastWrite_B {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (room : l.banks+l.stride*l.groups^2 ≤ 2^w) (team : Word w) {s t j : ℕ}
    (hs : s < t) (ht : t < l.groups) {mode : Role}
    (sel : (rows (l.rowIndex s t)).selected team = some (some mode))
    (hj : j < (rows (l.rowIndex s t)).width.val) (writesB : 14 ∈ mode.destinations) :
    LastWrite rows team (l.dataCount+l.groups.choose 2) (l.rowIndex s t) mode j (l.view t s+j) := by
  rw [← fields.second t ht s hs]
  exact shared_lastWrite fields room team hs ht sel hj 14 writesB

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionAcrossHistory.lean
section

/-! # Delivered words in returned native team histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- A successful native relay scan checks both legs of every actual nonlocal descriptor
bit. The quotient is computed from the prefix ordinal in the scheduler output. -/
theorem TableLayout.Image.checked_record {l : TableLayout} {row : ℕ → TableRow}
    {before after : ℕ → ℕ} (im : l.Image row before after) {hR : 2 < l.teams}
    {u z : Fin l.teams} (hd : u ≠ z) {i k : ℕ} (hi : i < l.count) (hk : k < (row i).width)
    (ends : (row i).first = u.val ∧ (row i).second = z.val ∨
      (row i).first = z.val ∧ (row i).second = u.val)
    (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (checked : let v := Routing.relay hR hd (after (l.ordinals+i)+k)
      RelayChecks l.teams (fun x y ↦ l.partnerLength row x v y) pub mem v) :
    let j := after (l.ordinals+i)+k
    RelayWordAgrees pub mem u (Routing.relay hR hd j) z (j/(l.teams-2)) := by
  let j := after (l.ordinals+i)+k
  have hj : j < Routing.demand (l.widthMatrix row) u z := im.recordBit_lt_demand hd hi hk ends
  let bit : Routing.Hop hR (l.widthMatrix row) u (Routing.relay hR hd j) :=
    ⟨z, ⟨j, by simp [Routing.pairBits, hd, hj]⟩⟩
  exact ((relayChecks_iff_hops l row hR _ pub mem).mp checked) u bit

end RoutingISA

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission

variable {R r t d link inner n w header : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {width : Fin (R+1) → Fin (R+1) → ℕ}

/-- The physical peer and ordinal read by the handler on a receiver in register nine. -/
private theorem receiver_regs (b : Range w) (team : Word w) (j : ℕ) (fit : j < 2^w) :
    (b.bitBank team j 9).val = b.teamA.val ∧
    (b.bitBank team j 15).val + (b.bitBank team j 16).val = b.ordinal.val+j := by
  simp only [Range.bitBank, Function.update_self, Function.update_of_ne (by decide : (9 : Reg) ≠ 16),
    Function.update_of_ne (by decide : (15 : Reg) ≠ 16), Fin.val_ofNat, Nat.mod_eq_of_lt fit]
  exact ⟨rfl, rfl⟩

/-- The physical peer and ordinal read by the handler on a sender or shared receiver
in register ten. -/
private theorem sender_regs (a : Range w) (team : Word w) (j : ℕ) (fit : j < 2^w) :
    (a.bitBank team j 10).val = a.teamB.val ∧
    (a.bitBank team j 15).val + (a.bitBank team j 16).val = a.ordinal.val+j := by
  simp only [Range.bitBank, Function.update_self, Function.update_of_ne (by decide : (10 : Reg) ≠ 16),
    Function.update_of_ne (by decide : (15 : Reg) ≠ 16), Fin.val_ofNat, Nat.mod_eq_of_lt fit]
  exact ⟨rfl, rfl⟩

/-- The word in the returned remote consumer's final address equals the literal or
substituted pin word at the sender's original source address. The physical wire
equality follows from the relay test and shared exterior inputs. -/
theorem TransferBank.remote_data {u z : Fin (R+1)} (hd : u ≠ z)
    (sender receiver : TeamHistory w) {i j dst : ℕ}
    (row : i < sender.count) (slot : j < (sender.rows i).width.val)
    (sending : (sender.rows i).selected sender.team = some (some .sendData))
    (receiving : LastWrite receiver.rows receiver.team receiver.count i .receiveB j dst)
    (A : TransferBank G pin ext width w header u) (B : TransferBank G pin ext width w header z)
    (ap : A.pub = sender.pub) (am : A.mem = sender.before i)
    (bp : B.pub = receiver.pub)
    (bm : B.mem = bitMemory receiver.rows receiver.team receiver.pub receiver.initial receiver.bits i .receiveB j)
    (peerA : (sender.rows i).teamB.val = z.val) (peerB : (receiver.rows i).teamA.val = u.val)
    (ord : (sender.rows i).ordinal.val = (receiver.rows i).ordinal.val)
    {h : 2 < R+1} (bound : (sender.rows i).ordinal.val+j < Routing.demand width u z)
    (V : TransferBank G pin ext width w header (Routing.relay h hd ((sender.rows i).ordinal.val+j)))
    (checked : let k := (sender.rows i).ordinal.val+j
      RelayWordAgrees (readings V.pub) (readings V.mem) u (Routing.relay h hd k) z (k/(R+1-2))) :
    receiver.history.val.2.2 dst = sender.before i ((sender.rows i).source.val+j) := by
  have fit := slot.trans (sender.rows i).width.isLt
  have sa := sender_regs (sender.rows i) sender.team j fit
  have rb := receiver_regs (receiver.rows i) receiver.team j fit
  have wire := A.endpoint_eq hd B bound V checked 10 9 _ _ (sa.1.trans peerA) (rb.1.trans peerB)
    sa.2 (rb.2.trans (congrArg (·+j) ord.symm))
  rw [ap, am, bp, bm] at wire
  apply sender.remote_data receiver row slot sending receiving
  unfold TeamHistory.linkWord
  convert wire using 2
  rw [endpointNat_eq]
  simp only [Range.senderAddress, sa.1, sa.2]

/-- The two final consumer cells of a remote shared interval read the same physical
assignment after their relay has checked its two incident legs. -/
theorem TransferBank.remote_shared {u z : Fin (R+1)} (hd : u ≠ z)
    (left right : TeamHistory w) {i j a b : ℕ}
    (toA : LastWrite left.rows left.team left.count i .receiveA j a)
    (toB : LastWrite right.rows right.team right.count i .receiveB j b)
    (A : TransferBank G pin ext width w header u) (B : TransferBank G pin ext width w header z)
    (ap : A.pub = left.pub)
    (am : A.mem = bitMemory left.rows left.team left.pub left.initial left.bits i .receiveA j)
    (bp : B.pub = right.pub)
    (bm : B.mem = bitMemory right.rows right.team right.pub right.initial right.bits i .receiveB j)
    (peerA : (left.rows i).teamB.val = z.val) (peerB : (right.rows i).teamA.val = u.val)
    (ord : (left.rows i).ordinal.val = (right.rows i).ordinal.val)
    {h : 2 < R+1} (bound : (left.rows i).ordinal.val+j < Routing.demand width u z)
    (V : TransferBank G pin ext width w header (Routing.relay h hd ((left.rows i).ordinal.val+j)))
    (checked : let k := (left.rows i).ordinal.val+j
      RelayWordAgrees (readings V.pub) (readings V.mem) u (Routing.relay h hd k) z (k/(R+1-2))) :
    left.history.val.2.2 a = right.history.val.2.2 b := by
  have fit := toA.slot_lt.trans (left.rows i).width.isLt
  have sa := sender_regs (left.rows i) left.team j fit
  have rb := receiver_regs (right.rows i) right.team j fit
  have wire := A.endpoint_eq hd B bound V checked 10 9 _ _ (sa.1.trans peerA) (rb.1.trans peerB)
    sa.2 (rb.2.trans (congrArg (·+j) ord.symm))
  rw [ap, am, bp, bm] at wire
  exact left.remote_shared right toA toB wire

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentBucketLoop.lean
section

/-! # Running a native counting-sort pass over its actual finite input bound -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Start the actual loop index at zero; the pass body advances it by one. -/
def forEach (idx limit : Reg) (step : Code) : Code :=
  (Code.constant idx 0).seq (.whileLt idx limit step)

/-- Execute a complete bounded native pass with a common constant row charge. -/
theorem forEach_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (idx limit : Reg) (step : Code) (n ticks : ℕ) (I : ℕ → NatState → Prop)
    (s : Bank w) (m : Memory w)
    (init : I 0 ((Code.constant idx 0).fixedEval (readings pub) (.ofWords s m)))
    (fields : ∀ i z, I i z → z.reg idx = i ∧ z.reg limit = n)
    (advance : ∀ i : Fin n, ∀ t : Bank w, ∀ mt : Memory w, I i.val (.ofWords t mt) →
      BoundedRun pub macros step t mt ticks (I (i.val+1))) :
    BoundedRun pub macros (forEach idx limit step) s m (2+n*(ticks+1)) (I n) := by
  have zero := (Code.constant idx 0).runFixed pub macros s m (by
    simp [Code.fixedSafe,Code.safeReadOnly])
  obtain ⟨es,t,mt,first,hcost,eq⟩ := zero
  obtain ⟨fs,u,mu,rest,done,sc⟩ := Transmission.loop_runs idx limit step n (fun _ => ticks)
    (fun i t mt => I i (.ofWords t mt)) (fun i t mt => fields i (.ofWords t mt))
    (fun i hi t mt h => by obtain ⟨fs,u,mu,hr,ht,hp⟩ := advance ⟨i,hi⟩ t mt h; exact ⟨fs,u,mu,hr,hp,ht⟩)
    0 (Nat.zero_le _) t mt (eq ▸ init)
  refine ⟨es++fs,u,mu,.seq first rest,?_,done⟩
  change traceCost es ≤ 1 at hcost
  rw [Transmission.cost_append]
  simp only [Nat.Ico_zero_eq_range,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] at sc
  omega

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentBucketHeader.lean
section

/-! # Loading the true fragment table bases from the extended evaluator controller -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open private indirect_eval from OAI.Computability.BorderVNP.CubeSharedRowsEmission

/-- The dynamic occupied row count is read after the sparse fragment emitter. The
other five words are the bases and cell count published by geometry. -/
structure Layout.Header (l : Layout) (frame ctl : ℕ) (mem : ℕ → ℕ) : Prop where
  pointer : mem (frame+92) = ctl
  quads : mem (ctl+28) = l.quads
  rows : mem (ctl+29) = l.rows
  cells : mem (ctl+30) = l.cells
  pairs : mem (ctl+31) = l.pairs
  triples : mem (ctl+32) = l.triples
  cursors : mem (ctl+33) = l.cursors

/-- Dereference the actual frame and controller using native public-operand and
word-load instructions. No input register contents are required. -/
def setup : Code := .block [readFrame 27 62 63 92,Cube.SharedRows.indirect 2 28,Cube.SharedRows.indirect 3 29,
  Cube.SharedRows.indirect 4 30,Cube.SharedRows.indirect 5 31,Cube.SharedRows.indirect 6 32,Cube.SharedRows.indirect 7 33]

theorem setup_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (frame ctl : ℕ) (addr : readings pub 0 = frame)
    (header : l.Header frame ctl (readings m)) (fr : frame+92 < 2^w) (cr : ctl+33 < 2^w) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.reg 0 = (s 0).val ∧ z.mem = readings m) := by
  obtain ⟨ptr,q,n,c,b,t,u⟩ := header
  have fs := readFrame_fixedSafe 27 92 (readings pub) (.ofWords s m) w (by rw [addr]; exact fr)
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,Cube.SharedRows.indirect,readFrame_fixedEval,NatState.ofWords,addr,ptr,addressOp,addressOpFits]
    exact ⟨fs,by omega⟩
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,readFrame_fixedEval,indirect_eval,
    NatState.ofWords,Layout.Ready,addr,ptr,q,n,c,b,t,u]
  rfl

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamNativeMinimum.lean
section

/-! # Native first-minimum scan of the team load array

Register 3 holds the number of teams and register 6 the base address of
their loads. The scan compares in increasing team order and changes its
incumbent exactly on a strict improvement. Registers below 9 and all
shared-memory words survive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Initialize the incumbent at team zero. -/
def minimumStart : Code := .block [.copy 10 0, .load 11 6, .copy 9 1]

/-- Read one candidate, update the incumbent on a strict decrease and advance. -/
def minimumStep : Code := .block [
  .binary .add 12 6 9, .load 13 12,
  .ifLt 13 11 (.block [.copy 10 9, .copy 11 13]) .nop,
  .binary .add 9 9 1]

/-- Read the full team-load array, returning its first minimizer in 10
and the minimum itself in 11. -/
def teamMinimum : Code := minimumStart.seq (.whileLt 9 3 minimumStep)

private def PrefixBest {r : ℕ} (f : Fin (r+1) → ℕ) (i : ℕ) (b : Fin (r+1)) : Prop :=
  b.val < i ∧ ∀ j : Fin (r+1), j.val < i → f b ≤ f j ∧ (f j ≤ f b → b ≤ j)

private theorem prefix_step {r i : ℕ} (f : Fin (r+1) → ℕ) {b : Fin (r+1)}
    (hi : i < r+1) (h : PrefixBest f i b) :
    PrefixBest f (i+1) (if f ⟨i,hi⟩ < f b then ⟨i,hi⟩ else b) := by
  by_cases hc : f ⟨i,hi⟩ < f b
  · rw [ite_eq_left hc]
    refine ⟨Nat.lt_succ_self _, fun j hj => ?_⟩
    by_cases he : j.val = i
    · obtain rfl : j = ⟨i,hi⟩ := Fin.ext he
      exact ⟨le_rfl, fun _ => le_rfl⟩
    · have hj' := (h.2 j (by omega)).1
      exact ⟨hc.le.trans hj',fun hz => False.elim (hc.not_ge (hj'.trans hz))⟩
  · rw [ite_eq_right hc]
    refine ⟨h.1.trans (Nat.lt_succ_self _), fun j hj => ?_⟩
    by_cases he : j.val = i
    · obtain rfl : j = ⟨i,hi⟩ := Fin.ext he
      exact ⟨le_of_not_gt hc, fun _ => h.1.le⟩
    · exact h.2 j (by omega)

/-- Exact native cost and output of the team minimum search. -/
theorem run_teamMinimum {w r : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base : ℕ) (f : Fin (r+1) → ℕ)
    (h0 : readings s 0 = 0) (h1 : readings s 1 = 1) (h3 : readings s 3 = r+1)
    (h6 : readings s 6 = base) (hm : ∀ j, readings m (base+j.val) = f j)
    (hb : ∀ j : Fin (r+1), base+j.val < 2^w) :
    BoundedRun pub macros teamMinimum s m (12*(r+1)) (fun z =>
      (∀ j : Reg, j.val < 9 → z.reg j = readings s j) ∧ z.mem = readings m ∧
        z.reg 10 = (firstMinimum f).val ∧ z.reg 11 = f (firstMinimum f)) := by
  let P (i : ℕ) (z : NatState) := (∀ j : Reg, j.val < 9 → z.reg j = readings s j) ∧
    z.mem = readings m ∧ z.reg 9 = i ∧ ∃ b : Fin (r+1),
      z.reg 10 = b.val ∧ z.reg 11 = f b ∧ PrefixBest f i b
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 9 = i ∧ z.reg 3 = r+1 :=
    ⟨h.2.2.1, (h.1 3 (by decide)).trans h3⟩
  have step (i : ℕ) (hi : i < r+1) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros minimumStep u mu 9 (P (i+1)) := by
    let z := NatState.ofWords u mu
    obtain ⟨hs,hm',h9,b,h10,h11,hbest⟩ := h
    change z.reg 9 = i at h9
    change z.reg 10 = b.val at h10
    change z.reg 11 = f b at h11
    have h1' : z.reg 1 = 1 := (hs 1 (by decide)).trans h1
    have h6' : z.reg 6 = base := (hs 6 (by decide)).trans h6
    have hval : z.mem (base+i) = f ⟨i,hi⟩ := (congrFun hm' (base+i)).trans (hm ⟨i,hi⟩)
    have haddr : base+i < 2^w := hb ⟨i,hi⟩
    have hR : r+1 < 2^w := h3 ▸ (show readings s 3 < _ from (s 3).isLt)
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi hR
    have hsaf : minimumStep.fixedSafe w (readings pub) z := by
      by_cases hc : f ⟨i,hi⟩ < f b <;>
        simp (config := {decide := true}) [minimumStep, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, h1', h6', h9,h11,
          haddr,hval,inc,hc]
    apply (minimumStep.runFixed pub macros u mu hsaf).mono (by decide)
    rintro y rfl
    refine ⟨fun j hj => (minimumStep.fixedEval_protected _ z (by decide) j hj).trans (hs j hj), ?_⟩
    refine ⟨?_,?_,(if f ⟨i,hi⟩ < f b then ⟨i,hi⟩ else b), ?_, ?_, prefix_step f hi hbest⟩ <;>
      by_cases hc : f ⟨i,hi⟩ < f b <;>
      simp (config := {decide := true}) [minimumStep, Code.block, Code.fixedEval, Code.evalNat,
        addressOp, ← show z = NatState.ofWords u mu from rfl, h9,h10,h11,h1',h6',hm ⟨i,hi⟩,hc,
        show z.mem = readings m from hm']
  have start := minimumStart.runFixed pub macros s m (by
    simp [minimumStart, Code.block, Code.fixedSafe, Code.safeReadOnly])
  have run := start.seq (b := .whileLt 9 3 minimumStep) (t := (r+1-1)*(9+1)+1)
    (Q := P (r+1)) (fun u mu hu => run_counted_loop pub macros 9 3 minimumStep (r+1) 9
      P regs step 1 (by omega) u mu (by
        rw [hu]
        refine ⟨fun j hj => minimumStart.fixedEval_protected _ _ (by decide) j hj, rfl, ?_, 0, ?_, ?_, ?_⟩
        · simp (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h1]
        · simp (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h0]
        · simpa (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h6] using hm 0
        · refine ⟨by simp, fun j hj => ?_⟩
          obtain rfl : j = 0 := Fin.ext (by simpa using hj)
          exact ⟨le_rfl,fun _ => le_rfl⟩))
  apply run.mono (by change 3+(r+1-1)*(9+1)+1 ≤ 12*(r+1); omega)
  rintro z ⟨hs,hm',_,b,h10,h11,hb'⟩
  have he := (firstMinimum_eq_iff f b).2
    ⟨fun j => (hb'.2 j j.isLt).1, fun j => (hb'.2 j j.isLt).2⟩
  exact ⟨hs,hm',he.symm ▸ h10, he.symm ▸ h11⟩

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamNativeLayout.lean
section

/-! # Memory intervals of the sparse group assignment pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Public counts and the three array base addresses. There are `r+1` teams. -/
structure Layout where
  /-- Team count minus one. -/
  r : ℕ
  /-- Number of symbol groups in the selected coordinate. -/
  groups : ℕ
  /-- Input joint weight of each group. -/
  weights : ℕ
  /-- Writable total for each team. -/
  totals : ℕ
  /-- Writable selected team for each group. -/
  owners : ℕ

/-- Register values kept throughout the two counted loops. -/
structure Layout.Ready (l : Layout) (z : NatState) : Prop where
  zeroReg : z.reg 0 = 0
  oneReg : z.reg 1 = 1
  teamCount : z.reg 3 = l.r+1
  groupCount : z.reg 4 = l.groups
  weightBase : z.reg 5 = l.weights
  totalBase : z.reg 6 = l.totals
  ownerBase : z.reg 7 = l.owners

/-- Equalities on the fixed low registers preserve the public layout. -/
theorem Layout.Ready.congr {l : Layout} {a b : NatState} (h : l.Ready a)
    (he : ∀ j : Reg, j.val < 8 → b.reg j = a.reg j) : l.Ready b :=
  ⟨(he 0 (by decide)).trans h.zeroReg,(he 1 (by decide)).trans h.oneReg,
    (he 3 (by decide)).trans h.teamCount,(he 4 (by decide)).trans h.groupCount,
    (he 5 (by decide)).trans h.weightBase,(he 6 (by decide)).trans h.totalBase,
    (he 7 (by decide)).trans h.ownerBase⟩

/-- Actual word bounds and separation of the input and output intervals. -/
structure Layout.Allocated (l : Layout) (w : ℕ) : Prop where
  weightsFit : ∀ i < l.groups, l.weights+i < 2^w
  totalsFit : ∀ j : Fin (l.r+1), l.totals+j.val < 2^w
  ownersFit : ∀ i < l.groups, l.owners+i < 2^w
  weightsTotals : ∀ i < l.groups, ∀ j : Fin (l.r+1), l.weights+i ≠ l.totals+j.val
  weightsOwners : ∀ i < l.groups, ∀ k < l.groups, l.weights+i ≠ l.owners+k
  ownersTotals : ∀ i < l.groups, ∀ j : Fin (l.r+1), l.owners+i ≠ l.totals+j.val

/-- Memory outside the two writable intervals retains every original word. -/
def Layout.Preserves (l : Layout) (orig mem : ℕ → ℕ) : Prop :=
  ∀ a, (∀ j : Fin (l.r+1), a ≠ l.totals+j.val) → (∀ i < l.groups, a ≠ l.owners+i) →
    mem a = orig a

/-- Prefix semantics of the native group pass. -/
structure Tables (l : Layout) (ws orig : ℕ → ℕ) (k : ℕ) (mem : ℕ → ℕ) : Prop where
  totals : ∀ j : Fin (l.r+1), mem (l.totals+j.val) = loads l.r ws k j
  owners : ∀ i < k, mem (l.owners+i) = (owner l.r ws i).val
  other : l.Preserves orig mem

/-- Two writes of the native commit step, to the owner cell and then the total. -/
def commitWords (l : Layout) (ws : ℕ → ℕ) (k : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let j := owner l.r ws k
  Function.update (Function.update mem (l.owners+k) j.val)
    (l.totals+j.val) (loads l.r ws k j + ws k)

/-- The native two-store commit realizes the next prefix of the greedy assignment. -/
theorem Tables.commit {l : Layout} {ws orig mem : ℕ → ℕ} {w k : ℕ}
    (t : Tables l ws orig k mem) (al : l.Allocated w) (hk : k < l.groups) :
    Tables l ws orig (k+1) (commitWords l ws k mem) := by
  let j := owner l.r ws k
  constructor
  · intro i
    by_cases h : i = j
    · subst i
      simp [commitWords, loads, owner, j]
    · have ht : l.totals+i.val ≠ l.totals+j.val := by
        intro he
        exact h (Fin.ext (Nat.add_left_cancel he))
      have hw := (al.ownersTotals k hk i).symm
      change Function.update (Function.update mem (l.owners+k) j.val)
        (l.totals+j.val) (loads l.r ws k j + ws k) (l.totals+i.val) =
        Function.update (loads l.r ws k) j (loads l.r ws k j + ws k) i
      rw [Function.update_of_ne ht, Function.update_of_ne hw, Function.update_of_ne h]
      exact t.totals i
  · intro i hi
    have ht := al.ownersTotals i (by omega) j
    rw [commitWords,Function.update_of_ne ht]
    by_cases he : i = k
    · subst i
      simp
    · rw [Function.update_of_ne (show l.owners+i ≠ l.owners+k by omega)]
      exact t.owners i (by omega)
  · intro a ht ho
    rw [commitWords,Function.update_of_ne (ht j),Function.update_of_ne (ho k hk)]
    exact t.other a ht ho

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamNativeFrame.lean
section

/-! # Native frame loading and team-total initialization -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Read the group count and its three arrays from fields 74–77.
Field 1 is the common physical team count. -/
def loadTeamLayout : Code := .block [
  .constant 0 0, .constant 1 1, readFrame 3 62 63 1, readFrame 4 62 63 74,
  readFrame 5 62 63 75, readFrame 6 62 63 76, readFrame 7 62 63 77]

/-- Numeric contents of the group-assignment frame. -/
structure Layout.Frame (l : Layout) (frame : ℕ) (mem : ℕ → ℕ) : Prop where
  teamCount : mem (frame+1) = l.r+1
  groupCount : mem (frame+74) = l.groups
  weightBase : mem (frame+75) = l.weights
  totalBase : mem (frame+76) = l.totals
  ownerBase : mem (frame+77) = l.owners

/-- Every parameter used by the scheduler is read from its physical frame. -/
theorem run_loadTeamLayout {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout)
    (fit : readings pub 0+77 < 2^w) (h : l.Frame (readings pub 0) (readings m)) :
    BoundedRun pub macros loadTeamLayout s m loadTeamLayout.slots
      (fun z => l.Ready z ∧ z.mem = readings m) := by
  have safe (d : Reg) (f : Word 8) (z : NatState) (hf : f.val ≤ 77) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by omega)
  apply (loadTeamLayout.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
      simp (config := {decide := true}) [loadTeamLayout,Code.block,Code.fixedEval,
        readFrame_fixedEval,Code.evalNat,NatState.ofWords,h.teamCount,h.groupCount,
        h.weightBase,h.totalBase,h.ownerBase]
  · simp (config := {decide := true}) [loadTeamLayout,Code.block,Code.fixedSafe,Code.safeReadOnly,
      safe _ _ _ (by decide : (1 : Word 8).val ≤ 77), safe _ _ _ (by decide : (74 : Word 8).val ≤ 77),
      safe _ _ _ (by decide : (75 : Word 8).val ≤ 77), safe _ _ _ (by decide : (76 : Word 8).val ≤ 77),
      safe _ _ _ (by decide : (77 : Word 8).val ≤ 77)]
    by_contra he; subst w; simp at fit

/-- Initialize all team totals before the public traversal of the group table. -/
def clearTotals : Code := .seq (.copy 9 0) (.whileLt 9 3 (.block [
  .binary .add 12 6 9, .store 12 0, .binary .add 9 9 1]))

/-- Initialization produces precisely the empty group prefix, preserving all
addresses outside the team-total array. -/
theorem run_clearTotals {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws : ℕ → ℕ) (al : l.Allocated w)
    (ready : l.Ready (.ofWords s m)) :
    BoundedRun pub macros clearTotals s m (4*(l.r+1)+2)
      (fun z => l.Ready z ∧ Tables l ws (readings m) 0 z.mem) := by
  let b := Code.block [.binary .add 12 6 9, .store 12 0, .binary .add 9 9 1]
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 9 = i ∧
    z.mem = zeroPrefix l.totals i (readings m)
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 9 = i ∧ z.reg 3 = l.r+1 :=
    ⟨h.2.1,h.1.teamCount⟩
  have step (i : ℕ) (hi : i < l.r+1) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu 3 (P (i+1)) := by
    let z := NatState.ofWords u mu
    have h0 : z.reg 0 = 0 := h.1.zeroReg
    have h1 : z.reg 1 = 1 := h.1.oneReg
    have h6 : z.reg 6 = l.totals := h.1.totalBase
    have h9 : z.reg 9 = i := h.2.1
    have hf : l.totals+i < 2^w := al.totalsFit ⟨i,hi⟩
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi (h.1.teamCount ▸ (u 3).isLt)
    have safe : b.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [b,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
        Code.safeReadOnly,addressOpFits,h6,h9,h1,hf,inc]
    apply (b.runFixed pub macros u mu safe).mono (by decide)
    rintro y rfl
    refine ⟨h.1.congr (fun j hj => b.fixedEval_protected _ _ (by decide) j hj),?_,?_⟩
    · change (b.fixedEval _ z).reg 9 = i+1
      simp (config := {decide := true}) [b,Code.block,Code.fixedEval,Code.evalNat,addressOp,h9,h1]
    · change (b.fixedEval _ z).mem = _
      simp (config := {decide := true}) [b,Code.block,Code.fixedEval,Code.evalNat,addressOp,h6,h9,h0]
      rw [show z.mem = _ from h.2.2,extend_zeroPrefix]
  have run := ((Code.copy 9 0).runFixed pub macros s m trivial).seq (b := .whileLt 9 3 b)
    (t := (l.r+1-0)*(3+1)+1) (Q := P (l.r+1)) (fun u mu hu =>
    run_counted_loop pub macros 9 3 b (l.r+1) 3 P regs step 0 (by omega) u mu (by
      rw [hu]
      refine ⟨ready.congr (fun j hj => Code.fixedEval_protected _ _ _ (by decide) j hj),?_,?_⟩
      · simpa [Code.fixedEval,Code.evalNat] using ready.zeroReg
      · funext a
        simp [zeroPrefix,Code.fixedEval,NatState.ofWords]))
  apply run.mono (by change 1+(l.r+1-0)*(3+1)+1 ≤ 4*(l.r+1)+2; omega)
  rintro z ⟨hz,_,hm⟩
  rw [hm]
  refine ⟨hz,⟨?_,fun i hi => False.elim (Nat.not_lt_zero i hi),?_⟩⟩
  · intro j
    simp [zeroPrefix,loads,j.isLt]
  · intro a ht _
    have hn : ¬ (l.totals ≤ a ∧ a < l.totals+(l.r+1)) := by
      rintro ⟨hlo,hhi⟩
      exact ht ⟨a-l.totals,by omega⟩ (by dsimp; omega)
    simp [zeroPrefix,hn]

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamNativeAssignment.lean
section

/-! # The finite native group assignment pass of Section 8.2

The native pass scans the current team totals, records the selected team and
increments its scaled weight. Its work is linear in the number of groups
times the number of teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Commit one owner and its increased load, then advance the group cursor. -/
def commitGroup : Code := .block [
  .binary .add 14 5 8, .load 15 14, .binary .add 16 11 15,
  .binary .add 17 7 8, .store 17 10, .binary .add 18 6 10, .store 18 16,
  .binary .add 8 8 1]

/-- Process all groups in numeric symbol order. -/
def assignmentLoop : Code := .seq (.copy 8 0) (.whileLt 8 4 (teamMinimum.seq commitGroup))

/-- Section 8.2's native frame read, team initialization, and group traversal. -/
def assignGroupsNative : Code := loadTeamLayout.seq (clearTotals.seq assignmentLoop)

/-- Total tick bound, including the setup and both terminating guards. -/
def assignmentTicks (l : Layout) : ℕ :=
  loadTeamLayout.slots + (4*(l.r+1)+2 + (l.groups*(12*(l.r+1)+9)+2))

private theorem run_commitGroup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws orig : ℕ → ℕ) (k : ℕ) (hk : k < l.groups)
    (al : l.Allocated w) (hr : l.Ready (.ofWords s m)) (t : Tables l ws orig k (readings m))
    (h8 : readings s 8 = k) (h10 : readings s 10 = (owner l.r ws k).val)
    (h11 : readings s 11 = loads l.r ws k (owner l.r ws k))
    (hw : orig (l.weights+k) = ws k) (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros commitGroup s m 8 (fun z =>
      l.Ready z ∧ z.reg 8 = k+1 ∧ Tables l ws orig (k+1) z.mem) := by
  let z := NatState.ofWords s m
  let j := owner l.r ws k
  have h1 : z.reg 1 = 1 := hr.oneReg
  have h5 : z.reg 5 = l.weights := hr.weightBase
  have h6 : z.reg 6 = l.totals := hr.totalBase
  have h7 : z.reg 7 = l.owners := hr.ownerBase
  change z.reg 8 = k at h8
  change z.reg 10 = j.val at h10
  change z.reg 11 = loads l.r ws k j at h11
  have hread : z.mem (l.weights+k) = ws k :=
    (t.other _ (al.weightsTotals k hk) (al.weightsOwners k hk)).trans hw
  have hweight := al.weightsFit k hk
  have howner := al.ownersFit k hk
  have htotal := al.totalsFit j
  have inc : k+1 < 2^w := Nat.lt_of_le_of_lt hk (hr.groupCount ▸ (s 4).isLt)
  have hsum' : loads l.r ws k j + ws k < 2^w := by
    apply lt_of_le_of_lt _ hsum
    apply (Nat.add_le_add_right (loads_le _ _ _ _) _).trans
    rw [← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hk)
  have safe : commitGroup.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,h1,h5,h6,h7,h8,h10,h11,hread,
      inc,hweight,howner,htotal,hsum']
  apply (commitGroup.runFixed pub macros s m safe).mono (by decide)
  rintro y rfl
  refine ⟨hr.congr (fun a ha => commitGroup.fixedEval_protected _ _ (by decide) a ha), ?_, ?_⟩
  · change (commitGroup.fixedEval _ z).reg 8 = k+1
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,h1,h8]
  · change Tables l ws orig (k+1) (commitGroup.fixedEval _ z).mem
    convert t.commit al hk using 1
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,h5,h6,h7,h8,h10,h11,hread,commitWords,j]
    rfl

/-- The loop consumes a linearly bounded minimum scan per group and returns all
actual owners and loads while preserving every other word. -/
theorem run_assignmentLoop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws orig : ℕ → ℕ) (al : l.Allocated w)
    (ready : l.Ready (.ofWords s m)) (initial : Tables l ws orig 0 (readings m))
    (hw : ∀ i < l.groups, orig (l.weights+i) = ws i)
    (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros assignmentLoop s m (l.groups*(12*(l.r+1)+9)+2)
      (fun z => l.Ready z ∧ Tables l ws orig l.groups z.mem) := by
  let b := teamMinimum.seq commitGroup
  let cost := 12*(l.r+1)+8
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 8 = i ∧ Tables l ws orig i z.mem
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 8 = i ∧ z.reg 4 = l.groups :=
    ⟨h.2.1,h.1.groupCount⟩
  have step (i : ℕ) (hi : i < l.groups) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu cost (P (i+1)) := by
    have run := run_teamMinimum pub macros u mu l.totals (loads l.r ws i)
      h.1.zeroReg h.1.oneReg h.1.teamCount h.1.totalBase h.2.2.totals al.totalsFit
    apply run.seq
    rintro v mv ⟨hp,hm,h10,h11⟩
    change readings mv = readings mu at hm
    exact run_commitGroup pub macros v mv l ws orig i hi al (h.1.congr fun a ha =>
      hp a (by omega)) (by rw [hm]; exact h.2.2) ((hp 8 (by decide)).trans h.2.1)
      h10 h11 (hw i hi) hsum
  have run := ((Code.copy 8 0).runFixed pub macros s m trivial).seq (b := .whileLt 8 4 b)
    (t := (l.groups-0)*(cost+1)+1) (Q := P l.groups) (fun u mu hu =>
    run_counted_loop pub macros 8 4 b l.groups cost P regs step 0 (by omega) u mu (by
      rw [hu]
      refine ⟨ready.congr (fun j hj => Code.fixedEval_protected _ _ _ (by decide) j hj), ?_, initial⟩
      simpa [Code.fixedEval,Code.evalNat] using ready.zeroReg))
  exact run.mono (by
    change 1+(l.groups-0)*(12*(l.r+1)+8+1)+1 ≤ _
    rw [Nat.sub_zero, show 12*(l.r+1)+8+1 = 12*(l.r+1)+9 by omega]
    omega)
    fun _ h => ⟨h.1,h.2.2⟩

/-- The full native program from a physical input frame. It implements the public
group assignment for every admissible word array, including an empty group list. -/
theorem run_assignGroupsNative {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws : ℕ → ℕ) (al : l.Allocated w)
    (fit : readings pub 0+77 < 2^w) (frame : l.Frame (readings pub 0) (readings m))
    (hw : ∀ i < l.groups, readings m (l.weights+i) = ws i)
    (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros assignGroupsNative s m (assignmentTicks l)
      (fun z => l.Ready z ∧ Tables l ws (readings m) l.groups z.mem) := by
  apply (run_loadTeamLayout pub macros s m l fit frame).seq
  rintro u mu ⟨hr,hm⟩
  apply (run_clearTotals pub macros u mu l ws al hr).seq
  rintro v mv ⟨hr',ht⟩
  change readings mu = readings m at hm
  rw [hm] at ht
  exact run_assignmentLoop pub macros v mv l ws (readings m) al hr' ht hw hsum

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamNativeBudget.lean
section

/-! # The paper's joint-weight bound on native team totals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

/-- Every team total actually written by the public pass, measured in the paper's
units, is at most the mean weight plus the largest permitted group weight. -/
theorem Tables.team_weight_le {l : Layout} {ws orig mem : ℕ → ℕ}
    (t : Tables l ws orig l.groups mem) (M : ℚ) (hM : 0 ≤ M)
    (hw : ∀ i < l.groups, unscale (ws i) ≤ M) (j : Fin (l.r+1)) :
    unscale (mem (l.totals+j.val)) ≤
      ((List.range l.groups).map (fun i => unscale (ws i))).sum/(l.r+1)+M := by
  rw [t.totals, congrFun (loads_unscale l.r ws l.groups) j]
  apply assigned_weight_le _ M hM
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  exact ⟨by unfold unscale; positivity, hw i (List.mem_range.mp hi)⟩

/-- The owner stored for group `i` minimizes the current rational joint load, with
the paper's numerical tie rule. -/
theorem Tables.owner_eq_rational {l : Layout} {ws orig mem : ℕ → ℕ}
    (t : Tables l ws orig l.groups mem) {i : ℕ} (hi : i < l.groups) :
    mem (l.owners+i) = (firstMinimum (assignGroups
      ((List.range i).map (fun k => unscale (ws k))) (fun _ : Fin (l.r+1) => 0))).val := by
  rw [t.owners i hi, ← loads_unscale l.r ws i, firstMinimum_unscale]
  rfl

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupWeightLayout.lean
section

/-! # Inputs and exact prefix weights of the group histogram -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- Public word addresses and dimensions for constructing the group-weight vector. -/
structure Layout where
  /-- Native frame base and declaration-header base. -/
  frame : ℕ
  /-- Base of the secondary declaration header. -/
  header : ℕ
  /-- Alphabet of symbols, number of cube axes and selected axis. -/
  groups : ℕ
  /-- Number of cube coordinates. -/
  axes : ℕ
  /-- Selected grouping coordinate. -/
  axis : ℕ
  /-- Crossing matrix base, fixed off-diagonal selector length and output weight array. -/
  rows : ℕ
  /-- Fixed number of selector bits in each strict symbol row. -/
  selectors : ℕ
  /-- Base of the output group-weight array. -/
  weights : ℕ
  /-- Count of packed cells, their labels and their incoming data totals. -/
  cells : ℕ
  /-- Base of the packed-cell product-label array. -/
  labels : ℕ
  /-- Base of the incoming bit widths per cell. -/
  demands : ℕ
  /-- Public table of alphabet powers and number of product labels. -/
  powers : ℕ
  /-- Number of product labels. -/
  alphabet : ℕ
  /-- Number of wires per packet block and number of blocks per ordered label pair. -/
  blockWidth : ℕ
  /-- Number of packet blocks per ordered pair of product labels. -/
  blocks : ℕ

/-- Place value of the grouping coordinate in the little-endian label code. -/
def Layout.place (l : Layout) := l.groups^l.axis

/-- Raw charge for one symbol, obtained by inclusion and exclusion of the two ends. -/
def Layout.raw (l : Layout) :=
  l.blocks*l.blockWidth*(l.alphabet/l.groups)*(2*l.alphabet-l.alphabet/l.groups)

/-- Row location of an unordered symbol pair in the declared square matrix. -/
def Layout.rowAddr (l : Layout) (s t : ℕ) :=
  l.rows + ((min s t)*l.groups + max s t)*l.axes + l.axis

/-- Numeric grouping symbol of a packed cell. -/
def Layout.symbol (l : Layout) (orig : ℕ → ℕ) (c : ℕ) :=
  orig (l.labels+c) / l.place % l.groups

/-- Contribution to group `s` from one ordered pair of symbols.
The two orders count incidence separately at the two ends. -/
def Layout.rowCharge (l : Layout) (orig : ℕ → ℕ) (q s : ℕ) :=
  if q/l.groups = s ∧ s ≠ q%l.groups then orig (l.rowAddr s (q%l.groups)) + l.selectors else 0

/-- Incoming bits at a cell are charged once to its receiving group. -/
def Layout.dataCharge (l : Layout) (orig : ℕ → ℕ) (c s : ℕ) :=
  if l.symbol orig c = s then orig (l.demands+c) else 0

/-- Shared width incident to a symbol after the first `k` ordered-pair reads. -/
def Layout.sharedTotal (l : Layout) (orig : ℕ → ℕ) (k s : ℕ) :=
  ∑ q ∈ Finset.range k, l.rowCharge orig q s

/-- Delivery width after the first `k` packed-cell reads. -/
def Layout.dataTotal (l : Layout) (orig : ℕ → ℕ) (k s : ℕ) :=
  ∑ c ∈ Finset.range k, l.dataCharge orig c s

/-- Exact value to store at group `s`. -/
def Layout.weight (l : Layout) (orig : ℕ → ℕ) (s : ℕ) :=
  TeamNative.scaledWeight (l.sharedTotal orig (l.groups*l.groups) s) (l.dataTotal orig l.cells s) l.raw

/-- Initialization, incident declaration reads and incoming data reads. -/
inductive Phase | init | shared | data
  deriving DecidableEq

/-- Each square-matrix read or packed-cell read occurs only once in its pass. -/
def Phase.count (p : Phase) (l : Layout) := match p with
  | .init => l.groups | .shared => l.groups*l.groups | .data => l.cells

/-- Exact weight after a prefix of a pass. -/
def Phase.value (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i s : ℕ) := match p with
  | .init => if s < i then l.raw else orig (l.weights+s)
  | .shared => TeamNative.scaledWeight (l.sharedTotal orig i s) 0 l.raw
  | .data => TeamNative.scaledWeight (l.sharedTotal orig (l.groups*l.groups) s) (l.dataTotal orig i s) l.raw

/-- Exact prefix contents of every output word, with all other addresses preserved. -/
structure Image (p : Phase) (l : Layout) (orig mem : ℕ → ℕ) (i : ℕ) : Prop where
  /-- Output words, including unprocessed slots in the initialization pass. -/
  weights : ∀ s < l.groups, mem (l.weights+s) = p.value l orig i s
  /-- The program only writes the group-weight interval. -/
  outside : ∀ a, (∀ s < l.groups, a ≠ l.weights+s) → mem a = orig a

/-- Expected stable values loaded by the physical setup. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1000000 | 3 => l.groups | 4 => l.axes
  | 5 => l.axis | 6 => l.rows | 7 => l.selectors | 8 => l.weights
  | 9 => l.cells | 10 => l.labels | 11 => l.demands | 12 => l.place
  | 13 => l.raw | 14 => l.groups*l.groups | _ => 0

/-- Stable register prefix for the three scans. -/
def Layout.Ready (l : Layout) (z : NatState) := ∀ j : Reg, j.val < 15 → z.reg j = l.param j.val

/-- All addresses actually touched during the public scans fit their word and the
input cells stay disjoint from the output interval. -/
structure Layout.Fits (l : Layout) (w : ℕ) (orig : ℕ → ℕ) : Prop where
  positive : 0 < l.groups
  square : l.groups*l.groups < 2^w
  weights : ∀ s < l.groups, l.weights+s < 2^w
  rows : ∀ s < l.groups, ∀ t < l.groups, l.rowAddr s t < 2^w
  labels : ∀ c < l.cells, l.labels+c < 2^w
  demands : ∀ c < l.cells, l.demands+c < 2^w
  rowSep : ∀ s < l.groups, ∀ t < l.groups, ∀ u < l.groups, l.rowAddr s t ≠ l.weights+u
  labelSep : ∀ c < l.cells, ∀ u < l.groups, l.labels+c ≠ l.weights+u
  dataSep : ∀ c < l.cells, ∀ u < l.groups, l.demands+c ≠ l.weights+u
  /-- Only the final nonnegative weight needs a separate volume bound. -/
  weightsFit : ∀ s < l.groups, l.weight orig s < 2^w

/-- Prefixes of a nonnegative histogram are bounded by the final group word. -/
theorem value_le_weight {l : Layout} {orig : ℕ → ℕ} (p : Phase) (hp : p ≠ .init)
    (i s : ℕ) (hi : i ≤ p.count l) : p.value l orig i s ≤ l.weight orig s := by
  have hs {i j : ℕ} (h : i ≤ j) : l.sharedTotal orig i s ≤ l.sharedTotal orig j s :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hd {i j : ℕ} (h : i ≤ j) : l.dataTotal orig i s ≤ l.dataTotal orig j s :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  cases p with
  | init => contradiction
  | shared =>
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add (hs hi) (Nat.zero_le _)
  | data =>
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add_left (hd hi) _

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeHostScatterCoupling.lean
section

/-! # The checked bit loop reads the actual directed-bin and endpoint descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The concrete field values for a cable end in the real directory. -/
def Layout.cached (l : Layout) (before : ℕ → ℕ) (i : ℕ) (side : Bool) : BitFields :=
  let k := l.key before i
  let a := l.pairs+3*k
  ⟨l.width before i,k,before (l.ordinals+i),before a,before (a+1),before (a+2),side.toNat,
    l.dest before i side,l.singles,l.packets,l.blocks,l.bc,l.bankWidth,l.selectorWidth⟩

/-- Each cached source address is exactly the singleton or packet address of the real bit. -/
theorem Layout.cached_source (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) (j : ℕ) :
    (l.cached m i side).source j = l.source m i side j := rfl

/-- The word bounds for the native inner loop follow from the actual allocated addresses. -/
theorem Layout.Fits.cached {l : Layout} {before : ℕ → ℕ} {w i : ℕ} (fit : l.Fits w before)
    (hi : i < l.count) {side : Bool} (owned : l.Owned before i side) : (l.cached before i side).Fits w := by
  let f := l.cached before i side
  have room (j : ℕ) (hj : j < f.width) : f.source j < 2^w := fit.sourceFit i hi side owned j hj
  have pos : 0 < f.bankWidth := fit.positive.2
  have bc : 0 < f.bc := fit.positive.1
  change f.Fits w
  refine ⟨(fit.ordFit i hi side owned).trans fit.stride.le,fit.destFit i hi side owned,
    fun _ => fit.stride,fun _ _ => bc,?_,?_,room⟩
  · intro j hj hk
    have h := room j hj
    simp only [BitFields.source,ite_eq_right hk] at h
    have hle := Nat.le_mul_of_pos_right (f.first+(f.start+j)/f.bc) pos
    omega
  · intro hk hw
    have h := room 0 hw
    simp only [BitFields.source,ite_eq_right hk] at h
    have hle := Nat.le_mul_of_pos_right (2*f.vertex+f.side) bc
    omega

/-- Sources are outside this owned write interval. -/
theorem Layout.Fits.source_outside {l : Layout} {before : ℕ → ℕ} {w i : ℕ} (fit : l.Fits w before)
    (hi : i < l.count) {side : Bool} (owned : l.Owned before i side) (j : ℕ) (hj : j < l.width before i) :
    l.source before i side j < l.dest before i side ∨
      l.dest before i side+l.width before i ≤ l.source before i side j :=
  fit.disjoint i hi side owned _ ⟨i,hi,side,Or.inr ⟨owned,j,hj,rfl⟩⟩

/-- The image of an owned native bit copy restores the original sources, including
after previous cells have already populated their own external banks. -/
theorem Layout.Frozen.image_eq {l : Layout} {before mem : ℕ → ℕ} {i : ℕ} {side : Bool}
    (frozen : l.Frozen before mem) (hi : i < l.count) (owned : l.Owned before i side) :
    (l.cached before i side).image mem (l.width before i) = l.copyEnd before mem i side := by
  funext a
  simp only [BitFields.image,Layout.copyEnd,owned,true_and]
  change (if l.dest before i side ≤ a ∧ a < l.dest before i side+l.width before i then
    mem (l.source before i side (a-l.dest before i side)) else mem a) = _
  split_ifs with hx
  · have hj : a-l.dest before i side < l.width before i := by omega
    exact frozen _ ⟨i,hi,side,Or.inr ⟨owned,_,hj,rfl⟩⟩
  · rfl

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end
