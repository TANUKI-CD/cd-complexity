-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.RoutingISATableOrdinalEquiv
import OAI.Computability.BorderVNP.RoutingISAPaddingSchedule
import OAI.Computability.BorderVNP.RoutingISALoops
import OAI.Computability.BorderVNP.CubeSharedRowsEmission
import OAI.Computability.BorderVNP.TransmissionExteriorWire
import OAI.Computability.BorderVNP.RoutingISATransmissionTicks
import OAI.Computability.BorderVNP.TransmissionPinsIdentity

-- OAI/Computability/BorderVNP/TransmissionSafeTables.lean
section

/-!
# Immutable words of the physical endpoint schedule

The address program reads the frame, the cubic partner-prefix array and the square oriented
totals array. The following lemmas carry their *actual* values through each selected scan,
allowing writable input slots elsewhere in memory to change.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- Words read to locate scheduled physical endpoint bits in a team of `R` peers. -/
def scheduleRead (pub : Arg → ℕ) (m : ℕ → ℕ) (R a : ℕ) : Prop :=
  (∃ i ≤ 25, a = pub 0+i) ∨
    (∃ u v j : Fin R, a = tripleIndex (frameField pub m 17) R u v j) ∨
    ∃ u v : Fin R, a = pairIndex (frameField pub m 18) R u v

/-- Equality of all addressed immutable words required by a physical routing lookup. -/
def KeepsSchedule (pub : Arg → ℕ) (R : ℕ) (m m' : ℕ → ℕ) : Prop :=
  ∀ a, scheduleRead pub m R a → m' a = m a

/-- The stored base address and dimension words survive any writes outside the table. -/
theorem KeepsSchedule.field {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {i : ℕ} (hi : i ≤ 25) :
    frameField pub m' i = frameField pub m i := keep _ (Or.inl ⟨_,hi,rfl⟩)

/-- A scan with separated destination slots preserves the complete broadcast frame. -/
theorem KeepsSchedule.broadcast {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {f : BroadcastFrame} (h : f.At pub m) : f.At pub m' := by
  simpa only [BroadcastFrame.At, keep.field (by decide : 0 ≤ 25), keep.field (by decide : 1 ≤ 25),
    keep.field (by decide : 2 ≤ 25), keep.field (by decide : 3 ≤ 25),
    keep.field (by decide : 4 ≤ 25), keep.field (by decide : 5 ≤ 25), keep.field le_rfl] using h

/-- All oriented prefix and load words still agree with the same mathematical hop bijections. -/
theorem KeepsSchedule.addressTables {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {hR : 2<R} {width : Fin R → Fin R → ℕ}
    (tab : AddressTables hR width pub m) : AddressTables hR width pub m' := by
  refine ⟨(keep.field (by decide)).trans tab.teams, ?_, ?_⟩
  · intro u v j
    rw [keep.field (by decide : 17 ≤ 25)]
    exact (keep _ (.inr (.inl ⟨u,v,j,rfl⟩))).trans (tab.front u v j)
  · intro u v
    rw [keep.field (by decide : 18 ≤ 25)]
    exact (keep _ (.inr (.inr ⟨u,v,rfl⟩))).trans (tab.total u v)

/-- Every prefix of a valid destination range preserves the routing data if its actual
writable intervals fit in memory and are disjoint from the relevant read words. -/
theorem rangeMemory_keepsSchedule {w R : ℕ} (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (bits : ℕ → Bool) (k : ℕ) (hk : k ≤ (s 11).val)
    (fit : ∀ d ∈ mode.destinations, (s d).val+(s 11).val ≤ 2^w)
    (apart : ∀ a, scheduleRead (readings pub) (readings m) R a →
      ∀ d ∈ mode.destinations, a < (s d).val ∨ (s d).val+(s 11).val ≤ a) :
    KeepsSchedule (readings pub) R (readings m) (readings (rangeMemory mode pub s m bits k)) := by
  intro a ha
  exact congrArg Fin.val (rangeMemory_eq_of_outside mode pub s m bits k a
    (fun d hd => by have := fit d hd; omega)
    (fun d hd => by have := apart a ha d hd; omega))

/-- The sender does not write to either destination array. Its memory remains the memory
at the beginning of the range at every offset. -/
theorem rangeMemory_send {w : ℕ} (pub : Arg → Word w) (s : Bank w) (m : Memory w) (bits : ℕ → Bool)
    (k : ℕ) : rangeMemory .sendData pub s m bits k = m := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSafe.lean
section

/-!
# Address safety for the transmitted bits of a range

The peer and the ordinal are the ones loaded from the directory. The actual address
program reads the frame and offset arrays in the current memory. Destination separation
preserves these arrays throughout the scan. A data sender still performs its explicit
bit comparison on the real source and the computed physical endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The initial physical routing arrays and their publicly allocated address bounds. -/
structure Schedule (f : BroadcastFrame) (width : Fin f.teams → Fin f.teams → ℕ)
    (pub : Arg → Word w) (m : Memory w) : Prop where
  /-- Values at the actual addresses of the seven frame fields. -/
  frame : f.At (readings pub) (readings m)
  /-- Physical input, frame and header-copy allocations fit the word width. -/
  fit : f.Fits w (readings pub 0)
  /-- The ordered prefix and oriented load tables encode the round-robin schedule. -/
  table : AddressTables fit.three width (readings pub) (readings m)
  /-- Allocated end of the cubic prefix array. -/
  triple : frameField (readings pub) (readings m) 17 + f.teams^3 ≤ 2^w
  /-- Allocated end of the square oriented-load array. -/
  pair : frameField (readings pub) (readings m) 18 + f.teams^2 ≤ 2^w
  /-- Both oriented lists and the broadcast fit into each incident physical block. -/
  capacity : ∀ v : Fin f.teams, v.val ≠ f.team → f.usedPrefix fit width v ≤ f.capacity

/-- Retaining the addressed routing cells preserves every numerical and table fact. -/
theorem Schedule.of_keeps {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m m' : Memory w} (a : Schedule f width pub m)
    (keep : KeepsSchedule (readings pub) f.teams (readings m) (readings m')) :
    Schedule f width pub m' :=
  ⟨keep.broadcast a.frame, a.fit, keep.addressTables a.table,
    (keep.field (by decide : 17 ≤ 25)) ▸ a.triple, (keep.field (by decide : 18 ≤ 25)) ▸ a.pair, a.capacity⟩

/-- The finite directory range occupies consecutive in-range ordinals in the appropriate
unordered demand list. -/
structure ScheduledRange (f : BroadcastFrame) (width : Fin f.teams → Fin f.teams → ℕ)
    (r : Range w) : Prop where
  /-- First team is within the physical cluster. -/
  first : r.teamA.val < f.teams
  /-- Second team is within the physical cluster. -/
  second : r.teamB.val < f.teams
  /-- Nonlocal ordinals fit in the endpoint pair's whole demand list. -/
  demand : r.teamA ≠ r.teamB → r.ordinal.val+r.width.val ≤
    Routing.demand width ⟨r.teamA.val, first⟩ ⟨r.teamB.val, second⟩
  /-- Forming an ordinal for any transmitted bit fits in its native word. -/
  word : r.teamA ≠ r.teamB → r.ordinal.val+r.width.val ≤ 2^w

/-- Forming the peer and ordinal registers and then running the complete endpoint-address
routine is safe for any actual bit in the mathematical demand list. -/
theorem endpoint_safe_of_schedule {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} (a : Schedule f width pub m) (s : Bank w)
    (peer : Reg) (v : Fin f.teams) (hv : (s peer).val = v.val)
    (hd : f.team ≠ v.val) (hword : (s 15).val+(s 16).val < 2^w)
    (hj : (s 15).val+(s 16).val < Routing.demand width ⟨f.team,a.fit.own⟩ v) :
    (endpoint peer).safeReadOnly w (readings pub) (readings m) (readings s) := by
  let state := Function.update (Function.update (readings s) (30 : Reg) (readings s peer))
    (31 : Reg) (readings s 15+readings s 16)
  have hs30 : state 30 = v.val := by simpa only [state, Function.update_of_ne (by decide : (30 : Reg) ≠ 31),
    Function.update_self] using (show readings s peer = v.val from hv)
  have hs31 : state 31 = (s 15).val+(s 16).val := Function.update_self ..
  have room := endpointLegRoom f a.frame a.fit a.table a.triple a.pair a.capacity v hd _ hj
  have teams := a.frame.2.1
  have endSafe := endpointAddress_safe (readings pub) (readings m) state
    (teams ▸ a.fit.three) ((m ((pub 0).val+1)).isLt) (by rw [hs30,hs31]; exact room)
  change True ∧ addressOpFits w .add (readings s 15) (readings s 16) ∧ _
  exact ⟨trivial, hword, endSafe⟩

private def remote : Role → Prop
  | .sendData | .receiveA | .receiveB => True
  | _ => False

private def peerReg : Role → Reg
  | .receiveB => 9
  | _ => 10

private def peerWord (r : Range w) : Role → Word w
  | .receiveB => r.teamA
  | _ => r.teamB

/-- The real decision tree chooses the opposite endpoint whenever it dispatches a
nonlocal role, including on the data sender and on both orientations of a shared bit. -/
private theorem selected_remote {r : Range w} {self : Word w} {mode : Role}
    (sel : r.selected self = some (some mode)) (hr : remote mode) :
    r.teamA ≠ r.teamB ∧
      ((self = r.teamA ∧ peerWord r mode = r.teamB) ∨ (self = r.teamB ∧ peerWord r mode = r.teamA)) := by
  change (if r.kind = 0 then
    (if self = r.teamA then (if r.teamA = r.teamB then some (some .sharedHere) else some (some .receiveA))
     else (if self = r.teamB then some (some .receiveB) else some none))
    else if r.kind = 1 then
      (if self = r.teamA then (if r.teamA = r.teamB then some (some .dataHere) else some (some .sendData))
       else (if self = r.teamB then some (some .receiveB) else some none))
    else none) = some (some mode) at sel
  split_ifs at sel <;> simp_all [peerWord, remote]
  all_goals (subst mode; simp_all <;> grind)

private theorem peerReg_eq (r : Range w) (mode : Role) (t : Bank w) (hr : rangeBank t = r) :
    t (peerReg mode) = peerWord r mode := by
  cases mode <;> first | exact congrArg Range.teamA hr | exact congrArg Range.teamB hr

/-- Address safety for the bit in register 16 after loading a well-formed descriptor.
No arithmetic or endpoint acceptance premise appears here. -/
theorem Role.addressSafe_of_schedule {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} (a : Schedule f width pub m) {r : Range w}
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team) (mode : Role)
    (sel : r.selected self = some (some mode)) (t : Bank w) (hrow : rangeBank t = r)
    (hj : (t 16).val < r.width.val) : mode.addressSafe pub t m := by
  by_cases rem : remote mode
  · obtain ⟨hne, hends⟩ := selected_remote sel rem
    have hp := peerReg_eq r mode t hrow
    have ho : (t 15).val = r.ordinal.val := congrArg (fun (q : Range w) => q.ordinal.val) hrow
    have hw : (t 15).val+(t 16).val < 2^w := by have := span.word hne; omega
    have sd := span.demand hne
    have ep : (endpoint (peerReg mode)).safeReadOnly w (readings pub) (readings m) (readings t) := by
      rcases hends with ⟨rfl,e⟩ | ⟨rfl,e⟩
      · have hf : (⟨f.team, a.fit.own⟩ : Fin f.teams) = ⟨r.teamA.val, span.first⟩ := Fin.ext hs.symm
        apply endpoint_safe_of_schedule a t (peerReg mode) ⟨r.teamB.val, span.second⟩
          (congrArg Fin.val (hp.trans e)) (hs ▸ Fin.val_ne_of_ne hne) hw
        rw [hf, ho]
        omega
      · have hf : (⟨f.team, a.fit.own⟩ : Fin f.teams) = ⟨r.teamB.val, span.second⟩ := Fin.ext hs.symm
        apply endpoint_safe_of_schedule a t (peerReg mode) ⟨r.teamA.val, span.first⟩
          (congrArg Fin.val (hp.trans e)) (hs ▸ Fin.val_ne_of_ne hne.symm) hw
        rw [hf, ho]
        have symm (u v : Fin f.teams) : Routing.demand width u v = Routing.demand width v u := by
          by_cases he : u = v
          · subst v; rfl
          · simp [Routing.demand, he, Ne.symm he, min_comm u v, max_comm u v]
        rw [symm]
        omega
    cases mode <;> first | exact ep | trivial
  · cases mode <;> simp_all [remote,Role.addressSafe]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionReady.lean
section

/-!
# Actual bit acceptance on a scheduled native range

The only physical data test beyond the address and allocation conditions is the
sender's equality between the prepared source word and its exterior-link bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The destinations written in each active role fit and do not overlap the routing
frame, prefix table, or oriented-load table. Other regions need no allocation here. -/
def Range.scheduleSeparated (r : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (teams : ℕ) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧
      ∀ a, scheduleRead (readings pub) (readings m) teams a →
        a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a

/-- Every selected role and every genuine in-range offset has safe endpoint arithmetic.
This includes intermediate memory after all earlier updates in this range. -/
theorem Range.arithmeticSafe_of_tables {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} {r : Range w} (a : Schedule f width pub m)
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team)
    (sep : r.scheduleSeparated self pub m f.teams) : r.arithmeticSafe self pub m := by
  intro mode sel bits j hj t row _ _ _ hjreg
  have h11 : r.bank self 11 = r.width := rfl
  have hk : j ≤ (r.bank self 11).val := h11 ▸ hj.le
  have keep := rangeMemory_keepsSchedule (R := f.teams) mode pub (r.bank self) m bits j hk
    (fun d hd => h11 ▸ (sep mode sel d hd).1)
    (fun addr haddr d hd => h11 ▸ (sep mode sel d hd).2 addr haddr)
  have hjw : j < 2^w := hj.trans r.width.isLt
  apply Role.addressSafe_of_schedule (a.of_keeps keep) span self hs mode sel t row
  simpa only [hjreg, Fin.val_ofNat, Nat.mod_eq_of_lt hjw] using hj

/-- Address of the physical relay bit against which a data sender compares its origin,
computed from the ordinal and the real immutable offset tables. -/
def Range.senderAddress (r : Range w) (pub : Arg → Word w) (m : Memory w) (j : ℕ) : ℕ :=
  let p := readings pub
  let a := readings m
  let me := frameField p a 0
  let R := frameField p a 1
  let ordinal := r.ordinal.val+j
  routedAddress p a me (endpointRelay R me r.teamB.val ordinal) r.teamB.val (ordinal/(R-2))

/-- A sending data row must agree at every bit with the exterior endpoint words chosen
for this contraction. These are the actual fields tested by the native sender. -/
def Range.senderMatches (r : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w) : Prop :=
  r.selected self = some (some .sendData) → ∀ j < r.width.val,
    m (r.source.val+j) = m (r.senderAddress pub m j)

/-- A descriptor with either allowed kind always selects a well-defined action, including
a skipped action when the caller is neither of the two endpoints. -/
theorem Range.selected_of_kind (r : Range w) (self : Word w) (hk : r.kind = 0 ∨ r.kind = 1) :
    ∃ role, r.selected self = some role := by
  change ∃ role : Option Role, (if r.kind = 0 then
    (if self = r.teamA then (if r.teamA = r.teamB then some (some .sharedHere) else some (some .receiveA))
     else (if self = r.teamB then some (some .receiveB) else some none))
    else if r.kind = 1 then
      (if self = r.teamA then (if r.teamA = r.teamB then some (some .dataHere) else some (some .sendData))
       else (if self = r.teamB then some (some .receiveB) else some none))
    else none) = some role
  split_ifs <;> simp_all

private theorem sender_check {pub : Arg → Word w} {m : Memory w} {r : Range w}
    {self : Word w} {t : Bank w} {j : ℕ} (row : rangeBank t = r)
    (hj : j < r.width.val) (h16 : t 16 = Fin.ofNat _ j)
    (fit : r.source.val+r.width.val ≤ 2^w)
    (sel : r.selected self = some (some .sendData)) (hmatch : r.senderMatches self pub m) :
    m (t 12+t 16).val = m (endpointNat 10 pub t m) := by
  have src : (t 12).val = r.source.val := congrArg (fun (s : Range w) => s.source.val) row
  have peer : (t 10).val = r.teamB.val := congrArg (fun (s : Range w) => s.teamB.val) row
  have ord : (t 15).val = r.ordinal.val := congrArg (fun (s : Range w) => s.ordinal.val) row
  have cursor : (t 16).val = j := by rw [h16, Fin.val_ofNat, Nat.mod_eq_of_lt (hj.trans r.width.isLt)]
  rw [Fin.val_add, src, cursor, Nat.mod_eq_of_lt (by omega), endpointNat_eq]
  simpa only [ord, cursor, peer, Range.senderAddress] using hmatch sel j hj

/-- Concrete table bounds and disjoint destinations imply the exact row acceptance
hypothesis of the native forward interpreter, whenever the prescribed sender check holds. -/
theorem Range.allowed_of_tables {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} {r : Range w} (a : Schedule f width pub m)
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team)
    (kind : r.kind = 0 ∨ r.kind = 1) (sep : r.scheduleSeparated self pub m f.teams)
    (sourceFit : r.selected self = some (some .sendData) → r.source.val+r.width.val ≤ 2^w)
    (hmatch : r.senderMatches self pub m) (bits : ℕ → Bool) : r.allowed self pub m bits := by
  have safe := r.arithmeticSafe_of_tables a span self hs sep
  obtain ⟨role,select⟩ := r.selected_of_kind self kind
  refine ⟨role,select,?_⟩
  rintro mode rfl j hj t row team one zero cursor
  have harith := safe mode select bits j hj t row team one zero cursor
  cases mode with
  | sendData =>
    rw [rangeMemory_send] at harith ⊢
    exact ⟨harith, sender_check row hj cursor (sourceFit select) select hmatch⟩
  | receiveA | receiveB | dataHere | sharedHere => exact harith

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSafeAllocation.lean
section

/-! # Read-only schedule allocation and the exact sender acceptance condition -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Exclusive upper bound on the routing frame, cubic offsets and oriented totals. -/
def scheduleCeiling (pub : Arg → ℕ) (mem : ℕ → ℕ) (R : ℕ) : ℕ :=
  max (pub 0+26) (max (frameField pub mem 17+R^3) (frameField pub mem 18+R^2))

private theorem two_digits_lt {a b R : ℕ} (ha : a < R) (hb : b < R) : a*R+b < R^2 :=
  calc a*R+b < a*R+R := Nat.add_lt_add_left hb _
       _ = (a+1)*R := (Nat.succ_mul ..).symm
       _ ≤ R^2 := by simpa only [pow_two] using Nat.mul_le_mul_right R ha

/-- All actually addressed schedule words lie below the aggregate allocation bound. -/
theorem scheduleRead_lt_ceiling {pub : Arg → ℕ} {mem : ℕ → ℕ} {R a : ℕ}
    (hr : scheduleRead pub mem R a) : a < scheduleCeiling pub mem R := by
  rcases hr with ⟨i,hi,rfl⟩ | ⟨u,v,j,rfl⟩ | ⟨u,v,rfl⟩
  · unfold scheduleCeiling
    omega
  · have uv := two_digits_lt u.isLt v.isLt
    have span : (u.val*R+v.val)*R+j.val < R^3 :=
      calc (u.val*R+v.val)*R+j.val < (u.val*R+v.val)*R+R := Nat.add_lt_add_left j.isLt _
           _ = (u.val*R+v.val+1)*R := (Nat.succ_mul ..).symm
           _ ≤ R^3 := by simpa only [pow_succ R 2] using Nat.mul_le_mul_right R uv
    unfold tripleIndex scheduleCeiling
    omega
  · have uv := two_digits_lt u.isLt v.isLt
    unfold pairIndex scheduleCeiling
    omega

/-- Placing the written cell-input ranges after the routing tables establishes
disjointness for every intermediate lookup without any hypothesis about its execution. -/
theorem Range.scheduleSeparated_of_above (r : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (teams : ℕ)
    (bounds : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      scheduleCeiling (readings pub) (readings m) teams ≤ (r.bank self d).val ∧
        (r.bank self d).val+r.width.val ≤ 2^w) : r.scheduleSeparated self pub m teams := by
  intro mode sel d hd
  obtain ⟨lo, fit⟩ := bounds mode sel d hd
  exact ⟨fit, fun _ h => Or.inl ((scheduleRead_lt_ceiling h).trans_le lo)⟩

/-- Any accepted row forces the explicit physical sender checks, bit for bit. -/
theorem Range.senderMatches_of_allowed {r : Range w} {self : Word w} {pub : Arg → Word w}
    {m : Memory w} {bits : ℕ → Bool} (ok : r.allowed self pub m bits)
    (fit : r.selected self = some (some .sendData) → r.source.val+r.width.val ≤ 2^w) :
    r.senderMatches self pub m := by
  intro hs j hj
  obtain ⟨role, sel, permits⟩ := ok
  have hr : role = some .sendData := Option.some.inj (sel.symm.trans hs)
  let t := Function.update (r.bank self) (16 : Reg) (Fin.ofNat _ j)
  have row : rangeBank t = r := by cases r; rfl
  have permit := permits .sendData hr j hj t row rfl rfl rfl (Function.update_self ..)
  rw [rangeMemory_send] at permit
  have matchBit := permit.2
  have ht : (t 16).val = j := by rw [show t 16 = Fin.ofNat _ j from Function.update_self ..,
    Fin.val_ofNat, Nat.mod_eq_of_lt (hj.trans r.width.isLt)]
  have h12 : (t 12).val = r.source.val := rfl
  have h10 : (t 10).val = r.teamB.val := rfl
  have h15 : (t 15).val = r.ordinal.val := rfl
  rw [Fin.val_add, h12, ht, Nat.mod_eq_of_lt (by have := fit hs; omega), endpointNat_eq] at matchBit
  simpa only [Range.senderAddress, h10, h15, ht] using matchBit

/-- Under the checked schedule and numeric allocations, the sole remaining acceptance
condition is comparison with the prescribed source bits on a transmitting team. -/
theorem Range.allowed_iff_senderMatches {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} {r : Range w} (a : Schedule f width pub m)
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team)
    (kind : r.kind = 0 ∨ r.kind = 1) (sep : r.scheduleSeparated self pub m f.teams)
    (sourceFit : r.selected self = some (some .sendData) → r.source.val+r.width.val ≤ 2^w)
    (bits : ℕ → Bool) : r.allowed self pub m bits ↔ r.senderMatches self pub m :=
  ⟨fun h => Range.senderMatches_of_allowed h sourceFit, fun h =>
    r.allowed_of_tables a span self hs kind sep sourceFit h bits⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionScheduled.lean
section

/-! # The scheduled transmission ranges read from the native table image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- The stored pair widths, indexed by team numbers in the physical frame. -/
def tableWidth (l : TableLayout) (row : ℕ → TableRow) {R : ℕ} (teams : R = l.teams)
    (u v : Fin R) : ℕ :=
  l.widthMatrix row (u.cast teams) (v.cast teams)

/-- The actual row popped at the two word cursors, before any payload writes. -/
def tableRange {w : ℕ} (l : TableLayout) (m : Memory w) (i : ℕ) : Range w :=
  rangeAt m (cursorAt (Fin.ofNat _ l.records) 7 i) (cursorAt (Fin.ofNat _ l.ordinals) 1 i)

/-- The checked offset table, physical frame and the two-direction capacity of
each block supply the complete native transmission schedule. -/
theorem Schedule.of_table {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    Schedule f (tableWidth l row teams) pub m := by
  obtain ⟨tripleFit,pairFit⟩ := image.directoryFits al (readings pub) hf loaded
  rcases f with ⟨team,R,processors,literal,link,header,dst⟩
  change R = l.teams at teams
  subst R
  exact ⟨im,fit,image.addressTables al (readings pub) hf loaded,tripleFit,pairFit,
    fun v _ => capacity ⟨team,fit.own⟩ v⟩

private theorem addFieldVal {w : ℕ} (base : Word w) (k : ℕ) (h : base.val+k < 2^w) :
    (base + Fin.ofNat _ k).val = base.val+k := by
  rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^w), Nat.mod_eq_of_lt h]

private theorem cursorVal {w : ℕ} (base stride i : ℕ) (h : base + i*stride < 2^w) :
    (cursorAt (Fin.ofNat _ base : Word w) (Fin.ofNat _ stride) i).val = base + i*stride := by
  induction i with
  | zero =>
    simp only [cursorAt, zero_nsmul, add_zero, Nat.zero_mul] at h ⊢
    exact Nat.mod_eq_of_lt (by omega)
  | succ i ih =>
    rw [Nat.succ_mul] at h ⊢
    have prior := ih (by omega)
    rw [cursorAt, succ_nsmul, ← add_assoc]
    change (cursorAt (Fin.ofNat _ base : Word w) (Fin.ofNat _ stride) i + Fin.ofNat _ stride).val = _
    rw [addFieldVal _ _ (by omega), prior, Nat.add_assoc]

/-- After scheduling, the actual two-cursor load returns the kind, original
endpoint numbers, recorded bit length, and the newly computed ordinal for this row. -/
theorem tableRange_fields {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (initial : l.recordsMatch row before) {i : ℕ} (hi : i < l.count) :
    let r := tableRange l m i
    r.kind.val = (row i).kind ∧ r.teamA.val = (row i).first ∧ r.teamB.val = (row i).second ∧
      r.width.val = (row i).width ∧ r.ordinal.val = l.ordinal row i := by
  let base : Word w := cursorAt (Fin.ofNat _ l.records) 7 i
  let ord : Word w := cursorAt (Fin.ofNat _ l.ordinals) 1 i
  have hf : 7*i+l.records+3 < 2^w := al.address (l.contains_record hi (by decide : 3 < 7))
  have hb : base.val = 7*i+l.records := by
    have hfit : l.records + i*7 < 2^w := by omega
    calc
      base.val = l.records+i*7 := cursorVal l.records 7 i hfit
      _ = 7*i+l.records := by omega
  have ho : ord.val = l.ordinals+i := by
    have hfit : l.ordinals + i < 2^w := al.address (l.contains_offset (a := .ordinals) hi)
    calc
      ord.val = l.ordinals+i*1 := cursorVal l.ordinals 1 i (by simpa only [Nat.mul_one] using hfit)
      _ = l.ordinals+i := by rw [Nat.mul_one]
  have addr (k : ℕ) (hk : k ≤ 3) : (base + Fin.ofNat _ k).val = 7*i+l.records+k :=
    (addFieldVal base k (by omega)).trans (congrArg (· + k) hb)
  have record (k : ℕ) (hk : k ≤ 3) : readings m (7*i+l.records+k) = before (7*i+l.records+k) := by
    have h := l.contains_record hi (by omega : k < 7)
    exact image.outside _ (al.separate .records .widths _ (by decide) h)
      (al.separate .records .ordinals _ (by decide) h) (al.separate .records .offsets _ (by decide) h)
      (al.separate .records .used _ (by decide) h)
  change readings m base.val = _ ∧ readings m (base+Fin.ofNat _ 1).val = _ ∧ readings m (base+Fin.ofNat _ 2).val = _ ∧
    readings m (base+Fin.ofNat _ 3).val = _ ∧ readings m ord.val = _
  rw [addr 1 (by decide), addr 2 (by decide), addr 3 (by decide), ho,
    record 1 (by decide), record 2 (by decide), record 3 (by decide), image.ordinals i hi, hb]
  have keep := record 0 (by decide)
  simp only [Nat.add_zero] at keep
  exact ⟨keep.trans (initial i hi).1,(initial i hi).2.1,(initial i hi).2.2.1,(initial i hi).2.2.2,rfl⟩

/-- The kind actually loaded by the evaluator is one of the two legal word tags. -/
theorem tableRange_valid_kind {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before) {i : ℕ} (hi : i < l.count) :
    (tableRange l m i).kind = 0 ∨ (tableRange l m i).kind = 1 := by
  have kind := (tableRange_fields image al initial hi).1
  have bound := (rowsFit.labels i hi).1
  have oneFits : 1 < 2^w := by have := al.teamCount; have := al.teamsFit; omega
  rcases Nat.lt_or_ge (row i).kind 1 with h | h
  · exact Or.inl (Fin.ext (kind.trans (by omega : (row i).kind = 0)))
  · apply Or.inr
    apply Fin.ext
    rw [kind, Fin.val_one', Nat.mod_eq_of_lt oneFits]
    omega

/-- Each concrete two-cursor range in the physical scheduler output satisfies the
pair demand and word-space bounds used by every bit of the transmission scan. -/
theorem ScheduledRange.of_table {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before)
    (f : BroadcastFrame) (teams : f.teams = l.teams) {i : ℕ} (hi : i < l.count) :
    ScheduledRange f (tableWidth l row teams) (tableRange l m i) := by
  rcases f with ⟨team,R,processors,literal,link,header,dst⟩
  change R = l.teams at teams
  subst R
  let r := tableRange l m i
  obtain ⟨_,ha,hb,hw,ho⟩ := tableRange_fields image al initial hi
  have first : r.teamA.val < l.teams := ha ▸ (rowsFit.labels i hi).2.1
  have second : r.teamB.val < l.teams := hb ▸ (rowsFit.labels i hi).2.2
  let u : Fin l.teams := ⟨r.teamA.val,first⟩
  let v : Fin l.teams := ⟨r.teamB.val,second⟩
  have ne (h : r.teamA ≠ r.teamB) : (row i).first ≠ (row i).second :=
    fun e => h (Fin.ext (ha.trans (e.trans hb.symm)))
  have bound (h : r.teamA ≠ r.teamB) : r.ordinal.val + r.width.val ≤
      l.pairWidth row l.count (l.pairKey (row i).first (row i).second) := by
    rw [show r.ordinal.val = _ from ho, show r.width.val = _ from hw]
    exact l.ordinal_add_width_le row hi (ne h)
  refine ⟨first,second,?_,fun h => (bound h).trans
    ((l.pairWidth_le_sum row le_rfl _).trans rowsFit.widths.le)⟩
  intro h
  have huv : u ≠ v := fun e => h (Fin.ext (show u.val = v.val from congrArg Fin.val e))
  change _ ≤ Routing.demand (l.widthMatrix row) u v
  rw [Routing.demand, ite_eq_right huv]
  have mono : Monotone (@Fin.val l.teams) := fun _ _ e => e
  simpa only [TableLayout.widthMatrix, TableLayout.pairKey, mono.map_min, mono.map_max,
    show u.val = (row i).first from ha, show v.val = (row i).second from hb] using bound h

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionTableSafety.lean
section

/-! # Endpoint address safety throughout the actual sequence of memory updates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The routing read addresses themselves remain fixed if the frame fields are preserved. -/
theorem KeepsSchedule.sameReads {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') (a : ℕ) : scheduleRead pub m' R a ↔ scheduleRead pub m R a := by
  simp only [scheduleRead, keep.field (by decide : 17 ≤ 25), keep.field (by decide : 18 ≤ 25)]

/-- Immutability of the concrete schedule composes across successive ranges. -/
theorem KeepsSchedule.trans {pub : Arg → ℕ} {R : ℕ} {m m' m'' : ℕ → ℕ}
    (k : KeepsSchedule pub R m m') (k' : KeepsSchedule pub R m' m'') : KeepsSchedule pub R m m'' :=
  fun a ha => (k' a ((k.sameReads a).mpr ha)).trans (k a ha)

/-- The destination-separation certificate established at the beginning of the directory
still applies at any later memory with the same routing table. -/
theorem Range.scheduleSeparated_of_keeps {r : Range w} {self : Word w} {pub : Arg → Word w}
    {m m' : Memory w} {R : ℕ} (keep : KeepsSchedule (readings pub) R (readings m) (readings m'))
    (sep : r.scheduleSeparated self pub m R) : r.scheduleSeparated self pub m' R := by
  intro mode sel d hd
  obtain ⟨fit, away⟩ := sep mode sel d hd
  exact ⟨fit, fun a ha => away a ((keep.sameReads a).mp ha)⟩

private theorem keeps_after_range {r : Range w} {self : Word w} {pub : Arg → Word w}
    {m : Memory w} {R : ℕ} (sep : r.scheduleSeparated self pub m R) (bits : ℕ → Bool) :
    KeepsSchedule (readings pub) R (readings m) (readings (r.apply self pub m bits)) := by
  cases sel : r.selected self with
  | none => simp only [Range.apply, sel]; exact fun _ _ => rfl
  | some role =>
    cases role with
    | none => simp only [Range.apply, sel, finishedMemory]; exact fun _ _ => rfl
    | some mode =>
      change KeepsSchedule _ R _ (readings ((r.selected self).elim m (fun role =>
        finishedMemory role pub (r.bank self) m bits)))
      rw [sel]
      exact rangeMemory_keepsSchedule mode pub (r.bank self) m bits r.width.val le_rfl
        (fun d hd => (sep mode sel d hd).1) (fun a ha d hd => (sep mode sel d hd).2 a ha)

/-- The actual frame, offsets, and oriented load entries survive all earlier ranges,
including ranges that overwrite destinations many times. Only the written intervals
of a team that actually handles a range are required to avoid those arrays. -/
theorem tableMemory_keepsSchedule (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) (R k : ℕ)
    (sep : ∀ i < k, (rows i).scheduleSeparated self pub m R) :
    KeepsSchedule (readings pub) R (readings m) (readings (tableMemory rows self pub m bits k)) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    have prev := ih (fun i hi => sep i (by omega))
    exact prev.trans (keeps_after_range (Range.scheduleSeparated_of_keeps prev (sep k (by omega))) _)

/-- A numerical certificate for the entire sparse directory. Each row's addresses are
checked in the actual prefix memory. The schedule bounds need to be established just
once, before the first destination write. -/
theorem allTableArithmetic {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    (rows : ℕ → Range w) (self : Word w) {pub : Arg → Word w} {m : Memory w}
    (a : Schedule f width pub m) (hs : self.val = f.team) (count : ℕ)
    (spans : ∀ i < count, ScheduledRange f width (rows i))
    (sep : ∀ i < count, (rows i).scheduleSeparated self pub m f.teams) :
    ∀ bits : ℕ → ℕ → Bool, ∀ i < count,
      (rows i).arithmeticSafe self pub (tableMemory rows self pub m bits i) := by
  intro bits i hi
  have keep := tableMemory_keepsSchedule rows self pub m bits f.teams i
    (fun j hj => sep j (hj.trans hi))
  exact Range.arithmeticSafe_of_tables (a.of_keeps keep) (spans i hi) self hs
    (Range.scheduleSeparated_of_keeps keep (sep i hi))

/-- In the actual memory at the beginning of any directory row, the predicate consumed
by the native forward proof equals just its physical sender comparison. -/
theorem table_allowed_iff_senderMatches {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    (rows : ℕ → Range w) (self : Word w) {pub : Arg → Word w} {m : Memory w}
    (a : Schedule f width pub m) (hs : self.val = f.team) (count : ℕ)
    (spans : ∀ i < count, ScheduledRange f width (rows i))
    (kind : ∀ i < count, (rows i).kind = 0 ∨ (rows i).kind = 1)
    (sep : ∀ i < count, (rows i).scheduleSeparated self pub m f.teams)
    (sourceFit : ∀ i < count, (rows i).selected self = some (some .sendData) →
      (rows i).source.val+(rows i).width.val ≤ 2^w) (bits : ℕ → ℕ → Bool) {i : ℕ} (hi : i<count) :
    (rows i).allowed self pub (tableMemory rows self pub m bits i) (bits i) ↔
      (rows i).senderMatches self pub (tableMemory rows self pub m bits i) := by
  have keep := tableMemory_keepsSchedule rows self pub m bits f.teams i (fun j hj => sep j (hj.trans hi))
  exact Range.allowed_iff_senderMatches (a.of_keeps keep) (spans i hi) self hs (kind i hi)
    (Range.scheduleSeparated_of_keeps keep (sep i hi)) (sourceFit i hi) (bits i)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSenderStable.lean
section

/-!
# Sender acceptance is independent of preceding local choices

The sender reads an origin and an exterior input selected by an immutable routing table.
Only destination slots are writable during the sparse directory scan. Protecting those two
input regions fixes the acceptance of a sender row before any locally shared bits are guessed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM


variable {w : ℕ}

/-- For a data sender, the local team is the first endpoint and the second endpoint differs. -/
theorem Range.sender_endpoints {r : Range w} {self : Word w}
    (sel : r.selected self = some (some .sendData)) : self = r.teamA ∧ r.teamA ≠ r.teamB := by
  obtain ⟨hne, ha | hb⟩ := selected_remote sel (by trivial)
  · exact ⟨ha.1,hne⟩
  · exact (hne (show r.teamB = r.teamA from hb.2).symm).elim

/-- An immutable schedule gives the same physical address for an arbitrary fitted relay leg. -/
theorem KeepsSchedule.routedAddress {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') (teams : frameField pub m 1 = R)
    (u v y : Fin R) (q : ℕ) :
    routedAddress pub m' u v y q = routedAddress pub m u v y q := by
  have hfront : m' (tripleIndex (frameField pub m 17) R u v y) = m _ :=
    keep _ (.inr (.inl ⟨u,v,y,rfl⟩))
  have htotal : m' (pairIndex (frameField pub m 18) R v u) = m _ :=
    keep _ (.inr (.inr ⟨v,u,rfl⟩))
  simp only [BorderVNP.RoutingISA.routedAddress, legPosition, keep.field (by decide : 0 ≤ 25),
    keep.field (by decide : 1 ≤ 25), keep.field (by decide : 3 ≤ 25), keep.field (by decide : 4 ≤ 25),
    keep.field (by decide : 5 ≤ 25), keep.field (by decide : 17 ≤ 25),
    keep.field (by decide : 18 ≤ 25), teams, hfront, htotal]

/-- Any earlier writes outside the routing schedule leave the actual endpoint selected for
a sender at the same address, including the ordinal division and the cyclic relay choice. -/
theorem Range.senderAddress_of_keeps {r : Range w} {pub : Arg → Word w} {m m' : Memory w}
    {f : BroadcastFrame} (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (keep : KeepsSchedule (readings pub) f.teams (readings m) (readings m'))
    (self : Word w) (hs : self.val = f.team) (sel : r.selected self = some (some .sendData))
    (hB : r.teamB.val < f.teams) (j : ℕ) :
    r.senderAddress pub m' j = r.senderAddress pub m j := by
  obtain ⟨rfl, hd⟩ := r.sender_endpoints sel
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  let v : Fin f.teams := ⟨r.teamB.val,hB⟩
  have huv : u ≠ v := fun e => hd (Fin.ext (hs.trans (congrArg Fin.val e)))
  let z := Routing.relay fit.three huv (r.ordinal.val+j)
  have hrelay : endpointRelay f.teams f.team r.teamB.val (r.ordinal.val+j) = z.val :=
    endpointRelay_eq fit.three huv _
  have eq := keep.routedAddress im.2.1 u z v ((r.ordinal.val+j)/(f.teams-2))
  simpa only [Range.senderAddress, keep.field (by decide : 0 ≤ 25),
    keep.field (by decide : 1 ≤ 25), im.1, im.2.1, hrelay] using eq

/-- A protected address lies outside every destination interval actually written for
this descriptor and team. Unused destination fields are immaterial. -/
def Range.protectsCell (r : Range w) (self : Word w) (a : ℕ) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧
      (a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a)

private theorem Range.apply_protected {r : Range w} {self : Word w} {a : ℕ}
    (protect : r.protectsCell self a) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) :
    r.apply self pub m bits a = m a := by
  cases sel : r.selected self with
  | none => simp [Range.apply,sel]
  | some role =>
    cases role with
    | none => simp [Range.apply,sel,finishedMemory]
    | some mode =>
      simp only [Range.apply, sel, Option.elim_some, finishedMemory]
      exact rangeMemory_eq_of_outside mode pub (r.bank self) m bits r.width.val a
        (fun d hd => (protect mode sel d hd).1) (fun d hd => (protect mode sel d hd).2)

/-- A directory prefix preserves a protected source or exterior bit through the true
memory changes of every earlier incident row. -/
theorem tableMemory_protected (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) (k a : ℕ)
    (protect : ∀ i < k, (rows i).protectsCell self a) : tableMemory rows self pub m bits k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (Range.apply_protected (protect k (by omega)) pub _ _).trans (ih fun i hi => protect i (by omega))

/-- The sender constraints in the prefix memory equal the constraints on the original
literal/substitution and physical wire words when their two read addresses are protected. -/
theorem table_senderMatches_stable {f : BroadcastFrame} (rows : ℕ → Range w) (self : Word w)
    (pub : Arg → Word w) (m : Memory w) (bits : ℕ → ℕ → Bool) (k : ℕ)
    (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) (hs : self.val = f.team)
    (sep : ∀ i < k, (rows i).scheduleSeparated self pub m f.teams)
    (peer : (rows k).teamB.val < f.teams)
    (protect : (rows k).selected self = some (some .sendData) → ∀ j < (rows k).width.val,
      ∀ i < k, (rows i).protectsCell self ((rows k).source.val+j) ∧
        (rows i).protectsCell self ((rows k).senderAddress pub m j)) :
    (rows k).senderMatches self pub (tableMemory rows self pub m bits k) ↔
      (rows k).senderMatches self pub m := by
  have keep := tableMemory_keepsSchedule rows self pub m bits f.teams k sep
  apply forall_congr'
  intro sel
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [Range.senderAddress_of_keeps im fit keep self hs sel peer j,
    tableMemory_protected rows self pub m bits k ((rows k).source.val+j) (fun i hi => (protect sel j hj i hi).1),
    tableMemory_protected rows self pub m bits k ((rows k).senderAddress pub m j) (fun i hi => (protect sel j hj i hi).2)]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionImageDirectory.lean
section

/-! # Reading the scheduler's physical directory throughout transmission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM


variable {l : TableLayout} {row : ℕ → TableRow} {w : ℕ} {before : ℕ → ℕ} {m : Memory w}

private theorem frame_slot (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) {j : ℕ} (hj : j < 21) :
    (directoryFrame pub m (Fin.ofNat _ j)).val = before (l.frame + j) := by
  have inside := l.contains_offset (a := .frame) hj
  have hfit : l.frame + j < 2^w := al.address inside
  have addr := addFieldVal (pub 0) j (hf ▸ hfit)
  change readings m (pub 0 + Fin.ofNat _ j).val = _
  rw [addr,hf]
  exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
    (al.separate .frame .ordinals _ (by decide) inside)
    (al.separate .frame .offsets _ (by decide) inside) (al.separate .frame .used _ (by decide) inside)

/-- The count read by the transmission setup is the actual scheduler's record count. -/
theorem image_count (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    (directoryFrame pub m 13).val = l.count :=
  (frame_slot image al pub hf (j := 13) (by decide)).trans loaded.2.2.1

/-- The descriptor cursor starts at the base of the allocated seven-word records. -/
theorem image_records (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    directoryFrame pub m 12 = Fin.ofNat _ l.records := by
  have h : (directoryFrame pub m 12).val = l.records :=
    (frame_slot image al pub hf (j := 12) (by decide)).trans loaded.2.1
  rw [← h, Fin.ofNat_val_eq_self]

/-- The separate ordinal cursor starts at its allocated base. -/
theorem image_ordinals (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    directoryFrame pub m 20 = Fin.ofNat _ l.ordinals := by
  have h : (directoryFrame pub m 20).val = l.ordinals :=
    (frame_slot image al pub hf (j := 20) (by decide)).trans loaded.2.2.2.2.2.2
  rw [← h, Fin.ofNat_val_eq_self]

/-- Each local destination interval fits a machine word and excludes the descriptor
and ordinal arrays. A pure sender has no destination to check. -/
def Range.directorySeparated (r : Range w) (self : Word w) (l : TableLayout) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧ ∀ a, l.contains .records a ∨ l.contains .ordinals a →
      a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a

private theorem prefix_at (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (bits : ℕ → ℕ → Bool) (k : ℕ) (a : ℕ) (inside : l.contains .records a ∨ l.contains .ordinals a)
    (sep : ∀ i < k, (rows i).directorySeparated self l) :
    tableMemory rows self pub m bits k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tableMemory,Range.apply]
    have prior := ih (fun i hi => sep i (hi.trans k.lt_succ_self))
    cases sel : (rows k).selected self with
    | none => exact prior
    | some role =>
      cases role with
      | none => exact prior
      | some mode =>
        let r := rows k
        have h := sep k k.lt_succ_self mode sel
        exact (rangeMemory_eq_of_outside mode pub (r.bank self) _ _ r.width.val a
          (fun d hd => (h d hd).1) (fun d hd => (h d hd).2 a inside)).trans prior

/-- At every iteration the physical load from the current memory reads the original
seven record words and the ordinal installed by the scheduler. -/
theorem image_directory (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (sep : ∀ j < l.count, (tableRange l m j).directorySeparated (directoryFrame pub m 0) l)
    (bits : ℕ → ℕ → Bool) (i : ℕ) (hi : i < (directoryFrame pub m 13).val) :
    rangeAt (tableMemory (tableRange l m) (directoryFrame pub m 0) pub m bits i)
      (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = tableRange l m i := by
  rw [image_count image al pub hf loaded] at hi
  rw [image_records image al pub hf loaded, image_ordinals image al pub hf loaded]
  let base : Word w := cursorAt (Fin.ofNat _ l.records) 7 i
  let ord : Word w := cursorAt (Fin.ofNat _ l.ordinals) 1 i
  let M := tableMemory (tableRange l m) (directoryFrame pub m 0) pub m bits i
  have stay (a : ℕ) (h : l.contains .records a ∨ l.contains .ordinals a) : M a = m a :=
    prefix_at _ _ _ bits i a h (fun j hj => sep j (hj.trans hi))
  have fieldAddr (k : Fin 7) : l.contains .records (7*i+l.records+k.val) := l.contains_record hi k.isLt
  have baseVal : base.val = 7*i+l.records := by
    have room := al.address (fieldAddr 0)
    have bound : l.records+i*7 < 2^w := by omega
    exact (cursorVal l.records 7 i bound).trans (by omega)
  have first : M base.val = m base.val := by
    rw [baseVal]
    exact stay _ (Or.inl (by simpa using fieldAddr 0))
  have field (k : Fin 7) : M (base + Fin.ofNat _ k.val).val = m (base + Fin.ofNat _ k.val).val := by
    have addr := fieldAddr k
    have bound := al.address addr
    rw [addFieldVal base k.val (baseVal ▸ bound),baseVal]
    exact stay _ (Or.inl addr)
  have ordinal : M ord.val = m ord.val := by
    have inside := l.contains_offset (a := .ordinals) hi
    have bound : l.ordinals+i*1 < 2^w := by simpa only [TableLayout.base, Nat.mul_one] using al.address inside
    have val : ord.val = l.ordinals+i := (cursorVal l.ordinals 1 i bound).trans (by rw [Nat.mul_one])
    rw [val]
    exact stay _ (Or.inr inside)
  change rangeAt M base ord = rangeAt m base ord
  unfold rangeAt
  congr 1
  · exact field 1
  · exact field 2
  · exact field 3
  · exact field 4
  · exact field 5
  · exact field 6

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionAcross.lean
section

/-! # Cross-team consistency of native endpoint reads

The sender, relay and recipient may have different scratch states. The processor input
images share the same exterior variables, and the built scheduling tables assign both
ends of each physical block the same position.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission

variable {R r t d link inner n w header : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {width : Fin (R+1) → Fin (R+1) → ℕ}

/-- The actual routing frame for one team in the common physical wiring. -/
def Wiring.transferFrame (G : Wiring R r t d link inner n Edge) (team : Fin (R+1))
    (header dst : ℕ) : BroadcastFrame :=
  ⟨team, R+1, r, G.program.length+t, link, header, dst⟩

/-- A team memory at a read of a transmission or relay bit. Only the processor input,
the routing tables, and the fields naming these allocations need to survive. -/
structure TransferBank (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (width : Fin (R+1) → Fin (R+1) → ℕ)
    (w header : ℕ) (team : Fin (R+1)) where
  /-- Native public arguments. -/
  pub : Arg → Word w
  /-- The team's current native memory. -/
  mem : Memory w
  /-- Scratch base for the substituted row pin. -/
  ibase : ℕ
  /-- Scratch base for the original pin. -/
  hbase : ℕ
  /-- Advice pin base. -/
  starbase : ℕ
  /-- Scratch destination of the common prefix. -/
  dst : ℕ
  /-- The inputs at their actual processor addresses. -/
  physical : (G.processorFields team pin ext ibase hbase starbase).ContainsInput mem
  /-- The populated schedule and its capacity in the allocated physical link. -/
  schedule : Schedule (G.transferFrame team header dst) width pub mem

private theorem hop_relay {N : ℕ} {h : 2 < N} {a : Fin N → Fin N → ℕ} {u v : Fin N}
    (p : Routing.Hop h a u v) :
    ∃ hd : u ≠ p.1, Routing.relay h hd p.2.val = v := by
  have hp := p.2.property
  by_cases hd : u ≠ p.1
  · simp only [Routing.pairBits, dite_eq_left hd] at hp
    exact ⟨hd, (Finset.mem_filter.mp hp).2⟩
  · simp only [Routing.pairBits, dite_eq_right hd, Finset.notMem_empty] at hp

/-- Reading the scheduled position at the logical endpoint and at the intermediate
team yields the same word of the shared physical exterior assignment. -/
theorem TransferBank.leg_read_swap {u v : Fin (R+1)}
    (A : TransferBank G pin ext width w header u) (B : TransferBank G pin ext width w header v)
    {h : 2 < R+1} (bit : Routing.Hop h width u v) :
    A.mem (routedAddress (readings A.pub) (readings A.mem) u v bit.1 (bit.2.val / (R+1-2))) =
      B.mem (routedAddress (readings B.pub) (readings B.mem) u v bit.1 (bit.2.val / (R+1-2))) := by
  obtain ⟨hd, eq⟩ := hop_relay bit
  have hvu : v ≠ u := eq ▸ (Routing.relay_ne_endpoints h hd bit.2.val).1
  have hval : v.val ≠ u.val := fun e => hvu (Fin.ext e)
  let pos := (Routing.legEquiv h width u v bit).val + header +
    (if v < u then Routing.legLoad h width v u else 0)
  have hc := A.schedule.capacity v hval
  change header + Routing.legLoad h width u v + Routing.legLoad h width v u ≤ link*r at hc
  have hp : pos < r*link := by
    have hl := (Routing.legEquiv h width u v bit).isLt
    dsimp only [pos]
    rw [Nat.mul_comm r link]
    split <;> omega
  obtain ⟨a0, a1, _, a3, a4, a5, _⟩ := A.schedule.frame
  obtain ⟨b0, b1, _, b3, b4, b5, _⟩ := B.schedule.frame
  have pa : legPosition (readings A.pub) (readings A.mem) u v bit.1 (bit.2.val/(R+1-2)) = pos :=
    (A.schedule.table.legPosition_eq bit).trans (by rw [a5]; rfl)
  have pb : legPosition (readings B.pub) (readings B.mem) u v bit.1 (bit.2.val/(R+1-2)) = pos :=
    (B.schedule.table.legPosition_eq bit).trans (by rw [b5]; rfl)
  simp only [routedAddress, a0, a1, a3, a4, b0, b1, b3, b4, pa, pb,
    Wiring.transferFrame, ite_true, ite_eq_right hval]
  exact G.read_exterior_swap u v hvu.symm pin ext A.ibase A.hbase A.starbase
    B.ibase B.hbase B.starbase A.mem B.mem A.physical B.physical ⟨pos,hp⟩

/-- A relay that passes its equality test transmits the same word to the two
logical endpoints at their separately computed local addresses. -/
theorem TransferBank.hop_read_eq {u v : Fin (R+1)} {h : 2 < R+1} (bit : Routing.Hop h width u v)
    (A : TransferBank G pin ext width w header u) (V : TransferBank G pin ext width w header v)
    (B : TransferBank G pin ext width w header bit.1)
    (checked : RelayWordAgrees (readings V.pub) (readings V.mem) u v bit.1 (bit.2.val / (R+1-2))) :
    A.mem (routedAddress (readings A.pub) (readings A.mem) u v bit.1 (bit.2.val / (R+1-2))) =
      B.mem (routedAddress (readings B.pub) (readings B.mem) bit.1 v u (bit.2.val / (R+1-2))) :=
  (A.leg_read_swap V bit).trans <| (Fin.ext checked.1).trans
    (B.leg_read_swap V (Routing.otherHop h width bit)).symm

/-- The word read by the actual endpoint register program on a descriptor bit. -/
theorem TransferBank.endpoint_eq {u z : Fin (R+1)} (hd : u ≠ z)
    (A : TransferBank G pin ext width w header u) (B : TransferBank G pin ext width w header z)
    {h : 2 < R+1} {j : ℕ} (bound : j < Routing.demand width u z)
    (V : TransferBank G pin ext width w header (Routing.relay h hd j))
    (checked : RelayWordAgrees (readings V.pub) (readings V.mem) u (Routing.relay h hd j) z (j / (R+1-2)))
    (pA pB : Reg) (sA sB : Bank w) (ha : (sA pA).val = z.val) (hb : (sB pB).val = u.val)
    (oa : (sA 15).val + (sA 16).val = j) (ob : (sB 15).val + (sB 16).val = j) :
    A.mem (endpointNat pA A.pub sA A.mem) = B.mem (endpointNat pB B.pub sB B.mem) := by
  let bit : Routing.Hop h width u (Routing.relay h hd j) :=
    ⟨z, ⟨j, by simp [Routing.pairBits, hd, bound]⟩⟩
  have eq := TransferBank.hop_read_eq bit A V B checked
  obtain ⟨a0, a1, _⟩ := A.schedule.frame
  obtain ⟨b0, b1, _⟩ := B.schedule.frame
  simp only [endpointNat_eq, a0, a1, b0, b1, Wiring.transferFrame, ha, hb, oa, ob,
    endpointRelay_eq h hd, endpointRelay_eq h hd.symm, ← Routing.relay_swap h hd j]
  exact eq

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionLegCapacity.lean
section

/-! # Capacity of the two-hop schedule of the actual descriptor table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset Filter VPVNP.BurstRAM

/-- Bit width charged to this team's exterior budget by one descriptor. A
co-located pair is processed locally, and hence has zero exterior width. -/
def TableRow.exteriorWidth (r : TableRow) (u : ℕ) : ℕ :=
  if r.first ≠ r.second ∧ (r.first = u ∨ r.second = u) then r.width else 0

private theorem index_injective {R a b c d : ℕ} (hb : b < R) (hd : d < R)
    (h : a*R+b = c*R+d) : a = c ∧ b = d := by
  have smaller {x y p q : ℕ} (hxy : x < y) (hp : p < R) : x*R+p < y*R+q := by
    have h := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hxy)
    rw [Nat.succ_mul] at h
    omega
  have eq : a = c := by
    rcases lt_trichotomy a c with hlt | eq | hgt
    · exact False.elim ((smaller (q := d) hlt hb).ne h)
    · exact eq
    · exact False.elim ((smaller (q := b) hgt hd).ne h.symm)
  subst c
  exact ⟨rfl,by omega⟩

/-- A valid row-major pair key identifies precisely one unordered pair. -/
theorem TableLayout.pairKey_eq_iff (l : TableLayout) {a b c d : ℕ}
    (ha : a < l.teams) (hb : b < l.teams) (hc : c < l.teams) (hd : d < l.teams) :
    l.pairKey a b = l.pairKey c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    obtain ⟨lo,hi⟩ := index_injective (max_lt ha hb) (max_lt hc hd) h
    change min a b = min c d at lo
    omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · simp only [TableLayout.pairKey, min_comm, max_comm]

private theorem demand_rows (l : TableLayout) (row : ℕ → TableRow)
    (labels : ∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) (u v : Fin l.teams) :
    Routing.demand (l.widthMatrix row) u v = ∑ i ∈ range l.count,
      if (row i).first ≠ (row i).second ∧
        ((row i).first = u.val ∧ (row i).second = v.val ∨ (row i).first = v.val ∧ (row i).second = u.val)
      then (row i).width else 0 := by
  by_cases e : u = v
  · subst v
    rw [Routing.demand, ite_eq_left rfl]
    symm
    apply sum_eq_zero
    intro i _
    split
    next h => exact False.elim (h.1 ((h.2.elim id id).1.trans (h.2.elim id id).2.symm))
    next => rfl
  · have mono : Monotone (@Fin.val l.teams) := fun _ _ h => h
    simp only [Routing.demand, ite_eq_right e, TableLayout.widthMatrix, TableLayout.pairWidth,
      mono.map_min, mono.map_max]
    apply sum_congr rfl
    intro i hi
    obtain ⟨ha,hb⟩ := labels i (mem_range.mp hi)
    simp only [← show l.pairKey u.val v.val = min u.val v.val*l.teams+max u.val v.val from rfl,
      l.pairKey_eq_iff ha hb u.isLt v.isLt]

private theorem row_width_sum {R : ℕ} (r : TableRow) (u : Fin R) (ha : r.first < R) (hb : r.second < R) :
    (∑ v : Fin R, if r.first ≠ r.second ∧
      (r.first = u.val ∧ r.second = v.val ∨ r.first = v.val ∧ r.second = u.val)
      then r.width else 0) = r.exteriorWidth u := by
  by_cases eq : r.first = r.second
  · simp [eq, TableRow.exteriorWidth]
  simp only [TableRow.exteriorWidth, ne_eq, eq, not_false_eq_true, true_and]
  by_cases a : r.first = u.val
  · have b : r.second ≠ u.val := fun h => eq (a.trans h.symm)
    let t : Fin R := ⟨r.second,hb⟩
    have partner (v : Fin R) : r.second = v.val ↔ v = t :=
      ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
    simp [a, b, partner]
  · by_cases b : r.second = u.val
    · let t : Fin R := ⟨r.first,ha⟩
      have partner (v : Fin R) : r.first = v.val ↔ v = t :=
        ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
      simp [a, b, partner]
    · simp [a, b]

/-- Summing the table-driven demand over all partners counts every incident
nonlocal descriptor once, with its entire width, and counts local rows zero times. -/
theorem TableLayout.demand_sum_eq (l : TableLayout) (row : ℕ → TableRow)
    (labels : ∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) (u : Fin l.teams) :
    ∑ v, Routing.demand (l.widthMatrix row) u v = ∑ i ∈ range l.count, (row i).exteriorWidth u := by
  simp_rw [demand_rows l row labels]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact row_width_sum _ _ (labels i (mem_range.mp hi)).1 (labels i (mem_range.mp hi)).2

/-- At the manuscript's rounded link scale, the actual per-team widths of the
descriptor table guarantee room for the common prefix and both directions of
every physical block. The threshold precedes the team count and table. -/
theorem eventually_table_leg_capacity {α ξ : ℝ} (hξ : 0 ≤ ξ) (gap : ξ+2*α < 1/25) :
    ∀ᶠ n : ℕ in atTop, ∀ (l : TableLayout) (row : ℕ → TableRow),
      (∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) → ∀
      (hR : 2 < l.teams) (f : BroadcastFrame), 1 ≤ f.processors →
      (l.teams : ℝ) ≤ (n : ℝ) ^ (2*α) → (f.header : ℝ) ≤ f.processors * (n : ℝ) ^ (24/25 : ℝ) →
      f.link = TeamScales.link ξ l.teams n →
      (∀ u : Fin l.teams, ∑ i ∈ range l.count, (row i).exteriorWidth u ≤
        TeamScales.exterior ξ f.processors n / 64) →
      ∀ u v, f.header + Routing.legLoad hR (l.widthMatrix row) u v +
        Routing.legLoad hR (l.widthMatrix row) v u ≤ f.capacity := by
  filter_upwards [Routing.eventually_fit_block hξ gap] with n h
  intro l row labels hR f procs teams header link budget u v
  have widthBudget (x : Fin l.teams) := (l.demand_sum_eq row labels x).le.trans (budget x)
  simpa only [BroadcastFrame.capacity, link, Nat.mul_comm f.processors] using
    h f.processors l.teams f.header hR procs teams header (l.widthMatrix row) widthBudget u v

/-- At every sufficiently large length, the actual memory image supplies the endpoint
schedule, both addresses of the relay traversal, and the fitted span of every native
row. Only the descriptor widths enter the incident exterior budget. -/
theorem eventually_table_schedule {α ξ : ℝ} (hξ : 0 ≤ ξ) (gap : ξ+2*α < 1/25) :
    ∀ᶠ n : ℕ in atTop, ∀ (w : ℕ) (l : TableLayout) (row : ℕ → TableRow)
      (before : ℕ → ℕ) (pub : Arg → Word w) (m : Memory w) (f : BroadcastFrame)
      (teams : f.teams = l.teams),
      l.Image row before (readings m) → l.Allocated w → l.RowsFit w row → l.recordsMatch row before →
      (pub 0).val = l.frame → l.frameFields before → f.At (readings pub) (readings m) →
      f.Fits w (pub 0).val → (l.teams : ℝ) ≤ (n : ℝ) ^ (2*α) →
      (f.header : ℝ) ≤ f.processors * (n : ℝ) ^ (24/25 : ℝ) → f.link = TeamScales.link ξ l.teams n →
      (∀ u : Fin l.teams, ∑ i ∈ range l.count, (row i).exteriorWidth u ≤
        TeamScales.exterior ξ f.processors n / 64) →
      Transmission.Schedule f (Transmission.tableWidth l row teams) pub m ∧
      RelayRooms w l.teams (fun u y => l.partnerLength row u f.team y) (readings pub) (readings m) f.team ∧
      ∀ i < l.count, Transmission.ScheduledRange f (Transmission.tableWidth l row teams)
        (Transmission.tableRange l m i) := by
  filter_upwards [eventually_table_leg_capacity hξ gap] with n cap
  intro w l row before pub m f teams image al rowsFit initial hf loaded im fit scale head link budget
  have capacity := cap l row (fun i hi => (rowsFit.labels i hi).2) al.teamCount f fit.procs scale head link budget
  exact ⟨Transmission.Schedule.of_table image al pub hf loaded f im fit teams capacity,
    image.relayRooms al (readings pub) hf loaded f im fit capacity,
    fun _ hi => Transmission.ScheduledRange.of_table image al rowsFit initial f teams hi⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionBudget.lean
section

/-! # Uniform time constants for reading public ranges and their incident bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- An unrelated team pays only the descriptor overhead; an incident team scans its width
once even if both endpoints are local. -/
def Range.incident (row : Range w) (team : Word w) : ℕ :=
  if team = row.teamA ∨ team = row.teamB then row.width.val else 0

/-- The longest single-bit handler, including the full addressed two-hop calculation,
fits in a fixed 256-slot budget. -/
theorem bitCode_budget (mode : Role) : mode.bitCode.slots+2 ≤ 256 := by cases mode <;> decide

/-- Executing the payload on one team costs a constant times its incident bit width. -/
theorem Range.teamCost_le (row : Range w) (team : Word w) : row.teamCost team ≤ 256*row.incident team := by
  by_cases h : team = row.teamA ∨ team = row.teamB
  · rw [Range.teamCost,Range.incident,ite_eq_left h]
    cases row.selected team with
    | none => exact Nat.zero_le _
    | some role =>
      cases role with
      | none => exact Nat.zero_le _
      | some mode =>
        exact (Nat.mul_le_mul_left _ (bitCode_budget mode)).trans_eq (Nat.mul_comm ..)
  · have ha : team ≠ row.teamA := fun he => h (.inl he)
    have hb : team ≠ row.teamB := fun he => h (.inr he)
    have hs : row.selected team =
        if row.kind = 0 then some none else if row.kind = 1 then some none else none := by
      change (if row.kind = 0 then
        (if team = row.teamA then (if row.teamA=row.teamB then some (some Role.sharedHere) else some (some Role.receiveA))
         else if team=row.teamB then some (some Role.receiveB) else some none) else
         if row.kind=1 then (if team=row.teamA then (if row.teamA=row.teamB then some (some Role.dataHere) else some (some Role.sendData))
          else if team=row.teamB then some (some Role.receiveB) else some none) else none) = _
      simp [ha,hb]
    rw [Range.teamCost,hs,Range.incident,ite_eq_right h]
    split <;> first | rfl | split <;> rfl

/-- The concrete bound used when inserting the transmission fragment into the team clock.
It is linear in the number of public records plus the incident bit width at this team. -/
theorem directory_tick_bound (rows : ℕ → Range w) (team : Word w) (count : ℕ) :
    setup.slots + (20+decision.depth)*count +
      (∑ i ∈ Finset.range count, (rows i).teamCost team) + 1 ≤
      256*(1+count+∑ i ∈ Finset.range count, (rows i).incident team) := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range count) => (rows i).teamCost_le team)
  rw [← Finset.mul_sum] at h
  have hs : setup.slots + 1 ≤ 256 := by decide
  have hd : 20+decision.depth ≤ 256 := by decide
  have ht := Nat.mul_le_mul_right count hd
  omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSenderWords.lean
section

/-! # Multiplicity and runtime after scheduling the transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The finite words indexed by the actual locally shared slots that pass every
remote source/link comparison. Intermediate memories are obtained by the canonical
decoder; the predicate contains no machine-run or permittedness hypotheses. -/
def SenderWords (rows : ℕ → Range w) (pub : Arg → Word w) (m : Memory w) :=
  let team := directoryFrame pub m 0
  let count := (directoryFrame pub m 13).val
  {b : Fin (choiceOffset rows team count) → Bool // ∀ i < count,
    (rows i).senderMatches team pub (tableMemory rows team pub m (decodeChoices rows team (List.ofFn b)) i)}

/-- The checked scheduler and destination allocations reduce the finite assignment
domain to the explicit physical sender comparisons. Each passing word has exactly
one history, realizes its decoded memory fold with positive signs, and pays only for
incident bits in addition to the public directory scan. -/
theorem scheduled_sender_equiv {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (a : Schedule f width pub m)
    (spans : ∀ i < (directoryFrame pub m 13).val, ScheduledRange f width (rows i))
    (kind : ∀ i < (directoryFrame pub m 13).val, (rows i).kind = 0 ∨ (rows i).kind = 1)
    (sep : ∀ i < (directoryFrame pub m 13).val,
      (rows i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (sourceFit : ∀ i < (directoryFrame pub m 13).val,
      (rows i).selected (directoryFrame pub m 0) = some (some .sendData) →
        (rows i).source.val+(rows i).width.val ≤ 2^w)
    (table : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i) :
    let team := directoryFrame pub m 0
    let count := (directoryFrame pub m 13).val
    ∃ E : SenderWords rows pub m ≃ TableReturn pub macros s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
      (E b).val.2.2 = tableMemory rows team pub m (decodeChoices rows team (List.ofFn b.val)) count ∧
      traceCost (E b).val.1 ≤ 256*(1+count+∑ i ∈ Finset.range count, (rows i).incident team) ∧
      ∀ e ∈ (E b).val.1, e.sign = .plus := by
  let team := directoryFrame pub m 0
  let count := (directoryFrame pub m 13).val
  have ht : team.val = f.team := by simpa [team,directoryFrame,frameField,readings] using a.frame.1
  have hs := allTableArithmetic rows team a ht count spans sep
  have ok (b : SenderWords rows pub m) :
      ∀ i < count, (rows i).allowed team pub (tableMemory rows team pub m
        (decodeChoices rows team (List.ofFn b.val)) i) (decodeChoices rows team (List.ofFn b.val) i) :=
    fun i hi => (table_allowed_iff_senderMatches rows team a ht count spans kind sep sourceFit _ hi).mpr (b.property i hi)
  let H (b : Fin (choiceOffset rows team count) → Bool) := List.ofFn b
  have round (b : Fin (choiceOffset rows team count) → Bool) :
      tableChoiceBits rows team (decodeChoices rows team (H b)) count = H b :=
    tableChoiceBits_decodeChoices rows team (H b) List.length_ofFn
  let equiv : SenderWords rows pub m ≃ PermittedWords rows pub m := Equiv.subtypeEquivRight fun b => by
    constructor
    · intro matchBits
      exact ⟨decodeChoices rows team (H b), ok ⟨b,matchBits⟩, round b⟩
    · rintro ⟨bits,permit,stream⟩ i hi
      apply (table_allowed_iff_senderMatches rows team a ht count spans kind sep sourceFit _ hi).mp
      rw [← stream]
      exact (decodeChoices_allowed rows team pub m bits count i hi).mpr (permit i hi)
  obtain ⟨E, guesses⟩ := table_return_equiv rows pub macros m s table hs
  refine ⟨equiv.trans E, fun b => ?_⟩
  have stream := guesses (equiv b)
  change (E (equiv b)).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val at stream
  obtain ⟨mem,cost,signs⟩ := table_return_effects rows pub macros m s
    (decodeChoices rows team (H b.val)) (table _) (ok b) (E (equiv b)) (stream.trans (round b.val).symm)
  exact ⟨stream,mem,cost.trans (directory_tick_bound ..),signs⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionImageReturns.lean
section

/-! # Physical transmission histories for the actual scheduler image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- On the physical table constructed by the scheduler, returns of the complete
transmission program are in bijection with the locally guessed slot words whose
remote sends match the true source and link words. The scheduler image supplies
the directory reads and every endpoint address calculation. -/
theorem image_sender_equiv {w : ℕ} {l : TableLayout} {row : ℕ → TableRow}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m))
    (al : l.Allocated w) (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (frame : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (directory : ∀ i < l.count,
      (tableRange l m i).directorySeparated (directoryFrame pub m 0) l)
    (sep : ∀ i < l.count,
      (tableRange l m i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (sourceFit : ∀ i < l.count,
      (tableRange l m i).selected (directoryFrame pub m 0) = some (some .sendData) →
        (tableRange l m i).source.val+(tableRange l m i).width.val ≤ 2^w) :
    let team := directoryFrame pub m 0
    let rows := tableRange l m
    ∃ E : SenderWords rows pub m ≃ TableReturn pub macros s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
      (E b).val.2.2 = tableMemory rows team pub m (decodeChoices rows team (List.ofFn b.val)) l.count ∧
      traceCost (E b).val.1 ≤ 256*(1+l.count+∑ i ∈ Finset.range l.count, (rows i).incident team) ∧
      ∀ e ∈ (E b).val.1, e.sign = .plus := by
  let rows := tableRange l m
  have count := image_count image al pub hf loaded
  have inside {i : ℕ} (hi : i < (directoryFrame pub m 13).val) : i < l.count := count ▸ hi
  have a := Schedule.of_table image al pub hf loaded f frame fit teams capacity
  have h := scheduled_sender_equiv rows pub macros m s a
    (fun _ hi => ScheduledRange.of_table image al rowsFit initial f teams (inside hi))
    (fun _ hi => tableRange_valid_kind image al rowsFit initial (inside hi))
    (fun i hi => sep i (inside hi)) (fun i hi => sourceFit i (inside hi))
    (image_directory image al pub hf loaded directory)
  simpa only [count] using h

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end
