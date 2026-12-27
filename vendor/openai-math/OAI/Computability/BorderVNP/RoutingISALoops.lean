-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.TransmissionExteriorWire
import Mathlib.Tactic.IntervalCases
import OAI.Computability.BorderVNP.RoutingISAAddress

-- OAI/Computability/BorderVNP/TransmissionScan.lean
section

/-! # Executing one whole physical bit interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ}

/-- The five nonempty roles for a team in a range. -/
inductive Role where
  | sharedHere | dataHere | sendData | receiveA | receiveB
  deriving DecidableEq

/-- Fixed bit code selected for each role. -/
def Role.bitCode : Role → Code
  | .sharedHere => localShared
  | .dataHere => localData
  | .sendData => send
  | .receiveA => receive 10 13
  | .receiveB => receive 9 14

/-- The expected memory update for one physical bit. Only the co-located shared case
takes a free bit; sendData is a check and changes no memory. -/
def Role.output (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) (b : Bool) : Memory w :=
  match mode with
  | .sharedHere => let v := if b then s 1 else s 2; write s (write s m 13 v) 14 v
  | .dataHere => write s m 14 (m (s 12+s 16).val)
  | .sendData => m
  | .receiveA => write s m 13 (m (endpointNat 10 pub s m))
  | .receiveB => write s m 14 (m (endpointNat 9 pub s m))

/-- Numeric safety of endpoint arithmetic and, for a data sender, agreement of the live
link bit with the actual prescribed source. -/
def Role.permits (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Prop :=
  let safe := fun peer => (endpoint peer).safeReadOnly w (readings pub) (readings m) (readings s)
  match mode with
  | .sharedHere | .dataHere => True
  | .sendData => safe 10 ∧ m (s 12+s 16).val = m (endpointNat 10 pub s m)
  | .receiveA => safe 10
  | .receiveB => safe 9

/-- The endpoint formula depends only on the indicated peer, ordinal, current offset, and
the true memory frame and address directory. Scratch words never select a physical wire. -/
theorem endpointNat_eq (peer : Reg) (pub : Arg → Word w) (s : Bank w) (m : Memory w) :
    endpointNat peer pub s m =
      let p := readings pub
      let a := readings m
      let self := frameField p a 0
      let R := frameField p a 1
      let ordinal := (s 15).val + (s 16).val
      routedAddress p a self (endpointRelay R self (s peer).val ordinal)
        (s peer).val (ordinal / (R-2)) := by
  simp [endpointNat,endpoint,Code.block,Code.evalNat,readings,endpointAddress_evalNat,addressOp]

private theorem output_sameRange (mode : Role) (pub : Arg → Word w) {s t : Bank w}
    (m : Memory w) (b : Bool) (h : sameRange s t) : mode.output pub t m b = mode.output pub s m b := by
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h12 := h 12 (by decide)
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  have h15 := h 15 (by decide)
  have h16 := h 16 (by decide)
  cases mode <;> simp_all only [Role.output,write,endpointNat_eq]

/-- A selected bit handler realizes exactly the memory update at constant cost. -/
theorem role_runs (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (ok : mode.permits pub s m) :
    ∃ es t, Runs pub macros mode.bitCode s m es t (mode.output pub s m b) ∧
      traceCost es ≤ mode.bitCode.slots ∧ sameRange s t := by
  have get {es t mt} (h : Runs pub macros mode.bitCode s m es t mt) :
      traceCost es ≤ mode.bitCode.slots ∧ sameRange s t := by
    exact ⟨h.cost_le_slots (by cases mode <;> decide), h.sameRange (by cases mode <;> decide)⟩
  cases mode with
  | sharedHere =>
    obtain ⟨es,t,r,_⟩ := localShared_runs pub macros s m b
    exact ⟨es,t,r,get r⟩
  | dataHere =>
    obtain ⟨es,t,r,_⟩ := localData_runs pub macros s m
    exact ⟨es,t,r,get r⟩
  | receiveA =>
    obtain ⟨es,t,r,_⟩ := receive_runs pub macros 10 13 (by decide) s m ok
    exact ⟨es,t,r,get r⟩
  | receiveB =>
    obtain ⟨es,t,r,_⟩ := receive_runs pub macros 9 14 (by decide) s m ok
    exact ⟨es,t,r,get r⟩
  | sendData =>
    obtain ⟨es,t,r⟩ := (send_runs_iff pub macros s m ok.1).mpr ok.2
    exact ⟨es,t,r,get r⟩

/-- Expected memory states while processing a range, with the independent local-wire
bits specified by their offset. -/
def rangeMemory (mode : Role) (pub : Arg → Word w) (s : Bank w) (initial : Memory w)
    (bits : ℕ → Bool) : ℕ → Memory w
  | 0 => initial
  | j+1 => mode.output pub (Function.update s 16 (Fin.ofNat _ j)) (rangeMemory mode pub s initial bits j) (bits j)

/-- Scanning an incident range realizes its ordered sequence of updates with one comparison
and one increment per bit, plus its constant-cost bit handler. -/
theorem scan_runs (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) (hone : s 1 = 1) (hzero : s 16 = 0)
    (ok : ∀ j < (s 11).val, ∀ t, sameRange (Function.update s 16 (Fin.ofNat _ j)) t →
      mode.permits pub t (rangeMemory mode pub s m bits j)) :
    ∃ es t, Runs pub macros (scan mode.bitCode) s m es t
        (rangeMemory mode pub s m bits (s 11).val) ∧
      sameRange (Function.update s 16 (s 11)) t ∧
      traceCost es ≤ (s 11).val * (mode.bitCode.slots+2)+1 := by
  let Inv := fun j (t : Bank w) mt =>
    sameRange (Function.update s 16 (Fin.ofNat _ j)) t ∧ mt = rangeMemory mode pub s m bits j ∧ j ≤ (s 11).val
  have fields j t mt (h : Inv j t mt) : (t 16).val = j ∧ (t 11).val = (s 11).val := by
    have hfit := h.2.2.trans_lt (s 11).isLt
    simp only [h.1 16 (by decide),h.1 11 (by decide), Function.update_self, Function.update_of_ne (by decide : (11 : Reg) ≠ 16),
      Fin.val_ofNat,Nat.mod_eq_of_lt hfit,and_self]
  have step j (hj : j < (s 11).val) t mt (h : Inv j t mt) :
      ∃ es z mz, Runs pub macros (.seq mode.bitCode (.binary .add 16 16 1)) t mt es z mz ∧
        Inv (j+1) z mz ∧ traceCost es ≤ mode.bitCode.slots + 1 := by
    rcases h with ⟨ht,rfl,hj'⟩
    obtain ⟨es,u,ru,cost,low⟩ := role_runs mode pub macros t _ (bits j) (ok j hj t ht)
    let mz := mode.output pub t (rangeMemory mode pub s m bits j) (bits j)
    let z := Function.update u 16 (u 16 + u 1)
    have inc : Runs pub macros (.binary .add 16 16 1) u mz [tick w] z mz := Runs.localStep _ rfl rfl
    refine ⟨_,z,mz,.seq ru inc, ⟨?_,?_,hj⟩,?_⟩
    · intro i hi
      by_cases he : i = 16
      · subst i
        simp only [z, Function.update_self, low 1 (by decide), low 16 (by decide), ht 1 (by decide), ht 16 (by decide),Function.update_of_ne (by decide : (1 : Reg) ≠ 16),hone]
        exact Fin.ext (Nat.add_mod ..).symm
      · simp [z,he,low i hi,ht i hi]
    · exact output_sameRange _ _ _ _ ht
    · rw [cost_append]; exact Nat.add_le_add_right cost 1
  have init : Inv 0 s m := ⟨fun i _ => by by_cases e : i=16 <;> simp [e,hzero],rfl,Nat.zero_le _⟩
  obtain ⟨es,t,mt,r,ht,cost⟩ := loop_runs 16 11 _ _ (fun _ => mode.bitCode.slots+1) Inv fields step 0 (Nat.zero_le _) s m init
  refine ⟨es,t,ht.2.1 ▸ r,?_,?_⟩
  · simpa using ht.1
  · simpa [Nat.mul_comm] using cost

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionInverseBit.lean
section

/-! # Inverting the physical transmission bit handlers

Arithmetic address safety alone is assumed. For a sending team, a successful native
return itself establishes equality of the actual source and link words. The only
handler consuming a private bit is the locally shared case.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Whether a fragment has neither stores nor private burst writes. -/
def Code.storeFree : Code → Bool
  | .store .. | .call .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.storeFree && b.storeFree
  | .whileLt _ _ a => a.storeFree
  | _ => true

/-- A store-free returning fragment leaves the entire actual memory unchanged. -/
theorem Runs.memory_eq_of_storeFree {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c s m es t mt} (r : Runs pub macros c s m es t mt) (h : c.storeFree = true) : mt = m := by
  induction r with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom, Code.storeFree] at atomic h <;> try contradiction
    case binary op d i j =>
      simp only [Code.atom] at ha
      split at ha <;> simp [TeamRAM.Instr.action] at ha
      subst a; rfl
    all_goals simp [Code.atom, TeamRAM.Instr.action] at ha
    all_goals subst a; rfl
  | seq _ _ ih jh =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact (jh hr).trans (ih hl)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact ih (by split <;> assumption)
  | whileDone => rfl
  | whileStep _ _ _ ih jh => exact (jh h).trans (ih h)

namespace Transmission

variable {w : ℕ}

/-- Address arithmetic hypotheses for a bit handler. A sender's data check is a
separate assertion that is forced by successful native execution. -/
def Role.addressSafe (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Prop :=
  match mode with
  | .sharedHere | .dataHere => True
  | .sendData | .receiveA => (endpoint 10).safeReadOnly w (readings pub) (readings m) (readings s)
  | .receiveB => (endpoint 9).safeReadOnly w (readings pub) (readings m) (readings s)

/-- Choices of one bit interval, empty at every transmitting or receiving endpoint. -/
def Role.bits (mode : Role) (b : Bool) : List Bool := if mode = .sharedHere then [b] else []

/-- A canonical step has precisely the specified choices and physical effects. -/
theorem role_runs_bits (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (ok : mode.permits pub s m) :
    ∃ es t, Runs pub macros mode.bitCode s m es t (mode.output pub s m b) ∧
      es.flatMap TeamRAM.Event.choices = mode.bits b ∧ sameRange s t ∧ traceCost es ≤ mode.bitCode.slots := by
  by_cases hs : mode = .sharedHere
  · subst mode
    obtain ⟨es,t,r,_,hb,hl⟩ := localShared_runs pub macros s m b
    exact ⟨es,t,r,by simpa [Role.bits] using hb,hl,r.cost_le_slots (by decide)⟩
  · obtain ⟨es,t,r,hc,hl⟩ := role_runs mode pub macros s m b ok
    have hd : mode.bitCode.deterministic = true := by cases mode <;> first | decide | contradiction
    exact ⟨es,t,r, by simpa [Role.bits, hs] using Pins.noChoices r hd, hl, hc⟩

/-- A successful bit-handler return determines its permittedness, its exact memory
update, and its choice string. Sender agreement is inferred from the physical comparison. -/
theorem role_sound (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (safe : mode.addressSafe pub s m) {es t mt}
    (r : Runs pub macros mode.bitCode s m es t mt) :
    let b := (es.flatMap TeamRAM.Event.choices).headD false
    mode.permits pub s m ∧ mt = mode.output pub s m b ∧
      es.flatMap TeamRAM.Event.choices = mode.bits b ∧ sameRange s t ∧ traceCost es ≤ mode.bitCode.slots := by
  let b := (es.flatMap TeamRAM.Event.choices).headD false
  have hp : mode.permits pub s m := by
    cases mode with
    | sendData =>
      have hm := r.memory_eq_of_storeFree (by decide)
      exact ⟨safe, (send_runs_iff pub macros s m safe).mp ⟨es,t, hm ▸ r⟩⟩
    | sharedHere | dataHere | receiveA | receiveB => exact safe
  obtain ⟨fs,u,rr,hbits,hu,hcost⟩ := role_runs_bits mode pub macros s m b hp
  have compat : ∃ tail tail' : List Bool, fs.flatMap TeamRAM.Event.choices ++ tail =
      es.flatMap TeamRAM.Event.choices ++ tail' := by
    rw [hbits, Role.bits]
    by_cases h : mode = .sharedHere
    · simp only [h, ite_true]
      cases he : es.flatMap TeamRAM.Event.choices with
      | nil => exact ⟨[], [b], by simp⟩
      | cons v vs => exact ⟨vs, [], by simp [b, he]⟩
    · exact ⟨es.flatMap TeamRAM.Event.choices, [], by simp [h]⟩
  obtain ⟨u',v',he⟩ := compat
  obtain ⟨etr, eb, em⟩ := DiagonalResidueRAM.unique_returns (by cases mode <;> decide) rr r he
  exact ⟨hp, em.symm, (congrArg (List.flatMap TeamRAM.Event.choices) etr.symm).trans hbits, eb ▸ hu, etr ▸ hcost⟩

end Transmission
end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionReadPreservation.lean
section

/-! # Read-only memory across a physical transmission range

Only an endpoint locally selected for writing needs an address-fit or disjointness
bound. A sending team performs no writes, even to its nominal destination addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Registers whose destination intervals a team actually writes in the selected role. -/
def Role.destinations : Role → List Reg
  | .sharedHere => [13,14]
  | .receiveA => [13]
  | .dataHere | .receiveB => [14]
  | .sendData => []

private theorem dest_ne_cursor {mode : Role} {d : Reg} (h : d ∈ mode.destinations) : d ≠ 16 := by
  intro he
  subst d
  cases mode <;> revert h <;> decide

/-- A single transmission update preserves every word outside its actual physical writes. -/
theorem Role.output_eq_of_outside (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (b : Bool) (a : ℕ)
    (outside : ∀ d ∈ mode.destinations, a ≠ (s d + s 16).val) :
    mode.output pub s m b a = m a := by
  cases mode with
  | sharedHere =>
    rw [Role.output,write,Function.update_of_ne (outside 14 (by decide)),
      write,Function.update_of_ne (outside 13 (by decide))]
  | dataHere | receiveB =>
    exact Function.update_of_ne (outside 14 (by decide)) ..
  | receiveA =>
    exact Function.update_of_ne (outside 13 (by decide)) ..
  | sendData => rfl

/-- A prefix of an addressed range leaves every word outside the selected destination
intervals unchanged. The endpoint sums may equal the word capacity at the exclusive end. -/
theorem rangeMemory_eq_of_outside (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (bits : ℕ → Bool) (k a : ℕ)
    (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (outside : ∀ d ∈ mode.destinations, a < (s d).val ∨ (s d).val+k ≤ a) :
    rangeMemory mode pub s m bits k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rangeMemory,Role.output_eq_of_outside]
    · exact ih (fun d hd ↦ by have := fit d hd; omega)
        (fun d hd ↦ by have := outside d hd; omega)
    · intro d hd
      have hb := fit d hd
      have hk : k < 2^w := by omega
      have hs : (s d).val+k < 2^w := by omega
      rw [Function.update_of_ne (dest_ne_cursor hd),Function.update_self,
        Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hs]
      have := outside d hd
      omega

/-- A protected consecutive array is unchanged after the range. This applies equally
to frame words, prefix tables, offset tables, source literals, and the two pin arrays. -/
theorem rangeMemory_segment (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (bits : ℕ → Bool) (k base len : ℕ)
    (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (disjoint : ∀ d ∈ mode.destinations, base+len ≤ (s d).val ∨ (s d).val+k ≤ base) :
    ∀ i < len, rangeMemory mode pub s m bits k (base+i) = m (base+i) := by
  intro i hi
  apply rangeMemory_eq_of_outside _ _ _ _ _ _ _ fit
  intro d hd
  have := disjoint d hd
  omega

end RoutingISA.Transmission

namespace RoutingISA.Pins

open VPVNP.BurstRAM Transmission

variable {w : ℕ} {L : Layout}

/-- All original processor literal, exterior, and pin words survive every partial range
whose local destination intervals lie above the actual initialized header. -/
theorem ProcessorFields.ContainsInput.rangeMemory {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (mode : Role) (pub : Arg → Word w) (s : Bank w) (bits : ℕ → Bool)
    (k : ℕ) (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (above : ∀ d ∈ mode.destinations, r.header.length ≤ (s d).val) :
    r.ContainsInput (Transmission.rangeMemory mode pub s m bits k) := by
  intro a ha
  rw [rangeMemory_eq_of_outside mode pub s m bits k a fit
    (fun d hd ↦ Or.inl (ha.trans_le (above d hd)))]
  exact h a ha

/-- Protecting the 25 consecutive public descriptor words preserves the pin layout read
from the real memory, for every prefix of the selected transmission interval. -/
theorem Frame.rangeMemory {pub : Arg → Word w} {m : Memory w} (h : Frame L (readings pub) (readings m))
    (mode : Role) (s : Bank w) (bits : ℕ → Bool) (k : ℕ)
    (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (disjoint : ∀ d ∈ mode.destinations,
      (pub 0).val+25 ≤ (s d).val ∨ (s d).val+k ≤ (pub 0).val) :
    Frame L (readings pub) (readings (Transmission.rangeMemory mode pub s m bits k)) := by
  have fields (i : ℕ) (hi : i < 25) :
      frameField (readings pub) (readings (Transmission.rangeMemory mode pub s m bits k)) i =
        frameField (readings pub) (readings m) i :=
    congrArg Fin.val (rangeMemory_segment mode pub s m bits k (pub 0).val 25 fit disjoint i hi)
  exact ⟨(fields 0 (by decide)).trans h.team, (fields 1 (by decide)).trans h.teams,
    (fields 2 (by decide)).trans h.processors, (fields 3 (by decide)).trans h.literal,
    (fields 4 (by decide)).trans h.link, (fields 21 (by decide)).trans h.ibase,
    (fields 22 (by decide)).trans h.hbase, (fields 23 (by decide)).trans h.width,
    (fields 24 (by decide)).trans h.starbase⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionDirectory.lean
section

/-! # Actual public directory reads for the routed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

/-- An interval in the directory. The type tag distinguishes data delivery from a
wire shared by two substituted tables. -/
structure Range (w : ℕ) where
  /-- Zero for a shared wire, one for delivery. -/
  kind : Word w
  /-- Origin or first wire endpoint. -/
  teamA : Word w
  /-- Recipient or second endpoint. -/
  teamB : Word w
  /-- Number of bits in this interval. -/
  width : Word w
  /-- Absolute address of the first source bit. -/
  source : Word w
  /-- Absolute address of the first endpoint slot. -/
  dstA : Word w
  /-- Absolute address of the second endpoint slot. -/
  dstB : Word w
  /-- First ordinal within the physical team pair. -/
  ordinal : Word w

variable {w : ℕ}

/-- Interpret seven successive directory words and the single base-ordinal word. -/
def rangeAt (m : Memory w) (base ord : Word w) : Range w :=
  ⟨m base.val, m (base+1).val, m (base+2).val, m (base+3).val, m (base+4).val,
    m (base+5).val, m (base+6).val, m ord.val⟩

/-- The seven words and their ordinal in the working bank. -/
def rangeBank (s : Bank w) : Range w := ⟨s 8,s 9,s 10,s 11,s 12,s 13,s 14,s 15⟩

/-- Register effect of one actual directory pop. -/
private def afterPop (m : Memory w) (s : Bank w) (d c : Reg) : Bank w :=
  Function.update (Function.update s d (m (s c).val)) c (s c + s 1)

private theorem pop_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (d c : Reg) (hcd : c ≠ d) (h1 : (1 : Reg) ≠ d) :
    ∃ es, Runs pub macros (popWord d c) s m es (afterPop m s d c) m ∧ traceCost es = 2 := by
  have hload := Runs.load pub macros d c s m
  refine ⟨_,.seq hload (Runs.localStep _ rfl ?_),rfl⟩
  simp [Code.atom, BinaryOp.eval, afterPop,hcd,h1]

private theorem afterPop_apply (m : Memory w) (s : Bank w) (d c i : Reg) :
    afterPop m s d c i = if i=c then s c+s 1 else if i=d then m (s c).val else s i := by
  simp [afterPop,Function.update_apply]

/-- Fetching a range performs precisely the prescribed eight reads, leaves memory
unchanged, advances both cursors, and clears the within-range offset. -/
theorem loadRange_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h₁ : s 1 = 1) (h₀ : s 2 = 0) :
    ∃ es t, Runs pub macros loadRange s m es t m ∧ traceCost es = 17 ∧
      rangeBank t = rangeAt m (s 3) (s 6) ∧ t 3 = s 3 + 7 ∧ t 6 = s 6 + 1 ∧ t 16 = 0 ∧
      (∀ i : Reg, i.val ≤ 5 → i ≠ 3 → t i = s i) := by
  let s1 := afterPop m s 8 3
  obtain ⟨e0,r0,h0c⟩ := pop_runs pub macros m s 8 3 (by decide) (by decide)
  let s2 := afterPop m s1 9 3
  obtain ⟨e1,r1,h1c⟩ := pop_runs pub macros m s1 9 3 (by decide) (by decide)
  let s3 := afterPop m s2 10 3
  obtain ⟨e2,r2,h2c⟩ := pop_runs pub macros m s2 10 3 (by decide) (by decide)
  let s4 := afterPop m s3 11 3
  obtain ⟨e3,r3,h3c⟩ := pop_runs pub macros m s3 11 3 (by decide) (by decide)
  let s5 := afterPop m s4 12 3
  obtain ⟨e4,r4,h4c⟩ := pop_runs pub macros m s4 12 3 (by decide) (by decide)
  let s6 := afterPop m s5 13 3
  obtain ⟨e5,r5,h5c⟩ := pop_runs pub macros m s5 13 3 (by decide) (by decide)
  let s7 := afterPop m s6 14 3
  obtain ⟨e6,r6,h6c⟩ := pop_runs pub macros m s6 14 3 (by decide) (by decide)
  let s8 := afterPop m s7 15 6
  obtain ⟨e7,r7,h7c⟩ := pop_runs pub macros m s7 15 6 (by decide) (by decide)
  let t := Function.update s8 16 (s8 2)
  have rc : Runs pub macros (.copy 16 2) s8 m [tick w] t m := Runs.localStep _ rfl rfl
  refine ⟨_,t,r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq rc))))))),?_,?_,?_,?_,?_,?_⟩
  · simp only [cost_append,h0c,h1c,h2c,h3c,h4c,h5c,h6c,h7c]; rfl
  all_goals try
    intro i hi h3
    have above (a : Reg) (h : 5 < a.val) : i ≠ a := by intro e; subst i; omega
    simp (config := { decide := true }) [t,s8,s7,s6,s5,s4,s3,s2,s1,afterPop_apply,above,h3]
  all_goals
    have addWord (i j : ℕ) : (Fin.ofNat _ i : Word w) + Fin.ofNat _ j = Fin.ofNat _ (i+j) :=
      Fin.ext (Nat.add_mod ..).symm
    have h2 : (1 : Word w) + 1 = 2 := addWord 1 1
    have h3 : (1 : Word w) + 2 = 3 := addWord 1 2
    have h4 : (1 : Word w) + 3 = 4 := addWord 1 3
    have h5 : (1 : Word w) + 4 = 5 := addWord 1 4
    have h6 : (1 : Word w) + 5 = 6 := addWord 1 5
    have h7 : (1 : Word w) + 6 = 7 := addWord 1 6
    simp (config := { decide := true }) [rangeBank,rangeAt,t,s8,s7,s6,s5,s4,s3,s2,s1,afterPop_apply,h₁,h₀,add_assoc]
    all_goals simp only [h2,h3,h4,h5,h6,h7] <;> trivial

/-- The start-of-directory frame in actual initialized shared memory. -/
def directoryFrame (pub : Arg → Word w) (m : Memory w) (i : Word w) := m (pub 0 + i).val

/-- The setup opcode table loads the relevant memory-frame words and sets both
loop constants independently of the incoming register bank. -/
theorem setup_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) :
    ∃ es t, Runs pub macros setup s m es t m ∧ traceCost es ≤ setup.slots ∧
      t 0 = directoryFrame pub m 0 ∧ t 1 = 1 ∧ t 2 = 0 ∧ t 5 = 0 ∧
      t 3 = directoryFrame pub m 12 ∧ t 4 = directoryFrame pub m 13 ∧
      t 6 = directoryFrame pub m 20 := by
  let F (i : Word w) := m (pub 0 + i).val
  have read (d a scratch : Reg) (field : Word 8) (b : Bank w)
      (das : a ≠ scratch) :
      ∃ es u, Runs pub macros (readFrame d a scratch field) b m es u m ∧ traceCost es = 4 ∧
        u = Function.update (Function.update (Function.update b scratch (Fin.ofNat _ field.val))
          a (pub 0 + Fin.ofNat _ field.val)) d (F (Fin.ofNat _ field.val)) := by
    let s₁ := Function.update b a (pub 0)
    let s₂ := Function.update s₁ scratch (Fin.ofNat _ field.val)
    let s₃ := Function.update s₂ a (pub 0 + Fin.ofNat _ field.val)
    have eq : s₂ a = pub 0 := by simp [s₂,s₁,das]
    have eq₂ : s₂ scratch = Fin.ofNat _ field.val := Function.update_self ..
    have h3 : Runs pub macros (.binary .add a a scratch) s₂ m [tick w] s₃ m :=
      Runs.localStep _ rfl (by simp only [Code.atom, BinaryOp.eval, eq, eq₂]; rfl)
    have r₄ := Runs.load pub macros d a s₃ m
    refine ⟨_,_,Runs.seq (Runs.localStep _ rfl rfl) (.seq (Runs.localStep _ rfl rfl) (.seq h3 r₄)), rfl, ?_⟩
    simp [s₃,s₂,s₁,F,Function.update_comm das,Function.update_idem]
  obtain ⟨e0,s0,r0,h0,hs0⟩ := read 0 27 28 0 s (by decide)
  let s1 := Function.update s0 1 (1 : Word w)
  let s2 := Function.update s1 2 (0 : Word w)
  have r1 : Runs pub macros (.constant 1 1) s0 m [tick w] s1 m := Runs.localStep _ rfl rfl
  have r2 : Runs pub macros (.constant 2 0) s1 m [tick w] s2 m := Runs.localStep _ rfl rfl
  obtain ⟨e3,s3,r3,h3,hs3⟩ := read 3 27 28 12 s2 (by decide)
  obtain ⟨e4,s4,r4,h4,hs4⟩ := read 4 27 28 13 s3 (by decide)
  let s5 := Function.update s4 5 (s4 2)
  have r5 : Runs pub macros (.copy 5 2) s4 m [tick w] s5 m := Runs.localStep _ rfl rfl
  obtain ⟨e6,s6,r6,h6,hs6⟩ := read 6 27 28 20 s5 (by decide)
  refine ⟨_,s6,Runs.seq r0 (.seq r1 (.seq r2 (.seq r3 (.seq r4 (.seq r5 r6))))),?_,?_⟩
  · simp only [cost_append,h0,h3,h4,h6]; rfl
  · simp [hs6,s5,hs4,hs3,s2,s1,hs0,F,directoryFrame]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionDispatch.lean
section

/-! # Sparse role selection on a physical team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The small decision tree at the entry to a range. An unrelated team skips its payload. -/
inductive Decision where
  | skip | invalid
  | active (mode : Role)
  | test (x y : Reg) (yes no : Decision)

/-- Compile the decisions to physical comparison instructions. -/
def Decision.code : Decision → Code
  | .skip => .nop
  | .invalid => .reject
  | .active m => scan m.bitCode
  | .test x y a b => .ifEq x y a.code b.code

/-- Interpret the same decisions on the current team, tag, and endpoint words.
The outer option rejects malformed tags; the inner option omits nonincident ranges. -/
def Decision.role (s : Bank w) : Decision → Option (Option Role)
  | .skip => some none
  | .invalid => none
  | .active m => some (some m)
  | .test x y a b => if s x = s y then a.role s else b.role s

/-- Maximum number of comparisons before reaching the selected role. -/
def Decision.depth : Decision → ℕ
  | .test _ _ a b => 1+max a.depth b.depth
  | _ => 0

/-- The actual team-side tests for shared and data intervals. -/
def decision : Decision :=
  .test 8 2
    (.test 0 9 (.test 9 10 (.active .sharedHere) (.active .receiveA))
      (.test 0 10 (.active .receiveB) .skip))
    (.test 8 1
      (.test 0 9 (.test 9 10 (.active .dataHere) (.active .sendData))
        (.test 0 10 (.active .receiveB) .skip))
      .invalid)

/-- The emitted decision tree is the one used by the native evaluator. -/
theorem decision_code : decision.code = dispatch := rfl

/-- Memory after skipping or processing this range. -/
def finishedMemory (role : Option Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (bits : ℕ → Bool) : Memory w :=
  role.elim m fun mode => rangeMemory mode pub s m bits (s 11).val

/-- The bit-dependent cost is charged to the selected endpoint only. -/
def payloadCost (role : Option Role) (len : ℕ) : ℕ :=
  role.elim 0 fun mode => len*(mode.bitCode.slots+2)

/-- A range selected at the current team has safe arithmetic and passes all sender checks
in the sequence of true memories. An unselected range needs no payload checks. -/
def Ready (role : Option Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) (bits : ℕ → Bool) : Prop :=
  ∀ mode, role = some mode → ∀ j < (s 11).val, ∀ t, sameRange (Function.update s 16 (Fin.ofNat _ j)) t →
    mode.permits pub t (rangeMemory mode pub s m bits j)

/-- Dispatch executes the chosen scan and preserves every lower register except its offset.
The total bound charges the number of comparisons even for skipped ranges. -/
theorem Decision.run {D : Decision} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) {role : Option Role}
    (hrole : D.role s = some role) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (ok : Ready role pub s m bits) :
    ∃ es t, Runs pub macros D.code s m es t (finishedMemory role pub s m bits) ∧
      (∀ i : Reg, i.val < 16 → t i = s i) ∧ traceCost es ≤ D.depth + payloadCost role (s 11).val + 1 := by
  induction D with
  | invalid => cases hrole
  | skip =>
    cases hrole
    exact ⟨_,_,Runs.localStep _ rfl rfl,fun _ _ => rfl,le_rfl⟩
  | active mode =>
    cases hrole
    obtain ⟨es,t,r,hl,hc⟩ := scan_runs mode pub macros s m bits h1 h0 (ok mode rfl)
    refine ⟨es,t,r,fun i hi => ?_,by simpa [Decision.depth,payloadCost] using hc⟩
    exact (hl i hi.le).trans (Function.update_of_ne (fun he => by subst i; omega) ..)
  | test x y a b iha ihb =>
    by_cases eq : s x = s y
    · have hr : a.role s = some role := by simpa [Decision.role,eq] using hrole
      obtain ⟨es,t,r,hl,hc⟩ := iha hr
      refine ⟨_,t,.ifEq (by rw [ite_eq_left eq]; exact r),hl,?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega
    · have hr : b.role s = some role := by simpa [Decision.role,eq] using hrole
      obtain ⟨es,t,r,hl,hc⟩ := ihb hr
      refine ⟨_,t,.ifEq (by rw [ite_eq_right eq]; exact r),hl,?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionModel.lean
section

/-! # The transmission interval as a physical memory operation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Normalize the scratch and directory registers, retaining just the fields needed for
an interval. The table interpreter need not actually initialize these scratch words. -/
def Range.bank (r : Range w) (self : Word w) : Bank w := fun i =>
  match i.val with
  | 0 => self
  | 1 => 1
  | 8 => r.kind
  | 9 => r.teamA
  | 10 => r.teamB
  | 11 => r.width
  | 12 => r.source
  | 13 => r.dstA
  | 14 => r.dstB
  | 15 => r.ordinal
  | 16 => 0
  | _ => 0

/-- Selecting the team-side role only requires the public descriptor and the team number. -/
def Range.selected (r : Range w) (self : Word w) : Option (Option Role) :=
  decision.role (r.bank self)

/-- The expected addressed memory transformation on the selected team. -/
def Range.apply (r : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) : Memory w :=
  (r.selected self).elim m (fun role => finishedMemory role pub (r.bank self) m bits)

/-- The number of payload bits handled by this team. -/
def Range.teamCost (r : Range w) (self : Word w) : ℕ :=
  (r.selected self).elim 0 (fun role => payloadCost role r.width.val)

private theorem fields {r : Range w} {self : Word w} {s : Bank w} (hr : rangeBank s = r)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    ∀ i : Reg, i = 0 ∨ i = 1 ∨ i = 2 ∨ (8 ≤ i.val ∧ i.val ≤ 15) → s i = r.bank self i := by
  intro i hi
  subst r
  rcases hi with rfl | rfl | rfl | h
  · exact hself
  · exact h1
  · exact h0
  · rcases i with ⟨i,hi⟩
    obtain ⟨hlo,hhi⟩ := h
    interval_cases i <;> rfl

/-- Scratch contents cannot change which interval a team selects. -/
theorem Range.role_eq {r : Range w} {s : Bank w} {self : Word w}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    decision.role s = r.selected self := by
  have h := fields hr hself h1 h0
  simp only [Range.selected,decision,Decision.role,h 0 (by decide),h 1 (by decide),
    h 2 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide)]

/-- The ideal memory after any number of processed bits is independent of scratch values
and the directory cursors. The endpoint address and source are re-read from the real memory
at that bit. -/
theorem Range.memory_eq {r : Range w} {s : Bank w} {self : Word w}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (mode : Role) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) (k : ℕ) :
    rangeMemory mode pub s m bits k = rangeMemory mode pub (r.bank self) m bits k := by
  have h := fields hr hself h1 h0
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeMemory, ih]
    cases mode <;>
      simp only [Role.output,write,endpointNat_eq,Function.update_self,Function.update_of_ne (by decide : (1 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (2 : Reg) ≠ 16),Function.update_of_ne (by decide : (9 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (10 : Reg) ≠ 16),Function.update_of_ne (by decide : (12 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (13 : Reg) ≠ 16),Function.update_of_ne (by decide : (14 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (15 : Reg) ≠ 16),
        h 1 (by decide),h 2 (by decide),h 9 (by decide),h 10 (by decide),h 12 (by decide),
        h 13 (by decide),h 14 (by decide),h 15 (by decide)]

/-- The forward dispatch theorem returns the pure addressed memory transformation of its row. -/
theorem Range.finished_eq {r : Range w} {s : Bank w} {self : Word w} {role : Option Role}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (sel : r.selected self = some role) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) :
    finishedMemory role pub s m bits = r.apply self pub m bits := by
  rw [Range.apply,sel]
  cases role with
  | none => rfl
  | some mode =>
    change rangeMemory mode pub s m bits (s 11).val = rangeMemory mode pub (r.bank self) m bits r.width.val
    rw [Range.memory_eq hr hself h1 h0, show s 11 = r.width from congrArg Range.width hr]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionReadback.lean
section

/-!
# What each substituted consumer reads

A received bit is the value from the endpoint's actual initialized link. A local
data bit comes directly from its source address and a local shared bit is the single
chosen value at that offset. The readback proof covers coincident destinations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
open scoped Classical

variable {w : ℕ}

/-- The addresses written by one role at the current within-range offset. -/
def Role.writes (mode : Role) (s : Bank w) (a : ℕ) : Prop :=
  match mode with
  | .sharedHere => a = (s 13+s 16).val ∨ a = (s 14+s 16).val
  | .dataHere | .receiveB => a = (s 14+s 16).val
  | .receiveA => a = (s 13+s 16).val
  | .sendData => False

/-- Value delivered to a consumer. In the origin-only role the source is checked against
its physical link and there is no consumer in this row. -/
def Role.payload (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) (b : Bool) : Word w :=
  match mode with
  | .sharedHere => if b then s 1 else s 2
  | .dataHere | .sendData => m (s 12+s 16).val
  | .receiveA => m (endpointNat 10 pub s m)
  | .receiveB => m (endpointNat 9 pub s m)

/-- The complete addressed update, including every untouched memory word. -/
theorem Role.output_at (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (b : Bool) (a : ℕ) :
    mode.output pub s m b a = if mode.writes s a then mode.payload pub s m b else m a := by
  cases mode <;> simp only [Role.output,Role.writes,Role.payload,write,Function.update_apply]
  all_goals split_ifs <;> simp_all

/-- The addressed consumer receives the value computed at the nominated bit offset. Later
offsets preserve it whenever they do not write that same address. -/
theorem rangeMemory_readback (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (bits : ℕ → Bool) {a j k : ℕ} (hj : j < k)
    (hit : mode.writes (Function.update s 16 (Fin.ofNat _ j)) a)
    (later : ∀ i, j < i → i < k → ¬ mode.writes (Function.update s 16 (Fin.ofNat _ i)) a) :
    rangeMemory mode pub s m bits k a =
      mode.payload pub (Function.update s 16 (Fin.ofNat _ j)) (rangeMemory mode pub s m bits j) (bits j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [rangeMemory,Role.output_at]
    by_cases h : j=k
    · subst k; rw [ite_eq_left hit]
    · have hlt : j < k := by omega
      rw [ite_eq_right (later k hlt k.lt_succ_self)]
      exact ih hlt fun i hi hi' => later i hi (hi'.trans k.lt_succ_self)

/-- Readback from the canonical memory transform of a whole selected row. -/
theorem Range.readback (row : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w)
    (bits : ℕ → Bool) {mode : Role} (hs : row.selected self = some (some mode))
    {a j : ℕ} (hj : j < row.width.val)
    (hit : mode.writes (Function.update (row.bank self) 16 (Fin.ofNat _ j)) a)
    (later : ∀ i, j < i → i < row.width.val →
      ¬ mode.writes (Function.update (row.bank self) 16 (Fin.ofNat _ i)) a) :
    row.apply self pub m bits a =
      mode.payload pub (Function.update (row.bank self) 16 (Fin.ofNat _ j))
        (rangeMemory mode pub (row.bank self) m bits j) (bits j) := by
  rw [Range.apply,hs]
  exact rangeMemory_readback _ _ _ _ _ hj hit later

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionInverseScan.lean
section

/-! # Recovering the actual local choices and sender checks of a full bit scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A loop invariant carrying the chronological binary choice stream. -/
theorem Runs.while_choices_invariant {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (cursor bound : Reg) (body : Code) (Inv : List Bool → Bank w → Memory w → Prop)
    (step : ∀ {bs s m es t mt}, Inv bs s m → s cursor < s bound →
      Runs pub macros body s m es t mt → Inv (bs ++ es.flatMap TeamRAM.Event.choices) t mt)
    (same : c = .whileLt cursor bound body) (bs : List Bool) (init : Inv bs s m) :
    Inv (bs ++ es.flatMap TeamRAM.Event.choices) t mt ∧ ¬t cursor < t bound := by
  induction run generalizing bs with
  | atom ha _ _ => subst same; cases ha
  | seq | ifEq | ifLt | choose => contradiction
  | whileDone hg => cases same; exact ⟨by simpa [tick] using init, hg⟩
  | whileStep hg r _ _ ih =>
    cases same
    simpa [tick, List.append_assoc] using ih rfl _ (step init hg r)

namespace Transmission



variable {w : ℕ}

/-- The trace word for the first `k` positions of a role, empty at nonlocal roles. -/
def Role.prefixBits (mode : Role) (k : ℕ) (bits : ℕ → Bool) : List Bool :=
  if mode = .sharedHere then List.ofFn (fun i : Fin k => bits i.val) else []

/-- Choices beyond a prefix do not affect that prefix's actual memory. -/
theorem rangeMemory_congr (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    {a b : ℕ → Bool} {k : ℕ} (h : ∀ i < k, a i = b i) :
    rangeMemory mode pub s m a k = rangeMemory mode pub s m b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeMemory, h k (by omega), ih (fun i hi => h i (by omega))]

private theorem prefixBits_update (mode : Role) (k : ℕ) (a : ℕ → Bool) (v : Bool) :
    mode.prefixBits k a ++ mode.bits v = mode.prefixBits (k+1) (Function.update a k v) := by
  by_cases h : mode = .sharedHere
  · simp only [Role.prefixBits, Role.bits, h, ite_true, List.ofFn_succ', List.concat_eq_append,
      Fin.val_last, Fin.val_castSucc, Function.update_self]
    congr 2
    funext i
    exact (Function.update_of_ne (Nat.ne_of_lt i.isLt) ..).symm
  · simp [Role.prefixBits, Role.bits, h]

private theorem permits_congr (mode : Role) (pub : Arg → Word w) {s t : Bank w} {m : Memory w}
    (h : sameRange s t) (safe : mode.addressSafe pub t m) (ok : mode.permits pub s m) :
    mode.permits pub t m := by
  cases mode with
  | sendData =>
    refine ⟨safe, ?_⟩
    have eq := ok.2
    simpa only [endpointNat_eq, h 10 (by decide), h 12 (by decide), h 15 (by decide), h 16 (by decide)]
      using eq
  | sharedHere | dataHere | receiveA | receiveB => exact safe

/-- All endpoint arithmetic stays in range on each possible guessed prefix. This
assumption does not require any source/link equality. -/
def SafeScan (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Prop :=
  ∀ bits : ℕ → Bool, ∀ j < (s 11).val, ∀ t,
    sameRange (Function.update s 16 (Fin.ofNat _ j)) t →
    mode.addressSafe pub t (rangeMemory mode pub s m bits j)

/-- Every returning scan has the precise memory and guess effects of a permitted
role assignment. The guard's exit also fixes the final offset exactly. -/
theorem scan_sound (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h1 : s 1 = 1) (h0 : s 16 = 0) (safe : SafeScan mode pub s m)
    {es t mt} (r : Runs pub macros (scan mode.bitCode) s m es t mt) :
    ∃ bits : ℕ → Bool, es.flatMap TeamRAM.Event.choices = mode.prefixBits (s 11).val bits ∧
      mt = rangeMemory mode pub s m bits (s 11).val ∧ sameRange (Function.update s 16 (s 11)) t ∧
      Ready (some mode) pub s m bits := by
  let N := (s 11).val
  let bank (i : ℕ) := Function.update s 16 (Fin.ofNat _ i)
  let mem (bits : ℕ → Bool) (i : ℕ) := rangeMemory mode pub s m bits i
  let Inv (bs : List Bool) (t : Bank w) (mt : Memory w) :=
    ∃ i ≤ N, ∃ bits : ℕ → Bool, bs = mode.prefixBits i bits ∧
      sameRange (bank i) t ∧ mt = mem bits i ∧
      ∀ j < i, ∀ v, sameRange (bank j) v → mode.permits pub v (mem bits j)
  have cursor {i : ℕ} {v : Bank w} (hi : i ≤ N) (hv : sameRange (bank i) v) :
      (v 16).val = i ∧ (v 11).val = N := by
    have hfit := hi.trans_lt (s 11).isLt
    simp only [hv 16 (by decide), hv 11 (by decide), bank, N, Function.update_self,
      Function.update_of_ne (by decide : (11 : Reg) ≠ 16), Fin.val_ofNat, Nat.mod_eq_of_lt hfit, and_self]
  have step {bs v mv fs z mz} (init : Inv bs v mv) (guard : v 16 < v 11)
      (hr : Runs pub macros (.seq mode.bitCode (.binary .add 16 16 1)) v mv fs z mz) :
      Inv (bs ++ fs.flatMap TeamRAM.Event.choices) z mz := by
    obtain ⟨i, hi, bits, rfl, hv, rfl, hprev⟩ := init
    have hlt : i < N := by
      change (v 16).val < (v 11).val at guard
      simpa [(cursor hi hv).1,(cursor hi hv).2] using guard
    cases hr with
    | atom ha => cases ha
    | @seq _ _ _ _ gs u mu hs _ _ rbit rinc =>
      let b := (gs.flatMap TeamRAM.Event.choices).headD false
      let bits' := Function.update bits i b
      obtain ⟨hperm, hmem, hbits, hu, _⟩ := role_sound mode pub macros v _ (safe bits i hlt v hv) rbit
      change gs.flatMap TeamRAM.Event.choices = mode.bits b at hbits
      have inc : Runs pub macros (.binary .add 16 16 1) u mu [tick w]
          (Function.update u 16 (u 16 + u 1)) mu := Runs.localStep _ rfl rfl
      obtain ⟨einc, ebank, emem⟩ := inc.unique_of_deterministic (by decide) rinc
      subst hs; subst z; subst mz
      have earlier {j : ℕ} (hj : j ≤ i) : mem bits' j = mem bits j :=
        rangeMemory_congr mode pub s m (fun k hk => Function.update_of_ne (by omega : k ≠ i) ..)
      refine ⟨i+1, hlt, bits', ?_, ?_, ?_, ?_⟩
      · simp only [List.flatMap_append, tick, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hbits]
        exact prefixBits_update mode i bits b
      · intro j hj
        by_cases he : j = 16
        · subst j
          simp only [Function.update_self, hu 16 (by decide), hu 1 (by decide), hv 1 (by decide),
            hv 16 (by decide), bank, Function.update_self, Function.update_of_ne (by decide : (1 : Reg) ≠ 16), h1]
          exact Fin.ext (Nat.add_mod ..).symm
        · simp only [bank, Function.update_of_ne he, hu j hj, hv j hj]
      · change mu = mode.output pub (bank i) (mem bits' i) (bits' i)
        rw [earlier le_rfl, show bits' i = b from Function.update_self .., hmem]
        exact output_sameRange _ _ _ _ hv
      · intro j hj v' hv'
        have hji : j ≤ i := by omega
        rw [earlier hji]
        by_cases hji' : j = i
        · subst j
          apply permits_congr mode pub (fun k hk => (hv' k hk).trans (hv k hk).symm)
            (safe bits i hlt v' hv') hperm
        · exact hprev j (by omega) v' hv'
  have init : Inv [] s m := by
    refine ⟨0, Nat.zero_le _, fun _ => false, ?_, ?_, rfl, by simp⟩
    · simp [Role.prefixBits]
    · intro j _
      by_cases he : j=16 <;> simp [bank, he, h0]
  obtain ⟨⟨i,hi,bits,hbits,ht,rfl,perm⟩,exit⟩ :=
    r.while_choices_invariant 16 11 _ Inv step rfl [] init
  have hit : i = N := by
    change ¬(t 16).val < (t 11).val at exit
    rw [(cursor hi ht).1, (cursor hi ht).2] at exit
    omega
  subst i
  refine ⟨bits, by simpa using hbits, rfl, ?_, ?_⟩
  · simpa only [bank,N,Fin.ofNat_val_eq_self] using ht
  · intro other he
    cases he
    exact perm

end Transmission
end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionChoiceScan.lean
section

/-! # Prescribed chronological choices in a returning native transmission scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM


variable {w : ℕ}

/-- One more bit appends precisely its possible private choice to the role's stream. -/
theorem Role.prefixBits_succ (mode : Role) (k : ℕ) (bits : ℕ → Bool) :
    mode.prefixBits (k+1) bits = mode.prefixBits k bits ++ mode.bits (bits k) := by
  by_cases h : mode = .sharedHere
  · simp only [Role.prefixBits, Role.bits, h, ite_true, List.ofFn_succ', List.concat_eq_append,
      Fin.val_last, Fin.val_castSucc]
  · simp [Role.prefixBits, Role.bits, h]

/-- For each permitted assignment, there is an actual returning scan with precisely
the assigned chronological choices, final memory, and endpoint cursor. -/
theorem scan_runs_bits (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (ok : Ready (some mode) pub s m bits) :
    ∃ es t, Runs pub macros (scan mode.bitCode) s m es t (rangeMemory mode pub s m bits (s 11).val) ∧
      es.flatMap TeamRAM.Event.choices = mode.prefixBits (s 11).val bits ∧
      sameRange (Function.update s 16 (s 11)) t ∧
      traceCost es ≤ (s 11).val*(mode.bitCode.slots+2)+1 := by
  let N := (s 11).val
  let bank (i : ℕ) := Function.update s 16 (Fin.ofNat _ i)
  let M := rangeMemory mode pub s m bits
  have go (k i : ℕ) (hi : i+k=N) (v : Bank w) (hv : sameRange (bank i) v) :
      ∃ es t, Runs pub macros (scan mode.bitCode) v (M i) es t (M N) ∧
        mode.prefixBits i bits ++ es.flatMap TeamRAM.Event.choices = mode.prefixBits N bits ∧
        sameRange (bank N) t ∧ traceCost es ≤ k*(mode.bitCode.slots+2)+1 := by
    induction k generalizing i v with
    | zero =>
      have e : i = N := by omega
      subst i
      have guard : ¬v 16 < v 11 := by
        change ¬(v 16).val < (v 11).val
        simp [hv 16 (by decide), hv 11 (by decide), bank, N]
      exact ⟨_,v,.whileDone guard,by simp [tick],hv,by simp only [Nat.zero_mul, Nat.zero_add]; exact le_rfl⟩
    | succ k ih =>
      have hlt : i<N := by omega
      have guard : v 16 < v 11 := by
        change (v 16).val < (v 11).val
        simpa only [hv 16 (by decide), hv 11 (by decide), bank, Function.update_self,
          Function.update_of_ne (by decide : (11 : Reg) ≠ 16), Fin.val_ofNat,
          Nat.mod_eq_of_lt (hlt.trans (s 11).isLt)] using hlt
      obtain ⟨es,u,r,bs,hu,ct⟩ := role_runs_bits mode pub macros v (M i) (bits i)
        (ok mode rfl i hlt v hv)
      let z := Function.update u 16 (u 16 + u 1)
      have hm : mode.output pub v (M i) (bits i) = M (i+1) := output_sameRange _ _ _ _ hv
      rw [hm] at r
      have inc : Runs pub macros (.binary .add 16 16 1) u (M (i+1)) [tick w] z (M (i+1)) :=
        Runs.localStep _ rfl rfl
      have hz : sameRange (bank (i+1)) z := by
        intro j hj
        by_cases he : j=16
        · subst j
          simp only [z, bank, Function.update_self, hu 16 (by decide), hu 1 (by decide),
            hv 16 (by decide), hv 1 (by decide), Function.update_of_ne (by decide : (1 : Reg) ≠ 16), h1]
          exact Fin.ext (Nat.add_mod ..).symm
        · simp only [z, bank, Function.update_of_ne he, hu j hj, hv j hj]
      obtain ⟨fs,t,rr,bf,ht,cf⟩ := ih (i+1) (by omega) z hz
      refine ⟨_, t, Runs.whileStep guard (r.seq inc) rr, ?_, ht, ?_⟩
      · simpa only [tick, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.nil_append,
          List.append_nil, bs, Role.prefixBits_succ, List.append_assoc] using bf
      · change 1+traceCost ((es++[tick w])++fs) ≤ _
        rw [cost_append, cost_append, Nat.succ_mul]
        change 1+(traceCost es+1+traceCost fs) ≤ _
        omega
  have init : sameRange (bank 0) s := fun j _ => by by_cases he : j=16 <;> simp [bank, he, h0]
  obtain ⟨es,t,rr,bs,ht,ct⟩ := go N 0 (by omega) s init
  refine ⟨es,t,rr, ?_, ?_,ct⟩
  · have e : mode.prefixBits 0 bits = [] := by simp [Role.prefixBits]
    simpa only [e, List.nil_append] using bs
  · simpa only [bank,N,Fin.ofNat_val_eq_self] using ht

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionInverseDispatch.lean
section

/-! # Exact effects and chronological choices of a sparse transmission dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- A skipped payload emits no guesses. An active payload emits its role's choice word. -/
def optionBits (role : Option Role) (k : ℕ) (bits : ℕ → Bool) : List Bool :=
  role.elim [] fun mode => mode.prefixBits k bits

/-- Exact choices in the forward dispatch of a permitted role. -/
theorem Decision.run_bits {D : Decision} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) {role : Option Role}
    (hrole : D.role s = some role) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (ok : Ready role pub s m bits) :
    ∃ es t, Runs pub macros D.code s m es t (finishedMemory role pub s m bits) ∧
      es.flatMap TeamRAM.Event.choices = optionBits role (s 11).val bits ∧
      (∀ i : Reg, i.val < 16 → t i = s i) ∧ traceCost es ≤ D.depth + payloadCost role (s 11).val + 1 := by
  induction D with
  | invalid => cases hrole
  | skip => cases hrole; exact ⟨_,_,Runs.localStep _ rfl rfl,rfl,fun _ _ => rfl,le_rfl⟩
  | active mode =>
    cases hrole
    obtain ⟨es,t,r,hb,hl,hc⟩ := scan_runs_bits mode pub macros s m bits h1 h0 ok
    exact ⟨es,t,r,hb,fun i hi => (hl i hi.le).trans
      (Function.update_of_ne (fun he => by subst i; omega) ..),by simpa [Decision.depth,payloadCost] using hc⟩
  | test x y a b iha ihb =>
    by_cases eq : s x = s y
    · obtain ⟨es,t,r,bs,hl,hc⟩ := iha (by simpa [Decision.role,eq] using hrole)
      refine ⟨_,t,.ifEq (by rw [ite_eq_left eq]; exact r), by simpa [tick] using bs, hl, ?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega
    · obtain ⟨es,t,r,bs,hl,hc⟩ := ihb (by simpa [Decision.role,eq] using hrole)
      refine ⟨_,t,.ifEq (by rw [ite_eq_right eq]; exact r), by simpa [tick] using bs, hl, ?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega

/-- Every returning dispatch selected a valid role. Its chronological choice word gives
the local assignment, and each source comparison in its actual scan succeeded. -/
theorem Decision.sound (D : Decision) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (safe : ∀ mode, D.role s = some (some mode) → SafeScan mode pub s m)
    {es t mt} (r : Runs pub macros D.code s m es t mt) :
    ∃ role : Option Role, ∃ bits : ℕ → Bool, D.role s = some role ∧
      Ready role pub s m bits ∧ mt = finishedMemory role pub s m bits ∧
      es.flatMap TeamRAM.Event.choices = optionBits role (s 11).val bits ∧
      (∀ i : Reg, i.val < 16 → t i = s i) ∧ traceCost es ≤ D.depth + payloadCost role (s 11).val + 1 := by
  induction D generalizing es t mt with
  | invalid => cases r with | atom ha => cases ha
  | skip =>
    have canon : Runs pub macros .nop s m [tick w] s m := Runs.localStep _ rfl rfl
    obtain ⟨rfl,rfl,rfl⟩ := canon.unique_of_deterministic (by decide) r
    exact ⟨none,fun _ => false,rfl,(fun _ h => by cases h),rfl,rfl,fun _ _ => rfl,le_rfl⟩
  | active mode =>
    obtain ⟨bits,hb,hm,hl,ok⟩ := scan_sound mode pub macros s m h1 h0 (safe mode rfl) r
    obtain ⟨fs,u,forward,fb,_,ct⟩ := scan_runs_bits mode pub macros s m bits h1 h0 ok
    have hb' : fs.flatMap TeamRAM.Event.choices ++ [] = es.flatMap TeamRAM.Event.choices ++ [] := by rw [hb,fb]
    have tag : ∀ i, (scan mode.bitCode).program.tag i = .native := by cases mode <;> decide
    have eq := (DiagonalResidueRAM.unique_returns tag forward r hb').1
    refine ⟨some mode,bits,rfl,ok,hm,hb,fun i hi => ?_,by simpa [Decision.depth,payloadCost,← eq] using ct⟩
    exact (hl i hi.le).trans (Function.update_of_ne (fun he => by subst i; omega) ..)
  | test x y a b iha ihb =>
    change Runs _ _ (.ifEq x y a.code b.code) _ _ _ _ _ at r
    cases r with
    | atom ha => cases ha
    | @ifEq _ _ _ _ _ _ fs _ _ hr =>
      by_cases he : s x = s y
      · rw [ite_eq_left he] at hr
        obtain ⟨role,bits,sel,ok,hm,bs,hl,ct⟩ := iha
          (fun mode h => safe mode (by simpa [Decision.role,he] using h)) hr
        refine ⟨role,bits,by simpa [Decision.role,he] using sel,ok,hm,by simpa [tick] using bs,hl,?_⟩
        change 1+traceCost fs ≤ 1+max a.depth b.depth+_+1
        omega
      · rw [ite_eq_right he] at hr
        obtain ⟨role,bits,sel,ok,hm,bs,hl,ct⟩ := ihb
          (fun mode h => safe mode (by simpa [Decision.role,he] using h)) hr
        refine ⟨role,bits,by simpa [Decision.role,he] using sel,ok,hm,by simpa [tick] using bs,hl,?_⟩
        change 1+traceCost fs ≤ 1+max a.depth b.depth+_+1
        omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionProgram.lean
section

/-! # Execution of the complete physical transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Memory obtained by processing the first rows in order. Guesses are indexed by
row and bit offset; an unrelated team's row has no memory effect. -/
def tableMemory (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) : ℕ → Memory w
  | 0 => m
  | i+1 => (rows i).apply self pub (tableMemory rows self pub m bits i) (bits i)

/-- Public directory address after consuming `i` rows with the indicated stride. -/
def cursorAt (base stride : Word w) (i : ℕ) : Word w :=
  base + i • stride

/-- Numeric conditions for executing a selected row. The sender's comparison and
all read-only arithmetic are checked against the memory after the preceding bits. -/
def Range.allowed (row : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w)
    (bits : ℕ → Bool) : Prop :=
  ∃ role, row.selected self = some role ∧
    ∀ mode, role = some mode → ∀ j < row.width.val, ∀ t : Bank w,
      rangeBank t = row → t 0 = self → t 1 = 1 → t 2 = 0 → t 16 = Fin.ofNat _ j →
      mode.permits pub t (rangeMemory mode pub (row.bank self) m bits j)

private theorem ready_of_allowed {row : Range w} {self : Word w} {pub : Arg → Word w}
    {m : Memory w} {bits : ℕ → Bool} {s : Bank w}
    (ok : row.allowed self pub m bits) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    ∃ role, row.selected self = some role ∧ Ready role pub s m bits := by
  obtain ⟨role, sel, allow⟩ := ok
  refine ⟨role, sel, ?_⟩
  intro mode hmode j hj t ht
  have eq (i : Reg) (hi : i.val < 16) : t i = s i := by
    rw [ht i hi.le, Function.update_of_ne (by intro e; subst i; omega)]
  have tr : rangeBank t = row := by
    rw [← hr]
    simp only [rangeBank, eq 8 (by decide), eq 9 (by decide), eq 10 (by decide), eq 11 (by decide),
      eq 12 (by decide), eq 13 (by decide), eq 14 (by decide), eq 15 (by decide)]
  rw [Range.memory_eq hr hself h1 h0]
  exact allow mode hmode j ((congrArg Range.width hr) ▸ hj) t tr
    ((eq 0 (by decide)).trans hself) ((eq 1 (by decide)).trans h1) ((eq 2 (by decide)).trans h0)
    ((ht 16 (by decide)).trans (Function.update_self ..))

/-- Register contents on arrival at row `i`, including the two independent directory cursors. -/
structure AtRow (teamId base count ord : Word w) (i : ℕ) (s : Bank w) : Prop where
  /-- The executing team. -/
  team : s 0 = teamId
  /-- Unit increment word. -/
  one : s 1 = 1
  /-- Word used for zero tag and offset. -/
  zero : s 2 = 0
  /-- Address of the next seven-word descriptor. -/
  baseAddr : s 3 = cursorAt base 7 i
  /-- Total number of rows loaded at startup. -/
  bound : s 4 = count
  /-- Number of completed descriptors. -/
  index : (s 5).val = i
  /-- Address of the next ordinal word. -/
  ordinal : s 6 = cursorAt ord 1 i

private theorem directory_step {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {r : Range w}
    (hs : AtRow self base count ord i s) (hi : i < count.val)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = r)
    (bits : ℕ → Bool) (ok : r.allowed self pub m bits) :
    ∃ es t, Runs pub macros step s m es t (r.apply self pub m bits) ∧
      AtRow self base count ord (i+1) t ∧ traceCost es ≤ 19 + decision.depth + r.teamCost self := by
  obtain ⟨es,a,load,hc,ha,ha3,ha6,hoff,hkeep⟩ := loadRange_runs pub macros s m hs.one hs.zero
  have hr : rangeBank a = r := by rwa [hs.baseAddr, hs.ordinal, table] at ha
  have ateam := (hkeep 0 (by decide) (by decide)).trans hs.team
  have aone := (hkeep 1 (by decide) (by decide)).trans hs.one
  have azero := (hkeep 2 (by decide) (by decide)).trans hs.zero
  obtain ⟨role,sel,hready⟩ := ready_of_allowed ok hr ateam aone azero
  obtain ⟨fs,b,dispatch,low,hf⟩ := Decision.run pub macros a m bits
    ((Range.role_eq hr ateam aone azero).trans sel) aone hoff hready
  rw [decision_code, Range.finished_eq hr ateam aone azero sel] at dispatch
  let t := Function.update b 5 (b 5 + b 1)
  have inc : Runs pub macros (.binary .add 5 5 1) b (r.apply self pub m bits) [tick w] t
      (r.apply self pub m bits) := Runs.localStep _ rfl rfl
  refine ⟨_,t,load.seq (dispatch.seq inc),?_,?_⟩
  · have same (j : Reg) (hj : j.val < 16) (h5 : j ≠ 5) : t j = a j :=
      (Function.update_of_ne h5 ..).trans (low j hj)
    refine ⟨(same 0 (by decide) (by decide)).trans ateam, (same 1 (by decide) (by decide)).trans aone,
      (same 2 (by decide) (by decide)).trans azero, ?_, ?_, ?_, ?_⟩
    · rw [same 3 (by decide) (by decide), ha3, hs.baseAddr]
      simp only [cursorAt, add_nsmul, one_nsmul, add_assoc]
    · exact (same 4 (by decide) (by decide)).trans ((hkeep 4 (by decide) (by decide)).trans hs.bound)
    · have h5 := hkeep 5 (by decide) (by decide)
      have hfit : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt count.isLt
      simp only [t,Function.update_self,low 5 (by decide),low 1 (by decide),aone,h5,
        Fin.val_add, hs.index]
      have hw : 1 < 2^w := by omega
      simp [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hfit]
    · rw [same 6 (by decide) (by decide), ha6, hs.ordinal]
      simp only [cursorAt, add_nsmul, one_nsmul, add_assoc]
  · have hp : r.teamCost self = payloadCost role (a 11).val := by
      rw [Range.teamCost, sel, ← congrArg Range.width hr]
      rfl
    rw [cost_append,cost_append,hc,hp]
    change 17 + (traceCost fs + 1) ≤ _
    omega

/-- The fixed program reads its two public directory cursors, executes each incident
range on the current team, and produces the ordered memory fold. Its charge is linear
in the number of rows plus payload work on this team alone. -/
theorem table_runs (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (bits : ℕ → ℕ → Bool)
    (table : ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (allowed : ∀ i < (directoryFrame pub m 13).val,
      (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) :
    ∃ es t, Runs pub macros transmitRanges s m es t
        (tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val) ∧
      traceCost es ≤ setup.slots + (20 + decision.depth) * (directoryFrame pub m 13).val +
        (∑ i ∈ Finset.range (directoryFrame pub m 13).val, (rows i).teamCost (directoryFrame pub m 0)) + 1 := by
  let self := directoryFrame pub m 0
  let base := directoryFrame pub m 12
  let count := directoryFrame pub m 13
  let ord := directoryFrame pub m 20
  let M := tableMemory rows self pub m bits
  let Inv := fun i t mt => AtRow self base count ord i t ∧ mt = M i
  let cost := fun i => 19 + decision.depth + (rows i).teamCost self
  obtain ⟨es,a,rs,hc,hself,h1,h0,h5,h3,h4,h6⟩ := setup_runs pub macros s m
  have init : Inv 0 a m :=
    ⟨⟨hself,h1,h0,by simpa [cursorAt,base] using h3,h4,by simp [h5],by simpa [cursorAt,ord] using h6⟩,rfl⟩
  have oneStep i (hi : i < count.val) t mt (h : Inv i t mt) :
      ∃ es z mz, Runs pub macros step t mt es z mz ∧ Inv (i+1) z mz ∧ traceCost es ≤ cost i := by
    rcases h with ⟨h, rfl⟩
    obtain ⟨fs,z,r,hz,hf⟩ := directory_step (macros := macros) h hi (table i hi) (bits i) (allowed i hi)
    exact ⟨fs,z,_,r,⟨hz,rfl⟩,hf⟩
  obtain ⟨fs,z,mz,r,hz,hf⟩ := loop_runs 5 4 step count.val cost Inv
    (fun _ _ _ h => ⟨h.1.index, congrArg Fin.val h.1.bound⟩) oneStep 0 (Nat.zero_le _) a m init
  refine ⟨_,z,rs.seq (hz.2 ▸ r),?_⟩
  rw [cost_append]
  have he : (∑ i ∈ Finset.Ico 0 count.val, (cost i + 1)) =
      (20 + decision.depth) * count.val + ∑ i ∈ Finset.range count.val, (rows i).teamCost self := by
    rw [Nat.Ico_zero_eq_range]
    have eq (i : ℕ) : cost i + 1 = (20 + decision.depth) + (rows i).teamCost self := by
      dsimp [cost]; omega
    simp only [eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
    ring
  rw [he] at hf
  exact (Nat.add_le_add hc hf).trans (by dsimp [count,self]; omega)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionRowSafety.lean
section

/-! # Endpoint arithmetic and physical sender agreement at a directory row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Address safety for each potentially selected role on every actual prefix memory.
A malformed row need not select a role, and sender equality is established by the
returning comparison. -/
def Range.arithmeticSafe (row : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w) : Prop :=
  ∀ mode, row.selected self = some (some mode) → ∀ bits : ℕ → Bool, ∀ j < row.width.val,
    ∀ t : Bank w, rangeBank t = row → t 0 = self → t 1 = 1 → t 2 = 0 → t 16 = Fin.ofNat _ j →
      mode.addressSafe pub t (rangeMemory mode pub (row.bank self) m bits j)

private theorem bank_atCursor (s : Bank w) (j : ℕ) (t : Bank w)
    (ht : sameRange (Function.update s 16 (Fin.ofNat _ j)) t) :
    rangeBank t = rangeBank s ∧ t 0 = s 0 ∧ t 1 = s 1 ∧ t 2 = s 2 ∧ t 16 = Fin.ofNat _ j := by
  have h (i : Reg) (hi : i.val < 16) : t i = s i :=
    (ht i hi.le).trans (Function.update_of_ne (fun he => by subst i; omega) ..)
  refine ⟨?_, h 0 (by decide), h 1 (by decide), h 2 (by decide), (ht 16 (by decide)).trans (Function.update_self ..)⟩
  simp only [rangeBank, h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide),
    h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)]

/-- The frame-level bound supplies the address-safety contract used to invert a scan. -/
theorem Range.safeScan {row : Range w} {self : Word w} {pub : Arg → Word w} {m : Memory w} {s : Bank w}
    (safe : row.arithmeticSafe self pub m) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) (mode : Role)
    (sel : decision.role s = some (some mode)) : SafeScan mode pub s m := by
  intro bits j hj t ht
  obtain ⟨hb,ha,hone,hzero,hcursor⟩ := bank_atCursor s j t ht
  have width : s 11 = row.width := congrArg Range.width hr
  rw [Range.memory_eq hr hself h1 h0]
  exact safe mode ((Range.role_eq hr hself h1 h0).symm.trans sel) bits j (width ▸ hj) t
    (hb.trans hr) (ha.trans hself) (hone.trans h1) (hzero.trans h0) hcursor

/-- A returned scan verifies the sender's equality for the descriptor, independently of
the scratch registers chosen to read that descriptor. -/
theorem Range.allowed_of_ready {row : Range w} {self : Word w} {pub : Arg → Word w} {m : Memory w}
    {s : Bank w} {bits : ℕ → Bool} {role : Option Role}
    (safe : row.arithmeticSafe self pub m) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (sel : row.selected self = some role) (ok : Ready role pub s m bits) :
    row.allowed self pub m bits := by
  refine ⟨role,sel, ?_⟩
  intro mode he j hj t ht hteam hone hzero hoff
  subst role
  have hs := safe mode sel bits j hj t ht hteam hone hzero hoff
  cases mode with
  | sharedHere | dataHere | receiveA | receiveB => exact hs
  | sendData =>
    refine ⟨hs, ?_⟩
    let v := Function.update s 16 (Fin.ofNat _ j)
    have width : s 11 = row.width := congrArg Range.width hr
    have hcheck := (ok .sendData rfl j (width ▸ hj) v (fun _ _ => rfl)).2
    have hv : rangeBank v = row := (bank_atCursor s j v (fun _ _ => rfl)).1.trans hr
    have heq := ht.trans hv.symm
    have h10 : t 10 = v 10 := congrArg Range.teamB heq
    have h12 : t 12 = v 12 := congrArg Range.source heq
    have h15 : t 15 = v 15 := congrArg Range.ordinal heq
    have h16 : t 16 = v 16 := by simpa [v] using hoff
    rw [Range.memory_eq hr hself h1 h0] at hcheck
    simpa only [endpointNat_eq, h10, h12, h15, h16] using hcheck

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISALoops.lean
section

/-!
# Counted loops in the finite word evaluator

The converse invariant applies even when the loop body has rejecting branches.
Every successful loop history satisfies the checked exit condition.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Any returned history of a loop preserves every invariant preserved by
successful body executions and leaves its actual guard false. -/
theorem Runs.while_invariant {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (cursor bound : Reg) (body : Code) (Inv : Bank w → Memory w → Prop)
    (step : ∀ {s m es t mt}, Inv s m → s cursor < s bound →
      Runs pub macros body s m es t mt → Inv t mt)
    (same : c = .whileLt cursor bound body) (init : Inv s m) :
    Inv t mt ∧ ¬ t cursor < t bound := by
  induction run with
  | atom ha _ _ => subst same; cases ha
  | seq | ifEq | ifLt | choose => contradiction
  | whileDone guard => cases same; exact ⟨init,guard⟩
  | whileStep guard first loop ih₁ ih₂ =>
    cases same
    exact ih₂ rfl (step init guard first)

end RoutingISA

end BorderVNP
end Computability
end OAI

end
