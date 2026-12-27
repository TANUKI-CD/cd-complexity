-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.RoutingISATransmissionTicks
import OAI.Computability.BorderVNP.TransmissionExteriorWire
import OAI.Computability.BorderVNP.TransmissionImageReturns
import OAI.Computability.BorderVNP.RoutingISAPaddingSchedule
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.CubeISAOwnedScan
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.CubeSharedRowsEmission
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.RoutingISATableOrdinalEquiv

-- OAI/Computability/BorderVNP/RoutingWireReads.lean
section

/-! # Native reads of the header, two transmission legs and padding

The routing program reads words of initialized RAM at physical processor addresses.
The wire-layout equivalence identifies each such word with its Boolean component
in the common exterior assignment, including at the higher endpoint of a block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
  (L : WireLayout (R+1) r link) (u v : Fin (R+1)) (hne : u ≠ v) (pin : Fin d → Bool)
  (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
  (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)

private theorem exterior_region (b : Block (R+1)) (z : L.Slot b) :
    ext (b,L.coordinates b z) = L.regionValues (L.exteriorEquiv ext) b z := by
  have h := congrFun (L.exteriorEquiv.symm_apply_apply ext) (b,L.coordinates b z)
  change L.regionValues _ b ((L.coordinates b).symm (L.coordinates b z)) = _ at h
  simpa only [Equiv.symm_apply_apply] using h.symm

include physical

/-- Physical RAM read for any of the four regions of the actual unordered block. -/
theorem Wiring.read_message_region (hw : 0 < w) (z : L.Slot (blockOf u v hne)) :
    readings m (physicalBitAddress u.val (R+1) (G.program.length+t) link v.val
      (L.position (blockOf u v hne) z).val) =
      (L.regionValues (L.exteriorEquiv ext) (blockOf u v hne) z).toNat := by
  exact (G.read_exterior_val hw u v hne pin ext ibase hbase starbase m physical _).trans
    (congrArg Bool.toNat (exterior_region L ext (blockOf u v hne) z))

/-- The actual processor RAM prefix returns the broadcast component of its shared block. -/
theorem Wiring.read_message_header (hw : 0 < w) (i : Fin L.header) :
    readings m (physicalBitAddress u.val (R+1) (G.program.length+t) link v.val i.val) =
      ((L.exteriorEquiv ext).broadcast (blockOf u v hne) i).toNat :=
  G.read_message_region L u v hne pin ext ibase hbase starbase m physical hw (.inl i)

/-- The actual padding scan reads each bit of the unused suffix in its native order. -/
theorem Wiring.read_message_padding (hw : 0 < w) (i : Fin (L.slack (blockOf u v hne))) :
    let b := blockOf u v hne
    readings m (physicalBitAddress u.val (R+1) (G.program.length+t) link v.val
      (L.header + (legLoad L.three L.width b.val.1 b.val.2 +
        (legLoad L.three L.width b.val.2 b.val.1 + i.val)))) =
      ((L.exteriorEquiv ext).padding ⟨b,i⟩).toNat :=
  G.read_message_region L u v hne pin ext ibase hbase starbase m physical hw (.inr (.inr (.inr i)))

/-- With the genuine prefix and total tables installed, the processor at the specified
endpoint reads exactly its oriented hop. The same physical word is visible to its relay. -/
theorem Wiring.read_message_leg (hw : 0 < w) {endpoint relay : Fin (R+1)}
    (p : Hop L.three L.width endpoint relay)
    (shared : blockOf u v hne = blockOf endpoint relay (hop_ne_relay p))
    (pub : Arg → ℕ) (tab : AddressTables L.three L.width pub (readings m))
    (head : frameField pub (readings m) 5 = L.header) :
    readings m (physicalBitAddress u.val (R+1) (G.program.length+t) link v.val
      (legPosition pub (readings m) endpoint relay p.1 (p.2.val / ((R+1)-2)))) =
      ((L.exteriorEquiv ext).hop endpoint relay p).toNat := by
  rw [tab.legPosition_eq p, head]
  rcases lt_or_gt_of_ne (hop_ne_relay p) with huv | hvu
  · let b : Block (R+1) := ⟨(endpoint,relay),huv⟩
    have hslot : blockOf endpoint relay (hop_ne_relay p) = b := by simp [blockOf,b,huv]
    have hread := G.read_exterior_val hw u v hne pin ext ibase hbase starbase m physical
      (L.position b (.inr (.inl p)))
    rw [shared, hslot] at hread
    have he := congrArg Bool.toNat (exterior_region L ext b (.inr (.inl p)))
    change _ = ((L.exteriorEquiv ext).hop endpoint relay p).toNat at he
    simpa only [L.position_low, b, ite_eq_right (not_lt_of_gt huv), Nat.add_zero, Nat.zero_add, Nat.add_comm] using hread.trans he
  · let b : Block (R+1) := ⟨(relay,endpoint),hvu⟩
    have hslot : blockOf endpoint relay (hop_ne_relay p) = b := by simp [blockOf,b,not_lt_of_gt hvu]
    have hread := G.read_exterior_val hw u v hne pin ext ibase hbase starbase m physical
      (L.position b (.inr (.inr (.inl p))))
    rw [shared, hslot] at hread
    have he := congrArg Bool.toNat (exterior_region L ext b (.inr (.inr (.inl p))))
    change _ = ((L.exteriorEquiv ext).hop endpoint relay p).toNat at he
    simpa only [L.position_high, b, ite_eq_left hvu, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hread.trans he

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingWirePadding.lean
section

/-! # Padding scans of the physical routing blocks

The scan begins immediately after both directed legs. Its endpoint is the actual
processor count times the link width. In either orientation these are exactly
the padding components of the corresponding unordered block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- Scanning one partner's physical suffix is equivalent to requiring all padding
variables in the associated unordered message block to be zero. -/
theorem TransferBank.padding_iff (hw : 0 < w) {u : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) (v : Fin (R+1)) (hd : u ≠ v) :
    let f := G.transferFrame u L.header A.dst
    f.ZeroFrom (readings A.mem) (f.usedPrefix A.schedule.fit L.width v) v ↔
      ∀ i : Fin (L.slack (blockOf u v hd)), (L.exteriorEquiv ext).padding ⟨blockOf u v hd,i⟩ = false := by
  intro f
  let b := blockOf u v hd
  let start := L.header + (legLoad L.three L.width b.val.1 b.val.2 + legLoad L.three L.width b.val.2 b.val.1)
  have hs : f.usedPrefix A.schedule.fit L.width v = start := by
    change L.header + legLoad L.three L.width u v + legLoad L.three L.width v u = _
    by_cases huv : u < v <;> simp [start,b,blockOf,huv,Nat.add_assoc,Nat.add_comm]
  have cap : f.capacity = r*link := Nat.mul_comm ..
  have room : start ≤ r*link := by simpa only [start,Nat.add_assoc] using L.fits b
  have len : L.slack b = r*link-start := by simp only [WireLayout.slack,start,Nat.add_assoc]
  have read (i : Fin (L.slack b)) : readings A.mem (f.addr v (start+i.val)) =
      ((L.exteriorEquiv ext).padding ⟨b,i⟩).toNat := by
    simpa only [start,b,f,BroadcastFrame.addr,Wiring.transferFrame,Nat.add_assoc] using
      G.read_message_padding L u v hd pin ext A.ibase A.hbase A.starbase A.mem A.physical hw i
  rw [hs]
  constructor
  · intro h i
    apply Bool.toNat_eq_zero.mp
    rw [← read i]
    apply h _ (Nat.le_add_right ..)
    have hi : i.val < r*link-start := len ▸ i.isLt
    omega
  · intro h j hstart hj
    let i : Fin (L.slack b) := ⟨j-start,by rw [len]; omega⟩
    have he : start+i.val = j := Nat.add_sub_of_le hstart
    exact he ▸ (read i).trans (Bool.toNat_eq_zero.mpr (h i))

/-- All teams' actual suffix scans check exactly all global padding bits. -/
theorem transfer_padding_iff (hw : 0 < w)
    (A : ∀ u, TransferBank G pin ext L.width w L.header u) :
    (∀ u v : Fin (R+1), u ≠ v →
      let f := G.transferFrame u L.header (A u).dst
      f.ZeroFrom (readings (A u).mem) (f.usedPrefix (A u).schedule.fit L.width v) v) ↔
      ∀ i, (L.exteriorEquiv ext).padding i = false := by
  constructor
  · intro h i
    obtain ⟨⟨⟨u,v⟩,huv⟩,i⟩ := i
    have hp := ((A u).padding_iff hw v huv.ne).mp (h u v huv.ne)
    have hb : blockOf u v huv.ne = ⟨(u,v),huv⟩ := by simp [blockOf,huv]
    rw [hb] at hp
    exact hp i
  · intro h u v hd
    exact ((A u).padding_iff hw v hd).mpr fun _ => h _

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingWireRelay.lean
section

/-! # The native relay test on the two physical message positions

Each routed data bit occurs once on each side of its relay. Reading the two
computed addresses in the relay's own RAM gives exactly the pair compared by
the global message check. Both words are genuine Boolean values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- Reading a routed address at the relay gives the appropriate physical message
variable, even though the leg is indexed by its logical endpoint. -/
theorem TransferBank.read_relay_hop (hw : 0 < w) {v : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header v) {u : Fin (R+1)}
    (p : Hop L.three L.width u v) :
    readings A.mem (routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val / ((R+1)-2))) =
      ((L.exteriorEquiv ext).hop u v p).toNat := by
  have hd := hop_ne_relay p
  obtain ⟨f0,f1,_,f3,f4,f5,_⟩ := A.schedule.frame
  have neq : v.val ≠ u.val := fun he => hd (Fin.ext he.symm)
  simp only [routedAddress,f0,f1,f3,f4,Wiring.transferFrame,ite_eq_right neq]
  exact G.read_message_leg L v u hd.symm pin ext A.ibase A.hbase A.starbase A.mem
    A.physical hw p (blockOf_swap ..) (readings A.pub) A.schedule.table f5

/-- Equality of the two initialized physical words at the checked quotient is
equivalent to equality of the two legs of this bit in the abstract routing message. -/
theorem TransferBank.relay_hop_iff (hw : 0 < w) {v : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header v) {u : Fin (R+1)}
    (p : Hop L.three L.width u v) :
    RelayWordAgrees (readings A.pub) (readings A.mem) u v p.1 (p.2.val / ((R+1)-2)) ↔
      (L.exteriorEquiv ext).hop u v p =
        (L.exteriorEquiv ext).hop p.1 v (otherHop L.three L.width p) := by
  let p' := otherHop L.three L.width p
  have hr := A.read_relay_hop hw p'
  change readings A.mem (routedAddress (readings A.pub) (readings A.mem) p.1 v u (p.2.val/((R+1)-2))) = _ at hr
  rw [RelayWordAgrees,A.read_relay_hop hw p,hr]
  have inj : Function.Injective Bool.toNat := by decide
  exact ⟨fun h => inj h.1,fun h => ⟨congrArg Bool.toNat h,Bool.toNat_lt _⟩⟩

/-- On all relays together, the individual native tests impose precisely the
relay clause of the global physical-assignment check. -/
theorem transfer_relays_iff (hw : 0 < w) (A : ∀ v, TransferBank G pin ext L.width w L.header v) :
    (∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v),
      RelayWordAgrees (readings (A v).pub) (readings (A v).mem) u v p.1 (p.2.val / ((R+1)-2))) ↔
      ∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v),
        (L.exteriorEquiv ext).hop u v p = (L.exteriorEquiv ext).hop p.1 v (otherHop L.three L.width p) := by
  exact forall_congr' fun u => forall_congr' fun v => forall_congr' fun p => (A v).relay_hop_iff hw p

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingWireBroadcast.lean
section

/-! # Equivalence of the physical broadcast comparison and the message check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

private theorem incident_block {R : ℕ} (u v : Fin (R+1)) (h : u ≠ v) :
    Incident u (blockOf u v h) := by unfold blockOf; split <;> simp [Incident]

private theorem exists_partner {R : ℕ} {u : Fin (R+1)} {b : Block (R+1)} (hu : Incident u b) :
    ∃ (v : Fin (R+1)) (h : u ≠ v), blockOf u v h = b := by
  obtain ⟨⟨x,y⟩,hxy⟩ := b
  rcases hu with rfl | rfl
  · exact ⟨y,hxy.ne,by simp [blockOf,hxy]⟩
  · exact ⟨x,hxy.ne.symm,by simp [blockOf,not_lt_of_gt hxy]⟩

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The concrete header check in one team compares precisely the broadcasts
of its incident blocks. The reference partner is the one selected by the native code. -/
theorem TransferBank.broadcast_iff (hw : 0 < w) {u : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) :
    (G.transferFrame u L.header A.dst).Agrees (readings A.mem) ↔
      ∀ b c : Block (R+1), Incident u b → Incident u c →
        (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast c := by
  let f := G.transferFrame u L.header A.dst
  have hv := f.partner_spec L.three
  let partner : Fin (R+1) := ⟨f.partner,hv.2⟩
  have hp : u ≠ partner := fun h => hv.1 (congrArg Fin.val h.symm)
  have read (v : Fin (R+1)) (h : u ≠ v) (i : Fin L.header) :
      readings A.mem (f.addr v i) = ((L.exteriorEquiv ext).broadcast (blockOf u v h) i).toNat :=
    G.read_message_header L u v h pin ext A.ibase A.hbase A.starbase A.mem A.physical hw i
  constructor
  · intro h b c hb hc
    obtain ⟨v,hd,rfl⟩ := exists_partner hb
    obtain ⟨z,he,rfl⟩ := exists_partner hc
    funext i
    have hr (v : Fin (R+1)) (hd : u ≠ v) :
        ((L.exteriorEquiv ext).broadcast (blockOf u v hd) i).toNat =
          ((L.exteriorEquiv ext).broadcast (blockOf u partner hp) i).toNat :=
      (read v hd i).symm.trans ((h v v.isLt (fun he => hd (Fin.ext he.symm)) i i.isLt).trans (read partner hp i))
    have hx := (hr v hd).trans (hr z he).symm
    have inject : Function.Injective Bool.toNat := by decide
    exact inject hx
  · intro h v hv hd j hj
    let z : Fin (R+1) := ⟨v,hv⟩
    have hz : u ≠ z := fun he => hd (congrArg Fin.val he.symm)
    let i : Fin L.header := ⟨j,hj⟩
    have he := congrFun (h _ _ (incident_block u z hz) (incident_block u partner hp)) i
    exact (read z hz i).trans ((congrArg Bool.toNat he).trans (read partner hp i).symm)

/-- Running the physical header comparison at all teams is precisely the common
broadcast condition of the global message check. -/
theorem transfer_broadcasts_iff (hw : 0 < w)
    (A : ∀ u, TransferBank G pin ext L.width w L.header u) :
    (∀ u, (G.transferFrame u L.header (A u).dst).Agrees (readings (A u).mem)) ↔
      LocalBroadcast (L.exteriorEquiv ext).broadcast :=
  forall_congr' (fun u => (A u).broadcast_iff hw)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingWireChecks.lean
section

/-! # Reading the complete routing condition in the actual team memories

The fixed header is read at one block. A source reads the payload at its
oriented leg, the intermediate team reads both addressed copies, and the
remaining slots are checked at the physical padding positions. These five
families of memory conditions have exactly one shared exterior assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The source end of the directed leg reads its own initialized RAM word at the
actual frame and table address. -/
theorem TransferBank.read_source_hop (hw : 0 < w) {u v : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) (p : Hop L.three L.width u v) :
    readings A.mem (routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val/((R+1)-2))) =
      ((L.exteriorEquiv ext).hop u v p).toNat := by
  obtain ⟨f0,f1,_,f3,f4,f5,_⟩ := A.schedule.frame
  simp only [routedAddress,f0,f1,f3,f4,Wiring.transferFrame,ite_true]
  exact G.read_message_leg L u v (hop_ne_relay p) pin ext A.ibase A.hbase A.starbase A.mem
    A.physical hw p rfl (readings A.pub) A.schedule.table f5

/-- The successive native snapshots, each preserving its own processor input and
scheduling table. Every used leg may be read at a different instant. -/
structure WireSnapshots (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link) (w : ℕ) where
  /-- Input to the header check at each team. -/
  header : ∀ u, TransferBank G pin ext L.width w L.header u
  /-- Memory from which the source bit is read. -/
  source : ∀ u v, Hop L.three L.width u v → TransferBank G pin ext L.width w L.header u
  /-- Memory used in each comparison of two routed positions. -/
  relay : ∀ u v, Hop L.three L.width u v → TransferBank G pin ext L.width w L.header v
  /-- Memory at the beginning of a complete suffix scan. -/
  padding : ∀ u, TransferBank G pin ext L.width w L.header u

/-- Validity of all five physical predicates at their own snapshots. -/
def WireSnapshots.Passes (S : WireSnapshots G pin ext L w)
    (b : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) : Prop :=
  (∀ u, (G.transferFrame u L.header (S.header u).dst).Agrees (readings (S.header u).mem)) ∧
  (∀ i : Fin L.header, readings (S.header b.val.1).mem
    (physicalBitAddress b.val.1 (R+1) (G.program.length+t) link b.val.2 i) = (header i).toNat) ∧
  (∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v), u = sourceTeam high u p.1 p.2.val →
    let A := S.source u v p
    readings A.mem (routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val/((R+1)-2))) =
      (payload (min u p.1) (max u p.1) p.2.val).toNat) ∧
  (∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v),
    let A := S.relay u v p
    RelayWordAgrees (readings A.pub) (readings A.mem) u v p.1 (p.2.val/((R+1)-2))) ∧
  (∀ u v : Fin (R+1), u ≠ v →
    let A := S.padding u
    let f := G.transferFrame u L.header A.dst
    f.ZeroFrom (readings A.mem) (f.usedPrefix A.schedule.fit L.width v) v)

/-- Different native scratch states give the same five predicates on the one
shared exterior assignment. -/
theorem WireSnapshots.passes_iff (hw : 0 < w) (S : WireSnapshots G pin ext L w)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    S.Passes fixed header high payload ↔ Checks L.three L.width fixed header high payload (L.exteriorEquiv ext) := by
  have inj : Function.Injective Bool.toNat := by decide
  have hf : blockOf fixed.val.1 fixed.val.2 fixed.property.ne = fixed := by
    obtain ⟨⟨u,v⟩,h⟩ := fixed
    simp [blockOf,h]
  let B := S.header fixed.val.1
  have hheader (i : Fin L.header) := G.read_message_header L fixed.val.1 fixed.val.2 fixed.property.ne
    pin ext B.ibase B.hbase B.starbase B.mem B.physical hw i
  simp only [hf] at hheader
  rw [WireSnapshots.Passes, Checks, transfer_broadcasts_iff hw S.header, transfer_padding_iff hw S.padding]
  constructor
  · rintro ⟨broadcast,atFixed,atSource,relays,padding⟩
    exact ⟨broadcast,funext fun i => inj ((hheader i).symm.trans (atFixed i)),
      fun u v p hs => inj (((S.source u v p).read_source_hop hw p).symm.trans (atSource u v p hs)),
      fun u v p => ((S.relay u v p).relay_hop_iff hw p).mp (relays u v p),padding⟩
  · rintro ⟨broadcast,atFixed,atSource,relays,padding⟩
    exact ⟨broadcast,fun i => (hheader i).trans (congrArg Bool.toNat (congrFun atFixed i)),
      fun u v p hs => ((S.source u v p).read_source_hop hw p).trans (congrArg Bool.toNat (atSource u v p hs)),
      fun u v p => ((S.relay u v p).relay_hop_iff hw p).mpr (relays u v p),padding⟩

/-- A single team-bank snapshot for all the physical checks. -/
def WireSnapshots.common (A : ∀ u, TransferBank G pin ext L.width w L.header u) : WireSnapshots G pin ext L w :=
  ⟨A,fun u _ _ => A u,fun _ v _ => A v,A⟩

/-- Validity of the physical tests when each team uses one common bank snapshot. -/
abbrev PhysicalWireChecks (A : ∀ u, TransferBank G pin ext L.width w L.header u)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) : Prop :=
  (WireSnapshots.common A).Passes fixed header high payload

/-- At a common bank snapshot the physical RAM checks are equivalent to the
abstract message predicates. -/
theorem physicalWireChecks_iff (hw : 0 < w) (A : ∀ u, TransferBank G pin ext L.width w L.header u)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    PhysicalWireChecks A fixed header high payload ↔
      Checks L.three L.width fixed header high payload (L.exteriorEquiv ext) :=
  (WireSnapshots.common A).passes_iff hw fixed header high payload

/-- Even when the initialized banks and scratch states depend on the proposed physical
bits, exactly one exterior assignment passes all word-RAM checks for a fixed term. -/
theorem existsUnique_physicalWireChecks (hw : 0 < w)
    (A : ∀ (ext : Exterior R r link → Bool) u, TransferBank G pin ext L.width w L.header u)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    ∃! ext, PhysicalWireChecks (A ext) fixed header high payload := by
  obtain ⟨e,pass,unique⟩ := L.existsUnique_exterior fixed header high payload
  refine ⟨e,(physicalWireChecks_iff hw _ ..).mpr pass,fun ext h => ?_⟩
  exact unique ext ((physicalWireChecks_iff hw _ ..).mp h)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingWireNative.lean
section

/-! # Native success and soundness at the logical message coordinates

The compiled header, relay and padding instruction fragments return on exactly
their local clauses of the exterior assignment. Their original time bounds
and final memory properties are retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
  {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)

/-- Native header-copy and comparison on an actual processor input, at its proved
clock, return exactly when the incident messages have one common broadcast. -/
theorem TransferBank.native_broadcast (hw : 0 < w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    let f := G.transferFrame u L.header A.dst
    TestRun A.pub macros readBroadcast s A.mem f.readTicks
      (∀ b c : Block (R+1), Incident u b → Incident u c →
        (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast c)
      (fun z => f.Stable z.reg ∧ z.mem = f.copied (readings A.mem) f.header) := by
  intro f
  have hp := f.partner_spec L.three
  let v : Fin (R+1) := ⟨f.partner,hp.2⟩
  have hd : u ≠ v := fun he => hp.1 (congrArg Fin.val he.symm)
  have bits : f.ReferenceBits (readings A.mem) := by
    intro j hj
    exact (G.read_message_header L u v hd pin ext A.ibase A.hbase A.starbase A.mem A.physical
      hw ⟨j,hj⟩).trans_lt (Bool.toNat_lt _)
  exact (readBroadcast_test f A.pub macros s A.mem A.schedule.frame A.schedule.fit bits).mono
    le_rfl (A.broadcast_iff hw) (fun _ h => h)

/-- Native scan over all incident padding positions. Every return validates the typed
padding bits, and zero padding supplies a returning run within the same cost. -/
theorem TransferBank.native_padding (hw : 0 < w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    let f := G.transferFrame u L.header A.dst
    NativeLinkCheck A.pub macros checkPadding s A.mem
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots)
      (∀ (v : Fin (R+1)) (hd : u ≠ v) (i : Fin (L.slack (blockOf u v hd))),
        (L.exteriorEquiv ext).padding ⟨blockOf u v hd,i⟩ = false) := by
  intro f
  have h := checkPadding_schedule f A.pub macros s A.mem A.schedule.frame A.schedule.fit L.width
    A.schedule.table A.schedule.pair A.schedule.capacity
  constructor
  · intro good
    exact h.complete (fun v hv => ((A.padding_iff hw v (fun h => hv (congrArg Fin.val h.symm)))).mpr (good v _))
  · intro es q m run
    obtain ⟨hm,pass⟩ := h.sound run
    exact ⟨hm, fun v hd => (A.padding_iff hw v hd).mp (pass v (fun eq => hd (Fin.ext eq.symm)))⟩

/-- On an initialized public scheduling table the actual relay code tests the two
copies of every oriented message bit. The frame bounds apply at the real RAM word width. -/
theorem TransferBank.native_relays (hw : 0 < w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (l : TableLayout) (row : ℕ → TableRow) (hcount : l.teams = R+1)
    (hwidth : L.width = fun a b => l.widthMatrix row (Fin.cast hcount.symm a) (Fin.cast hcount.symm b))
    (al : l.Allocated w) (fit : l.RowsFit w row) (base : (A.pub 0).val = l.frame)
    (fields : l.frameFields (readings A.mem))
    (widths : ∀ i < l.teams^2, readings A.mem (l.widths+i) = l.pairWidth row l.count i)
    (space : RelayRooms w l.teams (fun x y => l.partnerLength row x u.val y)
      (readings A.pub) (readings A.mem) u.val) :
    let len := fun x y => l.partnerLength row x u.val y
    TestRun A.pub macros checkRelays s A.mem (relayCheckCost l.teams len)
      (∀ (x : Fin (R+1)) (p : Hop L.three L.width x u),
        (L.exteriorEquiv ext).hop x u p = (L.exteriorEquiv ext).hop p.1 u (otherHop L.three L.width p))
      (RelayState l (readings A.mem) u.val l.teams) := by
  intro len
  obtain ⟨frame,teams,count,records,widthsBase,offsets,used,ordinals⟩ := l
  change teams = R+1 at hcount
  subst teams
  let l : TableLayout := ⟨frame,R+1,count,records,widthsBase,offsets,used,ordinals⟩
  have hmat : L.width = l.widthMatrix row := hwidth
  have chk := checkRelays_test A.pub macros al row s A.mem fit base fields A.schedule.frame.1 u.isLt widths space
  apply chk.mono le_rfl _ (fun _ h => h)
  refine (relayChecks_iff_hops l row L.three u (readings A.pub) (readings A.mem)).trans ?_
  rw [← hmat]
  exact forall_congr' fun x => forall_congr' fun p => A.relay_hop_iff hw p

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionHeaderNative.lean
section

/-! # The physical block and native copy of the whole common header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {L : WireLayout (R+1) r link}

/-- The list of field bits viewed as one full physical block header. -/
def headerBits {H : ℕ} (bits : List Bool) (fit : bits.length = H) (j : Fin H) : Bool :=
  bits[j.val]'(fit ▸ j.isLt)

/-- The exterior bit assignment for a completely specified common header and demand
payloads. Both legs use the same payload, and every unused exterior wire is zero. -/
noncomputable def exterior (L : WireLayout (R+1) r link) (bits : List Bool) (fit : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) : Exterior R r link → Bool :=
  L.exteriorEquiv.symm ⟨fun _ => headerBits bits fit,
    fun u _ p => payload (min u p.1) (max u p.1) p.2.val,fun _ => false⟩

/-- Every unordered block actually contains the entire same list, including its branch bit. -/
theorem exterior_header (L : WireLayout (R+1) r link) (bits : List Bool) (fit : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (k : Block (R+1)) :
    (L.exteriorEquiv (exterior L bits fit payload)).broadcast k = headerBits bits fit := by
  simp [exterior]

/-- All physical routing, padding and header clauses hold, and they force this exterior
bit assignment uniquely. This includes an all-zero unit header and payload. -/
theorem exterior_unique (L : WireLayout (R+1) r link) (fixed : Block (R+1)) (bits : List Bool)
    (fit : bits.length = L.header) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    ∀ ext, Checks L.three L.width fixed (headerBits bits fit) high payload (L.exteriorEquiv ext) ↔
      ext = exterior L bits fit payload := by
  have valid : Checks L.three L.width fixed (headerBits bits fit) high payload
      (L.exteriorEquiv (exterior L bits fit payload)) := by
    unfold exterior
    rw [Equiv.apply_symm_apply]
    unfold Checks
    exact ⟨fun _ _ _ _ _ => rfl,rfl,fun _ _ _ _ => rfl,
      fun _ _ p => by simp [otherHop,min_comm,max_comm],fun _ => rfl⟩
  obtain ⟨x,_,unique⟩ := L.existsUnique_exterior fixed (headerBits bits fit) high payload
  exact fun ext => ⟨fun h => (unique ext h).trans (unique _ valid).symm,fun h => h ▸ valid⟩

/-- Read and compare the common bit list from the actual processor fields after
startup. No populated routing-table assumption is needed before these instructions. -/
theorem native_copy (L : WireLayout (R+1) r link) (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (bits : List Bool)
    (length : bits.length = L.header) (common : ∀ k, (L.exteriorEquiv ext).broadcast k = headerBits bits length)
    (ibase hbase starbase dst : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 0 < w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (image : (G.transferFrame u L.header dst).At (readings pub) (readings m))
    (fit : (G.transferFrame u L.header dst).Fits w (pub 0).val) :
    let f := G.transferFrame u L.header dst
    BoundedRun pub mac readBroadcast s m f.readTicks (fun z =>
      f.Stable z.reg ∧ z.mem = f.copied (readings m) L.header ∧
      ∀ j : Fin bits.length, z.mem (dst+j.val) = bits[j.val].toNat) := by
  intro f
  have h := f.partner_spec L.three
  let partner : Fin (R+1) := ⟨f.partner,h.2⟩
  have hp : u ≠ partner := fun he => h.1 (congrArg Fin.val he.symm)
  have read (v : Fin (R+1)) (hv : u ≠ v) (i : Fin L.header) :
      readings m (f.addr v i) = (headerBits bits length i).toNat := by
    have got := G.read_message_header L u v hv pin ext ibase hbase starbase m physical hw i
    rw [common] at got
    exact got
  have agree : f.Agrees (readings m) := by
    intro v hv hd j hj
    exact (read ⟨v,hv⟩ (fun he => hd (congrArg Fin.val he.symm)) ⟨j,hj⟩).trans (read partner hp ⟨j,hj⟩).symm
  have source : f.ReferenceBits (readings m) := fun i hi => (read partner hp ⟨i,hi⟩).trans_lt (Bool.toNat_lt _)
  apply ((readBroadcast_test f pub mac s m image fit source).complete agree).mono le_rfl
  rintro z ⟨stable,stored⟩
  refine ⟨stable,stored,?_⟩
  intro j
  have bound : j.val < L.header := length ▸ j.isLt
  change z.mem (f.dst+j.val) = _
  rw [stored,f.copied_at (readings m) (show j.val < f.header from bound)]
  exact read partner hp ⟨j.val,bound⟩

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingWireSnapshots.lean
section

/-! # Exterior multiplicity during a sequence of native checks

Scratch memory can change between the source, relay, and padding instructions.
Each snapshot records the currently initialized input and scheduling table. The
same exterior assignment is therefore read throughout all of these checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- In a finite sum over the actual processor-by-partner exterior variables, the
unique passing histories contribute the selected term once, in any additive monoid. -/
theorem sum_physical_snapshots {M : Type*} [AddCommMonoid M] (hw : 0 < w)
    (S : ∀ ext : Exterior R r link → Bool, WireSnapshots G pin ext L w)
    (b : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool)
    (value : M) :
    (∑ ext : Exterior R r link → Bool, if (S ext).Passes b header high payload then value else 0) = value := by
  obtain ⟨chosen,pass,unique⟩ := L.existsUnique_exterior b header high payload
  have h (ext : Exterior R r link → Bool) : (S ext).Passes b header high payload ↔ ext = chosen :=
    ((S ext).passes_iff hw ..).trans ⟨unique ext, fun he => he ▸ pass⟩
  simp only [h]
  simp

/-- Summing over all original exterior assignments and over the fully assigned
expansion terms returns exactly the original sum. Each term may have its own
leg widths, broadcast payload, and scratch snapshots throughout the checks. -/
theorem sum_expansion_snapshots {M ι : Type*} [AddCommMonoid M] [Fintype ι] (hw : 0 < w)
    (layout : ι → WireLayout (R+1) r link)
    (S : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (b : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → M) :
    (∑ ext : Exterior R r link → Bool, ∑ i : ι,
      if (S i ext).Passes (b i) (header i) (high i) (payload i) then value i else 0) = ∑ i, value i := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => sum_physical_snapshots hw (S i) (b i) (header i) (high i) (payload i) (value i)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedTrace.lean
section

/-! # Bounded positive executions with the exact chronological private bits

A row's physical scatter contributes private choices only in its accepted
callbacks. Counting loops and address calculation contribute ordinary ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM DiagonalResidueRAM Finset

/-- Bounded native return with the indicated flattened private choice stream
and positive event signs. -/
def TraceRun {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (c : Code)
    (s : Bank w) (m : Memory w) (bits : List Bool) (budget : ℕ) (post : Bank w → Memory w → Prop) : Prop :=
  ∃ es t mt, Runs pub macros c s m es t mt ∧ TraceOK es bits es.length ∧ traceCost es ≤ budget ∧ post t mt

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
variable {a b c : Code} {s : Bank w} {m : Memory w} {bs cs : List Bool} {l k : ℕ}
variable {P Q : Bank w → Memory w → Prop}

/-- Append two actual executions, retaining all their choice bits. -/
theorem TraceRun.seq (r : TraceRun pub macros a s m bs l P)
    (next : ∀ t mt, P t mt → TraceRun pub macros b t mt cs k Q) :
    TraceRun pub macros (.seq a b) s m (bs++cs) (l+k) Q := by
  obtain ⟨es,t,mt,ra,ta,ca,hp⟩ := r
  obtain ⟨fs,z,mz,rb,tb,cb,hq⟩ := next t mt hp
  exact ⟨_,z,mz,ra.seq rb,by simpa only [List.length_append] using ta.append tb,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ca cb),hq⟩

/-- Enlarge a tick budget and weaken the output condition. -/
theorem TraceRun.mono {v : ℕ} (r : TraceRun pub macros c s m bs k P) (h : k ≤ v)
    (post : ∀ t mt, P t mt → Q t mt) : TraceRun pub macros c s m bs v Q := by
  obtain ⟨es,t,mt,run,tr,cap,hp⟩ := r
  exact ⟨es,t,mt,run,tr,cap.trans h,post _ _ hp⟩

/-- An actual unsigned bounded execution contributes no private choices. -/
theorem traceRun_unsigned {post : NatState → Prop} (r : BoundedRun pub macros c s m k post)
    (h : c.unsigned = true) :
    TraceRun pub macros c s m [] k (fun t mt => post (.ofWords t mt)) := by
  obtain ⟨es,t,mt,run,cap,hp⟩ := r
  have fields := run.unsigned_events h
  refine ⟨es,t,mt,run,⟨rfl,?_,fun e he => (fields e he).2⟩,cap,hp⟩
  exact List.flatMap_eq_nil_iff.mpr fun e he => (fields e he).1

/-- A counted native loop concatenates exactly the per-iteration private words;
its physical time is the sum of the local bounds and the actual guard ticks. -/
theorem trace_counted (x y : Reg) (body : Code) (N : ℕ) (cost : ℕ → ℕ)
    (choices : ℕ → List Bool) (I : ℕ → Bank w → Memory w → Prop)
    (regs : ∀ i s m, I i s m → readings s x = i ∧ readings s y = N)
    (step : ∀ i < N, ∀ s m, I i s m → TraceRun pub macros body s m (choices i) (cost i) (I (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (start : I i s m) :
    TraceRun pub macros (.whileLt x y body) s m ((List.range' i (N-i)).flatMap choices)
      ((∑ j ∈ Ico i N, (cost j+1))+1) (I N) := by
  obtain ⟨hx,hy⟩ := regs i s m start
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases eqn : i = N
  · rw [eqn] at start ⊢
    refine ⟨_,s,m,Runs.whileDone (show ¬(s x).val < (s y).val by omega),?_,?_,start⟩
    · simp [TraceOK,tick]
    · simp [traceCost,tick,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]
  · have lt : i < N := by omega
    obtain ⟨es,t,mt,r,tr,cap,hp⟩ := step i lt s m start
    obtain ⟨fs,z,mz,next,tr',cap',done⟩ := trace_counted x y body N cost choices I regs step
      (i+1) lt t mt hp
    refine ⟨_,z,mz,Runs.whileStep (show (s x).val < (s y).val by omega) r next,?_,?_,done⟩
    · rw [show N-i = (N-(i+1))+1 by omega, List.range'_succ]
      simpa only [List.flatMap_cons,List.length_cons,List.length_append] using (tr.append tr').cons_tick
    · change 1+traceCost (es++fs) ≤ _
      rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        sum_eq_sum_Ico_succ_bot lt]
      omega
termination_by N-i

/-- The guard at a chosen or skipped candidate adds one tick and no bit. -/
theorem TraceRun.branch {a b : Code} {x y : Reg}
    (h : TraceRun pub macros (if s x = s y then a else b) s m bs k P) :
    TraceRun pub macros (.ifEq x y a b) s m bs (1+k) P := by
  obtain ⟨es,t,mt,r,tr,cap,hp⟩ := h
  exact ⟨_,t,mt,Runs.ifEq r,tr.cons_tick,show 1+traceCost es ≤ _ from Nat.add_le_add_left cap _,hp⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedTraceScan.lean
section

/-! # Chronological private words of the owned-row scanner

This version records every callback's actual private bits. Rejected digit
candidates fall through without consuming a bit. The native counter, fixed
preparation, and branch guards are included in the tick bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM DiagonalResidueRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Raw physical state after advancing a word-sized cursor using its unit register. -/
def bumpBank (s : Bank w) (cursor : Reg) : Bank w :=
  Function.update s cursor (s cursor + s 1)

private theorem bump_run (cursor : Reg) (s : Bank w) (m : Memory w) :
    TraceRun pub mac (.binary .add cursor cursor 1) s m [] 1 (fun t mt => t = bumpBank s cursor ∧ mt = m) := by
  have r : Runs pub mac (.binary .add cursor cursor 1) s m [tick w] (bumpBank s cursor) m :=
    Runs.localStep m rfl rfl
  exact ⟨_,_,_,r,by simp [TraceOK,tick],le_rfl,rfl,rfl⟩

/-- The chronological concatenation of private bits from the selected row
candidates, as a list indexed by the finite local counter. -/
def rowChoices {N : ℕ} (select : Fin N → Prop) [DecidablePred select] (bs : Fin N → List Bool) :=
  (List.ofFn fun t => if select t then bs t else []).flatten

/-- A full native row for prescribed local private bits. Preparation preserves
the actual word bank invariants needed by the physical scatter callback. -/
theorem traceRow_run {N : ℕ} (candidate body : Code) (prep : ℕ)
    (select : Fin N → Prop) [DecidablePred select] (bs : Fin N → List Bool) (cost : Fin N → ℕ)
    (I : ℕ → Bank w → Memory w → Prop) (P : Fin N → Bank w → Memory w → Prop)
    (regs : ∀ k s m, I k s m → readings s 18 = k ∧ readings s 19 = N)
    (prepare : ∀ (t : Fin N) s m, I t.val s m → TraceRun pub mac candidate s m [] prep (P t))
    (flag : ∀ t s m, P t s m → (s 40 = s 1 ↔ select t))
    (visit : ∀ t, select t → ∀ s m, P t s m → TraceRun pub mac body s m (bs t) (cost t)
      (fun u mu => I (t.val+1) (bumpBank u 18) mu))
    (skip : ∀ t, ¬select t → ∀ s m, P t s m → I (t.val+1) (bumpBank s 18) m)
    (s : Bank w) (m : Memory w) (start : I 0 s m) :
    TraceRun pub mac (rowLoop candidate body) s m (rowChoices select bs)
      ((∑ t : Fin N, (prep+3 + if select t then cost t else 1))+1) (I N) := by
  let b (k : ℕ) := if h : k < N then (if select ⟨k,h⟩ then bs ⟨k,h⟩ else []) else []
  let v (k : ℕ) := if h : k < N then (if select ⟨k,h⟩ then cost ⟨k,h⟩ else 1) else 1
  have step k (hk : k < N) s m (hi : I k s m) :
      TraceRun pub mac (.seq candidate (.seq (.ifEq 40 1 body .nop) (.binary .add 18 18 1))) s m
        (b k) (prep+(1+v k+1)) (I (k+1)) := by
    let t : Fin N := ⟨k,hk⟩
    have selectRun u mu (hu : P t u mu) :
        TraceRun pub mac (.ifEq 40 1 body .nop) u mu (b k) (1+v k)
          (fun a ma => I (k+1) (bumpBank a 18) ma) := by
      apply TraceRun.branch
      by_cases valid : select t
      · have he := (flag t u mu hu).mpr valid
        have ht : select ⟨k,hk⟩ := valid
        simpa [he,b,v,hk,t,ht] using visit t valid u mu hu
      · have he := (flag t u mu hu).not.mpr valid
        have no : Runs pub mac .nop u mu [tick w] u mu := Runs.localStep mu rfl rfl
        have eqn : b k = [] := by simp [b,hk,← show t = ⟨k,hk⟩ from rfl,valid]
        rw [ite_eq_right he,eqn,show v k = 1 by simp [v,hk,← show t = ⟨k,hk⟩ from rfl,valid]]
        exact ⟨_,_,_,no,by simp [TraceOK,tick],le_rfl,skip t valid u mu hu⟩
    have step' := (prepare t s m hi).seq (fun u mu hu =>
      (selectRun u mu hu).seq (fun a ma ha => (bump_run 18 a ma).mono le_rfl
        (fun z mz ⟨hz,hm⟩ => hz ▸ hm ▸ ha)))
    simpa only [List.nil_append,List.append_nil] using step'
  have run := trace_counted 18 19 _ N (fun k => prep+(1+v k+1)) b I regs step 0 (Nat.zero_le _) s m start
  have same : (List.range' 0 (N-0)).flatMap b = rowChoices select bs := by
    simp only [Nat.sub_zero,← List.range_eq_range',rowChoices, List.flatMap_def]
    apply congrArg List.flatten
    apply List.ext_getElem (by simp)
    intro i h _
    have hi : i < N := by simpa using h
    simp [b,hi]
  rw [same] at run
  apply run.mono ?_ (fun _ _ h => h)
  rw [Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro t _
  have eqn : v t.val = if select t then cost t else 1 := by
    unfold v; rw [dite_eq_left t.isLt]
  rw [eqn]
  omega

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterChoiceTape.lean
section

/-! # Slicing one chronological guess tape into the private fields of an owned row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.ChoiceTape

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM

/-- Consecutive bits of a tape, in execution order. -/
def segment (tape : ℕ → Bool) (start len : ℕ) := (List.range' start len).map tape

/-- Two consecutive slices of the same tape concatenate to the combined slice. -/
theorem segment_append (tape : ℕ → Bool) (start l k : ℕ) :
    segment tape start l ++ segment tape (start+l) k = segment tape start (l+k) := by
  simp only [segment,← List.map_append,List.range'_append_1]

/-- Zero-extended bits of an actual finite choice word. -/
def extend (xs : List Bool) (i : ℕ) := xs[i]?.getD false

/-- The extended tape and any finite slice starting at zero have a common continuation. -/
theorem compatible (xs : List Bool) (len : ℕ) :
    ∃ a b : List Bool, segment (extend xs) 0 len ++ a = xs ++ b := by
  have same : segment (extend xs) 0 xs.length = xs := by
    apply List.ext_getElem (by simp [segment])
    intro j _ hj
    simp [segment,extend,List.getElem?_eq_getElem hj]
  let last := max len xs.length
  refine ⟨segment (extend xs) (0+len) (last-len),segment (extend xs) (0+xs.length) (last-xs.length),?_⟩
  apply Eq.trans _ (congrArg (· ++ segment (extend xs) (0+xs.length) (last-xs.length)) same)
  rw [segment_append,segment_append]
  have h1 : len + (last-len) = last := Nat.add_sub_of_le (le_max_left ..)
  have h2 : xs.length + (last-xs.length) = last := Nat.add_sub_of_le (le_max_right ..)
  rw [h1,h2]

/-- Number of private choices consumed by a fixed digit table. -/
def privateCount : List Mode → ℕ
  | [] => 0
  | m::ms => (if m = .privateBit then 1 else 0) + privateCount ms

/-- Realize a digit table using successive tape bits only at its private positions. -/
def fill (tape : ℕ → Bool) : ℕ → List Mode → List Digit
  | _,[] => []
  | k,.selector::ms => .selector :: fill tape k ms
  | k,.crossing::ms => .crossing :: fill tape k ms
  | k,.unused::ms => .unused :: fill tape k ms
  | k,.privateBit::ms => .privateBit (tape k) :: fill tape (k+1) ms

/-- Filling a tape preserves every opcode and consumes exactly its predicted segment. -/
theorem fill_spec (tape : ℕ → Bool) (k : ℕ) (ms : List Mode) :
    (fill tape k ms).map Digit.mode = ms ∧ (fill tape k ms).flatMap Digit.choices = segment tape k (privateCount ms) := by
  induction ms generalizing k with
  | nil => simp [fill,privateCount,segment]
  | cons m ms ih =>
    cases m <;> simp [fill,privateCount,Digit.choices,Digit.mode,ih,segment,Nat.add_comm 1]
    rfl

/-- The starting tape offset for a trial. Unused finite indices contribute zero. -/
def offset {N : ℕ} (width : Fin N → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => offset width k + (if hk : k < N then width ⟨k,hk⟩ else 0)

/-- Concatenating all accepted trial slices produces precisely the initial tape word of their
total length. This includes all rejected trials as empty slices. -/
theorem row_segment {N : ℕ} (select : Fin N → Prop) [DecidablePred select] (bits : Fin N → List Bool)
    (width : Fin N → ℕ) (tape : ℕ → Bool)
    (h : ∀ t : Fin N, (if select t then bits t else []) = segment tape (offset width t.val) (width t)) :
    rowChoices select bits = segment tape 0 (offset width N) := by
  let chunk (j : ℕ) := if hj : j < N then (if select ⟨j,hj⟩ then bits ⟨j,hj⟩ else []) else []
  have loop (k : ℕ) (hk : k ≤ N) : (List.range k).flatMap chunk = segment tape 0 (offset width k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hl : k < N := hk
      rw [List.range_succ,List.flatMap_append,ih hl.le]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,chunk,hl,dite_true,h,offset]
      simpa only [Nat.zero_add] using segment_append tape 0 (offset width k) (width ⟨k,hl⟩)
  rw [← loop N le_rfl]
  unfold rowChoices
  rw [List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro j hj _
  have hl : j < N := by simpa using hj
  simp [chunk,hl]

end Cube.Scatter.ChoiceTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedRoutedStart.lean
section

/-! # Opening the routed selector and crossing streams of a physical symbol row

The team chooses its ordered endpoint view using the local grouping symbol,
then uses the strict row's fixed selector-prefix length to locate the start
of its crossing bits. Both pointers are computed from the installed frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.SharedRows

/-- Fetch the two pair-bank parameters and secondary selector width, select
the opposite endpoint, and form the two chronological source cursors. -/
def routedStart : Code := .block [
  readFrame 31 62 63 85, readFrame 32 62 63 86, readFrame 27 62 63 63, indirect 34 6,
  .ifEq 3 14 (.copy 33 15) (.copy 33 14),
  .binary .mul 36 3 10, .binary .add 36 36 33, .binary .mul 36 32 36,
  .binary .add 36 31 36, .binary .add 37 36 34]

private theorem headerRead (dst : Reg) (p : Arg → ℕ) (z : NatState) :
    (indirect dst 6).fixedEval p z =
      ⟨Function.update (Function.update (Function.update z.reg 63 6) 62 (z.reg 27+6))
        dst (z.mem (z.reg 27+6)),z.mem⟩ := by
  simp (config := {decide := true}) [indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

/-- A team holding one side of a strict row obtains precisely the view address
in the native shared descriptor and its crossing suffix. The low packet-loop
registers and all shared words survive this preparation. -/
theorem routedStart_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (lo hi : Fin l.groups) (ordered : lo < hi)
    (upper : Bool) (fit : l.Fits w (readings m)) (fields : l.Fields (readings m))
    (frame : readings pub 0 = l.frame) (d : readings s 10 = l.groups)
    (small : readings s 14 = lo.val) (large : readings s 15 = hi.val)
    (own : readings s 3 = (if upper then hi else lo).val)
    (endFit : l.view (if upper then hi else lo).val (if upper then lo else hi).val + l.selectors < 2^w) :
    TraceRun pub mac routedStart s m [] routedStart.slots (fun t mt =>
      let view := l.view (if upper then hi else lo).val (if upper then lo else hi).val
      readings t 36 = view ∧ readings t 37 = view+l.selectors ∧ mt = m ∧
        ∀ j : Reg, j.val < 24 → t j = s j) := by
  let ownIndex := (if upper then hi else lo).val
  let peerIndex := (if upper then lo else hi).val
  have top : ownIndex*l.groups + peerIndex < l.groups*l.groups := by
    have ho : ownIndex < l.groups := Fin.isLt _
    have hp : peerIndex < l.groups := Fin.isLt _
    exact (Nat.add_lt_add_left hp _).trans_le (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right l.groups ho)
  have cmp : ((if upper then hi else lo).val = lo.val) ↔ upper = false := by
    cases upper <;> simp [Fin.ext_iff.symm,ordered.ne']
  have scan (f : Word 8) (dst : Reg) (z : NatState) (hf : f.val ≤ 86) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe dst f _ z w (by rw [frame]; have := fit.headers.1; omega)
  have numeric : ownIndex*l.groups < 2^w ∧ ownIndex*l.groups+peerIndex < 2^w ∧
      l.stride*(ownIndex*l.groups+peerIndex) < 2^w ∧ l.view ownIndex peerIndex < 2^w := by
    have sq := fit.square
    change l.view ownIndex peerIndex + l.selectors < 2^w at endFit
    unfold Layout.view at endFit ⊢
    rw [pow_two] at sq
    omega
  have indirectSafe (z : NatState) (hz : z.reg 27 = l.header) :
      (indirect 34 6).fixedSafe w (readings pub) z := by
    have h6 := fit.headers.2
    simp (config := {decide := true}) [indirect,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,hz,h6]
    omega
  let st := NatState.ofWords s m
  have safe : routedStart.fixedSafe w (readings pub) st := by
    cases upper <;>
      simp (config := {decide := true}) [routedStart,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,readFrame_fixedEval,headerRead,addressOpFits,addressOp,st,NatState.ofWords,frame,
        scan _ _ _ (by decide : (85 : Word 8).val ≤ 86),scan _ _ _ (by decide : (86 : Word 8).val ≤ 86),
        scan _ _ _ (by decide : (63 : Word 8).val ≤ 86),indirectSafe,fields.declaration,fields.views.1,
        fields.views.2,fields.header.2.2,d,small,large,own,Fin.ext_iff.symm,ordered.ne'] at * <;>
      simp_all [ownIndex,peerIndex,Layout.view]
  obtain ⟨es,t,mt,r,cap,eqn⟩ := routedStart.runFixed pub mac s m safe
  have ret : mt = m := by
    apply funext; intro addr; apply Fin.ext
    exact congrFun (congrArg NatState.mem eqn) addr |>.trans (by
      by_cases e : (NatState.ofWords s m).reg 3 = (NatState.ofWords s m).reg 14 <;>
        simp [routedStart,Code.block,Code.fixedEval,readFrame_fixedEval,headerRead,e] <;> rfl)
  have stable j (hj : j.val < 24) : t j = s j := by
    apply r.keepsReg
    exact (by decide : ∀ j : Reg, j.val < 24 → routedStart.keeps j = true) j hj
  have post : readings t 36 = l.view ownIndex peerIndex ∧
      readings t 37 = l.view ownIndex peerIndex+l.selectors := by
    change (NatState.ofWords t mt).reg 36 = _ ∧ (NatState.ofWords t mt).reg 37 = _
    rw [eqn]
    cases upper <;> simp (config := {decide := true}) [routedStart,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,headerRead,addressOp,NatState.ofWords,ownIndex,peerIndex,Layout.view,frame,
      fields.declaration,fields.views.1,fields.views.2,fields.header.2.2,d,small,large,own,Fin.ext_iff.symm,ordered.ne']
  have signs := r.unsigned_events (by decide)
  exact ⟨es,t,mt,r,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (signs e he).1,
    fun e he => (signs e he).2⟩,cap,post.1,post.2,ret,stable⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRowPrepare.lean
section

/-! # Preparing an ordered pair for the native team traversal

The outer cursor already encodes both symbols in base `d`. Its linear index
also addresses the endpoint view emitted by the shared-row pass. The second
stream starts after the selector prefix in a strict row. A diagonal row has
an empty prefix and starts both cursors at the same address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowPrepare

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Public frame and secondary declaration fields needed by the team traversal. -/
structure Layout where
  /-- Base address of the public team frame. -/
  frame : ℕ
  /-- Base address of the declaration header, from frame field 63. -/
  header : ℕ
  /-- Alphabet size used to encode ordered symbol pairs. -/
  d : ℕ
  /-- Chosen coordinate of the cube. -/
  axis : ℕ
  /-- Number of selector bits preceding the crossing bits of a strict row. -/
  selectors : ℕ
  /-- Base address of the group-to-team owner table. -/
  ownerBase : ℕ
  /-- Base address of the ordered endpoint views. -/
  viewBase : ℕ
  /-- Spacing in words between consecutive endpoint views. -/
  stride : ℕ
  /-- Identifier of the team executing this traversal. -/
  teamID : ℕ

/-- The endpoint-view layout of the actual shared-row pass, for a given physical team. -/
def Layout.ofShared (l : SharedRows.Layout) (team : ℕ) : Layout :=
  ⟨l.frame,l.header,l.groups,l.axis,l.selectors,l.owners,l.banks,l.stride,team⟩

/-- The view addressed by a linear outer-loop cursor. -/
def Layout.view (l : Layout) (q : ℕ) := l.viewBase + l.stride*q

/-- The start of the crossing suffix, allowing the empty diagonal prefix. -/
def Layout.crossing (l : Layout) (q : ℕ) :=
  l.view q + if q/l.d = q%l.d then 0 else l.selectors

/-- The linear cursor addresses the same ordered buffer as the emitted descriptor. -/
theorem Layout.ofShared_view (l : SharedRows.Layout) (team q : ℕ) :
    (ofShared l team).view q = l.view (q/l.groups) (q%l.groups) := by
  simp [ofShared,view,SharedRows.Layout.view,Nat.div_add_mod']

/-- Actual memory values in the public and secondary frames. -/
structure Layout.Fields (l : Layout) (m : ℕ → ℕ) : Prop where
  team : m (l.frame+0) = l.teamID
  symbols : m (l.frame+59) = l.d
  declaration : m (l.frame+63) = l.header
  owners : m (l.frame+77) = l.ownerBase
  views : m (l.frame+85) = l.viewBase
  spacing : m (l.frame+86) = l.stride
  axis : m (l.header+5) = l.axis
  selectors : m (l.header+6) = l.selectors

/-- Recover the row-prepare frame from the descriptor frame and the public team word. -/
theorem Layout.Fields.ofShared {l : SharedRows.Layout} {team : ℕ} {m : ℕ → ℕ}
    (h : l.Fields m) (ht : m l.frame = team) : (Layout.ofShared l team).Fields m :=
  ⟨ht,h.shape.1,h.declaration,h.owners,h.views.1,h.views.2,h.header.2.1,h.header.2.2⟩

/-- Word bounds for the linear cursor, owner lookup, and the two stream cursors. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  frameFit : l.frame+86 < 2^w
  headerFit : l.header+6 < 2^w
  square : l.d*l.d < 2^w
  owners : l.ownerBase+l.d ≤ 2^w
  endFit : ∀ q < l.d*l.d, l.crossing q < 2^w

/-- The public descriptor allocation supplies the frame, owner, and square bounds.
The suffix cursor itself has to be representable as a word. -/
theorem Layout.Fits.ofShared {l : SharedRows.Layout} {w team : ℕ} {m : ℕ → ℕ}
    (h : l.Fits w m) (hend : ∀ q < l.groups*l.groups,
      (Layout.ofShared l team).crossing q < 2^w) : (Layout.ofShared l team).Fits w :=
  ⟨h.headers.1,h.headers.2,by simpa only [Layout.ofShared,pow_two] using h.square,h.ownersFit,hend⟩

/-- The descriptor allocation suffices even if the end of the bank is exactly
the word modulus. A strict row occurs before the last ordered pair, whose two
symbols coincide. For a zero stride the actual frame word represents the base. -/
theorem Layout.Fits.ofSharedFrame {l : SharedRows.Layout} {team w : ℕ} (m : Memory w)
    (h : l.Fits w (readings m)) (fields : l.Fields (readings m)) :
    (Layout.ofShared l team).Fits w := by
  apply Layout.Fits.ofShared h
  intro q hq
  have positive : 0 < l.groups := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hq
    simp at hq
  have a : q/l.groups < l.groups := (Nat.div_lt_iff_lt_mul positive).2 hq
  have b : q%l.groups < l.groups := Nat.mod_lt _ positive
  have bounds := h.viewsFit
  rw [pow_two] at bounds
  have baseFit : l.banks < 2^w := fields.views.1 ▸ (m (l.frame+85)).isLt
  change l.banks+l.stride*q+(if q/l.groups = q%l.groups then 0 else l.selectors) < 2^w
  by_cases eqn : q/l.groups = q%l.groups
  · simp only [eqn,ite_true,Nat.add_zero]
    by_cases zero : l.stride = 0
    · simpa [zero] using baseFit
    · exact (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hq (Nat.pos_of_ne_zero zero)) _).trans_le bounds
  · simp only [eqn,ite_false]
    have recode : q/l.groups*l.groups+q%l.groups = q := Nat.div_add_mod' q l.groups
    have spare : q+1 < l.groups*l.groups ∧ l.selectors ≤ l.stride := by
      rcases lt_or_gt_of_ne eqn with lt | gt
      · have below : q/l.groups+2 ≤ l.groups := by omega
        have pm := Nat.mul_le_mul_right l.groups below
        rw [Nat.add_mul,two_mul] at pm
        have width := h.widthFit _ b _ lt
        omega
      · have pm := Nat.mul_le_mul_right l.groups a
        change (q/l.groups+1)*l.groups ≤ l.groups*l.groups at pm
        rw [Nat.succ_mul] at pm
        have width := h.widthFit _ a _ gt
        omega
    by_cases zero : l.stride = 0
    · have noPrefix : l.selectors = 0 := by omega
      simpa [zero,noPrefix] using baseFit
    · have room := Nat.mul_lt_mul_of_pos_left spare.1 (Nat.pos_of_ne_zero zero)
      rw [Nat.mul_succ] at room
      omega

/-- Start the outer loop at zero and read the alphabet size before forming its square. -/
def setup : Code := .block [.constant 22 0, readFrame 23 62 63 59, .binary .mul 23 23 23]

private def loadFields : Code := .block [
  .constant 0 0,.constant 1 1,readFrame 47 62 63 0,readFrame 10 62 63 59,
  readFrame 27 62 63 63,readFrame 50 62 63 77,readFrame 31 62 63 85,readFrame 32 62 63 86,
  SharedRows.indirect 4 5,SharedRows.indirect 34 6]

private def decode : Code := .block [
  .binary .div 48 22 10,.binary .mod 49 22 10,.copy 3 48,.binary .add 46 50 48,.load 46 46,
  .binary .mul 36 32 22,.binary .add 36 31 36]

private def orderAndShift : Code := .block [
  .ifLt 48 49 (.block [.copy 14 48,.copy 15 49]) (.block [.copy 14 49,.copy 15 48]),
  .ifEq 48 49 (.copy 37 36) (.binary .add 37 36 34)]

/-- Load public fields, decode the owned endpoint first, and open its two streams. -/
def prepare : Code := .seq loadFields (.seq decode orderAndShift)

/-- Setup preserves the vertex table cursor. -/
theorem setup_keeps : setup.keeps 7 = true := by decide

/-- Preparing any ordered pair preserves the vertex table cursor. -/
theorem prepare_keeps : prepare.keeps 7 = true := by decide

/-- Complete register image needed to dispatch and process this ordered pair. -/
structure ReadyRow (l : Layout) (m : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  zero : z.reg 0 = 0
  one : z.reg 1 = 1
  localGroup : z.reg 3 = q/l.d
  axis : z.reg 4 = l.axis
  smaller : z.reg 14 = min (q/l.d) (q%l.d)
  larger : z.reg 15 = max (q/l.d) (q%l.d)
  selectorCursor : z.reg 36 = l.view q
  crossingCursor : z.reg 37 = l.crossing q
  owner : z.reg 46 = m (l.ownerBase+q/l.d)
  team : z.reg 47 = l.teamID
  left : z.reg 48 = q/l.d
  right : z.reg 49 = q%l.d
  cursor : z.reg 22 = q
  bound : z.reg 23 = l.d*l.d
  mem : z.mem = m

private structure Loaded (l : Layout) (m : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  zero : z.reg 0 = 0
  one : z.reg 1 = 1
  axis : z.reg 4 = l.axis
  symbols : z.reg 10 = l.d
  views : z.reg 31 = l.viewBase
  stride : z.reg 32 = l.stride
  selectors : z.reg 34 = l.selectors
  team : z.reg 47 = l.teamID
  owners : z.reg 50 = l.ownerBase
  cursor : z.reg 22 = q
  bound : z.reg 23 = l.d*l.d
  mem : z.mem = m

private structure Decoded (l : Layout) (m : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop
    extends Loaded l m q z where
  localGroup : z.reg 3 = q/l.d
  left : z.reg 48 = q/l.d
  right : z.reg 49 = q%l.d
  owner : z.reg 46 = m (l.ownerBase+q/l.d)
  selectorCursor : z.reg 36 = l.view q

private theorem frame_safe {l : Layout} {w : ℕ} {pub : Arg → Word w} (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 86) :
    (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
  readFrame_fixedSafe d f _ _ _ (by rw [hf]; have := fit.frameFit; omega)

/-- The square loop bound is calculated from the public alphabet field. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (h : l.Fields (readings m)) :
    BoundedRun pub macros setup s m setup.slots
      (fun z => z.reg 22 = 0 ∧ z.reg 23 = l.d*l.d ∧ z.mem = readings m) := by
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,readFrame_fixedEval,
      Code.evalNat,addressOp,NatState.ofWords,hf,h.symbols]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,readFrame_fixedEval,addressOpFits,NatState.ofWords,hf,h.symbols,
      frame_safe fit hf _ _ _ (by decide : (59 : Word 8).val ≤ 86), fit.square]

private theorem indirect_eval (dst : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (SharedRows.indirect dst f).fixedEval pub z =
      ⟨Function.update (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 27+f.val))
        dst (z.mem (z.reg 27+f.val)),z.mem⟩ := by
  simp (config := {decide := true}) [SharedRows.indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

private theorem indirect_safe {l : Layout} {w : ℕ} (fit : l.Fits w) (dst : Reg) (f : Word 8)
    (p : Arg → ℕ) (z : NatState) (h : f.val ≤ 6) (hz : z.reg 27 = l.header) :
    (SharedRows.indirect dst f).fixedSafe w p z := by
  have room := fit.headerFit
  simp (config := {decide := true}) [SharedRows.indirect,Code.block,Code.fixedSafe,Code.fixedEval,
    Code.safeReadOnly,Code.evalNat,addressOpFits,hz]
  omega

set_option maxHeartbeats 1600000 in
private theorem run_load {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (h : l.Fields (readings m))
    (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d) :
    BoundedRun pub macros loadFields s m loadFields.slots (Loaded l (readings m) q) := by
  have ht : readings m l.frame = l.teamID := h.team
  have fs := frame_safe fit hf
  have is5 := fun z => indirect_safe fit 4 5 (readings pub) z (by decide)
  have is6 := fun z => indirect_safe fit 34 6 (readings pub) z (by decide)
  apply (loadFields.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor <;>
      simp (config := {decide := true}) [loadFields,Code.block,Code.fixedEval,readFrame_fixedEval,
        indirect_eval,Code.evalNat,NatState.ofWords,hf,ht,h.symbols,h.declaration,h.owners,h.views,
        h.spacing,h.axis,h.selectors,cur,bound]
  · simp (config := {decide := true}) [loadFields,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,readFrame_fixedEval,indirect_eval,NatState.ofWords,hf,h.declaration,
      fs _ _ _ (by decide : (0 : Word 8).val ≤ 86),fs _ _ _ (by decide : (59 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (63 : Word 8).val ≤ 86),fs _ _ _ (by decide : (77 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (85 : Word 8).val ≤ 86),fs _ _ _ (by decide : (86 : Word 8).val ≤ 86),is5,is6]
    have := fit.frameFit
    by_contra he
    subst w
    simp at this

private theorem run_decode {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w) (hq : q < l.d*l.d)
    (m₀ : ℕ → ℕ) (h : Loaded l m₀ q (.ofWords s m)) :
    BoundedRun pub macros decode s m decode.slots (Decoded l m₀ q) := by
  have hd : 0 < l.d := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero] at hq
    simp at hq
  have small : q/l.d < l.d := (Nat.div_lt_iff_lt_mul hd).2 hq
  have ha : l.ownerBase+q/l.d < 2^w := (Nat.add_lt_add_left small _).trans_le fit.owners
  have hb : l.view q < 2^w := (Nat.le_add_right ..).trans_lt (fit.endFit q hq)
  have hc : l.stride*q < 2^w := (Nat.le_add_left ..).trans_lt hb
  change l.viewBase + l.stride*q < 2^w at hb
  let z := NatState.ofWords s m
  have safe : decode.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [decode,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,h.symbols,h.cursor,h.owners,
      h.stride,h.views,hd,ha,hb,hc,z]
  apply (decode.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor <;> simp (config := {decide := true}) [decode,Code.block,Code.fixedEval,Code.evalNat,
      h.zero,h.one,h.axis,h.symbols,h.views,h.stride,h.selectors,h.team,h.owners,h.cursor,h.bound,h.mem]
  all_goals simp (config := {decide := true}) [decode,Code.block,Code.fixedEval,Code.evalNat,
    addressOp,Layout.view,h.symbols,h.cursor,h.stride,h.views,h.owners,h.mem]

private theorem run_order {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w) (hq : q < l.d*l.d)
    (m₀ : ℕ → ℕ) (h : Decoded l m₀ q (.ofWords s m)) :
    BoundedRun pub macros orderAndShift s m orderAndShift.slots (ReadyRow l m₀ q) := by
  have endFit := fit.endFit q hq
  change l.view q + (if q/l.d = q%l.d then 0 else l.selectors) < 2^w at endFit
  by_cases hs : q/l.d < q%l.d <;> by_cases he : q/l.d = q%l.d
  all_goals
    have safe : orderAndShift.fixedSafe w (readings pub) (.ofWords s m) := by
      simp (config := {decide := true}) [orderAndShift,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOpFits,h.left,h.right,h.selectorCursor,h.selectors,hs,he] at endFit ⊢
      all_goals assumption
    apply (orderAndShift.runFixed pub macros s m safe).mono le_rfl
    rintro _ rfl
    constructor <;>
      simp (config := {decide := true}) [orderAndShift,Code.block,Code.fixedEval,Code.evalNat,addressOp,
        Layout.crossing,h.left,h.right,h.zero,h.one,h.localGroup,h.axis,h.selectorCursor,h.selectors,
        h.owner,h.team,h.cursor,h.bound,h.mem,hs,he,min_def,max_def] <;> omega

/-- The fixed native prepare program computes the ordered role, owner,
canonical row and both stream cursors from this physical frame. -/
theorem run_prepare {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (h : l.Fields (readings m)) (hq : q < l.d*l.d)
    (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d) :
    BoundedRun pub macros prepare s m prepare.slots (ReadyRow l (readings m) q) :=
  (run_load pub macros l s m q fit hf h cur bound).seq fun t mt hload =>
    (run_decode pub macros l t mt q fit hq (readings m) hload).seq fun u mu hdecode =>
      run_order pub macros l u mu q fit hq (readings m) hdecode

end Cube.TeamRowPrepare

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATableProof.lean
section

/-! # Execution and total cost of the fixed public routing schedule

The word program constructs its entire schedule from descriptor lengths. Every
intermediate addition, multiplication, and division is justified from the input
layout. No step iterates over the represented wire bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The physical straight-line and loop code computes the exact four table images.
Its tick cost is linear in the number of descriptors plus cubic in the number of teams. -/
theorem scheduleTable_image {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : TableLayout) (row : ℕ → TableRow)
    (al : l.Allocated w) (fit : l.RowsFit w row) (frame : (pub 0).val = l.frame)
    (loaded : l.frameFields (readings m)) (records : l.recordsMatch row (readings m)) :
    BoundedRun pub macros scheduleTable s m (256*((l.teams+1)^3+l.count+1))
      (fun z => l.ready z ∧ l.Image row (readings m) z.mem) := by
  let N := l.teams
  let M := readings m
  let P (z : NatState) := l.ready z ∧ l.Image row M z.mem
  let ic := l.count*(tabulateInterval.slots+1)+2
  let oc := 128*(N+1)^3
  have post (u : Bank w) (mu : Memory w) (h : l.ready (.ofWords u mu) ∧ l.IntervalImage row M l.count (readings mu)) :
      BoundedRun pub macros offsetPass u mu oc P := by
    have rr := offsetPass_image pub macros l row u mu al fit h.1 h.2.widths
    apply rr.mono le_rfl
    rintro z ⟨ready,off,used,out⟩
    refine ⟨ready, ⟨?_, ?_, off, used, ?_⟩⟩
    · intro k hk
      have inside := l.contains_offset (a := .widths) hk
      exact (out _ (al.separate .widths .offsets _ (by decide) inside)
        (al.separate .widths .used _ (by decide) inside)).trans (h.2.widths k hk)
    · intro j hj
      have inside := l.contains_offset (a := .ordinals) hj
      exact (out _ (al.separate .ordinals .offsets _ (by decide) inside)
        (al.separate .ordinals .used _ (by decide) inside)).trans (h.2.ordinals j hj)
    · intro x hw ho hf hu
      exact (out x hf hu).trans (h.2.outside x hw ho)
  have middle (u : Bank w) (mu : Memory w)
      (h : l.ready (.ofWords u mu) ∧ readings mu = zeroPrefix l.widths (N^2) M) :
      BoundedRun pub macros (.seq intervalPass offsetPass) u mu (ic+oc) P :=
    (run_intervalPass pub macros l row al fit M records u mu h.1
      (h.2 ▸ intervalImage_cleared l row M)).seq post
  have init := (run_tableSetup pub macros s m l al frame loaded).seq
    (b := .seq clearPairWidths (.seq intervalPass offsetPass)) (Q := P)
    (t := (4*N^2+2)+(ic+oc)) (fun u mu h =>
      (run_clearPairWidths pub macros l al u mu h.1).seq (fun t mt h' =>
        middle t mt ⟨h'.1,h'.2.trans (congrArg (zeroPrefix l.widths (N^2)) h.2)⟩))
  apply init.mono _ (fun _ h => h)
  have hsetup : tableSetup.slots ≤ 128 := by decide
  have hinterval : tabulateInterval.slots+1 ≤ 128 := by decide
  dsimp only [ic,oc,N]
  nlinarith only [hsetup, Nat.mul_le_mul_left l.count hinterval, Nat.zero_le (l.teams^3),
    Nat.zero_le (l.teams^2), Nat.zero_le l.teams, Nat.zero_le l.count]

/-- Running the emitted finite team opcode table from PC zero accepts on its genuine
chronological memory trace. Each step consumes no guess and contributes sign plus.
Every read and overwritten old word is consistent with the original memory. -/
theorem scheduleTable_execute {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : TableLayout) (row : ℕ → TableRow)
    (al : l.Allocated w) (fit : l.RowsFit w row) (frame : (pub 0).val = l.frame)
    (loaded : l.frameFields (readings m)) (records : l.recordsMatch row (readings m)) :
    ∃ es t mt, Runs pub macros scheduleTable s m es t mt ∧
      TeamRAM.execute (scheduleTable.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es ∧
      TeamRAM.Correct m es ∧ (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus) ∧
      traceCost es ≤ 256*((l.teams+1)^3+l.count+1) ∧ l.Image row (readings m) (readings mt) ∧
      AddressTables al.teamCount (l.widthMatrix row) (readings pub) (readings mt) := by
  obtain ⟨es,t,mt,run,cost,_,image⟩ := scheduleTable_image pub macros s m l row al fit frame loaded records
  have exec := run.execute
  exact ⟨es,t,mt,run,exec,(TeamRAM.execute_spec exec).2.1,run.unsigned_events scheduleTable_unsigned,
    cost,image,image.addressTables al _ frame loaded⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end
