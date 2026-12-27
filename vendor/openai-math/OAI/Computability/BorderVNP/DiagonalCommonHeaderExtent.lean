-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CubeLabelNetworkRun
import OAI.Computability.BorderVNP.DiagonalNativeChosenEntry
import OAI.Computability.BorderVNP.TransmissionSenderCount
import OAI.Computability.BorderVNP.DiagonalExternalFragmentLiveOrder
import OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve

-- OAI/Computability/BorderVNP/DiagonalNativePreparedRoute.lean
section

/-! # Native argument preparation after the true routing choices

A successful deterministic public geometry and directory prefix is shared by every
preparation path. Each admitted sender word then gives one route return. Its post-fold
memory and its bank are the input for the physical argument preparation, retaining
any further guesses made by that code.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Transmission
open scoped BigOperators Classical

variable {w : ℕ}

/-- Public geometry, interval layout and group emission before the four native routing stages. -/
def beforeRoute (epochs groups : Code) : Code := .block [epochs,Packing.Directory.ISA.program,groups]

private theorem prepare_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    (epochs groups arguments : Code) :
    Runs pub mac (prepareExpansion epochs groups arguments) s m es t mt ↔
      Runs pub mac (.seq (beforeRoute epochs groups) (.seq route arguments)) s m es t mt :=
  Runs.block_append_iff (a := [epochs,Packing.Directory.ISA.program,groups]) (b := [route,arguments])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

variable (epochs groups arguments : Code) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (pre : Runs pub mac (beforeRoute epochs groups) s m es t mt)
    (det : (beforeRoute epochs groups).deterministic = true)

include pre det in
/-- On rejected routed inputs, completing the entire argument preparation is impossible. -/
theorem prepare_empty_of_route (empty : IsEmpty (Returns route pub mac t mt)) :
    IsEmpty (Returns (prepareExpansion epochs groups arguments) pub mac s m) := by
  constructor
  rintro ⟨⟨fs,z,mz⟩,r⟩
  obtain ⟨_,_,_,_,_,start,next⟩ := Runs.seq_iff.mp ((prepare_iff epochs groups arguments).mp r)
  obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic det start
  obtain ⟨u,mu,hs,_,_,rt,_⟩ := Runs.seq_iff.mp next
  exact empty.false ⟨(hs,u,mu),rt⟩

/-- Appending each possible native argument construction to its particular routed
state identifies every complete preparation return, with exact multiplicities. -/
noncomputable def prepareRouteEquiv {B : Type*} (routePaths : B ≃ Returns route pub mac t mt) :
    (Σ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) ≃
      Returns (prepareExpansion epochs groups arguments) pub mac s m := by
  let go (a : Σ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) :
      Returns (prepareExpansion epochs groups arguments) pub mac s m :=
    ⟨(es ++ ((routePaths a.1).val.1 ++ a.2.val.1),a.2.val.2),
      (prepare_iff epochs groups arguments).mpr (pre.seq ((routePaths a.1).property.seq a.2.property))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨a,x⟩ ⟨b,y⟩ eq
    have he : (es++((routePaths a).val.1++x.val.1),x.val.2) =
      (es++((routePaths b).val.1++y.val.1),y.val.2) := congrArg Subtype.val eq
    obtain ⟨h,state⟩ := Prod.mk.inj he
    have same := List.append_cancel_left h
    obtain ⟨ev,reg,mem⟩ := (routePaths a).property.eq_of_shared_events (routePaths b).property same
    have ab : a = b := routePaths.injective (Subtype.ext (Prod.ext ev (Prod.ext reg mem)))
    subst b
    have xy : x = y := Subtype.ext (Prod.ext (List.append_cancel_left same) state)
    subst y
    rfl
  · rintro ⟨⟨fs,z,mz⟩,r⟩
    obtain ⟨_,_,_,_,rfl,start,next⟩ := Runs.seq_iff.mp ((prepare_iff epochs groups arguments).mp r)
    obtain ⟨rfl,rfl,rfl⟩ := pre.unique_of_deterministic det start
    obtain ⟨v,mv,rs,as,rfl,rt,ra⟩ := Runs.seq_iff.mp next
    obtain ⟨b,rb⟩ := routePaths.surjective ⟨(rs,v,mv),rt⟩
    have e := congrArg Subtype.val rb
    change (routePaths b).val = (rs,v,mv) at e
    have eqs : (routePaths b).val.2.1 = v := congrArg (fun x => x.2.1) e
    have eqm : (routePaths b).val.2.2 = mv := congrArg (fun x => x.2.2) e
    refine ⟨⟨b,⟨(as,z,mz),eqs ▸ eqm ▸ ra⟩⟩,?_⟩
    apply Subtype.ext
    change (es ++ ((routePaths b).val.1 ++ as),(z,mz)) = _
    rw [e]

/-- Exact chronological guess and post-state components, including all subsequent
argument-preparation choices after the public and physical routing history. -/
theorem prepareRouteEquiv_val {B : Type*} (routePaths : B ≃ Returns route pub mac t mt)
    (b : B) (x : Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) :
    (prepareRouteEquiv epochs groups arguments pre det routePaths ⟨b,x⟩).val =
      (es ++ ((routePaths b).val.1 ++ x.val.1),x.val.2) := rfl

/-- In particular a fitted deterministic typed argument constructor gives a single
complete preparation for each admitted physical sender word. Its actual output bank
and memory are precisely the constructor's output. -/
noncomputable def deterministicPreparationEquiv {B : Type*} (routePaths : B ≃ Returns route pub mac t mt)
    (argDet : arguments.deterministic = true)
    (build : ∀ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) :
    B ≃ Returns (prepareExpansion epochs groups arguments) pub mac s m := by
  let choice : B ≃ (Σ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) :=
    { toFun b := ⟨b,build b⟩
      invFun p := p.1
      left_inv _ := rfl
      right_inv := fun ⟨b,x⟩ => by
        obtain ⟨he,hr,hm⟩ := (build b).property.unique_of_deterministic argDet x.property
        have eq : build b = x := Subtype.ext (Prod.ext he (Prod.ext hr hm))
        exact congrArg (Sigma.mk b) eq }
  exact choice.trans (prepareRouteEquiv epochs groups arguments pre det routePaths)

/-- The chronological value after deterministic argument initialization. -/
theorem deterministicPreparationEquiv_val {B : Type*} (routePaths : B ≃ Returns route pub mac t mt)
    (argDet : arguments.deterministic = true)
    (build : ∀ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) (b : B) :
    (deterministicPreparationEquiv epochs groups arguments pre det routePaths argDet build b).val =
      (es ++ ((routePaths b).val.1 ++ (build b).val.1),(build b).val.2) := rfl

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSenderAssignments.lean
section

/-! # Removing the sender predicate from the local choice domain

The true source and routed word are independent of the team's locally guessed wires
when those words lie outside every earlier write. Thus a failed sender check rejects
all guesses, and otherwise every fixed-width local word has its own complete return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ} {f : BroadcastFrame} (rows : ℕ → Range w) (pub : Arg → Word w) (m : Memory w)
    (frame : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (sep : ∀ i < (directoryFrame pub m 13).val, (rows i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (peer : ∀ i < (directoryFrame pub m 13).val, (rows i).teamB.val < f.teams)
    (kept : ∀ k < (directoryFrame pub m 13).val, (rows k).selected (directoryFrame pub m 0) = some (some .sendData) →
      ∀ j < (rows k).width.val, ∀ i < k, (rows i).protectsCell (directoryFrame pub m 0) ((rows k).source.val+j) ∧
        (rows i).protectsCell (directoryFrame pub m 0) ((rows k).senderAddress pub m j))

/-- The single chronological Boolean string naming the local shared-wire choices. -/
abbrev LocalSlots := Fin (choiceOffset rows (directoryFrame pub m 0) (directoryFrame pub m 13).val) → Bool

/-- The physical sender check before any destination is written. -/
def SendersMatch : Prop :=
  ∀ i < (directoryFrame pub m 13).val, (rows i).senderMatches (directoryFrame pub m 0) pub m

include frame fit sep peer kept in
/-- The typed sender predicate on each actual guessed word is precisely the original
read-only comparison. Both addresses are preserved through all preceding writes. -/
theorem localSlots_check (b : LocalSlots rows pub m) :
    (∀ i < (directoryFrame pub m 13).val, (rows i).senderMatches (directoryFrame pub m 0) pub
      (tableMemory rows (directoryFrame pub m 0) pub m (decodeChoices rows (directoryFrame pub m 0) (List.ofFn b)) i)) ↔
      SendersMatch rows pub m := by
  have ht : (directoryFrame pub m 0).val = f.team := by simpa [directoryFrame,frameField,readings] using frame.1
  exact forall_congr' fun i => forall_congr' fun hi =>
    table_senderMatches_stable rows _ pub m _ i frame fit ht (fun j hj => sep j (hj.trans hi)) (peer i hi) (kept i hi)

/-- On true sender words the reindexing changes only the proofs carried by the subtype. -/
def localSlotsEquiv (yes : SendersMatch rows pub m) :
    LocalSlots rows pub m ≃ SenderWords rows pub m where
  toFun b := ⟨b,(localSlots_check rows pub m frame fit sep peer kept b).mpr yes⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

include frame fit sep peer kept in
/-- An incorrect physical sender word rejects the entire local choice domain. -/
theorem noSenderWords (bad : ¬ SendersMatch rows pub m) : IsEmpty (SenderWords rows pub m) :=
  ⟨fun b => bad ((localSlots_check rows pub m frame fit sep peer kept b.val).mp b.property)⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSenderHop.lean
section

/-! # The genuine exterior coordinate compared by a native data sender -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The native sender's team word is the team at its populated scheduling bank. -/
theorem TransferBank.teamWord {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u) :
    (directoryFrame A.pub A.mem 0).val = u.val := by
  simpa [directoryFrame,frameField,Wiring.transferFrame,readings] using A.schedule.frame.1

/-- A source leg lies inside the original physical input tape on the sending
team, with no assumption about local choices or sender equality. -/
theorem TransferBank.source_address_lt {u v : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    (p : Hop L.three L.width u v) :
    routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val/(R+1-2)) <
      (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length := by
  have ne := hop_ne_relay p
  have neq : v.val ≠ u.val := fun h => ne (Fin.ext h.symm)
  obtain ⟨f0,f1,_,f3,f4,f5,_⟩ := A.schedule.frame
  let pos := (legEquiv L.three L.width u v p).val + L.header + (if v < u then legLoad L.three L.width v u else 0)
  have addr : legPosition (readings A.pub) (readings A.mem) u v p.1 (p.2.val/(R+1-2)) = pos :=
    (A.schedule.table.legPosition_eq p).trans (show
    (legEquiv L.three L.width u v p).val + frameField (readings A.pub) (readings A.mem) 5 +
      (if v < u then legLoad L.three L.width v u else 0) = pos from by rw [f5]; rfl)
  have cap := A.schedule.capacity v neq
  change L.header+legLoad L.three L.width u v+legLoad L.three L.width v u ≤ link*r at cap
  have room : pos < r*link := by
    have lim := (legEquiv L.three L.width u v p).isLt
    dsimp only [pos]
    rw [Nat.mul_comm r link]
    split <;> omega
  simp only [routedAddress,f0,f1,f3,f4,addr,Wiring.transferFrame,ite_true]
  exact (G.processorFields u pin ext A.ibase A.hbase A.starbase).exterior_address_lt_header
    v.val pos u.isLt v.isLt neq room

/-- The source comparison's addressed word is precisely the exterior value on the
scheduled hop of this row. Its physical address precedes the end of the processor
input segment. Both the remote endpoint and relay ordinal are fixed by the row. -/
theorem TransferBank.sender_hop (hw : 0 < w) {u : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) (row : Range w)
    (span : ScheduledRange (G.transferFrame u L.header A.dst) L.width row)
    (sel : row.selected (directoryFrame A.pub A.mem 0) = some (some .sendData))
    {j : ℕ} (hj : j < row.width.val) :
    ∃ z : Fin (R+1), ∃ different : u ≠ z,
      let k := row.ordinal.val+j
      let v := Routing.relay L.three different k
      ∃ p : Hop L.three L.width u v, row.teamB.val = z.val ∧ p.1=z ∧ p.2.val=k ∧
        row.senderAddress A.pub A.mem j < (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length ∧
        (A.mem (row.senderAddress A.pub A.mem j)).val = ((L.exteriorEquiv ext).hop u v p).toNat := by
  obtain ⟨own,remote⟩ := row.sender_endpoints sel
  let z : Fin (R+1) := ⟨row.teamB.val,span.second⟩
  have first : row.teamA.val = u.val := (congrArg Fin.val own.symm).trans A.teamWord
  have diff : u ≠ z := fun e => remote (Fin.ext (first.trans (congrArg Fin.val e)))
  let k := row.ordinal.val+j
  let v := Routing.relay L.three diff k
  have bounds := span.demand remote
  have sa : (⟨row.teamA.val,span.first⟩ : Fin (R+1)) = u := Fin.ext first
  change row.ordinal.val+row.width.val ≤ demand L.width ⟨row.teamA.val,_⟩ z at bounds
  rw [sa] at bounds
  have valid : k < demand L.width u z := (Nat.add_lt_add_left hj _).trans_le bounds
  let p : Hop L.three L.width u v := ⟨z,⟨k,by simp [v,pairBits,diff,valid]⟩⟩
  have own0 : frameField (readings A.pub) (readings A.mem) 0 = u.val := A.schedule.frame.1
  have teams1 : frameField (readings A.pub) (readings A.mem) 1 = R+1 := A.schedule.frame.2.1
  have addr : row.senderAddress A.pub A.mem j =
      routedAddress (readings A.pub) (readings A.mem) u v z (k/(R+1-2)) := by
    change routedAddress _ _ _ (endpointRelay _ _ z.val k) z.val (k/(_-2)) = _
    rw [own0,teams1,endpointRelay_eq L.three diff]
  refine ⟨z,diff,p,rfl,rfl,rfl,?_,?_⟩
  · rw [addr]; exact A.source_address_lt p
  · rw [addr]; exact A.read_source_hop hw p

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionForwardSend.lean
section

/-! # Every genuine data comparison passes on the exterior assigned to the expansion term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ} {origin stride : ℕ}

private theorem not_sender_of_shared (a : Range w) (team : Word w) (tag : a.kind = 0) :
    a.selected team ≠ some (some .sendData) := by
  simp (config := {decide := true}) only [Range.selected,decision,Decision.role,Range.bank,tag]
  split_ifs <;> simp_all

/-- In every reached sender comparison the literal/substituted input and the
routed physical word agree with the assigned record payload. Both read addresses
are protected by every earlier store, for arbitrary locally shared guesses. -/
theorem TransferBank.assigned_senders {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    {tab : TableLayout} {row : ℕ → TableRow} {before : Memory w} (teams : R+1 = tab.teams)
    (widths : L.width = tableWidth tab row teams) (al : tab.Allocated w) (fit : tab.RowsFit w row)
    (base : (A.pub 0).val = tab.frame) (fields : tab.frameFields (readings before))
    (records : tab.recordsMatch row (readings before)) (im : tab.Image row (readings before) (readings A.mem))
    (written : WrittenPlacement tab row before A.pub D pp lp owner origin stride (G.pinLayout u A.ibase A.hbase A.starbase))
    (_inputRoom : (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length ≤ origin)
    (guess : Fin (R+1) → ℕ → Bool) (shared : Fin tab.count → ℕ → Bool)
    (sub : Pins.SubstitutionAt (G.pinLayout u A.ibase A.hbase A.starbase) (guess u) A.mem)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (tab.recordPayload row (G.assignedRows guess D pp lp shared))
      (L.exteriorEquiv ext)) :
    let rows := tableRange tab A.mem
    let team := directoryFrame A.pub A.mem 0
    SendersMatch rows A.pub A.mem ∧ ∀ k < (directoryFrame A.pub A.mem 13).val,
      (rows k).selected team = some (some .sendData) → ∀ j < (rows k).width.val, ∀ i < k,
        (rows i).protectsCell team ((rows k).source.val+j) ∧ (rows i).protectsCell team ((rows k).senderAddress A.pub A.mem j) := by
  let rows := tableRange tab A.mem
  let team := directoryFrame A.pub A.mem 0
  have count := image_count im al A.pub base fields
  obtain ⟨cols,sources⟩ := written.columns A.mem im
  have one (k : ℕ) (hk : k < (directoryFrame A.pub A.mem 13).val) (sel : (rows k).selected team = some (some .sendData))
      (j : ℕ) (hj : j < (rows k).width.val) :
      A.mem ((rows k).source.val+j) = A.mem ((rows k).senderAddress A.pub A.mem j) ∧
      ∀ i < k, (rows i).protectsCell team ((rows k).source.val+j) ∧ (rows i).protectsCell team ((rows k).senderAddress A.pub A.mem j) := by
    let idx : Fin tab.count := ⟨k,count ▸ hk⟩
    have data : k < (D.directory pp lp).length := by
      by_contra! earlier
      exact not_sender_of_shared _ _ (written.sharedTag A.mem im k earlier idx.isLt) sel
    let i : Fin (D.directory pp lp).length := ⟨k,data⟩
    let raw := (D.directory pp lp)[i.val]
    let a := rows k
    have hr : raw ∈ D.directory pp lp := List.getElem_mem i.isLt
    have src : a.source.val = raw.sourceBase (G.pinLayout u A.ibase A.hbase A.starbase) := sources.source i
    have ej : j < raw.width := (cols.width i) ▸ hj
    obtain ⟨hp,ho⟩ := D.populated_source_bounds pp lp hr written.positive ej
    have proc : D.processors = r := written.dimensions.1
    have lit : D.literal = G.program.length+t := written.dimensions.2
    have own : a.teamA.val = u.val := (congrArg Fin.val (a.sender_endpoints sel).1.symm).trans A.teamWord
    have fromTeam : raw.team = u.val := (sources.team i).symm.trans own
    have bits := G.read_dataBit guess u pin ext A.ibase A.hbase A.starbase A.mem A.physical sub raw fromTeam
      (proc ▸ hp) j (lit ▸ ho)
    let frame := G.transferFrame u L.header A.dst
    have span : ScheduledRange frame L.width a :=
      widths.symm ▸ ScheduledRange.of_table im al fit records frame teams idx.isLt
    obtain ⟨z,ne,p,peer,target,offset,addr,peek⟩ := A.sender_hop written.word a span sel hj
    obtain ⟨_,ha,hb,hw,hord⟩ := tableRange_fields im al records idx.isLt
    have first : (row idx).first = u.val := ha.symm.trans own
    have second : (row idx).second = z.val := hb.symm.trans peer
    have value := checks.hop_payload u _ p
    let pay := tab.recordPayload (N := R+1) row (G.assignedRows guess D pp lp shared)
    have off : p.2.val = tab.ordinal row idx+j := offset.trans (congrArg (·+j) hord)
    have rowVal := (congrArg (fun k => pay (min u p.1) (max u p.1) k) off).trans
      ((congrArg (fun peer => pay (min u peer) (max u peer) (tab.ordinal row idx+j)) target).trans
        (tab.recordPayload_eq row _ u z ne idx first second j (hw ▸ hj)))
    have assigned := value.trans rowVal
    rw [Wiring.assignedRows,dite_eq_left (show idx.val < (D.directory pp lp).length from data)] at assigned
    have matchWord : (A.mem (a.senderAddress A.pub A.mem j)).val = (G.dataBit guess raw j).toNat :=
      peek.trans (congrArg Bool.toNat assigned)
    constructor
    · change A.mem (a.source.val+j) = A.mem (a.senderAddress A.pub A.mem j)
      rw [src,bits]
      exact Fin.ext ((Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow written.word.ne' (by decide : 1<2)))).trans matchWord.symm)
    · have sourceLow := D.source_below pp lp hr written.positive ej _ written.dimensions.1 written.dimensions.2 (tab.readExtent _)
          (tab.readExtent_bounds _).2.1 (tab.readExtent_bounds _).2.2
      intro k' hk'
      exact ⟨written.protects A.mem im k' (hk'.trans idx.isLt) team _ (src ▸ sourceLow),
        written.protects A.mem im k' (hk'.trans idx.isLt) team _ (addr.trans_le (by rw [Pins.ProcessorFields.header_length]; exact (tab.readExtent_bounds _).2.1))⟩
  exact ⟨fun k hk sel j hj => (one k hk sel j hj).1,fun k hk sel j hj => (one k hk sel j hj).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionAssignedReturns.lean
section

/-! # Complete native route histories for a fully assigned expansion term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ} {origin stride : ℕ}

/-- The actual post-scheduler relay and padding predicates hold on the prescribed
exterior without assuming successful route execution. -/
theorem TransferBank.routing_of_checks (hw : 0 < w) {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    (tab : TableLayout) (row : ℕ → TableRow) (teams : R+1 = tab.teams) (widths : L.width = tableWidth tab row teams)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high payload (L.exteriorEquiv ext)) :
    routingChecks tab row (G.transferFrame u L.header A.dst) A.pub A.schedule.fit teams A.mem := by
  constructor
  · intro v hv
    have ne : u ≠ v := fun h => hv (congrArg Fin.val h.symm)
    have zero := (A.padding_iff hw v ne).mpr (fun x => checks.2.2.2.2 ⟨blockOf u v ne,x⟩)
    exact widths ▸ zero
  · obtain ⟨frame,T,c,rec,width,off,used,ord⟩ := tab
    change R+1 = T at teams
    subst T
    let l : TableLayout := ⟨frame,R+1,c,rec,width,off,used,ord⟩
    have mat : L.width = l.widthMatrix row := widths
    apply (relayChecks_iff_hops l row L.three u (readings A.pub) (readings A.mem)).mpr
    rw [← mat]
    intro x p
    exact (A.relay_hop_iff hw p).mpr (checks.2.2.2.1 x u p)

/-- Every fixed chronological local slot word has precisely one complete native
route return on the assigned exterior. All sender, relay and padding predicates are
derived from the actual physical inputs and populated row ordinals. The true final
memory, positive sign, exact local word and sparse cost are retained. -/
theorem TransferBank.assigned_slot_returns {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    {tab : TableLayout} {row : ℕ → TableRow} {before : Memory w} (teams : R+1 = tab.teams)
    (widths : L.width = tableWidth tab row teams) (al : tab.Allocated w) (ordered : tab.Ordered) (fit : tab.RowsFit w row)
    (base : (A.pub 0).val = tab.frame) (fields : tab.frameFields (readings before))
    (records : tab.recordsMatch row (readings before))
    (frame : (G.transferFrame u L.header A.dst).At (readings A.pub) (readings before))
    (capacity : ∀ x y, L.header+legLoad al.teamCount (tab.widthMatrix row) x y+
      legLoad al.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u L.header A.dst).capacity)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) {log t'}
    (scheduled : Runs A.pub mac scheduleTable s before log t' A.mem)
    (written : WrittenPlacement tab row before A.pub D pp lp owner origin stride (G.pinLayout u A.ibase A.hbase A.starbase))
    (inputRoom : (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length ≤ origin)
    (guess : Fin (R+1) → ℕ → Bool) (shared : Fin tab.count → ℕ → Bool)
    (sub : Pins.SubstitutionAt (G.pinLayout u A.ibase A.hbase A.starbase) (guess u) A.mem)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (tab.recordPayload row (G.assignedRows guess D pp lp shared))
      (L.exteriorEquiv ext)) :
    let rows := tableRange tab A.mem
    let team := directoryFrame A.pub A.mem 0
    ∃ E : LocalSlots rows A.pub A.mem ≃ Returns route A.pub mac s before, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      (E b).val.2.2 = tableMemory rows team A.pub A.mem (decodeChoices rows team (List.ofFn b)) tab.count ∧
      traceCost (E b).val.1 ≤ routeSetupBudget tab row (G.transferFrame u L.header A.dst) +
        256*(1+tab.count+∑ i ∈ Finset.range tab.count, (rows i).incident team) ∧
      ∀ e ∈ (E b).val.1, e.sign = .plus := by
  intro rows team
  obtain ⟨_,_,mt,canonical,image,_,all⟩ := route_image_returns tab row A.pub mac s before al ordered fit base fields records
    _ frame A.schedule.fit teams capacity
  obtain ⟨_,_,hm⟩ := canonical.unique_of_deterministic (by decide) scheduled
  subst mt
  have pass := A.routing_of_checks written.word tab row teams widths checks
  have ranges := written.route A.mem image
  obtain ⟨E,eff⟩ := all pass ranges
  obtain ⟨passing,kept⟩ := A.assigned_senders teams widths al fit base fields records image written inputRoom guess shared sub checks
  have count := image_count image al A.pub base fields
  have span {i : ℕ} (hi : i < (directoryFrame A.pub A.mem 13).val) :=
    ScheduledRange.of_table image al fit records (G.transferFrame u L.header A.dst) teams (count ▸ hi)
  have tr : (G.transferFrame u L.header A.dst).teams = tab.teams := teams
  let slots := localSlotsEquiv rows A.pub A.mem A.schedule.frame A.schedule.fit
    (fun i hi => tr ▸ Range.scheduleSeparated_of_ordered image ordered A.pub base fields _ _ (ranges.destinations i (count ▸ hi)))
    (fun _ hi => (span hi).second) kept passing
  exact ⟨slots.trans E,fun b => eff (slots b)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionAssignedProgram.lean
section

/-! # Forward routing from the populated pre-scheduler RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ} {origin stride : ℕ}

/-- The real scheduler supplies its own image and initialized physical bank. On the
assigned exterior every local slot word then indexes exactly one return of the whole
route, including the two validation stages and every remote data comparison. -/
theorem assigned_route_from_input (u : Fin (R+1)) (ib hb sb dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (before : Memory w)
    (tab : TableLayout) (row : ℕ → TableRow) (teams : R+1 = tab.teams)
    (widths : L.width = tableWidth tab row teams) (al : tab.Allocated w) (ordered : tab.Ordered) (fit : tab.RowsFit w row)
    (base : (pub 0).val = tab.frame) (fields : tab.frameFields (readings before)) (records : tab.recordsMatch row (readings before))
    (frame : (G.transferFrame u L.header dst).At (readings pub) (readings before))
    (fitFrame : (G.transferFrame u L.header dst).Fits w (pub 0).val)
    (capacity : ∀ x y, L.header+legLoad al.teamCount (tab.widthMatrix row) x y+
      legLoad al.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u L.header dst).capacity)
    (physical : (G.processorFields u pin ext ib hb sb).ContainsInput before)
    (inputBefore : (G.processorFields u pin ext ib hb sb).header.length ≤ tab.records)
    (written : WrittenPlacement tab row before pub D pp lp owner origin stride (G.pinLayout u ib hb sb))
    (guess : Fin (R+1) → ℕ → Bool) (shared : Fin tab.count → ℕ → Bool)
    (sub : Pins.SubstitutionAt (G.pinLayout u ib hb sb) (guess u) before)
    (subBefore : ib+(G.pinLayout u ib hb sb).count ≤ tab.records)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (tab.recordPayload row (G.assignedRows guess D pp lp shared))
      (L.exteriorEquiv ext)) :
    ∃ mt : Memory w, (∃ log t', Runs pub mac scheduleTable s before log t' mt) ∧
      tab.Image row (readings before) (readings mt) ∧
      let rows := tableRange tab mt
      let team := directoryFrame pub mt 0
      ∃ E : LocalSlots rows pub mt ≃ Returns route pub mac s before, ∀ b,
        (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
        (E b).val.2.2 = tableMemory rows team pub mt (decodeChoices rows team (List.ofFn b)) tab.count ∧
        traceCost (E b).val.1 ≤ routeSetupBudget tab row (G.transferFrame u L.header dst) +
          256*(1+tab.count+∑ i ∈ Finset.range tab.count, (rows i).incident team) ∧
        ∀ e ∈ (E b).val.1, e.sign = .plus := by
  obtain ⟨log,t',mt,scheduled,_,_,image⟩ := scheduleTable_image pub mac s before tab row al fit base fields records
  change tab.Image row (readings before) (readings mt) at image
  let A := TransferBank.ofScheduled pub u ib hb sb dst teams widths image al ordered base fields frame fitFrame capacity
    physical inputBefore
  have room : (G.processorFields u pin ext ib hb sb).header.length ≤ origin := by
    obtain ⟨_,rec,ws,off,use⟩ := ordered
    have after := written.after
    omega
  have prepared : Pins.SubstitutionAt (G.pinLayout u ib hb sb) (guess u) mt := by
    intro x hx
    have h := image.before_records ordered (by omega : ib+x < tab.records)
    exact (Fin.ext h).trans (sub x hx)
  exact ⟨mt,⟨log,t',scheduled⟩,image,A.assigned_slot_returns teams widths al ordered fit base fields records frame capacity mac s scheduled
    written room guess shared prepared checks⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionReverseSend.lean
section

/-! # Every actual hop of a returned nonlocal data row carries the forced input bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open private sendingData from OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve
open private hop_relay from OAI.Computability.BorderVNP.TransmissionImageReturns

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H PL

/-- A returning sender's actual comparison forces the originally programmed literal
or prepared substitute on the precisely identified exterior hop. The argument is
an arbitrary hop with the scheduled endpoints and ordinal, as needed to invert
`TableLayout.recordBitsEquiv` on all exterior positions. -/
theorem ReturnedDelivery.remote_data_hop (f : Delivery) (guess : Fin (R+1) → ℕ → Bool)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v) (sub : Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    (i : Fin (D.directory pp lp).length) (j : Fin (D.directory pp lp)[i.val].width)
    (first : (f.row i).first = u.val) (second : (f.row i).second = p.1.val)
    (ord : p.2.val = f.table.ordinal f.row i+j.val) :
    (L.exteriorEquiv ext).hop u v p = G.dataBit guess (D.directory pp lp)[i.val] j.val := by
  let raw := (D.directory pp lp)[i.val]
  let a := (H u).rows i
  have reach := i.isLt.trans_le (f.placed u).count
  obtain ⟨_,ha,hpeer,_,ho⟩ := tableRange_fields (f.image u) f.allocated (f.records u) (i.isLt.trans_le f.prefixCount)
  rw [← f.ranges u] at ha hpeer ho
  have srcTeam : a.teamA.val = u.val := ha.trans first
  have dstTeam : a.teamB.val = p.1.val := hpeer.trans second
  have own : (H u).team = a.teamA := Fin.ext ((f.bank u).team.trans srcTeam.symm)
  obtain ⟨ne,relay⟩ := hop_relay p
  have remote : a.teamA ≠ a.teamB := fun h => ne (Fin.ext (srcTeam.symm.trans ((congrArg Fin.val h).trans dstTeam)))
  have sel : a.selected (H u).team = some (some .sendData) :=
    own ▸ sendingData f.word ((f.placed u).columns.kind i) remote
  have hj : j.val < a.width.val := ((f.placed u).columns.width i).symm ▸ j.isLt
  have checked := (H u).word.property i reach sel j hj
  let A := (f.bank u).before (f.placed u) reach.le
  have args : A.pub = (H u).pub := (f.bank u).args
  have offset : a.ordinal.val+j.val = p.2.val := (congrArg (·+j.val) ho).trans ord.symm
  have own0 : frameField (readings A.pub) (readings A.mem) 0 = u.val := A.schedule.frame.1
  have num : frameField (readings A.pub) (readings A.mem) 1 = R+1 := A.schedule.frame.2.1
  have addr : a.senderAddress (H u).pub A.mem j = routedAddress (readings A.pub) (readings A.mem) u v p.1
      (p.2.val/(R+1-2)) := by
    calc _ = a.senderAddress A.pub A.mem j := congrArg (fun x => a.senderAddress x A.mem j) args.symm
         _ = _ := by simp only [Range.senderAddress,own0,num,dstTeam,offset,endpointRelay_eq L.three ne,relay]
  change A.mem (a.source.val+j.val) = A.mem (a.senderAddress (H u).pub A.mem j.val) at checked
  rw [addr] at checked
  have physical := A.read_source_hop f.word p
  have source : a.source.val = raw.sourceBase (PL u) := (f.placed u).sources.source i
  have hteam : raw.team = u.val := ((f.placed u).sources.team i).symm.trans srcTeam
  have low := D.source_below pp lp (List.getElem_mem i.isLt) f.positive j.isLt (PL u) (f.dimensions u).1 (f.dimensions u).2
    (f.table.readExtent (PL u)) (f.table.readExtent_bounds _).2.1 (f.table.readExtent_bounds _).2.2
  obtain ⟨hp,hbit⟩ := D.populated_source_bounds pp lp (List.getElem_mem i.isLt) f.positive j.isLt
  have pc : D.processors = r := (f.dimensions u).1
  have lc : D.literal = G.program.length+t := (f.dimensions u).2
  have bit := G.read_dataBit guess u pin ext (ib u) (hb u) (sb u) (H u).initial (f.loaded u) sub raw hteam
    (pc ▸ hp) j (lc ▸ hbit)
  have initial : A.mem (a.source.val+j.val) = (H u).initial (raw.sourceBase (PL u)+j.val) := by
    rw [source]; exact (f.placed u).before_low reach.le low
  have compare := (congrArg Fin.val checked).symm.trans (congrArg Fin.val (initial.trans bit))
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow f.word.ne' (by decide : 1<2)))] at compare
  exact (show Function.Injective Bool.toNat by decide) (physical.symm.trans compare)

/-- Either endpoint of any data descriptor forces the same concrete input bit.
The reversed leg follows from the successful native relay comparison. -/
theorem ReturnedDelivery.data_pair_value (f : Delivery) (guess : Fin (R+1) → ℕ → Bool)
    (sub : ∀ u, Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v)
    (i : Fin (D.directory pp lp).length) (j : Fin (D.directory pp lp)[i.val].width)
    (ends : (f.row i).first = u.val ∧ (f.row i).second = p.1.val ∨
      (f.row i).first = p.1.val ∧ (f.row i).second = u.val)
    (ord : p.2.val = f.table.ordinal f.row i+j.val) :
    (L.exteriorEquiv ext).hop u v p = G.dataBit guess (D.directory pp lp)[i.val] j.val := by
  rcases ends with ⟨first,second⟩ | ⟨first,second⟩
  · exact f.remote_data_hop guess p (sub u) i j first second ord
  · exact (((f.relay v).relay_hop_iff f.word p).mp (f.checked u v p)).trans
      (f.remote_data_hop guess (otherHop L.three L.width p) (sub p.1) i j first second ord)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterTransmissionRealization.lean
section

/-! # Complete native route histories realizing prescribed cube row words

The starting state is the populated pre-scheduler RAM. Each team runs the
actual scheduler, relay checks, padding checks and transmission traversal. The
prescribed row payload selects exactly one chronological return on that
team. Both views of every strict pair read the assigned row word, and the
complete positive physical cost is retained. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
variable {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

/-- Genuine inputs to the route, including both descriptor writers' placement,
the actual physical processor words and the already made pin substitutions. -/
structure SharedRoutePrepared (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ) (tab : TableLayout)
    (row : ℕ → TableRow) (pub : Fin (R+1) → Arg → Word w) (before : Fin (R+1) → Memory w)
    (dst ib hb sb : Fin (R+1) → ℕ) (guess : Fin (R+1) → ℕ → Bool) : Prop where
  teams : R+1 = tab.teams
  widths : L.width = tableWidth tab row teams
  allocated : tab.Allocated w
  ordered : tab.Ordered
  rowFit : tab.RowsFit w row
  base : ∀ u, (pub u 0).val = tab.frame
  fields : ∀ u, tab.frameFields (readings (before u))
  records : ∀ u, tab.recordsMatch row (readings (before u))
  frame : ∀ u, (G.transferFrame u L.header (dst u)).At (readings (pub u)) (readings (before u))
  fit : ∀ u, (G.transferFrame u L.header (dst u)).Fits w (pub u 0).val
  capacity : ∀ u x y, L.header+legLoad allocated.teamCount (tab.widthMatrix row) x y+
    legLoad allocated.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u L.header (dst u)).capacity
  physical : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (before u)
  inputBefore : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).header.length ≤ tab.records
  written : ∀ u, WrittenPlacement tab row (before u) (pub u) D pp lp (fun c => (owner c).val)
    origin stride (G.pinLayout u (ib u) (hb u) (sb u))
  substituted : ∀ u, Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (before u)
  subBefore : ∀ u, ib u+(G.pinLayout u (ib u) (hb u) (sb u)).count ≤ tab.records

/-- Chronological subword of an assigned table containing exactly the
co-located slots selected by this team's traversal. -/
def assignedLocalSlots (rows : ℕ → Range w) (p : Arg → Word w) (m : Memory w) (bit : ℕ → ℕ → Bool) :
    LocalSlots rows p m :=
  let bs := tableChoiceBits rows (directoryFrame p m 0) bit (directoryFrame p m 13).val
  fun j => bs[j.val]'(j.isLt.trans_eq (tableChoiceBits_length ..).symm)

private theorem listOfDigits (xs : List Bool) (k : ℕ) (len : xs.length = k) :
    List.ofFn (fun j : Fin k => xs[j.val]'(j.isLt.trans_eq len.symm)) = xs := by
  subst k
  exact List.ofFn_getElem

/-- Enumerating the local slot function reproduces the event stream. -/
theorem assignedLocalSlots_word (rows : ℕ → Range w) (p : Arg → Word w) (m : Memory w) (bit : ℕ → ℕ → Bool) :
    List.ofFn (assignedLocalSlots rows p m bit) = tableChoiceBits rows (directoryFrame p m 0) bit (directoryFrame p m 13).val := by
  exact listOfDigits _ _ (tableChoiceBits_length ..)

variable {a q blocks K h : ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- Run all teams on the prescribed shared payload and its physically assigned
exterior. Every local guess appears at its genuine chronological offset, each
positive return is unique for that tape, and the exact same raw word is read
back from the completed joint delivery. -/
theorem SharedRoutePrepared.realize
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (raw : Symbols q → List Bool) (lengths : ∀ p, (raw p).length = SharedRows.reserved blocks K h decl p)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high
      (tab.recordPayload row (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)) (L.exteriorEquiv ext)) :
    ∃ (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u)) (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      f.table = tab ∧ f.row = row ∧ SharedWriters f g src ∧ f.receivedRows g group = raw ∧
      ∀ u, (H u).history.val.2 = (z u).val.2 ∧
        (z u).val.1.flatMap TeamRAM.Event.choices = tableChoiceBits (H u).rows (H u).team (assignedShared g raw) (H u).count ∧
        (∀ alt : Returns route (pub u) (mac u) (regs u) (before u),
          alt.val.1.flatMap TeamRAM.Event.choices = (z u).val.1.flatMap TeamRAM.Event.choices → alt = z u) ∧
        traceCost (z u).val.1 ≤ routeSetupBudget tab row (G.transferFrame u L.header (dst u)) +
          256*(1+tab.count+∑ i ∈ Finset.range tab.count, ((H u).rows i).incident (H u).team) ∧
        ∀ e ∈ (z u).val.1, e.sign = .plus := by
  choose m sched _image E effects using fun u => assigned_route_from_input u (ib u) (hb u) (sb u) (dst u)
    (pub u) (mac u) (regs u) (before u) tab row input.teams input.widths input.allocated input.ordered input.rowFit
    (input.base u) (input.fields u) (input.records u) (input.frame u) (input.fit u) (input.capacity u)
    (input.physical u) (input.inputBefore u) (input.written u) guess (fun i => assignedShared g raw i.val)
    (input.substituted u) (input.subBefore u) checks
  let slots u := assignedLocalSlots (tableRange tab (m u)) (pub u) (m u) (assignedShared g raw)
  let z u := E u (slots u)
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z input.allocated input.ordered
    input.rowFit input.teams input.widths input.base input.fields input.records dst ib hb sb input.frame input.fit
    input.capacity input.physical input.inputBefore input.written
  let writer : SharedWriters f g src :=
    ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have initial (u : Fin (R+1)) : (H u).initial = m u := by
    obtain ⟨log,t',run⟩ := (real u).2.2.2.2.2.2.1
    obtain ⟨log',t'',run'⟩ := sched u
    exact (run.unique_of_deterministic (by decide) run').2.2
  have rows (u : Fin (R+1)) : (H u).rows = tableRange tab (m u) := (real u).2.2.2.1.trans (congrArg _ (initial u))
  have p (u : Fin (R+1)) := (real u).2.2.2.2.1
  have word (u : Fin (R+1)) : (z u).val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (H u).rows (H u).team (assignedShared g raw) (H u).count := by
    rw [TeamHistory.team,TeamHistory.count,rows,p,initial]
    exact (effects u (slots u)).1.trans (assignedLocalSlots_word ..)
  have checked : Checks L.three L.width fixed header high
      (f.table.recordPayload f.row (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)) (L.exteriorEquiv ext) := by
    let ok (table : TableLayout) (rs : ℕ → TableRow) := Checks L.three L.width fixed header high
      (table.recordPayload rs (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)) (L.exteriorEquiv ext)
    change ok f.table f.row
    rw [ft,fr]
    exact checks
  have recovered := writer.received_assigned frame raw lengths dataCount guess checked
    (fun u => (real u).2.1.trans (word u))
  refine ⟨z,H,f,ft,fr,writer,recovered,fun u => ⟨(real u).1,word u,?_,?_,(effects u _).2.2.2⟩⟩
  · intro alt tape
    obtain ⟨v,rfl⟩ := (E u).surjective alt
    exact congrArg (E u) (List.ofFn_injective ((effects u v).1.symm.trans (tape.trans (effects u (slots u)).1)))
  · rw [TeamHistory.team,rows,p,initial]
    exact (effects u (slots u)).2.2.1

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterTransmissionReverse.lean
section

/-! # The prescribed value of every shared or data hop on a returning route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open private hop_relay from OAI.Computability.BorderVNP.TransmissionImageReturns
open private index_covered from OAI.Computability.BorderVNP.CubeHostScatterCoupling
open private receivedWord_at from OAI.Computability.BorderVNP.DiagonalExternalFragmentLiveOrder

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

private theorem hop_ext {N : ℕ} {three : 2 < N} {width : Fin N → Fin N → ℕ}
    {u v : Fin N} {p p' : Hop three width u v} (peer : p.1 = p'.1) (ordinal : p.2.val = p'.2.val) :
    p = p' := by
  obtain ⟨z,k,hk⟩ := p
  obtain ⟨z',k',hk'⟩ := p'
  change z = z' at peer
  change k = k' at ordinal
  subst z'; subst k'; rfl

/-- The outgoing hop of any strict row contains the digit of that same row's
reconstructed ordered bank. No agreement with a preassigned expansion is assumed. -/
theorem SharedWriters.remote_shared_hop (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (sym : Symbols q)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v) (j : ℕ) (inside : j < (f.row (sharedIndex g sym)).width)
    (first : (f.row (sharedIndex g sym)).first = u.val) (second : (f.row (sharedIndex g sym)).second = p.1.val)
    (ord : p.2.val = f.table.ordinal f.row (sharedIndex g sym)+j) :
    (L.exteriorEquiv ext).hop u v p = assignedShared g (f.receivedRows g group) (sharedIndex g sym) j := by
  obtain ⟨z,k,hk⟩ := p
  let hop : Hop L.three L.width u v := ⟨z,⟨k,hk⟩⟩
  obtain ⟨diff,hv⟩ := hop_relay hop
  change u ≠ z at diff
  change Routing.relay L.three diff k = v at hv
  clear hop
  subst v
  change k = f.table.ordinal f.row (sharedIndex g sym)+j at ord
  subst k
  let y := sym.val.2
  have bg : y.val < g.groups := frame.groups ▸ y.isLt
  obtain ⟨p',peer,ordinal,digit⟩ := writer.remote_digit u z diff sym.property bg first second inside
  have he : p' = ⟨z,⟨f.table.ordinal f.row (sharedIndex g sym)+j,hk⟩⟩ := hop_ext peer ordinal
  rw [he] at digit
  have ueq : group sym.val.1 = u := Fin.ext ((writer.declaredRows frame sym).1.symm.trans first)
  have len : j < (f.receivedRows g group sym).length := by
    simpa only [ReturnedDelivery.receivedRows,receivedWord_length,sharedIndex] using inside
  rw [assignedShared_at _ _ _ _ len]
  have read := receivedWord_at (H (group sym.val.1)).history.val.2.2 (g.view sym.val.1 y)
    (f.row (sharedIndex g sym)).width j len
  exact digit.symm.trans ((congrArg (fun t => decide (((H t).history.val.2.2 (g.view sym.val.1 y+j)).val=1)) ueq.symm).trans read.symm)

/-- The same reconstructed digit occurs on either leg of an arbitrary shared
table bit, including every position of the compact triangular suffix. -/
theorem SharedWriters.shared_pair_value (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) {u v : Fin (R+1)} (p : Hop L.three L.width u v)
    (i : Fin f.table.count) (shared : g.dataCount ≤ i.val) (j : ℕ) (inside : j < (f.row i).width)
    (ends : (f.row i).first = u.val ∧ (f.row i).second = p.1.val ∨
      (f.row i).first = p.1.val ∧ (f.row i).second = u.val)
    (ord : p.2.val = f.table.ordinal f.row i+j) :
    (L.exteriorEquiv ext).hop u v p = assignedShared g (f.receivedRows g group) i j := by
  obtain ⟨y,hy,x,hxy,index⟩ := index_covered g shared (writer.count ▸ i.isLt)
  let sym : Symbols q := ⟨(⟨x,frame.groups ▸ hxy.trans hy⟩,⟨y,frame.groups ▸ hy⟩),hxy⟩
  have idx : i.val = sharedIndex g sym := index
  rw [idx] at inside ends ord ⊢
  rcases ends with ⟨first,second⟩ | ⟨first,second⟩
  · exact writer.remote_shared_hop frame sym p j inside first second ord
  · exact (((f.relay v).relay_hop_iff f.word p).mp (f.checked u v p)).trans
      (writer.remote_shared_hop frame sym (otherHop L.three L.width p) j inside first second ord)

variable {ib hb sb : Fin (R+1) → ℕ}
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)

/-- For every actually scheduled nonlocal bit, the returned exterior gives
exactly the recovered shared bit or the literal/substitution forced by its data
record. The value is the one used by the forward transmission constructor. -/
theorem SharedWriters.returned_record_value {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H PL}
    (writer : SharedWriters f g src) (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (dataCount : (D.directory pp lp).length = g.dataCount) (guess : Fin (R+1) → ℕ → Bool)
    (sub : ∀ u, Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v) (i : Fin f.table.count) (j : ℕ) (inside : j < (f.row i).width)
    (ends : (f.row i).first = u.val ∧ (f.row i).second = p.1.val ∨
      (f.row i).first = p.1.val ∧ (f.row i).second = u.val)
    (ord : p.2.val = f.table.ordinal f.row i+j) :
    (L.exteriorEquiv ext).hop u v p =
      G.assignedRows guess D pp lp (fun k => assignedShared g (f.receivedRows g group) k.val) i j := by
  by_cases data : i.val < (D.directory pp lp).length
  · let k : Fin (D.directory pp lp).length := ⟨i.val,data⟩
    obtain ⟨_,_,_,width,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) i.isLt
    rw [← f.ranges u] at width
    have fit : j < (D.directory pp lp)[k.val].width :=
      inside.trans_eq (width.symm.trans ((f.placed u).columns.width k))
    rw [Wiring.assignedRows,dite_eq_left data]
    exact f.data_pair_value guess sub p k ⟨j,fit⟩ ends ord
  · rw [Wiring.assignedRows,dite_eq_right data]
    exact writer.shared_pair_value frame p i (dataCount ▸ Nat.le_of_not_gt data) j inside ends ord

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterTransmissionRecovery.lean
section

/-! # Recovering the whole exterior and every local route tape

The returned data and shared words identify every physical hop, including
the opposite leg through its native relay. The startup header copies and
routing padding checks account for every other bit of every exterior block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {dst ib hb sb : Fin (R+1) → ℕ}
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- Every exterior hop, with arbitrary block, orientation and ordinal, is the
bit of the appropriate recovered shared row or its genuine data source. -/
theorem SharedWriters.returned_hops {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H PL}
    (writer : SharedWriters f g src) (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (dataCount : (D.directory pp lp).length = g.dataCount) (guess : Fin (R+1) → ℕ → Bool)
    (sub : ∀ u, Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    (u v : Fin (R+1)) (p : Hop L.three L.width u v) :
    let value := G.assignedRows guess D pp lp (fun k : Fin f.table.count => assignedShared g (f.receivedRows g group) k.val)
    (L.exteriorEquiv ext).hop u v p = f.table.recordPayload f.row value (min u p.1) (max u p.1) p.2.val := by
  intro value
  obtain ⟨i,j,inside,ord,ends,code⟩ := f.table.hop_record f.row f.rowsFit f.teams f.widths value p
  exact (writer.returned_record_value frame dataCount guess sub p i j inside ends ord.symm).trans code.symm

/-- The genuine state at the start of the common header copies, and the actual
copy returns. This stage executes before the scheduler is populated. -/
structure ReturnedHeaders (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link) (w : ℕ) where
  /-- Base of the prepared substitution array at startup. -/
  ibase : Fin (R+1) → ℕ
  /-- Base of the installed signed header fields. -/
  hbase : Fin (R+1) → ℕ
  /-- Base of the packed reference input. -/
  starbase : Fin (R+1) → ℕ
  /-- Destination of the physical common-header copy. -/
  dest : Fin (R+1) → ℕ
  /-- Actual argument bank passed to each native header reader. -/
  args : Fin (R+1) → Arg → Word w
  /-- Team opcode macros available to the executing machine. -/
  macros : Fin (R+1) → TeamOpcode.Macros w 8
  /-- Registers on entry to the native header-copy routine. -/
  regs : Fin (R+1) → Bank w
  /-- RAM immediately before the native copy. -/
  input : Fin (R+1) → Memory w
  physical : ∀ u, (G.processorFields u pin ext (ibase u) (hbase u) (starbase u)).ContainsInput (input u)
  resident : ∀ u, (G.transferFrame u L.header (dest u)).At (readings (args u)) (readings (input u))
  room : ∀ u, (G.transferFrame u L.header (dest u)).Fits w (args u 0).val
  /-- The actual returning event trace and final registers and RAM. -/
  returned : ∀ u, Returns readBroadcast (args u) (macros u) (regs u) (input u)

variable {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
variable {before : Fin (R+1) → Memory w} {guess : Fin (R+1) → ℕ → Bool}

/-- From any actual family of returning native routes and header checks,
recover the unique exterior assigned to its shared words and forced deliveries.
The statement also recovers every full chronological local transmission tape
and the actual common header in every startup destination bank. -/
theorem SharedRoutePrepared.recover
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (header : ReturnedHeaders G pin ext L w) (fixed : Block (R+1))
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u))
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) :
    ∃ (H : Fin (R+1) → TeamHistory w) (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H PL),
      f.table = tab ∧ f.row = row ∧ SharedWriters f g src ∧
      ext = JointHeader.exterior L (JointHeader.observed L ext fixed) (JointHeader.observed_length ..)
        (f.table.recordPayload f.row (G.assignedRows guess D pp lp
          (fun k => assignedShared g (f.receivedRows g group) k.val))) ∧
      ∀ u, (H u).history.val.2 = (z u).val.2 ∧
        JointHeader.FlatAt (header.returned u).val.2.2 (header.dest u) (JointHeader.observed L ext fixed) ∧
        (z u).val.1.flatMap TeamRAM.Event.choices =
          tableChoiceBits (H u).rows (H u).team (assignedShared g (f.receivedRows g group)) (H u).count := by
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z input.allocated input.ordered
    input.rowFit input.teams input.widths input.base input.fields input.records dst ib hb sb input.frame input.fit
    input.capacity input.physical input.inputBefore input.written
  let writer : SharedWriters f g src := ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have sub (u : Fin (R+1)) : Pins.SubstitutionAt (PL u) (guess u) (H u).initial := by
    intro j hj
    have image := (real u).2.2.1
    change j < (G.pinLayout u (ib u) (hb u) (sb u)).count at hj
    have bound := input.subBefore u
    have eq := image.before_records input.ordered (by omega : ib u+j < tab.records)
    exact (Fin.ext eq).trans (input.substituted u j hj)
  let A u := TransferBank.ofScheduled (pub u) u (ib u) (hb u) (sb u) (dst u) input.teams input.widths
    (real u).2.2.1 input.allocated input.ordered (input.base u) (input.fields u) (input.frame u) (input.fit u)
    (input.capacity u) (input.physical u) (input.inputBefore u)
  have padding : ∀ k, (L.exteriorEquiv ext).padding k = false := by
    apply (transfer_padding_iff f.word A).mp
    intro u v diff
    have zero := (real u).2.2.2.2.2.2.2.1 v (fun eq => diff (Fin.ext eq.symm))
    change (G.transferFrame u L.header (dst u)).ZeroFrom (readings (H u).initial)
      ((G.transferFrame u L.header (dst u)).usedPrefix (input.fit u) L.width v) v
    rw [input.widths]
    exact zero
  obtain ⟨common,copied⟩ := JointHeader.observed_of_returns fixed header.ibase header.hbase header.starbase header.dest
    header.args header.macros header.regs header.input f.word header.physical header.resident header.room header.returned
  let pay := f.table.recordPayload (N := R+1) f.row (G.assignedRows guess D pp lp (fun k => assignedShared g (f.receivedRows g group) k.val))
  have check : Checks L.three L.width fixed (JointHeader.headerBits (JointHeader.observed L ext fixed)
      (JointHeader.observed_length ..)) (fun _ _ _ => false) pay (L.exteriorEquiv ext) :=
    ⟨common,(JointHeader.observed_bits ..).symm,fun u v p _ => writer.returned_hops frame dataCount guess sub u v p,
      fun u v p => ((f.relay v).relay_hop_iff f.word p).mp (f.checked u v p),padding⟩
  refine ⟨H,f,ft,fr,writer,(JointHeader.exterior_unique L fixed _ _ _ pay ext).mp check,?_⟩
  intro u
  exact ⟨(real u).1,copied u,(real u).2.1.symm.trans (writer.recovered_local_tape frame dataCount u)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPrepRouteFiber.lean
section

/-! # The joint route fiber on an actual observed exterior

Read every shared row from the lower symbol's physical destination bank. On
the observed exterior, these row words index all and only the simultaneous
returns of the native route, including slots whose two owners coincide.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
    {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ} {guess : Fin (R+1) → ℕ → Bool}
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
    {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)

variable (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (header : ReturnedHeaders G pin ext L w) (fixed : Block (R+1))
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)

private abbrev JointRoutes := ∀ u : Fin (R+1), Returns route (pub u) (mac u) (regs u) (before u)
local notation "Routes" => JointRoutes (pub := pub) (before := before) mac regs

/-- Physical decoder of all the shared words from the actual returned states. -/
def readRouteRows (row : ℕ → TableRow) (g : SharedRows.Layout) (group : Fin q → Fin (R+1))
    (mem : Fin (R+1) → Memory w) (p : Symbols q) : List Bool :=
  receivedWord (mem (group p.val.1)) (g.view p.val.1 p.val.2) (row (sharedIndex g p)).width

private theorem readback {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins) (z : Routes)
    (fr : f.row = row) (returned : ∀ u, (H u).history.val.2 = (z u).val.2) :
    f.receivedRows g group = readRouteRows row g group (fun u => (z u).val.2.2) := by
  funext p
  simp only [ReturnedDelivery.receivedRows,readRouteRows,sharedIndex,fr,
    show (H (group p.val.1)).history.val.2.2 = (z (group p.val.1)).val.2.2 from congrArg Prod.snd (returned _)]

variable (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)

include input emitted fitted records count dataCount room frame in
private theorem returned_stream (z : Routes) (sched : Fin (R+1) → Memory w)
    (scheduled : ∀ u, ∃ log t, Runs (pub u) (mac u) scheduleTable (regs u) (before u) log t (sched u)) :
    ∀ u, (z u).val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (tableRange tab (sched u)) (directoryFrame (pub u) (sched u) 0)
        (assignedShared g (readRouteRows row g group (fun v => (z v).val.2.2))) tab.count := by
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z input.allocated input.ordered
    input.rowFit input.teams input.widths input.base input.fields input.records dst ib hb sb input.frame input.fit
    input.capacity input.physical input.inputBefore input.written
  have writer : SharedWriters f g src := ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have reads := readback (g := g) (group := group) mac regs f z fr (fun u => (real u).1)
  intro u
  obtain ⟨es,bank,run⟩ := (real u).2.2.2.2.2.2.1
  obtain ⟨fs,bank',run'⟩ := scheduled u
  have mem := (run.unique_of_deterministic (by decide) run').2.2
  have tape := (real u).2.1.symm.trans (writer.recovered_local_tape frame dataCount u)
  simpa only [reads,TeamHistory.team,(real u).2.2.2.1,(real u).2.2.2.2.1,mem,
    f.fullCount u,ft] using tape

/-- The free row words must fit their declared lengths and place the exact observed
exterior, with all source deliveries, relay copies and padding bits. -/
def RouteWords (raw : Symbols q → List Bool) : Prop :=
  (∀ p, (raw p).length = SharedRows.reserved blocks K h decl p) ∧
    ext = JointHeader.exterior L (JointHeader.observed L ext fixed) (JointHeader.observed_length ..)
      (tab.recordPayload row (G.assignedRows guess D pp lp (fun i => assignedShared g raw i.val)))

set_option maxRecDepth 10000 in
include input header emitted fitted records count dataCount room frame in
/-- An explicit bijection on the full joint native route domain. Its forward
map reads physical destination banks. Its inverse replays every local slot of
each prescribed raw word on its real word-RAM input. -/
noncomputable def SharedRoutePrepared.routeWordsEquiv :
    Routes ≃ {raw : Symbols q → List Bool //
      RouteWords (G := G) (ext := ext) (L := L) (D := D) (pp := pp) (lp := lp) (guess := guess)
        (tab := tab) (row := row) (g := g) (blocks := blocks) (K := K) (h := h) (decl := decl) fixed raw} := by
  let read (z : Routes) := readRouteRows row g group (fun v => (z v).val.2.2)
  have passed (z : Routes) : RouteWords (G := G) (ext := ext) (L := L) (D := D) (pp := pp) (lp := lp)
      (guess := guess) (tab := tab) (row := row) (g := g) (blocks := blocks) (K := K) (h := h)
      (decl := decl) fixed (read z) := by
    obtain ⟨H,f,ft,fr,writer,physical,real⟩ := input.recover header fixed mac regs z emitted fitted records count dataCount room frame
    have rb := readback (g := g) (group := group) mac regs f z fr (fun u => (real u).1)
    refine ⟨fun p => ?_,?_⟩
    · rw [show read z = f.receivedRows g group from rb.symm]
      exact (writer.declaredRows frame p).2.2.1
    · unfold read
      let canonical (t : TableLayout) (rs : ℕ → TableRow) (raw : Symbols q → List Bool) :=
        JointHeader.exterior L (JointHeader.observed L ext fixed) (JointHeader.observed_length ..)
          (t.recordPayload rs (G.assignedRows guess D pp lp (fun i => assignedShared g raw i.val)))
      change ext = canonical f.table f.row (f.receivedRows g group) at physical
      change ext = canonical tab row _
      exact physical.trans (by rw [ft,fr,rb])
  refine Equiv.ofBijective (fun z => ⟨read z,passed z⟩) ⟨?_,?_⟩
  · intro x y eq
    have rx : read x = read y := congrArg Subtype.val eq
    choose es endBank sched runs _cost _rest _image using fun u =>
      scheduleTable_image (pub u) (mac u) (regs u) (before u) tab row input.allocated input.rowFit
        (input.base u) (input.fields u) (input.records u)
    have supplied (u : Fin (R+1)) : ∃ log t, Runs (pub u) (mac u) scheduleTable (regs u) (before u) log t (sched u) := ⟨es u,endBank u,runs u⟩
    have tx := returned_stream input mac regs emitted fitted records count dataCount room frame x sched supplied
    have ty := returned_stream input mac regs emitted fitted records count dataCount room frame y sched supplied
    funext u
    have same : (x u).val.1.flatMap TeamRAM.Event.choices = (y u).val.1.flatMap TeamRAM.Event.choices := by
      rw [tx,ty]
      exact congrArg (fun bs => tableChoiceBits _ _ (assignedShared g bs) _) rx
    obtain ⟨h1,h2,h3⟩ := DiagonalResidueRAM.unique_returns (c := route) (route.program_tag_native (by decide)) (x u).property (y u).property
      (tail := []) (tail' := []) (by simpa using same)
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
  · rintro ⟨raw,hlen,hext⟩
    let high (_ _ : Fin (R+1)) (_ : ℕ) := false
    have checks := (JointHeader.exterior_unique L fixed _ (JointHeader.observed_length ..) high _ ext).mpr hext
    obtain ⟨z,H,f,_ft,fr,_writer,rb,real⟩ := input.realize mac regs emitted fitted records count dataCount room frame raw hlen checks
    exact ⟨z,Subtype.ext ((readback (g := g) (group := group) mac regs f z fr (fun u => (real u).1)).symm.trans rb)⟩

/-- The decoder in the bijection reads exactly the actual returned destination words. -/
theorem SharedRoutePrepared.routeWordsEquiv_apply (z : Routes) :
    (input.routeWordsEquiv header fixed mac regs emitted fitted records count dataCount room frame z).val =
      readRouteRows row g group (fun u => (z u).val.2.2) := rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterTransmissionFiber.lean
section

/-! # Multiplicity one for the physical transmission of a cube term

The family of local tapes depends only on the original public record columns
and the prescribed cube words. Its complete physical exterior is constructed
from the forced data, the common header and those same cube words. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
variable {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
variable {a q blocks K h : ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- Exterior assignment of a term carrying the given full binary header and
the original compact data and shared rows of its public schedule. -/
noncomputable def cubeExterior (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
    (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout) (raw : Symbols q → List Bool)
    (header : List Bool) (length : header.length = L.header) : Exterior R r link → Bool :=
  JointHeader.exterior L header length (tab.recordPayload row (G.assignedRows guess D pp lp
    (fun i => assignedShared g raw i.val)))

/-- Exactly one family of full native route returns carries the term's prescribed
local tapes. This is a statement on genuine returning event histories from each
team's populated input RAM. It permits arbitrary co-ownership and zero-width
rows and imposes no additional exterior check on the given canonical input. -/
theorem unique_assigned_routes (header : List Bool) (len : header.length = L.header)
    (raw : Symbols q → List Bool) (lengths : ∀ p, (raw p).length = SharedRows.reserved blocks K h decl p)
    (input : SharedRoutePrepared G pin (cubeExterior G L tab row D pp lp guess g raw header len) L D pp lp
      owner origin stride tab row pub before dst ib hb sb guess)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (fixed : Block (R+1)) :
    ∃! z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u),
      ∀ u, (z u).val.1.flatMap TeamRAM.Event.choices = coownedStream tab row u (assignedShared g raw) := by
  let pay := tab.recordPayload (N := R+1) row (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)
  let ext := cubeExterior G L tab row D pp lp guess g raw header len
  have checked := (JointHeader.exterior_unique L fixed header len (fun _ _ _ => false) pay ext).mpr rfl
  obtain ⟨z,H,f,ft,fr,_,_,all⟩ := input.realize mac regs emitted fitted records count dataCount room frame raw lengths checked
  have tape (u : Fin (R+1)) : (z u).val.1.flatMap TeamRAM.Event.choices = coownedStream tab row u (assignedShared g raw) :=
    (all u).2.1.trans ((f.tableChoiceBits_eq_coownedStream u _).trans (by rw [ft,fr]))
  refine ⟨z,tape,?_⟩
  intro alt same
  funext u
  exact (all u).2.2.1 (alt u) ((same u).trans (tape u).symm)

/-- Every family of actual returned header copies and routes yields precisely
its layout-defined local tapes and canonical exterior, so the two sides of the
multiplicity statement name exactly the same assignment. -/
theorem recovered_route_fiber {ext : Exterior R r link → Bool}
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (header : ReturnedHeaders G pin ext L w) (fixed : Block (R+1))
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u))
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      f.table = tab ∧ f.row = row ∧ SharedWriters f g src ∧
      ext = cubeExterior G L tab row D pp lp guess g (f.receivedRows g group) (JointHeader.observed L ext fixed)
        (JointHeader.observed_length ..) ∧ ∀ u, (H u).history.val.2 = (z u).val.2 ∧
        JointHeader.FlatAt (header.returned u).val.2.2 (header.dest u) (JointHeader.observed L ext fixed) ∧
        (z u).val.1.flatMap TeamRAM.Event.choices = coownedStream tab row u (assignedShared g (f.receivedRows g group)) := by
  obtain ⟨H,f,ft,fr,writer,he,all⟩ := input.recover header fixed mac regs z emitted fitted records count dataCount room frame
  let raw := f.receivedRows g group
  have target : ext = cubeExterior G L f.table f.row D pp lp guess g raw (JointHeader.observed L ext fixed)
      (JointHeader.observed_length ..) := he
  rw [ft,fr] at target
  refine ⟨H,f,ft,fr,writer,target,?_⟩
  intro u
  exact ⟨(all u).1,(all u).2.1,(all u).2.2.trans ((f.tableChoiceBits_eq_coownedStream u _).trans (by rw [ft,fr]))⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveExteriorRoutes.lean
section

/-! # Eliminating the entire physical exterior at a fixed positive source header

The common header occupies every unordered block. The incoming deliveries, relay
legs, co-owned route choices and unused zeros are then forced by the actual shared
row words. The equivalence retains these words even when a subsequent stage returns
field or signed value zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
variable (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
variable (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout)
variable {axes groups blocks K h : ℕ} (decl : LengthDeclaration axes groups)
variable (fixed : Block (R+1)) (header : List Bool) (len : header.length = L.header)

/-- Exterior assignments on which every block carries the specified exact list. -/
abbrev HeaderExterior (L : WireLayout (R+1) r link) (header : List Bool) :=
  {ext : Exterior R r link → Bool // ∀ b, JointHeader.observed L ext b = header}

/-- The full list observed at every block of the constructed canonical exterior. -/
theorem observed_exterior (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (b : Block (R+1)) :
    JointHeader.observed L (JointHeader.exterior L header len payload) b = header := by
  unfold JointHeader.observed
  rw [JointHeader.exterior_header]
  apply List.ext_getElem (by simp [len])
  intro j hj _
  simp only [List.getElem_ofFn,JointHeader.headerBits]

private theorem exterior_congr {xs ys : List Bool} {hx : xs.length = L.header} {hy : ys.length = L.header}
    (eq : xs=ys) (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    JointHeader.exterior L xs hx payload = JointHeader.exterior L ys hy payload := by subst ys; rfl

set_option quotPrecheck false in
local notation "Raw" => {z : Symbols groups → List Bool // ∀ p, (z p).length = SharedRows.reserved blocks K h decl p}
set_option quotPrecheck false in
local notation "Admitted" x => {z : Symbols groups → List Bool // RouteWords (G:=G) (ext:=Subtype.val x) (L:=L)
  (D:=D) (pp:=pp) (lp:=lp) (guess:=guess) (tab:=tab) (row:=row) (g:=g) (blocks:=blocks) (K:=K) (h:=h) (decl:=decl) fixed z}

/-- Exactly one exterior can carry a fixed family of routed shared words. Summing
over all complete exteriors with this source header therefore introduces no factor. -/
noncomputable def exteriorRouteWordsEquiv (len : header.length = L.header) :
    (Σ x : HeaderExterior L header, Admitted x) ≃ Raw := by
  let payload := fun (z : Symbols groups → List Bool) => tab.recordPayload (N:=R+1) row
    (G.assignedRows guess D pp lp fun i => assignedShared g z i.val)
  let ext := fun z : Raw => JointHeader.exterior L header len (payload z.val)
  have common (z : Raw) : ∀ b, JointHeader.observed L (ext z) b = header :=
    observed_exterior L header len (payload z.val)
  let choose := fun z : Raw => (⟨ext z,common z⟩ : HeaderExterior L header)
  let embed (z : Raw) : Admitted (choose z) := by
    refine ⟨z.val,z.property,?_⟩
    change JointHeader.exterior L header len (payload z.val) = JointHeader.exterior L
      (JointHeader.observed L (ext z) fixed) _ (payload z.val)
    exact (exterior_congr L (common z fixed) (payload z.val)).symm
  refine { toFun := fun a => ⟨a.2.val,a.2.property.1⟩
           invFun := fun z => ⟨choose z,embed z⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  rintro ⟨x,z⟩
  have forced := z.property.2
  change x.val = JointHeader.exterior L (JointHeader.observed L x.val fixed) _ (payload z.val) at forced
  have same : choose ⟨z.val,z.property.1⟩ = x := Subtype.ext ((forced.trans (exterior_congr L (x.property fixed) (payload z.val))).symm)
  apply Sigma.ext same
  let raw : Raw := ⟨z.val,z.property.1⟩
  change HEq (embed raw) z
  apply (Subtype.heq_iff_coe_eq (a1:=embed raw) (a2:=z) ?_).mpr
  · rfl
  · intro word
    rw [show choose raw = x from same]

/-- The inverse constructs the entire literal shared assignment from the source
header and all scheduled data, including zero padding and both relay legs. -/
theorem exteriorRouteWordsEquiv_symm (z : Raw) :
    ((exteriorRouteWordsEquiv G L tab row D pp lp guess g decl fixed header len).symm z).1.val =
      cubeExterior G L tab row D pp lp guess g z.val header len := rfl

/-- A length-correct list of shared row words has the finite cardinality of the
specified binary positions, including empty rows. -/
@[instance_reducible] noncomputable def routeRowWordFintype : Fintype Raw := by
  let positions := (p : Symbols groups) → Fin (SharedRows.reserved blocks K h decl p) → Bool
  let e : Raw ≃ positions := {
    toFun := fun z p j => (z.val p)[j.val]'(j.isLt.trans_eq (z.property p).symm)
    invFun := fun z => ⟨fun p => List.ofFn (z p),fun _ => List.length_ofFn⟩
    left_inv := fun z => Subtype.ext (funext fun p => by
      apply List.ext_getElem (List.length_ofFn.trans (z.property p).symm)
      intro i _ _
      simp only [List.getElem_ofFn])
    right_inv := fun z => funext fun p => funext fun i => by simp only [List.getElem_ofFn] }
  exact Fintype.ofEquiv positions e.symm

/-- After the actual native programs are initialized on their own exterior, all
joint route traces at this header are indexed by the raw selector/crossing words.
The inverse is the real simultaneous native replay, including all co-owned choices. -/
noncomputable def exteriorNativeRoutesEquiv (len : header.length = L.header) {pin : Fin d → Bool} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {dst ib hb sb : Fin (R+1) → ℕ} {src : HeaderExterior L header → Fin (R+1) → ℕ → ℕ}
    {group : Fin groups → Fin (R+1)} {anchor : Fin (R+1)}
    (pub : HeaderExterior L header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8)
    (regs : HeaderExterior L header → Fin (R+1) → Bank w) (before : HeaderExterior L header → Fin (R+1) → Memory w)
    (initialized : ∀ x : HeaderExterior L header, SharedRoutePrepared G pin x.val L D pp lp owner origin stride tab row (pub x) (before x) dst ib hb sb guess)
    (copies : ∀ x : HeaderExterior L header, ReturnedHeaders G pin x.val L w) (emitted : ∀ x u, g.Emitted (src x u) (readings (before x u)))
    (fitted : ∀ x u, g.Fits w (src x u)) (records : tab.records = g.records)
    (count : tab.count = g.dataCount+g.groups.choose 2) (dataCount : (D.directory pp lp).length = g.dataCount)
    (room : g.banks+g.stride*g.groups^2 ≤ 2^w) (frame : ∀ x, SymbolFrame g (src x anchor) blocks K h decl group) :
    (Σ x : HeaderExterior L header, ∀ u, Returns route (pub x u) (mac x u) (regs x u) (before x u)) ≃ Raw :=
  (Equiv.sigmaCongrRight fun x => (initialized x).routeWordsEquiv (copies x) fixed (mac x) (regs x)
    (emitted x) (fitted x) records count dataCount room (frame x)).trans
    (exteriorRouteWordsEquiv G L tab row D pp lp guess g decl fixed header len)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCommonHeaderExtent.lean
section

/-! # Common header positions across different scheduled relay widths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Diagonal.Layout Routing JointHeader

variable {R r link : ℕ} (L M : WireLayout (R+1) r link) (size : M.header=L.header)

include size

/-- The header is the literal prefix of each exterior block. Two schedules
may assign different lengths to both relay legs and still read the same
header from every physical exterior. -/
theorem observed_eq_of_header_length (ext : Exterior R r link → Bool) (b : Block (R+1)) :
    observed M ext b = observed L ext b := by
  apply List.ext_getElem (by simpa only [observed_length] using size)
  intro i hi hj
  let x : Fin M.header := ⟨i,hi.trans_eq (observed_length ..)⟩
  let y : Fin L.header := ⟨i,hj.trans_eq (observed_length ..)⟩
  have hp : M.position b (.inl x) = L.position b (.inl y) := Fin.ext rfl
  have same := congrArg (fun a : Fin (r*link) => ext (b,finProdFinEquiv.symm a)) hp
  exact (congrFun (observed_bits M ext b) x).trans (same.trans (congrFun (observed_bits L ext b) y).symm)

/-- Change the scheduled widths at a fixed physical header without touching
any of the raw wires, including wire bits outside the header. -/
def HeaderExterior.changeLayout (header : List Bool) : HeaderExterior L header ≃ HeaderExterior M header where
  toFun x := ⟨x.val,fun b => (observed_eq_of_header_length L M size x.val b).trans (x.property b)⟩
  invFun x := ⟨x.val,fun b => (observed_eq_of_header_length L M size x.val b).symm.trans (x.property b)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end
