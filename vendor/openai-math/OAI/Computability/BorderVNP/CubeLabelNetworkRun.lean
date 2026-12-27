-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedDirectoryLoop
import OAI.Computability.BorderVNP.RoutingISATableProof
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.DiagonalTallyPacketBank
import OAI.Computability.BorderVNP.CubeHostScatterCoupling
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.CubeSharedRowsEmission
import OAI.Computability.BorderVNP.CubeTeamOwnedGeometryWords
import OAI.Computability.BorderVNP.TransmissionImageReturns
import OAI.Computability.BorderVNP.DiagonalLayoutFieldContraction
import OAI.Computability.BorderVNP.CubeISARowAccumDecoder
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.CubeLabelNative

-- OAI/Computability/BorderVNP/TransmissionJointHeader.lean
section

/-! # The copied public branch, auxiliary and tally fields on the native evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA DiagonalResidueRAM

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- Recover the actual bit words at the destination of the native common-prefix read. -/
theorem flatAt_of_values (hw : 0 < w) (m : Memory w) (dst : ℕ) (bits : List Bool)
    (values : ∀ i : Fin bits.length, readings m (dst+i.val) = bits[i.val].toNat) : FlatAt m dst bits := by
  intro i
  apply Fin.ext
  rw [word_val _ _ ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow hw.ne' (by decide)))]
  exact values i

/-- Starting from the real processor input and a populated scalar frame, the
evaluation header is read from the physical exterior blocks. Its mode, auxiliary
and subtotal fields occupy separate fixed offsets in the native copy. -/
theorem evaluation_copy {h labels : ℕ} (L : WireLayout (R+1) r link) (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin : Fin d → Bool) (aux : List Bool) (b extra : ℕ)
    (claims : Fin (R+1) → Fin (h+labels) → ℕ)
    (length : 1+aux.length+(R+1)*(h+labels)*b+extra = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool)
    (ibase hbase starbase dst : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 0 < w) :
    let bits := padded (evaluation aux b claims) extra
    let fits : bits.length = L.header := by simpa [bits,padded,evaluation_length] using length
    let ext := exterior L bits fits payload
    let f := G.transferFrame u L.header dst
    (G.processorFields u pin ext ibase hbase starbase).ContainsInput m →
    f.At (readings pub) (readings m) → f.Fits w (pub 0).val →
    ∃ es q mq, Runs pub mac readBroadcast s m es q mq ∧ traceCost es ≤ f.readTicks ∧
      readings mq = f.copied (readings m) L.header ∧ FlatAt mq dst bits ∧
      mq dst = word w 1 ∧ FlatAt mq (dst+1) aux ∧
      DiagonalTallyBits.WordsAt mq (dst+1+aux.length) (DiagonalTallyRAM.broadcast b claims) := by
  intro bits fits ext f physical resident room
  obtain ⟨es,q,mq,run,cost,_,mem,vals⟩ := native_copy L G u pin ext bits fits
    (exterior_header L bits fits payload) ibase hbase starbase dst pub mac s m hw physical resident room
  have flat := flatAt_of_values hw mq dst bits vals
  have fields : FlatAt mq dst (spelling aux (DiagonalTallyRAM.broadcast b claims)) := flat.left
  have mode := fields (⟨0,by simp [spelling]⟩)
  have aux' := (FlatAt.right (xs := [true]) (ys := aux++(DiagonalTallyRAM.broadcast b claims).flatten) fields).left
  exact ⟨es,q,mq,run,cost,mem,flat,by simpa [spelling] using mode,aux',fieldsAt_padded hw dst aux _ extra flat⟩

/-- Supply all tally-stage input hypotheses from scalar layout, stored increment
records and a genuine copied evaluation header. The local scatter preserves those
raw words by the disjoint half-open ranges, giving the stage's required `bitsAt`. -/
theorem tally_input {teams h labels b : ℕ} (claims : Fin teams → Fin (h+labels) → ℕ)
    (aux : List Bool) (extra dst : ℕ) (f : DiagonalTallyRAM.Frame)
    (pub : Arg → Word w) (m : Memory w) (rs : List (ℕ × ℕ)) (hw : 0 < w)
    (copy : FlatAt m dst (padded (evaluation aux b claims) extra))
    (rawBase : f.rawBits = dst+1+aux.length) (nTeams : f.teams = teams)
    (nDim : f.dim = h+labels) (width : f.width = b)
    (fit : f.addressesFit w (pub 0).val) (resident : f.resident pub m)
    (records : DiagonalTallyScatter.RecordsAt m f.records rs) (count : rs.length = f.count)
    (coords : ∀ r ∈ rs, r.1 < f.dim)
    (valuesFit : ∀ a, (m a).val + DiagonalTallyScatter.incrementAt f.localBase a rs < 2^w)
    (recordsDisjoint : DiagonalTallyRAM.separated f.records (2*f.count) f.localBase f.dim)
    (localDir : DiagonalTallyRAM.separated f.localBase f.dim ((pub 0).val+32) 12)
    (claimDir : DiagonalTallyRAM.separated f.claims (f.teams*f.dim) ((pub 0).val+32) 12)
    (rawLocal : DiagonalTallyRAM.separated f.localBase f.dim f.rawBits ((f.teams*f.dim)*f.width))
    (rawClaim : DiagonalTallyRAM.separated f.rawBits ((f.teams*f.dim)*f.width) f.claims (f.teams*f.dim))
    (claimLocal : DiagonalTallyRAM.separated f.localBase f.dim f.claims (f.teams*f.dim))
    (claimBeforeTotal : f.claims+f.dim*f.teams ≤ f.totals) :
    DiagonalTallyRAM.Input f pub m rs (DiagonalTallyRAM.broadcast b claims) := by
  apply DiagonalTallyRAM.Input.of_disjoint f pub m rs _ fit resident records count coords valuesFit
    _ _ _ recordsDisjoint localDir claimDir rawLocal rawClaim claimLocal claimBeforeTotal
  · rw [rawBase]
    exact fieldsAt_padded hw dst aux _ extra copy
  · rw [nTeams,nDim]
    exact field_count claims b
  · rw [width]
    exact field_width claims b

/-- The all-zero branch has the same physical header capacity. Its unique exterior
also zeros every transmission and padding bit, and the copied native branch is zero. -/
theorem unit_copy (L : WireLayout (R+1) r link) (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ibase hbase starbase dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (hw : 0 < w) :
    let bits := unit L.header
    let fits : bits.length = L.header := List.length_replicate
    let ext := exterior L bits fits (fun _ _ _ => false)
    let f := G.transferFrame u L.header dst
    (G.processorFields u pin ext ibase hbase starbase).ContainsInput m →
    f.At (readings pub) (readings m) → f.Fits w (pub 0).val →
    ∃ es q mq, Runs pub mac readBroadcast s m es q mq ∧ traceCost es ≤ f.readTicks ∧
      FlatAt mq dst bits ∧ mq dst = word w 0 := by
  intro bits fits ext f physical resident room
  obtain ⟨es,q,mq,run,cost,_,_,vals⟩ := native_copy L G u pin ext bits fits
    (exterior_header L bits fits _) ibase hbase starbase dst pub mac s m hw physical resident room
  have flat := flatAt_of_values hw mq dst bits vals
  have h : 0 < bits.length := fits ▸ room.branch
  exact ⟨es,q,mq,run,cost,flat,by simpa [bits,unit] using flat ⟨0,h⟩⟩

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterTransmissionHeader.lean
section

/-! # Recovering the unique common header from the native startup copies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout RoutingISA Routing DiagonalResidueRAM
open private exists_partner from OAI.Computability.BorderVNP.RoutingISATableProof

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- An arbitrary return of the actual pre-scheduling header reader equates
the prefixes of every two incident physical blocks. -/
theorem incident_of_header_return (u : Fin (R+1)) (ib hb sb dst : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) (hw : 0 < w)
    (physical : (G.processorFields u pin ext ib hb sb).ContainsInput m)
    (frame : (G.transferFrame u L.header dst).At (readings pub) (readings m))
    (fit : (G.transferFrame u L.header dst).Fits w (pub 0).val)
    {es r' m'} (run : Runs pub mac readBroadcast r m es r' m') :
    ∀ b c : Block (R+1), Incident u b → Incident u c →
      (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast c := by
  let f := G.transferFrame u L.header dst
  obtain ⟨ne,lt⟩ := f.partner_spec L.three
  let partner : Fin (R+1) := ⟨f.partner,lt⟩
  have hp : u ≠ partner := fun eq => ne (congrArg Fin.val eq.symm)
  have read (v : Fin (R+1)) (diff : u ≠ v) (i : Fin L.header) :
      readings m (f.addr v i.val) = ((L.exteriorEquiv ext).broadcast (blockOf u v diff) i).toNat :=
    G.read_message_header L u v diff pin ext ib hb sb m physical hw i
  have bits : f.ReferenceBits (readings m) := fun i hi => (read partner hp ⟨i,hi⟩).trans_lt (Bool.toNat_lt _)
  have ok := (readBroadcast_test f pub mac r m frame fit bits).sound run
  have each (v : Fin (R+1)) (diff : u ≠ v) (i : Fin L.header) :
      ((L.exteriorEquiv ext).broadcast (blockOf u v diff) i).toNat =
        ((L.exteriorEquiv ext).broadcast (blockOf u partner hp) i).toNat :=
    (read v diff i).symm.trans ((ok.1 v v.isLt (fun eq => diff (Fin.ext eq.symm)) i.val i.isLt).trans (read partner hp i))
  intro b c atB atC
  obtain ⟨v,hv,rfl⟩ := exists_partner atB
  obtain ⟨z,hz,rfl⟩ := exists_partner atC
  funext i
  exact (show Function.Injective Bool.toNat by decide) ((each v hv i).trans (each z hz i).symm)

/-- The observed header is the full physical prefix of a fixed unordered block. -/
def observed (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (fixed : Block (R+1)) : List Bool :=
  List.ofFn ((L.exteriorEquiv ext).broadcast fixed)

@[simp] theorem observed_length (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (fixed : Block (R+1)) :
    (observed L ext fixed).length = L.header := List.length_ofFn

/-- The observed list records the genuine broadcast function at the fixed block. -/
theorem observed_bits (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (fixed : Block (R+1)) :
    headerBits (observed L ext fixed) (observed_length ..) = (L.exteriorEquiv ext).broadcast fixed := by
  funext i
  simp only [headerBits,observed,List.getElem_ofFn]

/-- All returning native header copies store this one exact list in every team's
RAM, including the branch bit and every advertised coordinate. -/
theorem observed_of_returns (fixed : Block (R+1)) (ib hb sb dst : Fin (R+1) → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (regs : Fin (R+1) → Bank w) (m : Fin (R+1) → Memory w) (hw : 0 < w)
    (physical : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (m u))
    (frame : ∀ u, (G.transferFrame u L.header (dst u)).At (readings (pub u)) (readings (m u)))
    (fit : ∀ u, (G.transferFrame u L.header (dst u)).Fits w (pub u 0).val)
    (z : ∀ u, Evaluator.Returns readBroadcast (pub u) (mac u) (regs u) (m u)) :
    LocalBroadcast (L.exteriorEquiv ext).broadcast ∧
      ∀ u, FlatAt (z u).val.2.2 (dst u) (observed L ext fixed) := by
  have all : LocalBroadcast (L.exteriorEquiv ext).broadcast := fun u =>
    incident_of_header_return u (ib u) (hb u) (sb u) (dst u) (pub u) (mac u) (regs u) (m u) hw
      (physical u) (frame u) (fit u) (z u).property
  refine ⟨all,?_⟩
  intro u
  obtain ⟨es,bank,mem,canon,_,_,_,read⟩ := native_copy L G u pin ext (observed L ext fixed) (observed_length ..)
    (fun k => (broadcast_eq all k fixed).trans (observed_bits ..).symm)
    (ib u) (hb u) (sb u) (dst u) (pub u) (mac u) (regs u) (m u) hw (physical u) (frame u) (fit u)
  have same := (canon.unique_of_deterministic (by decide) (z u).property).2.2
  exact same ▸ flatAt_of_values hw mem (dst u) (observed L ext fixed) read

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteExteriorBootstrap.lean
section

/-! # Starting the public schedule before its payload widths have been computed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open Diagonal.Layout Routing

variable {R r link : ℕ}

/-- Physical exterior containing the supplied bits on the prefix of each block and zeros on the suffix. -/
def bootstrap (bits : List Bool) (x : Exterior R r link) : Bool :=
  bits[(finProdFinEquiv x.2).val]?.getD false

/-- The preliminary layout fits from the header bound alone. Its messages have no routed bits. -/
def headerOnly (bits : List Bool) (three : 2 < R+1) (room : bits.length ≤ r*link) : WireLayout (R+1) r link :=
  ⟨three,fun _ _ => 0,bits.length,fun b => by
    have empty (u v : Fin (R+1)) : legLoad three (fun _ _ => 0) u v = 0 := by
      unfold legLoad
      apply Finset.sum_eq_zero
      intro z _
      by_cases h : u=z <;> simp [demand,pairLoad,pairBits,h]
    simpa only [empty,Nat.add_zero] using room⟩

/-- Encoding an empty payload in any later computed layout recovers exactly the initial physical bits. -/
theorem exterior_zero (L : WireLayout (R+1) r link) (bits : List Bool) (len : bits.length=L.header) :
    exterior L bits len (fun _ _ _ => false) = bootstrap bits := by
  funext ⟨block,addr⟩
  obtain ⟨slot,rfl⟩ := (L.coordinates block).surjective addr
  change L.regionValues _ block ((L.coordinates block).symm (L.coordinates block slot)) =
    bits[(finProdFinEquiv (L.coordinates block slot)).val]?.getD false
  rw [Equiv.symm_apply_apply]
  have ordinal : finProdFinEquiv (L.coordinates block slot) = L.position block slot :=
    finProdFinEquiv.apply_symm_apply _
  simp only [ordinal]
  rcases slot with j | p | p | j
  · simp only [L.position_header]
    rw [List.getElem?_eq_getElem (by have := j.isLt; omega)]
    rfl
  · simp only [L.position_low]
    rw [List.getElem?_eq_none (by omega)]
    rfl
  · simp only [L.position_high]
    rw [List.getElem?_eq_none (by omega)]
    rfl
  · simp only [L.position_padding]
    rw [List.getElem?_eq_none (by omega)]
    rfl

/-- The bootstrap and the intended exterior present the same bit list to the native header copy. -/
theorem observed_exterior (L : WireLayout (R+1) r link) (bits : List Bool) (len : bits.length=L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (block : Block (R+1)) :
    observed L (exterior L bits len payload) block = bits := by
  unfold observed
  rw [exterior_header]
  have list {H : ℕ} (h : bits.length=H) : List.ofFn (headerBits bits h)=bits := by
    subst H
    exact List.ofFn_getElem
  exact list len

/-- This startup uses only the shared header length and physical block capacity. -/
theorem bootstrap_observed (bits : List Bool) (three : 2 < R+1) (room : bits.length ≤ r*link) (block : Block (R+1)) :
    observed (headerOnly bits three room) (bootstrap bits) block = bits := by
  rw [← exterior_zero (headerOnly bits three room) bits rfl]
  exact observed_exterior _ _ _ _ _

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionDataLastWrite.lean
section

/-! # Last writers of the actual placed data inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function

variable {w : ℕ}

/-- On the receiver, a data row selects either a local copy or a physical read
from team A. A data row never writes its nominal A destination. -/
theorem Range.receivingData (r : Range w) (hw : 0 < w) (tag : r.kind = 1) :
    r.selected r.teamB = some (some (if r.teamA = r.teamB then .dataHere else .receiveB)) := by
  have one : (1 : Word w) ≠ 0 := fun h => by
    have v := congrArg Fin.val h
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow hw.ne' (by decide : 1 < 2))] at v
    omega
  by_cases here : r.teamA = r.teamB <;>
    simp [Range.selected,Range.bank,decision,Decision.role,tag,one,here,Ne.symm]

private theorem data_dest {r : Range w} {team : Word w} (hw : 0 < w) (tag : r.kind = 1)
    {mode : Role} (sel : r.selected team = some (some mode)) {reg : Reg}
    (dst : reg ∈ mode.destinations) : reg = 14 := by
  have one : (1 : Word w) ≠ 0 := fun h => by
    have v := congrArg Fin.val h
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow hw.ne' (by decide : 1 < 2))] at v
    omega
  simp (config := {decide := true}) only [Range.selected,decision,Decision.role,Range.bank,tag] at sel
  split_ifs at sel <;> cases sel <;> simp_all [Role.destinations]

/-- The four transfer columns that concern a data destination. These are read from
the scheduler image by `DataWriter.range_fields`; the source columns locate
the source team and its prepared data. -/
structure DataColumns (rows : ℕ → Range w) (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → ℕ) (origin stride : ℕ) : Prop where
  /-- All entries of the data prefix have tag one. -/
  kind : ∀ i : Fin (d.directory pp lp).length, (rows i).kind = 1
  /-- Destination team is the owner of the actual cell. -/
  team : ∀ i : Fin (d.directory pp lp).length, (rows i).teamB.val = owner (d.directory pp lp)[i.val].cell
  /-- Length of the exact populated delivery piece. -/
  width : ∀ i : Fin (d.directory pp lp).length, (rows i).width.val = (d.directory pp lp)[i.val].width
  /-- Receiver location is its physical bank base plus the within-cell slot. -/
  destination : ∀ i : Fin (d.directory pp lp).length,
    (rows i).dstB.val = origin+(d.directory pp lp)[i.val].cell*stride+(d.directory pp lp)[i.val].slot

/-- In the completed data-plus-shared directory, each bit of a genuine populated
data demand is the last writer of its assigned cell input. Compaction retains the
candidate, the two slicing schemes distinguish logical lanes, and the supplied-word
allocation gives distinct absolute addresses even for two ranges on the same team. -/
theorem data_lastWrite_disjoint {rows : ℕ → Range w} {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) (fits : origin+cells*stride ≤ 2^w) {owner : ℕ → ℕ}
    (cols : DataColumns rows d pp lp owner origin stride) (count : ℕ) (enough : (d.directory pp lp).length ≤ count)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width)
    (shared : ∀ k, (d.directory pp lp).length ≤ k → k < count → ∀ m,
      (rows k).selected (rows i).teamB = some (some m) → ∀ reg ∈ m.destinations,
        (origin+cells*stride ≤ ((rows k).bank (rows i).teamB reg).val ∨
         ((rows k).bank (rows i).teamB reg).val + (rows k).width.val ≤ origin) ∧
        ((rows k).bank (rows i).teamB reg).val + (rows k).width.val ≤ 2^w) :
    LastWrite rows (rows i).teamB count i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  let team := (rows i).teamB
  let mode : Role := if (rows i).teamA = team then .dataHere else .receiveB
  let a := d.deliveredAt pp lp origin stride ⟨i,j⟩
  have addr (n : Fin (d.directory pp lp).length) (k : Fin (d.directory pp lp)[n.val].width) :
      d.deliveredAt pp lp origin stride ⟨n,k⟩ = (rows n).dstB.val+k.val :=
    congrArg (· + k.val) (cols.destination n).symm
  have input_lt (n : Fin (d.directory pp lp).length) (k : Fin (d.directory pp lp)[n.val].width) :
      (rows n).dstB.val+k.val < origin+cells*stride := addr n k ▸ place.deliveredAt_lt bound origin stride room ⟨n,k⟩
  have positive (n : Fin (d.directory pp lp).length) : 0 < (d.directory pp lp)[n.val].width := by
    have mem := List.getElem_mem n.isLt
    exact of_decide_eq_true (List.mem_filter.mp (show (d.directory pp lp)[n.val] ∈ d.directory pp lp from mem)).2
  have fit (n : Fin (d.directory pp lp).length) :
      (rows n).dstB.val+(rows n).width.val ≤ 2^w := by
    let k : Fin (d.directory pp lp)[n.val].width := ⟨_,Nat.sub_lt (positive n) (by decide : 0 < 1)⟩
    have h := (input_lt n k).trans_le fits
    dsimp [k] at h
    rw [cols.width]; omega
  have selected : (rows i).selected team = some (some mode) := (rows i).receivingData hw (cols.kind i)
  apply LastWrite.of_intervals (i.isLt.trans_le enough) (show j.val < (rows i).width.val by rw [cols.width]; exact j.isLt)
    selected 14 (by dsimp [mode]; split <;> decide) (addr i j)
  · intro e he; rw [data_dest hw (cols.kind i) selected he]; exact fit i
  · intro e he; exact Or.inl (congrArg (fun x => ((rows i).bank team x).val) (data_dest hw (cols.kind i) selected he))
  · intro n hin hn m hm reg hr
    by_cases raw : n < (d.directory pp lp).length
    · let p : Fin (d.directory pp lp).length := ⟨n,raw⟩
      have hreg : reg = 14 := data_dest hw (cols.kind p) hm hr
      subst reg
      refine ⟨fit p,?_⟩
      change a < (rows p).dstB.val ∨ (rows p).dstB.val+(rows p).width.val ≤ a
      by_contra! clash
      let k : Fin (d.directory pp lp)[p.val].width := ⟨a-(rows p).dstB.val,by rw [← cols.width p]; omega⟩
      have he : d.deliveredAt pp lp origin stride ⟨i,j⟩ = d.deliveredAt pp lp origin stride ⟨p,k⟩ := by
        rw [addr p k]; change a = (rows p).dstB.val+(a-(rows p).dstB.val); omega
      have same := congrArg (fun b : d.PopulatedBit pp lp => b.1.val) (place.deliveredAt_injective bound origin stride room he)
      exact (Nat.ne_of_lt hin) same
    · obtain ⟨start,cap⟩ := shared n (by omega) hn m hm reg hr
      refine ⟨cap,start.elim (fun lo => Or.inl ((place.deliveredAt_lt bound origin stride room ⟨i,j⟩).trans_le lo)) ?_⟩
      intro hi
      have lo : origin ≤ a := by
        change origin ≤ origin + _ + _ + _
        omega
      exact Or.inr (hi.trans lo)

/-- The data-first specialization places every later writable range above the data slabs. -/
theorem data_lastWrite {rows : ℕ → Range w} {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) (fits : origin+cells*stride ≤ 2^w) {owner : ℕ → ℕ}
    (cols : DataColumns rows d pp lp owner origin stride) (count : ℕ) (enough : (d.directory pp lp).length ≤ count)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width)
    (shared : ∀ k, (d.directory pp lp).length ≤ k → k < count → ∀ m,
      (rows k).selected (rows i).teamB = some (some m) → ∀ reg ∈ m.destinations,
        origin+cells*stride ≤ ((rows k).bank (rows i).teamB reg).val ∧
        ((rows k).bank (rows i).teamB reg).val + (rows k).width.val ≤ 2^w) :
    LastWrite rows (rows i).teamB count i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  apply data_lastWrite_disjoint place bound origin stride room hw fits cols count enough i j
  intro k hk hc m hm r hr
  obtain ⟨lo,fit⟩ := shared k hk hc m hm r hr
  exact ⟨Or.inl lo,fit⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionDataColumns.lean
section

/-! # Correspondence of the two native seven-column encodings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word word_val)
open Packing.Directory.ISA (encodeRows encodeRows_length)

variable {w : ℕ}

private theorem row_words (r : Row) : r.words.length = 7 := rfl

private theorem encodeRows_at (rows : List Row) (i : Fin rows.length) (j : Fin 7) :
    (encodeRows w rows)[i.val*7+j.val]? = some (word w ((rows[i.val]).words[j.val]'j.isLt)) := by
  induction rows with
  | nil => exact i.elim0
  | cons r rows ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,encodeRows,List.flatMap_cons,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by simpa only [List.length_map,row_words] using j.isLt),
        List.getElem?_eq_getElem (by simpa only [List.length_map,row_words] using j.isLt),
        List.getElem_map]
    · change (r.words.map (word w) ++ encodeRows w rows)[(k.val+1)*7+j.val]? = some _
      have atEnd : (r.words.map (word w)).length ≤ (k.val+1)*7+j.val := by rw [List.length_map,row_words]; omega
      rw [List.getElem?_append_right atEnd,List.length_map,row_words,
        show (k.val+1)*7+j.val-7 = k.val*7+j.val by omega]
      exact ih k

/-- A read from the true input published by the placement generator recovers the
seven original natural fields, at their true compacted row number. -/
theorem DataWriter.demandAt_published (m : Memory w) (frame base : ℕ) (rows : List Row)
    (before : frame+9 < base) (i : Fin rows.length)
    (fitted : ∀ x ∈ rows[i.val].words, x < 2^w) :
    demandAt (readings (Packing.Directory.ISA.publish m frame base rows)) (base+i.val*7) = rows[i.val] := by
  obtain ⟨_,read⟩ := Packing.Directory.ISA.publish_read m frame base rows before
  have atWord (j : Fin 7) : readings (Packing.Directory.ISA.publish m frame base rows)
      (base+i.val*7+j.val) = (rows[i.val]).words[j.val]'j.isLt := by
    have room : i.val*7+j.val < (encodeRows w rows).length := by rw [encodeRows_length]; have := i.isLt; have := j.isLt; omega
    have eq := encodeRows_at (w := w) rows i j
    rw [List.getElem?_eq_getElem room] at eq
    have h := read ⟨i.val*7+j.val,room⟩
    change (Packing.Directory.ISA.publish m frame base rows (base+i.val*7+j.val)).val = _
    rw [Nat.add_assoc, h]
    change ((encodeRows w rows)[i.val*7+j.val]'room).val = _
    exact (congrArg Fin.val (Option.some.inj eq)).trans (word_val _ _ (fitted _ (List.getElem_mem j.isLt)))
  exact congrArg₇_row (atWord 0) (atWord 1) (atWord 2) (atWord 3) (atWord 4) (atWord 5) (atWord 6)
where
  congrArg₇_row {a b c d e f g a' b' c' d' e' f' g' : ℕ}
      (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f') (hg : g = g') :
      Row.mk a b c d e f g = Row.mk a' b' c' d' e' f' g' := by subst_vars; rfl

/-- Native scheduled rows have the destination columns used by `data_lastWrite`
whenever the public owner table encodes the fixed-stride bank allocation and the
shared-row appender retains the data prefix written by the native compiler. -/
theorem DataColumns.of_image {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (emit : DataWriter.Layout) (m : Memory w) (count : (d.directory pp lp).length ≤ l.count)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧
      readings m (emit.owners+cell*2+1) = origin+cell*stride)
    (recorded : ∀ i : Fin (d.directory pp lp).length, ∀ j : Fin 7,
      before (l.records+i.val*7+j.val) =
        (DataWriter.record emit (readings m) (d.directory pp lp)[i.val])[j.val]'j.isLt) :
    DataColumns (tableRange l after) d pp lp owner origin stride := by
  have fields (i : Fin (d.directory pp lp).length) :=
    DataWriter.range_fields image al (i.isLt.trans_le count) emit m (d.directory pp lp)[i.val] (recorded i)
  refine ⟨fun i => ?_,fun i => (fields i).2.2.1.trans (owners i).1,
    fun i => (fields i).2.2.2.1,fun i => ?_⟩
  · apply Fin.ext
    have bound := (tableRange l after i).kind.isLt
    rw [(fields i).1] at bound ⊢
    rw [Fin.val_one',Nat.mod_eq_of_lt bound]
  · rw [(fields i).2.2.2.2.2.2,(owners i).2]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionDataMaterialized.lean
section

/-! # The original data prefix in the combined native transfer table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

/-- The shared writer appends after every lowered delivery and updates only the
separate count word. Thus every scalar, including the absolute receiver address
and substituted source, survives with its initial data-row meaning. -/
theorem DataWriter.retained_record {g : Cube.SharedRows.Layout} {before : ℕ → ℕ}
    (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output) (count : g.dataCount = emit.count)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    {i : ℕ} (hi : i < emit.count) {r : Row}
    (raw : demandAt (readings m) (emit.input+i*7) = r)
    (fitted : ∀ x ∈ record emit (readings m) r, x < 2^w) (j : Fin 7) :
    before (emit.output+i*7+j.val) = (record emit (readings m) r)[j.val]'j.isLt := by
  rw [shared.outside]
  · have val := (publish_read emit pub m sep).2 i hi j
    change (publish emit pub m (emit.output+i*7+j.val)).val = _
    rw [val]
    unfold encoded
    simp only [List.getElem_map,raw]
    apply word_val
    exact fitted _ (List.getElem_mem j.isLt)
  · rw [frame]; have := j.isLt; rcases sep with lo | hi'; all_goals omega
  · left; unfold Cube.SharedRows.Layout.address; rw [output,count]; have := j.isLt; omega

/-- Feed the actual two consecutive writer outputs into the scheduler. A true cell-owner
table and the compacted placement records yield the exact columns used in the final
last-write proof. -/
theorem DataColumns.of_writers {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w) (g : Cube.SharedRows.Layout)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output)
    (sched : l.records = emit.output) (count : g.dataCount = emit.count)
    (data : (d.directory pp lp).length = emit.count) (full : emit.count ≤ l.count)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin (d.directory pp lp).length,
      DataWriter.demandAt (readings m) (emit.input+i.val*7) = (d.directory pp lp)[i.val])
    (fitted : ∀ i : Fin (d.directory pp lp).length,
      ∀ x ∈ DataWriter.record emit (readings m) (d.directory pp lp)[i.val], x < 2^w)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧
      readings m (emit.owners+cell*2+1) = origin+cell*stride) :
    DataColumns (tableRange l after) d pp lp owner origin stride := by
  apply DataColumns.of_image image al d pp lp owner origin stride emit m (data.trans_le full) owners
  intro i j; rw [sched]
  exact DataWriter.retained_record emit pub m shared frame output count sep (data ▸ i.isLt) (raw i) (fitted i) j

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPlacedData.lean
section

/-! # Last writers across the combined data and shared symbol-pair layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function
open private index_covered destination_key ordered_span from OAI.Computability.BorderVNP.CubeHostScatterCoupling

/-- Every selected shared destination lies in the fitted symbol-pair arena. This is
derived from the two real ordered endpoints of every emitted strict symbol pair. -/
theorem shared_destination_span {w : ℕ} {g : Cube.SharedRows.Layout} {rows : ℕ → Range w}
    (shared : g.LastWriteFields rows)
    (k : ℕ) (after : g.dataCount ≤ k) (doneAt : k < g.dataCount+g.groups.choose 2)
    (team : Word w) (mode : Role) (reg : Reg) (dest : reg ∈ mode.destinations) :
    g.banks ≤ ((rows k).bank team reg).val ∧
      ((rows k).bank team reg).val+(rows k).width.val ≤ g.banks+g.stride*g.groups^2 := by
  obtain ⟨t,ht,s,hs,rfl⟩ := index_covered g after doneAt
  obtain ⟨v,hv,base,_⟩ := destination_key shared team hs ht dest
  rw [base]
  have hi := ordered_span (l := g) hv
  have wid := shared.width t ht s hs
  omega

/-- Each fitted pair bank supplies a fitted word interval for an actual shared role. -/
theorem shared_destination_bounds {w : ℕ} {g : Cube.SharedRows.Layout} {rows : ℕ → Range w}
    (shared : g.LastWriteFields rows) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (k : ℕ) (after : g.dataCount ≤ k) (doneAt : k < g.dataCount+g.groups.choose 2)
    (team : Word w) (mode : Role) (reg : Reg) (dest : reg ∈ mode.destinations) :
    g.banks ≤ ((rows k).bank team reg).val ∧
      ((rows k).bank team reg).val+(rows k).width.val ≤ 2^w := by
  obtain ⟨lo,hi⟩ := shared_destination_span shared k after doneAt team mode reg dest
  exact ⟨lo,hi.trans room⟩

/-- With the packed-cell and pair arenas disjoint, every actual populated data bit is
the final physical store at its assigned consumer slot. Both writer images may be
obtained from the native programs via `DataColumns.of_writers` and
`Cube.SharedRows.Layout.LastWriteFields.of_scheduled`. -/
theorem placed_data_lastWrite_disjoint {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (disjoint : origin+cells*stride ≤ g.banks ∨ g.banks+g.stride*g.groups^2 ≤ origin)
    (dataRoom : origin+cells*stride ≤ 2^w) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width) :
    LastWrite rows (rows i).teamB (g.dataCount+g.groups.choose 2) i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  apply data_lastWrite_disjoint placement bound origin stride room hw dataRoom cols _ (by omega)
  intro k hk hke mode _ reg hreg
  obtain ⟨lo,hi⟩ := shared_destination_span shared k (by rwa [← count]) hke (rows i).teamB mode reg hreg
  exact ⟨disjoint.elim (fun h => Or.inl (h.trans lo)) (fun h => Or.inr (hi.trans h)),hi.trans capacity⟩

/-- Data-first specialization of the two-order last-writer result. -/
theorem placed_data_lastWrite {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (disjoint : origin+cells*stride ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width) :
    LastWrite rows (rows i).teamB (g.dataCount+g.groups.choose 2) i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) :=
  placed_data_lastWrite_disjoint placement bound origin stride room hw cols shared count (Or.inl disjoint)
    (by omega) capacity i j

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPlacedProtection.lean
section

/-! # Preservation of the source arrays below the cell and pair banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function


/-- Every reached store of a populated data row lies inside its cell allocation. -/
theorem data_destination_bounds {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    (i : Fin (d.directory pp lp).length) (team : Word w) (mode : Role)
    (sel : (rows i).selected team = some (some mode)) (reg : Reg) (dest : reg ∈ mode.destinations) :
    origin ≤ ((rows i).bank team reg).val ∧
      ((rows i).bank team reg).val+(rows i).width.val ≤ origin+cells*stride := by
  obtain rfl := data_dest hw (cols.kind i) sel dest
  let r := (d.directory pp lp)[i.val]
  have positive : 0 < r.width := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt :
    r ∈ d.directory pp lp)).2
  let j : Fin r.width := ⟨r.width-1,by omega⟩
  have upper := placement.deliveredAt_lt bound origin stride room ⟨i,j⟩
  change origin+r.cell*stride+r.slot+j.val < origin+cells*stride at upper
  change origin ≤ (rows i).dstB.val ∧ (rows i).dstB.val+(rows i).width.val ≤ _
  rw [cols.destination,cols.width]
  change origin ≤ origin+r.cell*stride+r.slot ∧ origin+r.cell*stride+r.slot+r.width ≤ _
  dsimp only [j] at upper
  omega

/-- All native data and symbol-pair writes protect every processor or prepared pin
address below the first cell bank. The statement holds for any selected role on any
team, even when a later shared row is local to both endpoints. -/
theorem placed_protects_below_banks {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (dataRoom : origin+cells*stride ≤ 2^w) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w)
    {k : ℕ} (reached : k < g.dataCount+g.groups.choose 2) (team : Word w)
    {a : ℕ} (low : a < min origin g.banks) : (rows k).protectsCell team a := by
  intro mode sel reg dest
  by_cases hd : k < (d.directory pp lp).length
  · obtain ⟨lo,hi⟩ := data_destination_bounds placement bound origin stride room hw cols ⟨k,hd⟩ team mode sel reg dest
    exact ⟨hi.trans (by omega),Or.inl ((lt_min_iff.mp low).1.trans_le lo)⟩
  · obtain ⟨lo,hi⟩ := shared_destination_bounds shared capacity k (by omega) reached team mode reg dest
    exact ⟨hi,Or.inl ((lt_min_iff.mp low).2.trans_le lo)⟩

/-- Data-first specialization of the protected prefix. -/
theorem placed_protects_below {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (disjoint : origin+cells*stride ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w)
    {k : ℕ} (reached : k < g.dataCount+g.groups.choose 2) (team : Word w)
    {a : ℕ} (low : a < origin) : (rows k).protectsCell team a :=
  placed_protects_below_banks placement bound origin stride room hw cols shared count (by omega) capacity
    reached team (lt_min_iff.mpr ⟨low,by omega⟩)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPlacedImage.lean
section

/-! # Actual destination and source columns at one team's return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Exclusive upper bound on the initialized processor tapes, substituted input
words and the live scheduling arrays needed during every data transfer. -/
def TableLayout.readExtent (tab : TableLayout) (pins : Pins.Layout) : ℕ :=
  max (tab.ordinals+tab.count) (max (pins.processors*pins.stride) (pins.ibase+pins.count))

/-- The three read regions fit below their common exclusive end. -/
theorem TableLayout.readExtent_bounds (tab : TableLayout) (p : Pins.Layout) :
    tab.ordinals+tab.count ≤ tab.readExtent p ∧ p.processors*p.stride ≤ tab.readExtent p ∧
    p.ibase+p.count ≤ tab.readExtent p := by unfold readExtent; omega

end RoutingISA

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function

variable {w : ℕ}

/-- Source team and physical source origin in each scheduled seven-column record. -/
structure SourceColumns (rows : ℕ → Range w) (d : Layout) (pp lp : ℕ → ℕ × ℕ) (pins : Pins.Layout) : Prop where
  /-- The source team is read from the packed demand. -/
  team : ∀ i : Fin (d.directory pp lp).length, (rows i).teamA.val = (d.directory pp lp)[i.val].team
  /-- Literal or substituted data at the actual processor-relative address. -/
  source : ∀ i : Fin (d.directory pp lp).length, (rows i).source.val = (d.directory pp lp)[i.val].sourceBase pins

/-- Source columns from the scheduled image of the true seven-word data compiler. -/
theorem SourceColumns.of_writers {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w)
    (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w) (g : Cube.SharedRows.Layout)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output)
    (sched : l.records = emit.output) (count : g.dataCount = emit.count)
    (data : (d.directory pp lp).length = emit.count) (full : emit.count ≤ l.count)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin (d.directory pp lp).length,
      DataWriter.demandAt (readings m) (emit.input+i.val*7) = (d.directory pp lp)[i.val])
    (fitted : ∀ i : Fin (d.directory pp lp).length,
      ∀ x ∈ DataWriter.record emit (readings m) (d.directory pp lp)[i.val], x < 2^w) :
    SourceColumns (tableRange l after) d pp lp emit.pins := by
  have fields (i : Fin (d.directory pp lp).length) := DataWriter.range_fields image al
    (i.isLt.trans_le (data.trans_le full)) emit m (d.directory pp lp)[i.val] (fun j => by
      rw [sched]; exact DataWriter.retained_record emit pub m shared frame output count sep (data ▸ i.isLt) (raw i) (fitted i) j)
  exact ⟨fun i => (fields i).2.1,fun i => (fields i).2.2.2.2.1⟩

/-- Field and writer facts at a real return of the complete data-plus-shared table. -/
structure PlacedImage (h : TeamHistory w) (d : Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ)
    (origin stride : ℕ) (pins : Pins.Layout) (cutoff : ℕ := origin) : Prop where
  /-- Actual consumer and tag columns. -/
  columns : DataColumns h.rows d pp lp owner origin stride
  /-- Actual sending team and source address. -/
  sources : SourceColumns h.rows d pp lp pins
  /-- The data prefix lies within the native loop count. -/
  count : (d.directory pp lp).length ≤ h.count
  /-- The start of the destination arena is a fitted address boundary. -/
  fits : cutoff ≤ 2^w
  /-- The consumer's absolute slot has its last writer at this data row. -/
  write : ∀ (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width),
    LastWrite h.rows (h.rows i).teamB h.count i.val
      (if (h.rows i).teamA = (h.rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩)
  /-- All processor and substituted inputs below the receiver arena survive. -/
  low : ∀ k < h.count, ∀ a < cutoff, (h.rows k).protectsCell h.team a

/-- The verified cell placement and actual native pair-row fields provide the
writer and preservation facts simultaneously for all consumers. -/
theorem PlacedImage.of_disjoint_layout {cutoff : ℕ} {h : TeamHistory w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns h.rows d pp lp owner origin stride)
    {pins : Pins.Layout} (sources : SourceColumns h.rows d pp lp pins)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields h.rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (returned : h.count = g.dataCount+g.groups.choose 2)
    (disjoint : origin+cells*stride ≤ g.banks ∨ g.banks+g.stride*g.groups^2 ≤ origin)
    (dataRoom : origin+cells*stride ≤ 2^w) (cut : cutoff ≤ min origin g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    PlacedImage h d pp lp owner origin stride pins cutoff := by
  refine ⟨cols,sources,by omega,by have := cut.trans (min_le_left ..); omega,?_,?_⟩
  · intro i j
    rw [returned]
    exact placed_data_lastWrite_disjoint placement bound origin stride room hw cols shared count disjoint dataRoom capacity i j
  · intro k hk a ha
    exact placed_protects_below_banks placement bound origin stride room hw cols shared count dataRoom capacity
      (returned ▸ hk) h.team (ha.trans_le cut)

/-- Data-first specialization with protection up to the first receiving cell. -/
theorem PlacedImage.of_layout {h : TeamHistory w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns h.rows d pp lp owner origin stride)
    {pins : Pins.Layout} (sources : SourceColumns h.rows d pp lp pins)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields h.rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (returned : h.count = g.dataCount+g.groups.choose 2)
    (disjoint : origin+cells*stride ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    PlacedImage h d pp lp owner origin stride pins :=
  of_disjoint_layout placement bound origin stride room hw cols sources shared count returned (Or.inl disjoint)
    (by omega) (le_min le_rfl (by omega)) capacity

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionPlacedBanks.lean
section

/-! # Reconstructing physical endpoint banks inside returning directory scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory

variable {w : ℕ} {h : TeamHistory w} {d : Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ}
variable {origin stride cutoff : ℕ} {pins : Pins.Layout}

/-- Read the unchanged lower memory at the actual prefix of this native return. -/
theorem PlacedImage.before_low (f : PlacedImage h d pp lp owner origin stride pins cutoff)
    {i : ℕ} (hi : i ≤ h.count) {a : ℕ} (ha : a < cutoff) :
    h.before i a = h.initial a :=
  tableMemory_protected h.rows h.team h.pub h.initial h.bits i a fun k hk => f.low k (hk.trans_le hi) a ha

/-- Earlier offsets of the selected current range also retain every lower address. -/
theorem PlacedImage.bit_low (f : PlacedImage h d pp lp owner origin stride pins cutoff)
    {i : ℕ} (hi : i < h.count) {mode : Role} (sel : (h.rows i).selected h.team = some (some mode))
    {j : ℕ} (hj : j ≤ (h.rows i).width.val) {a : ℕ} (ha : a < cutoff) :
    bitMemory h.rows h.team h.pub h.initial h.bits i mode j a = h.initial a := by
  unfold bitMemory
  rw [rangeMemory_eq_of_outside]
  · exact f.before_low hi.le ha
  · intro r hr
    have hb := (f.low i hi a ha mode sel r hr).1
    omega
  · intro r hr
    have hb := (f.low i hi a ha mode sel r hr).2
    omega

end RoutingISA.Transmission

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission

variable {R r t d link inner n w header : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {width : Fin (R+1) → Fin (R+1) → ℕ}
variable {u : Fin (R+1)}

/-- A real initialized processor tape and scheduled routing table remain valid after
a memory change confined to the banks above their fitted address intervals. -/
def TransferBank.atLowMemory (a : TransferBank G pin ext width w header u) (m : Memory w)
    (origin : ℕ) (low : ∀ i < origin, m i = a.mem i)
    (input : (G.processorFields u pin ext a.ibase a.hbase a.starbase).header.length ≤ origin)
    (table : scheduleCeiling (readings a.pub) (readings a.mem) (R+1) ≤ origin) :
    TransferBank G pin ext width w header u :=
  { a with
    mem := m
    physical := fun i hi => (low i (hi.trans_le input)).trans (a.physical i hi)
    schedule := a.schedule.of_keeps fun i hi => congrArg Fin.val (low i ((scheduleRead_lt_ceiling hi).trans_le table)) }

/-- The public arguments and memory of a physical bank at the start of a returning
history, together with the two scalar address bounds needed to move it to any bit. -/
structure HistoryBank (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (width : Fin (R+1) → Fin (R+1) → ℕ)
    (header : ℕ) (u : Fin (R+1)) (h : TeamHistory w) (origin : ℕ) where
  /-- The true input and scheduling snapshot at transmission entry. -/
  initial : TransferBank G pin ext width w header u
  /-- Native public argument values match the recorded return. -/
  args : initial.pub = h.pub
  /-- The bank refers to the actual starting RAM. -/
  memory : initial.mem = h.initial
  /-- The complete processor tape precedes the writable receiver arena. -/
  input : (G.processorFields u pin ext initial.ibase initial.hbase initial.starbase).header.length ≤ origin
  /-- Routing-table and frame cells all precede the receiver arena. -/
  table : scheduleCeiling (readings initial.pub) (readings initial.mem) (R+1) ≤ origin

variable {H : TeamHistory w} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → ℕ} {origin stride cutoff : ℕ} {pins : Pins.Layout}

/-- The executing team number agrees with its initialized routing frame. -/
theorem HistoryBank.team (a : HistoryBank G pin ext width header u H origin) : H.team.val = u.val := by
  have frame := a.initial.schedule.frame.1
  rw [a.args,a.memory] at frame
  simpa [TeamHistory.team,directoryFrame,frameField,Wiring.transferFrame,readings] using frame

/-- Reconstruct a valid physical bank at the sending team's actual prefix memory. -/
def HistoryBank.before (a : HistoryBank G pin ext width header u H cutoff)
    (f : PlacedImage H D pp lp owner origin stride pins cutoff) {i : ℕ} (hi : i ≤ H.count) :
    TransferBank G pin ext width w header u :=
  a.initial.atLowMemory (H.before i) cutoff (fun _ ha => (f.before_low hi ha).trans (congrFun a.memory.symm _))
    a.input a.table

/-- Reconstruct the receiving team's actual bank after the first offsets of its row.
The physical processor input and scheduled peer offsets survive at this instant. -/
def HistoryBank.bit (a : HistoryBank G pin ext width header u H cutoff)
    (f : PlacedImage H D pp lp owner origin stride pins cutoff) {i : ℕ} (hi : i < H.count)
    {mode : Role} (sel : (H.rows i).selected H.team = some (some mode)) {j : ℕ} (hj : j ≤ (H.rows i).width.val) :
    TransferBank G pin ext width w header u :=
  a.initial.atLowMemory (bitMemory H.rows H.team H.pub H.initial H.bits i mode j) cutoff
    (fun _ ha => (f.bit_low hi sel hj ha).trans (congrFun a.memory.symm _)) a.input a.table

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeRoute.lean
section

/-! # All four native routing stages, including every locally guessed slot

The finite word program constructs its own scheduling tables, checks actual relay and
padding bits, then transmits the ranges. The complete path family retains the local
choice string, exact destination writes and its charged cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Transmission Finset
open scoped BigOperators Classical

variable {w : ℕ}

/-- The deterministic table construction and both incident physical tests. -/
def routeBeforeTransmit : Code := .seq scheduleTable (.seq checkPadding checkRelays)

private theorem route_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac route s m es t mt ↔ Runs pub mac (.seq routeBeforeTransmit transmitRanges) s m es t mt :=
  Runs.block_append_iff (a := [scheduleTable,checkPadding,checkRelays]) (b := [transmitRanges])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

private noncomputable def joinRoute {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m pre t mt}
    (setup : Runs pub mac routeBeforeTransmit s m pre t mt) :
    TableReturn pub mac t mt ≃ Returns route pub mac s m := by
  let f (p : TableReturn pub mac t mt) : Returns route pub mac s m :=
    ⟨(pre++p.val.1,p.val.2),route_iff.mpr (setup.seq p.property)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b eq
    have same : (pre++a.val.1,a.val.2) = (pre++b.val.1,b.val.2) := congrArg Subtype.val eq
    obtain ⟨head,tail⟩ := Prod.mk.inj same
    exact Subtype.ext (Prod.ext (List.append_cancel_left head) tail)
  · rintro ⟨⟨es,z,mz⟩,r⟩
    obtain ⟨u,mu,hs,fs,rfl,first,rest⟩ := Runs.seq_iff.mp (route_iff.mp r)
    obtain ⟨rfl,rfl,rfl⟩ := setup.unique_of_deterministic (by decide) first
    exact ⟨⟨(fs,z,mz),rest⟩,rfl⟩

/-- Resource conditions on the actual decoded rows after scheduling. All destinations
are allocated beyond the scheduling arrays, and each sent range fits its source. -/
structure RouteRanges (l : TableLayout) (pub : Arg → Word w) (m : Memory w) : Prop where
  /-- The actually selected role writes only to a fitted destination beyond the ordinal array. -/
  destinations : ∀ i < l.count, let r := tableRange l m i
    let self := directoryFrame pub m 0
    ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w
  /-- Source ranges fit their native word addresses. -/
  sources : ∀ i < l.count, let r := tableRange l m i
    r.selected (directoryFrame pub m 0) = some (some .sendData) → r.source.val+r.width.val ≤ 2^w

/-- The two actual checks on the resulting public routing image. -/
def routingChecks (l : TableLayout) (row : ℕ → TableRow) (f : BroadcastFrame) (pub : Arg → Word w)
    (fit : f.Fits w (pub 0).val) (teams : f.teams = l.teams) (m : Memory w) : Prop :=
  (∀ v : Fin f.teams, v.val ≠ f.team →
    f.ZeroFrom (readings m) (f.usedPrefix fit (tableWidth l row teams) v) v) ∧
    RelayChecks l.teams (fun x y => l.partnerLength row x f.team y) (readings pub) (readings m) f.team

/-- Complete route cost outside the transmission scan. The latter charges only incident
bits in addition to the row loop. -/
def routeSetupBudget (l : TableLayout) (row : ℕ → TableRow) (f : BroadcastFrame) : ℕ :=
  256*((l.teams+1)^3+l.count+1) +
    (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots +
      relayCheckCost l.teams (fun x y => l.partnerLength row x f.team y))

/-- End-to-end native routing on the true pre-scheduler memory. The word-level image is
computed by the real scheduler. Failure of either physical validation leaves no returns.
On a valid image there is one real complete return per passing sender/slot word, with
its exact decoded memory and its positive chronological contribution. -/
theorem route_image_returns (l : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (ordered : l.Ordered) (rowsFit : l.RowsFit w row)
    (hf : (pub 0).val = l.frame) (loaded : l.frameFields (readings m)) (initial : l.recordsMatch row (readings m))
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    ∃ es t mt, Runs pub mac scheduleTable s m es t mt ∧ l.Image row (readings m) (readings mt) ∧
      (¬ routingChecks l row f pub fit teams mt → IsEmpty (Returns route pub mac s m)) ∧
      (routingChecks l row f pub fit teams mt → RouteRanges l pub mt →
        let rows := tableRange l mt
        let team := directoryFrame pub mt 0
        ∃ E : SenderWords rows pub mt ≃ Returns route pub mac s m, ∀ b,
          (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
          (E b).val.2.2 = tableMemory rows team pub mt (decodeChoices rows team (List.ofFn b.val)) l.count ∧
          traceCost (E b).val.1 ≤ routeSetupBudget l row f + 256*(1+l.count+∑ i ∈ range l.count, (rows i).incident team) ∧
          ∀ e ∈ (E b).val.1, e.sign = .plus) := by
  obtain ⟨es,t,mt,pre,ct,_,image⟩ := scheduleTable_image pub mac s m l row al rowsFit hf loaded initial
  change l.Image row (readings m) (readings mt) at image
  have check := route_checks pub mac t mt image al ordered rowsFit hf loaded f im fit teams capacity
  refine ⟨es,t,mt,pre,image,?_,?_⟩
  · intro bad
    constructor
    rintro ⟨⟨gs,q,mq⟩,r⟩
    obtain ⟨_,_,_,_,_,setup,_⟩ := Runs.seq_iff.mp (route_iff.mp r)
    obtain ⟨_,_,_,_,_,sched,checks⟩ := Runs.seq_iff.mp setup
    obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic (by decide) sched
    exact bad (check.sound checks).2
  · intro passed ranges rows team
    obtain ⟨gs,q,checked,cost⟩ := check.complete passed
    have done : Runs pub mac routeBeforeTransmit s m (es++gs) q mt := pre.seq checked
    obtain ⟨E,effects⟩ := image_sender_equiv image al rowsFit initial pub mac q hf loaded f
      (image.broadcast_of_ordered ordered hf im) fit teams capacity
      (fun i hi => Range.directorySeparated_of_ordered ordered _ _ (ranges.destinations i hi))
      (fun i hi => teams ▸ Range.scheduleSeparated_of_ordered image ordered pub hf loaded _ _ (ranges.destinations i hi))
      ranges.sources
    refine ⟨E.trans (joinRoute done),?_⟩
    intro b
    obtain ⟨hb,hm,hc,hp⟩ := effects b
    have eq : ((E.trans (joinRoute done)) b).val = ((es++gs)++(E b).val.1,(E b).val.2) := rfl
    have no : (es++gs).flatMap TeamRAM.Event.choices = [] := Pins.noChoices done (by decide)
    have pos := done.positive (by decide)
    rw [eq]
    refine ⟨?_,hm,?_,fun e he => (List.mem_append.mp he).elim (pos e) (hp e)⟩
    · change ((es++gs)++(E b).val.1).flatMap TeamRAM.Event.choices = _
      rw [List.flatMap_append,no,List.nil_append,hb]
    change traceCost ((es++gs)++(E b).val.1) ≤ _
    rw [Transmission.cost_append,Transmission.cost_append]
    exact Nat.add_le_add (Nat.add_le_add ct cost) hc

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalBranches.lean
section

/-! # The two branches of the finite-field team count

A unit path passes on precisely the all-zero exterior assignment. Every fully
assigned expansion term has its own unique exterior assignment, proved by the
native routing checks. This counts terms independently even if different terms
have the same field weight, and permits rejecting zero-weight assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open TeamContraction Routing
open scoped BigOperators Classical

variable {F ι : Type*} [Field F] {R r t d link inner n w : ℕ} {Edge : Type}
  {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}

/-- The branch value of one completely assigned term. The separate unit choice
contributes the multiplicative unit of the actual finite output field. -/
def branchWeight (value : ι → F) : Option ι → F := Option.elim' 1 value

/-- All physical guards for one branch. The finite obstruction fixes its pin
throughout, so the unit path only checks the zero exterior words. -/
def branchPasses (layout : ι → WireLayout (R+1) r link)
    (S : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (b : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (ext : Exterior R r link → Bool) :
    Option ι → Prop :=
  Option.elim' (∀ team, LocalUnit team pin pin ext)
    (fun i => (S i ext).Passes (b i) (header i) (high i) (payload i))

/-- The native routing guards contribute one unit branch and one copy of every
weighted expansion term in the finite field. -/
theorem sum_branches [Fintype ι] (hw : 0 < w) (layout : ι → WireLayout (R+1) r link)
    (S : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (b : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → F) :
    (∑ ext : Exterior R r link → Bool, ∑ tag : Option ι,
      if branchPasses layout S b header high payload ext tag then branchWeight value tag else 0) = 1 + ∑ i, value i := by
  let zero : Exterior R r link → Bool := fun _ => false
  have unit (ext : Exterior R r link → Bool) :
      (if branchPasses layout S b header high payload ext none then branchWeight value none else 0) =
      if ext = zero then 1 else 0 := by
    have he : branchPasses layout S b header high payload ext none ↔ ext = zero := by
      change (∀ team, LocalUnit team pin pin ext) ↔ _
      rw [forall_localUnit]
      simp [zero]
    by_cases hz : ext = zero
    · rw [ite_eq_left (he.mpr hz),ite_eq_left hz]
      rfl
    · rw [ite_eq_right (fun h => hz (he.mp h)),ite_eq_right hz]
  have term (ext : Exterior R r link → Bool) (i : ι) :
      (if branchPasses layout S b header high payload ext (some i) then branchWeight value (some i) else 0) =
      if (S i ext).Passes (b i) (header i) (high i) (payload i) then value i else 0 := rfl
  simp only [Fintype.sum_option,unit,term,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Fintype.sum_ite_eq' zero (fun _ => (1 : F)))
    (sum_expansion_snapshots hw layout S b header high payload value)

/-- A weight-preserving bijection on the nonzero trace and accepted branch tuples
identifies their sums. Arbitrarily many rejecting or zero-weight paths are allowed. -/
theorem sum_of_branch_decode {P T : Type*} [Fintype P] [Fintype T]
    (output : P → F) (pass : T → Prop) (value : T → F)
    (decode : {p : P // output p ≠ 0} ≃ {tag : T // pass tag ∧ value tag ≠ 0})
    (exactValue : ∀ p, output p.val = value (decode p).val) :
    ∑ p, output p = ∑ tag, if pass tag then value tag else 0 := by
  have nonzero : ∑ p, output p = ∑ p : {p : P // output p ≠ 0}, output p.val := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun p => output p ≠ 0) output
    have hz (p : {p : P // ¬ output p ≠ 0}) : output p.val = 0 := not_not.mp p.property
    simpa only [hz, Finset.sum_const_zero, add_zero] using h.symm
  let read (tag : T) := if pass tag then value tag else 0
  have reduce : ∑ tag : T, read tag = ∑ tag : {tag : T // pass tag ∧ value tag ≠ 0}, value tag.val := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun tag => pass tag ∧ value tag ≠ 0) read
    have yes (tag : {t : T // pass t ∧ value t ≠ 0}) : read tag.val = value tag.val :=
      ite_eq_left tag.property.1
    have no (tag : {t : T // ¬ (pass t ∧ value t ≠ 0)}) : read tag.val = 0 := by
      by_cases hpass : pass tag.val
      · exact (ite_eq_left hpass).trans (not_not.mp (fun hn => tag.property ⟨hpass,hn⟩))
      · exact ite_eq_right hpass
    simpa only [yes,no,Finset.sum_const_zero,add_zero] using h.symm
  exact nonzero.trans ((Fintype.sum_equiv decode _ _ exactValue).trans reduce.symm)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalNativeBranches.lean
section

/-! # Counting the complete tuple of native team traces

Each team contributes one accepting RAM trace on its true mutable memory.
The decoder acts on individual tuples of such traces. It preserves the actual
products of field outputs and counts the unit separately from the weighted
expansion terms, without comparing aggregate values as an input hypothesis.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP TeamContraction Routing FieldTeam Diagonal
open scoped BigOperators Classical

variable {F : Type*} [Field F] {R r w : ℕ} {S : Type*}

/-- One accepted chronological native RAM path per physical team. -/
abbrev NativeTuple (M : Fin (R+1) → MachineInput w S) (b : ∀ u, Bounds r (M u).inputSize) :=
  ∀ u, NativePath (M u) (b u).ticks (b u).burst (b u).privateClock

/-- Multiply the field outputs of the actual team traces. A team's output may
depend on its entire chronological run, including the private routine selected at each step. -/
noncomputable def tuplePathWeight {M : Fin (R+1) → MachineInput w S} {b : ∀ u, Bounds r (M u).inputSize}
    (weight : ∀ u, NativePath (M u) (b u).ticks (b u).burst (b u).privateClock → F)
    (p : NativeTuple M b) : F := ∏ u : Fin (R+1), weight u (p u)

/-- Specialization to field outputs obtained by multiplying weights attached to
individual events. -/
noncomputable def tupleWeight {M : Fin (R+1) → MachineInput w S} {b : ∀ u, Bounds r (M u).inputSize}
    (weight : Fin (R+1) → TeamRAM.Event w → F) (p : NativeTuple M b) : F :=
  tuplePathWeight (M := M) (b := b) (fun u trace => (trace.val.map (weight u)).prod) p

/-- The finite native trace enumeration used in the individual team sum. -/
noncomputable scoped instance nativeTraceFintype (M : MachineInput w S) (ticks burst privateClock : ℕ) :
    Fintype (NativePath M ticks burst privateClock) := Fintype.ofFinite _

/-- The independently summed native teams enumerate one tuple of accepting runs. -/
theorem prod_nativeValue (M : Fin (R+1) → MachineInput w S) (b : ∀ u, Bounds r (M u).inputSize)
    (weight : Fin (R+1) → TeamRAM.Event w → F) :
    (∏ u, FieldTeam.nativeValue (M u) (b u) (weight u)) = ∑ p, tupleWeight (M := M) (b := b) weight p := by
  exact Fintype.prod_sum (fun u (p : NativePath (M u) (b u).ticks (b u).burst (b u).privateClock) =>
    (p.val.map (weight u)).prod)

variable [Fintype F] {t d link inner n : ℕ} {Edge : Type} [Fintype Edge]
  (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)

/-- Weight-preserving decoding of individual accepted native tuples evaluates the
whole live contraction. The decoder ignores zero-output runs, can depend on the
exterior assignment, and must distinguish all contributing expansion terms. -/
theorem field_contraction_eq_one_add_paths {ι : Type*} [Fintype ι]
    (M : (Exterior R r link → Bool) → Fin (R+1) → MachineInput w S)
    (bnd : ∀ ext u, Bounds r (M ext u).inputSize)
    (weight : ∀ ext u, NativePath (M ext u) (bnd ext u).ticks (bnd ext u).burst (bnd ext u).privateClock → F)
    (localNative : ∀ ext u, fieldValue G F pin ext u = ∑ trace, weight ext u trace)
    (hw : 0 < w) (layout : ι → WireLayout (R+1) r link)
    (banks : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (fixed : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → F)
    (decode : ∀ ext, {p : NativeTuple (M ext) (bnd ext) // tuplePathWeight (M := M ext) (b := bnd ext) (weight ext) p ≠ 0} ≃
      {tag : Option ι // branchPasses layout banks fixed header high payload ext tag ∧ branchWeight value tag ≠ 0})
    (output : ∀ ext p, tuplePathWeight (M := M ext) (b := bnd ext) (weight ext) p.val =
      branchWeight value (decode ext p).val) :
    fieldContraction G F pin = 1 + ∑ i, value i := by
  rw [fieldContraction_eq]
  refine (Finset.sum_congr rfl ?_).trans (sum_branches hw layout banks fixed header high payload value)
  intro ext _
  have expanded : (∏ u, fieldValue G F pin ext u) = ∑ p, tuplePathWeight (M := M ext) (b := bnd ext) (weight ext) p :=
    (Finset.prod_congr rfl fun u _ => localNative ext u).trans (Fintype.prod_sum (weight ext))
  exact expanded.trans (sum_of_branch_decode _ _ _ (decode ext) (output ext))

/-- The event-product and checked-history version of the native branch count. -/
theorem field_contraction_eq_one_add {ι : Type*} [Fintype ι]
    (M : (Exterior R r link → Bool) → Fin (R+1) → MachineInput w S)
    (bnd : ∀ ext u, Bounds r (M ext u).inputSize) (place : ∀ ext u, Placement (bnd ext u) w)
    (weight : (Exterior R r link → Bool) → Fin (R+1) → TeamRAM.Event w → F)
    (localHistories : ∀ ext u, fieldValue G F pin ext u =
      FieldTeam.historyValue (M ext u) (bnd ext u) (place ext u) (weight ext u))
    (hw : 0 < w) (layout : ι → WireLayout (R+1) r link)
    (banks : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (fixed : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → F)
    (decode : ∀ ext, {p : NativeTuple (M ext) (bnd ext) // tupleWeight (M := M ext) (b := bnd ext) (weight ext) p ≠ 0} ≃
      {tag : Option ι // branchPasses layout banks fixed header high payload ext tag ∧ branchWeight value tag ≠ 0})
    (output : ∀ ext p, tupleWeight (M := M ext) (b := bnd ext) (weight ext) p.val =
      branchWeight value (decode ext p).val) :
    fieldContraction G F pin = 1 + ∑ i, value i := by
  apply field_contraction_eq_one_add_paths G pin M bnd
    (fun ext u p => (p.val.map (weight ext u)).prod) _ hw layout banks fixed header high payload value decode output
  intro ext u
  exact (localHistories ext u).trans (FieldTeam.historyValue_eq_native ..)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedPacketFrame.lean
section

/-! # Routed cursors survive local packet address preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM DiagonalResidueRAM

/-- The native filter is unsigned and never assigns either routed source cursor. -/
theorem packetFilter_frame (n : ℕ) :
    (packetFilter n).unsigned = true ∧ (packetFilter n).keeps 36 = true ∧ (packetFilter n).keeps 37 = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (true && ((packetFilter n).unsigned && true)) = true ∧
      (true && ((packetFilter n).keeps 36 && true)) = true ∧ (true && ((packetFilter n).keeps 37 && true)) = true
    simpa only [Bool.true_and,Bool.and_true] using ih

/-- A complete packet candidate contributes no private bits or signs and
retains the two shared stream cursors. -/
theorem packetCandidate_frame (n : ℕ) :
    (packetCandidate n).unsigned = true ∧ (packetCandidate n).keeps 36 = true ∧
      (packetCandidate n).keeps 37 = true := by
  change (true && (packetFilter n).unsigned) = true ∧
    (true && (packetFilter n).keeps 36) = true ∧ (true && (packetFilter n).keeps 37) = true
  simpa only [Bool.true_and] using packetFilter_frame n

/-- Refine the bounded physical candidate with its exact trace bits and the
two routed cursors, including on invalid digit trials. -/
theorem packetCandidate_traced {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {cost : ℕ} {post : NatState → Prop}
    (run : BoundedRun pub mac (packetCandidate n) r m cost post) :
    TraceRun pub mac (packetCandidate n) r m [] cost
      (fun t mt => post (.ofWords t mt) ∧ t 36 = r 36 ∧ t 37 = r 37) := by
  obtain ⟨unsigned,k36,k37⟩ := packetCandidate_frame n
  obtain ⟨es,t,mt,path,tr,cap,hp⟩ := traceRun_unsigned run unsigned
  exact ⟨es,t,mt,path,tr,cap,hp,path.keepsReg k36,path.keepsReg k37⟩

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedSingleFrame.lean
section

/-! # Routed cursors through the singleton address and validity test -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

/-- Even an unsuccessful label trial consumes no private choices and preserves both routed
stream cursors. The validity scan only examines the other-coordinate digits. -/
theorem singleCandidate_frame (n : ℕ) :
    (singleCandidate n).unsigned = true ∧ (singleCandidate n).keeps 36 = true ∧
      (singleCandidate n).keeps 37 = true := by
  induction n with
  | zero => decide
  | succ n ih => exact ih

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelNetworkRun.lean
section

/-! # Lemma 8.2 on the actual public memory of a packed network

The deterministic program reads the compressed cable and delivery arrays and writes a label
word for each cell. Decoding those words gives the two capacity bounds needed for packet routing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.BurstRAM RoutingISA Crossing MeanChoice LabelIndex Finset

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Decode the product label stored at a cell's real output address. -/
def memoryLabel {w k : ℕ} (mt : Memory w) (lab : ℕ) (cells : Cell ≃ Fin k)
    (a d : ℕ) (hd : 0 < d) (c : Cell) : Label (a+1) d :=
  decodeProduct a d hd (Fin.ofNat (d^(a+1)-1+1) (mt (lab+(cells c).val)).val)

/-- Correctness of the complete fixed program on the actual network. Both traffic bounds
apply to the product labels decoded from its output words, and those words are precisely the
chosen numeric labels. -/
theorem native_packed_labels {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (a d : ℕ) (hd : 0 < d) (reg : Bank w) (mem : Memory w) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv dataWidth W M (d^(a+1))) :
    let m := readings mem
    let base := (pub 0).val
    let l := layout base m
    let lab := m (base+48)
    ∀ (ep : Endpoints l m) (cells : Cell ≃ Fin l.cells)
      (edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount) (dataOrd : A ↪ Fin l.deliveryCount),
      RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd) →
      Allocated l → l.labels = d^(a+1) → lab+l.cells ≤ l.heads → base+56 < l.heads →
      l.dataMean+l.labels ≤ 2^w → wordEnvelope l.labels (inputWidth l m) < 2^w →
      ∃ tr out mt, Runs pub macros directoryProgram reg mem tr out mt ∧
        traceCost tr ≤ directoryTicks l (d^(a+1)-1) m ∧
        (∀ c, (mt (lab+(cells c).val)).val = (meanPackedCodes N cell recv dataWidth
          ((List.finRange l.cells).map cells.symm) (d^(a+1)-1) c).val) ∧
        (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
          (fun b : LiveBit N cell => crossDst N cell b.1) u v) (memoryLabel mt lab cells a d hd) ≤ 4*W/(d^(a+1) : ℕ)^2) ∧
        (∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u)
          (memoryLabel mt lab cells a d hd) ≤ 4*W/(d^(a+1) : ℕ)) ∧ ∀ addr < lab, mt addr = mem addr := by
  intro m base l lab ep cells edgeOrd dataOrd place al hz sep frame addresses cap
  let z := d^(a+1)-1
  have positive := pow_pos hd (a+1)
  have alphabet : l.labels = z+1 := by dsimp [z]; omega
  obtain ⟨tr,out,mt,run,cost,_,labels,off⟩ := native_table_codes pub macros z reg mem ep al alphabet sep frame addresses cap
  change ∀ c : Fin l.cells, (mt (lab+c.val)).val = (tableCodes l m ep z c).val at labels
  have numbers : tableCodes l m ep z = meanPackedCodes N cell recv dataWidth ((List.finRange l.cells).map cells.symm) z ∘ cells.symm := tableCodes_eq_meanPackedCodes N cell recv dataWidth l m ep cells place z
  have trueLabel : memoryLabel mt lab cells a d hd = fun c => decodeProduct a d hd (tableCodes l m ep z (cells c)) := by
    funext c
    unfold memoryLabel
    apply congrArg (decodeProduct a d hd)
    apply Fin.ext
    change (mt (lab+(cells c).val)).val%(z+1) = (tableCodes l m ep z (cells c)).val
    rw [labels (cells c),Nat.mod_eq_of_lt (tableCodes l m ep z (cells c)).isLt]
  obtain ⟨cable,data⟩ := tableCodes_balanced N cell recv dataWidth l m ep cells place a d hd budget
  refine ⟨tr,out,mt,run,cost,?_,trueLabel ▸ cable,trueLabel ▸ data,off⟩
  intro c
  simpa only [numbers,Function.comp_apply,Equiv.symm_apply_apply] using labels (cells c)

/-- The native initialization, trial, and commit clock is strictly below the bound in Lemma
8.2 at the sparse cell and descriptor scales. The threshold is independent of the public
array contents, the team size, and every allocation within the displayed caps. -/
theorem eventually_native_label_ticks {α : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (B C : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, ∀ (r degree z : ℕ) (l : Layout) (m : ℕ → ℕ), 1 ≤ r →
      (l.cells : ℝ) ≤ C*r*(n : ℝ)^(9/10 : ℝ) → (degree : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(l.cells+1)*(degree+1) →
      l.labels = labelCount α a n → l.labels = z+1 → (directoryTicks l z m : ℝ) < r*(n : ℝ)^(95/100 : ℝ) := by
  filter_upwards [eventually_scanEnvelope hα a small (600*B) C] with n bound
  intro r degree z l m hr cells sparse counts hlabel hz
  have ticks := directoryTicks_le_envelope l m z B degree hz counts
  rw [hlabel] at ticks
  exact (Nat.cast_le.mpr ticks).trans_lt (bound r l.cells degree hr cells sparse)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end
