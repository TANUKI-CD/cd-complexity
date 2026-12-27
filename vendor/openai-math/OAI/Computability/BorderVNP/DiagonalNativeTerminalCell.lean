-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
import OAI.Computability.BorderVNP.PackedSewnRecordCost
import OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
import OAI.Computability.BorderVNP.CellPacketGeometryDescriptorInverse
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.DiagonalIssuedOriginImage
import OAI.Computability.BorderVNP.CellSparseExteriorNativeSpan
import OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryOutput.lean
section

/-! # The physical output of the retained emitter gives the exact sorted network directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Crossing Shortening Packing Packing.Inherited FrozenTape VPVNP.VerifierNetwork ParseBatchSort
open CellSparse Packet LiveWords SiteWords Packing.BankPacket
open private branchDirectory runtimeArgs runtimeFields from OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus

/-- The two checked static marker capacities together with a real physical
forward permutation and its complete per-cell RAM image. -/
def Published {A O E : Type} {c : ℕ} (G : SiteWords.Directory A O c) (p d dest H : ℕ)
    (pointer : O → E) (arg : E → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∃ hf : c+G.words.length+c≤2^p, ∃ hs : c+(CellPacketGeometry.Schema.coords (G.referenceRows pointer).length).length+c≤2^d,
  ∃ π : Equiv.Perm (Fin (2^p)), CellPacketGeometry.Schema.Buffers G hf hs dest H
    (fun i => ((G.referenceRows pointer).get i).2) (fun i => ((G.referenceRows pointer).get i).1) arg mem π

private theorem published {A O E : Type} {c : ℕ} {G : SiteWords.Directory A O c} {p d dest H : ℕ}
    (pointer : O → E) {arg : E → ℕ} {mem : ℕ → ℕ} {hf : c+G.words.length+c≤2^p}
    {hs : c+(CellPacketGeometry.Schema.coords (G.referenceRows pointer).length).length+c≤2^d} {π : Equiv.Perm (Fin (2^p))}
    (h : CellPacketGeometry.Schema.Buffers G hf hs dest H
      (fun i => ((G.referenceRows pointer).get i).2) (fun i => ((G.referenceRows pointer).get i).1) arg mem π) :
    Published G p d dest H pointer arg mem := ⟨hf,hs,π,h⟩

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (boxes : Fin a → List (Source.Box Orig)) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin n) (ports : P ↪ Fin p) (state : N.Site → Site)
local notation3 "T₀" => template S L boxes sh lh priv rep
local notation3 "args₀" => F.arguments x
local notation3 "hist₀" => F.history.eval x
local notation3 "bind₀" => F.binding.eval x
local notation3 "G₀" => directory S L boxes sh lh priv rep args₀ hist₀ bind₀ cells off box
local notation3 "fields₀" => fun (i : Fin (roster a S L).length) => scalarArgs (cap := cap) S L hist₀ bind₀ off box ((roster a S L).get i)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (keysFit : C+1<2^k)
variable (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
variable (baseOwner : Fin (roster a S L).length → Fin (C+1))
variable (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- One true joint geometry output supplies both ordered RAM buffers of every
cell. Source arithmetic and range validity are derived from physical field,
factor and network-record bounds; no per-slot sorted-data hypotheses enter. -/
theorem Feeds.buffers (fs : Orig → List Factor)
    (historical : S.Image hist₀ (sid.trans Fin.valEmbedding) state)
    (last : L.Section bind₀ (sid.trans Fin.valEmbedding) (FinalCell.binding N cell sid edges ports state))
    (resolved : ∀ i, (boxes i).map (Source.factors fs)=FinalCell.slots sid (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (sid v) = CellAddresses.siteBase N cell (cell v) sid (fun u => (state u).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (sid v) = FinalCell.firstBox sid (fun i => (cells i).val) state v)
    (tc : ∀ i, value (fun j => F.table.eval x (i,.inl j))=(cells i).val)
    (ts : ∀ i b, value (fun j => F.table.eval x (i,.inr (b,j)))=(if b then box else off) i)
    (wide : 2^(T₀).recordDepth ≤ 2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+L.rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w)
    (reportRows : ∀ c, (rep c).length<2^w) (vectors : ∀ c r, r∈rep c → r.length<2^w)
    (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (cells i).val) N cell sid edges ports state
      c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : dest+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : H<2^w)
    (mem : ℕ → ℕ) (read : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth),
      mem (dest+i.val)=value (fun j => (F.ordered S L boxes sh lh priv rep hd ht room
        (Nat.lt_trans (Nat.lt_succ_self C) keysFit) hs hl baseOwner pointer pad dest H).eval x (.inl (i,j)))) :
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth dest H pointer ((T₀).arguments args₀ fields₀) mem := by
  let croom : C<2^k := Nat.lt_trans (Nat.lt_succ_self C) keysFit
  let up := source (cap := cap) S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)
    hd ht room croom hs hl
  let keys := anchors S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w) hd ht room
  let owner := cellOf S L hist₀ bind₀ cells
  let anch := anchor (a := a) S L hist₀ bind₀
  let input := F.frame.eval x
  obtain ⟨ha,hc,ea,ef⟩ := F.bus S L x cells off box sid state _ historical last hd ht room croom hs hl tc ts
  change runtimeArgs up input = args₀ at ea
  change runtimeFields up input = fields₀ at ef
  have linked : ∀ i, owner (anch i)=owner i := anchored S L hist₀ bind₀ cells
  have dEq : branchDirectory (T₀) up input owner anch = G₀ := by
    change ((T₀).directory owner _ _).regroup anch = _
    rw [ea,ef]
    rfl
  have cnt := cell_counts_fit S L boxes sh lh priv rep args₀ hist₀ bind₀ cells off box boxRoom rowRoom
  have fit z := rowPin_fits_final S L boxes sh lh priv rep args₀ hist₀ bind₀ cells off box N cell sid edges ports state fs
    historical last resolved bitBase boxBase hs hl capRoom three limit limitRoom bounds z
  have rfit (z : (T₀).RowPin) : ((tape ((T₀).format z.1))[z.2.val]).Fits w (runtimeFields up input z.1) :=
    by rw [ef]; exact fit z
  have literals := History.literal_fits S L boxes sh lh priv rep known reportRows vectors
  have outputs (i) : mem (dest+i.val) = value (fun j => ((T₀).orderedFrame up keys baseOwner pointer pad dest H).eval input (.inl (i,j))) :=
    (read i).trans (congrArg value (funext fun j => F.ordered_eval S L boxes sh lh priv rep hd ht room croom hs hl
      baseOwner pointer pad dest H x (.inl (i,j))))
  obtain ⟨π,out⟩ := (T₀).ordered_buffers up keys baseOwner pointer pad dest H input owner anch linked wide keysFit
    ha hc (fun c => dEq.symm ▸ (cnt c).1) (fun c => dEq.symm ▸ (cnt c).2) rfit literals
    sourceRoom descRoom header (by omega) mem outputs
  have image : Published (branchDirectory (T₀) up input owner anch) (T₀).publicDepth (T₀).chunkDepth dest H pointer
      ((T₀).arguments (runtimeArgs up input) (runtimeFields up input)) mem := published pointer out
  rw [dEq,ea,ef] at image
  exact image

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryPublishedCell.lean
section

/-! # The native supplemental reader's inputs in every physically published sparse cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords RoutingISA.CellPacket
open VPVNP.BurstRAM RoutingISA

variable {a C p d dest H : ℕ} {O E : Type}
variable {G : SiteWords.Directory (Fin a) O C} {ptr : O → E} {arg : E → ℕ} {mem : ℕ → ℕ}

/-- Concrete prepass inputs. The merged descriptors occupy the prefix of the
cell range, followed by its four reserved triples. -/
structure CellMemory (P : Placed O) (geom exclusive : ℕ) (mem : ℕ → ℕ) : Prop where
  prefixDescriptors : WordsAt mem P.descriptorBase (descriptors (Supplement.prefixChunks P))
  prefixWords : WordsAt mem P.publicBase ((Supplement.prefixParts P).flatMap Part.publicBuffer)
  geometry : WordsAt mem geom (fieldList record P.rows++fieldList vector P.reports)
  count : mem geom = P.rows.length
  tail : WordsAt mem (P.descriptorBase+(descriptors (Supplement.prefixChunks P)).length)
    ([0,geom,1+(P.rows.flatMap record).length+(fieldList vector P.reports).length] ++ List.replicate 9 0)
  endAddress : exclusive = P.descriptorBase+(descriptors (Supplement.prefixChunks P)).length+12

private theorem chunkCount (slot : O → ℕ) (fs : O → List Factor) (xs : List (Source.Part O)) (base : ℕ) :
    (chunks slot H fs base xs).length=xs.length := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [chunks,ih]

/-- All cells share the same reconstructed source/descriptor buffers. Their
absolute addresses are the ranks loaded from the two real native marker columns. -/
theorem Published.cells (h : Published G p d dest H ptr arg mem) (slot : O → ℕ) (fs : O → List Factor)
    (address : ∀ i, arg (ptr i)=slot i) :
    ∃ hf : C+G.words.length+C≤2^p, ∃ hs : C+(Schema.coords (G.referenceRows ptr).length).length+C≤2^d,
    ∀ c : Fin C, ∀ ext scratch burst external,
      let words := sectionRange mem dest (Markers.start hf c) (Markers.stop hf c)
      let table := sectionRange mem (descriptorBank dest p) (Markers.start hs c) (Markers.stop hs c)
      let placed := G.placed c H slot fs words.1 table.1 ext scratch burst external
      let geom := words.1+((Supplement.prefixParts placed).flatMap Part.publicBuffer).length
      CellMemory placed geom (descriptorBank dest p+mem (descriptorBank dest p+(2^d+(Markers.stop hs c).val))) mem := by
  obtain ⟨hf,hs,π,buf⟩ := h
  refine ⟨hf,hs,fun c ext scratch burst external => ?_⟩
  intro words table placed geom
  have r := buf.reserved_split address fs c
  have packed := r.1
  rw [List.append_assoc] at packed
  have prefixRows := packed.left
  have tail := packed.right
  have source := (buf.publicWords c).2
  have parts : plan (G.privateWires c) (G.cellBoxes c) (G.cellRecords c) (G.reports c) =
      Schema.prefixParts G c ++ [.publicWords (fieldList record (G.cellRecords c)++fieldList vector (G.reports c))] := rfl
  rw [parts] at source
  simp only [List.flatMap_append,List.flatMap_singleton,Part.publicBuffer] at source
  refine ⟨prefixRows,source.left,source.right,r.2.1,tail,?_⟩
  have stop := (buf.descriptor_end c).2
  have len := (buf.reserved address fs c).1
  rw [parts,List.length_append,List.length_singleton] at len
  have prefixLen : (descriptors (Supplement.prefixChunks placed)).length=3*(Schema.prefixParts G c).length := by
    rw [descriptors_length,Supplement.prefixChunks,chunkCount]
    rfl
  change table.1+table.2 = _ at stop
  change table.2 = _ at len
  change _ = table.1+(descriptors (Supplement.prefixChunks placed)).length+12
  rw [←stop,prefixLen]; omega

/-- A bounded read of the retained geometry survives the subsequent input and
task initialization stores whenever those addresses have been preserved. -/
private theorem keep_words {m n : ℕ → ℕ} {a : ℕ} {xs : List ℕ} (h : WordsAt m a xs)
    (kept : ∀ i : Fin xs.length, n (a+i.val)=m (a+i.val)) : WordsAt n a xs :=
  fun i => (kept i).trans (h i)

/-- The whole reserved descriptor range, including its final twelve words,
survives the task-row writer. The caller's interval condition also protects
the prefix passed to the sparse private reader. -/
theorem CellMemory.tail_scalars {O : Type} {P : Placed O} {geom exclusive : ℕ} {m : ℕ → ℕ}
    (h : CellMemory P geom exclusive m) (next : ℕ → ℕ)
    (kept : ∀ a, P.descriptorBase ≤ a → a < exclusive → next a=m a) :
    let t := P.descriptorBase+(descriptors (Supplement.prefixChunks P)).length
    next (t+1)=geom ∧ next (t+2)=1+(P.rows.flatMap record).length+(fieldList vector P.reports).length := by
  intro t
  have endEq : exclusive=t+12 := h.endAddress
  have first := h.tail ⟨1,by simp⟩
  have second := h.tail ⟨2,by simp⟩
  have start : P.descriptorBase ≤ t := Nat.le_add_right ..
  exact ⟨(kept (t+1) (by omega) (by omega)).trans first,(kept (t+2) (by omega) (by omega)).trans second⟩

/-- Actual delivered one-copy bodies supply the private chunks of the native
reader after the transmission phase. The geometry preservation assumptions
concern only its two public subintervals and the original descriptor prefix. -/
theorem CellMemory.metadata {O : Type} {exclusive description : ℕ} {origin : ℕ → ℕ}
    (owned : Supplement.Batch.Owned O) (h : CellMemory owned.placed owned.geometry exclusive origin)
    {w : ℕ} (m : Memory w)
    (descKept : ∀ i : Fin (descriptors (Supplement.prefixChunks owned.placed)).length,
      readings m (owned.placed.descriptorBase+i.val)=origin (owned.placed.descriptorBase+i.val))
    (pubKept : ∀ i : Fin ((Supplement.prefixParts owned.placed).flatMap Part.publicBuffer).length,
      readings m (owned.placed.publicBase+i.val)=origin (owned.placed.publicBase+i.val))
    (geomKept : ∀ i : Fin (fieldList record owned.placed.rows++fieldList vector owned.placed.reports).length,
      readings m (owned.geometry+i.val)=origin (owned.geometry+i.val))
    (delivered : ∀ j, Part.original j∈Supplement.prefixParts owned.placed →
      Delivered (description := description) (readings m) (owned.placed.slot j) owned.placed.headerWidth (owned.placed.factors j))
    (room : ∀ j, owned.placed.headerWidth+(boxBody (owned.placed.factors j)).length ≤ description)
    (fits : ∀ j, (boxBody (owned.placed.factors j)).length<2^owned.placed.headerWidth)
    (newRows : WordsAt (readings m) owned.layout.supplement (owned.extra.flatMap record)) :
    Supplement.Batch.Original owned.metadata owned.layout owned.geometry owned.extra m := by
  apply Supplement.Batch.metadataOriginal
  · exact keep_words h.prefixDescriptors descKept
  · exact chunks_stored _ _ _ _ _ _ delivered room fits (keep_words h.prefixWords pubKept)
  · exact keep_words h.geometry geomKept
  · exact newRows

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryPhysicalRanks.lean
section

/-! # Exclusive ends of physical descriptor sections in the native history packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited.FrozenTape VPVNP.VerifierNetwork ParseBatchSort CellSparse Packet LiveWords

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
    (boxes : Fin a → List (Source.Box Orig)) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (hd : d≤q) (ht : t≤q) (room : a<2^q) (key : C<2^k)
    (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
    (baseOwner : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
    (pad : (roster a S L).length<2^q) (dest H : ℕ) (x : σ → Bool) (mem : ℕ → ℕ)
local notation3 (prettyPrint := false) "T₀" => template S L boxes sh lh priv rep
local notation3 (prettyPrint := false) "emit" => F.ordered S L boxes sh lh priv rep hd ht room key hs hl baseOwner pointer pad dest H

set_option maxHeartbeats 800000 in
/-- Every rank word of the *second* physical sort identifies a real
descriptor position. In particular the last, exclusive rank of a real
cell's operand sequence is strictly below the next reserved native array. -/
theorem Feeds.descriptor_room (wide : 2^(T₀).chunkDepth≤2^w) (upper : ℕ)
    (gap : descriptorBank dest (T₀).publicDepth+2^(T₀).chunkDepth ≤ upper)
    (read : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), mem (dest+i.val) =
      value (fun j => (emit).eval x (.inl (i,j)))) :
    ∀ i : Fin (2^(T₀).chunkDepth), let base := descriptorBank dest (T₀).publicDepth
      mem (base+(2^(T₀).chunkDepth+i.val)) < 2^(T₀).chunkDepth ∧
      base+mem (base+(2^(T₀).chunkDepth+i.val)) < upper := by
  let up := source (cap := cap) S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)
    hd ht room key hs hl
  let anchors₀ := anchors S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w) hd ht room
  have output (i : Fin (Total (T₀).publicDepth (T₀).chunkDepth)) : mem (dest+i.val)=value (fun j =>
      ((T₀).orderedFrame up anchors₀ baseOwner pointer pad dest H).eval (F.frame.eval x) (.inl (i,j))) :=
    (read i).trans (congrArg value (funext fun j => F.ordered_eval S L boxes sh lh priv rep hd ht room key hs hl
      baseOwner pointer pad dest H x (.inl (i,j))))
  obtain ⟨π,rank⟩ := descriptorInverse_of_output _ _ (F.frame.eval x) dest mem wide output
  intro i base
  have got : mem (base+(2^(T₀).chunkDepth+i.val)) < 2^(T₀).chunkDepth := by
    rw [← Nat.add_assoc]
    exact (rank i).trans_lt (π.symm i).isLt
  exact ⟨got,(Nat.add_lt_add_left got base).trans_le gap⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryNativePlaces.lean
section

/-! # Typed cell placements at the two marker ranges of the actual terminal emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords VPVNP.BurstRAM RoutingISA CellPacket

variable {a C p d dest H : ℕ} {O E : Type} (G : SiteWords.Directory (Fin a) O C) (ptr : O → E)
variable (hf : C+G.words.length+C≤2^p) (hs : C+(Schema.coords (G.referenceRows ptr).length).length+C≤2^d)
variable (mem : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor)
variable (ext scratch burst : Fin C → ℕ) (external : Fin C → List Bool)

/-- The placement constructed from the true public and descriptor ranges of
the same terminal output. External and scratch arenas come from the native task table. -/
def atRanges (c : Fin C) : Placed O :=
  let pub := sectionRange mem dest (Markers.start hf c) (Markers.stop hf c)
  let tab := sectionRange mem (descriptorBank dest p) (Markers.start hs c) (Markers.stop hs c)
  G.placed c H slot fs pub.1 tab.1 (ext c) (scratch c) (burst c) (external c)

theorem atRanges_shape : TypedBatch.SourceShape
    (atRanges (dest := dest) (H := H) G ptr hf hs mem slot fs ext scratch burst external) G :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- The same concrete placements provide the complete prepass metadata inputs
and source-shape fields used by dispatch and the signed cell observation. -/
theorem Published.places {arg : E → ℕ} (published : Published G p d dest H ptr arg mem)
    (address : ∀ j, arg (ptr j)=slot j) :
    ∃ hf : C+G.words.length+C≤2^p, ∃ hs : C+(Schema.coords (G.referenceRows ptr).length).length+C≤2^d,
      let places := atRanges (dest := dest) (H := H) G ptr hf hs mem slot fs ext scratch burst external
      TypedBatch.SourceShape places G ∧
      ∀ c, CellMemory (places c) ((places c).publicBase+((Supplement.prefixParts (places c)).flatMap Part.publicBuffer).length)
        (descriptorBank dest p+mem (descriptorBank dest p+(2^d+(Markers.stop hs c).val))) mem := by
  obtain ⟨f,s,cell⟩ := published.cells slot fs address
  exact ⟨f,s,atRanges_shape G ptr f s mem slot fs ext scratch burst external,
    fun c => cell c (ext c) (scratch c) (burst c) (external c)⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteCandidateOriginalBitDelivery.lean
section

/-! # Charging each finite private box bit to its occupied physical delivery row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Packing

/-- The candidate's actual received operand numbers and widths locate every
positive-length published source row, in the order used by its finite field plan. -/
noncomputable def rowLocations {D C e p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin e) (portID : P ↪ Fin p)
    (dir : Directory.Layout) (original : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ) (bounds : dir.DestinationBounds) :
    let list := rows N cell edgeID portID dir original live gap
    Directory.RowLocations list Fin.val (receiver N cell edgeID portID dir original live gap bounds)
      (fun i : Fin list.length => list[i.val].width) :=
  ⟨Function.Embedding.refl _,receiver_val N cell edgeID portID dir original live gap bounds,fun _ => rfl⟩

end Packing.RoutingOutputs.NativeDemands

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.RoutingOutputs
open CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry.History
open _root_.OAI.Computability.BorderVNP.Cube.TeamRowClock RoutingISA.CellPacket
open VPVNP.BurstRAM RoutingISA
open scoped Classical

variable {a C D n e depth k w cap d t : ℕ} {P σ R B U V E : Type} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin e) (portID : P ↪ Fin n) (state : N.Site → Site)
    (F : CellAddressCircuit.Fields a e n C depth k w σ) (z : σ → Bool) (cp : 0<C)
    (physical : CellAddressPhysical.Represents N cell (fun v => (state v).size) siteID edgeID portID F z)
    (dir : Packing.Directory.Layout) (original : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V)
    (boxes : Fin a → List (Source.Box (Fin dir.entries))) (known : Fin a → List (List Factor))
    (roster : boxes = originalBoxes (original.trans siteID) known)
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (arg : E → ℕ)
    (x : FrozenTape.Pins R B d → Bool) (y : FrozenTape.Pins U V t → Bool) (off box : Fin a → ℕ)

local notation3 (prettyPrint := false) "cells" => TerminalTable.cell F cp z
local notation3 (prettyPrint := false) "G₀" => directory S L boxes sh lh priv rep arg x y cells off box
local notation3 (prettyPrint := false) "sent" => NativeDemands.rows N cell edgeID portID dir original live gap

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
include physical roster in
/-- On the measured finite terminal, every bit of every original private
box in a real cell injects into a bit of the emitted seven-word demand
directory at that same cell. Known public factors and unused sites do not
enter this charge. The split includes boxes spanning two processor tails. -/
noncomputable def originalBitDelivery {A G : Type} (recv : A → Fin C) (incoming : A → ℕ)
    (installed : Packing.Directory.RowLocations sent Fin.val recv incoming)
    (tail : 0 < dir.literal/2) (short : dir.description ≤ dir.literal/2)
    {p h dest head : ℕ} (ptr : Fin dir.entries → G)
    (hf : (C+1)+(G₀).words.length+(C+1) ≤ 2^p)
    (hs : (C+1)+(Schema.coords ((G₀).referenceRows ptr).length).length+(C+1) ≤ 2^h)
    (mem : ℕ → ℕ) (slot : Fin dir.entries → ℕ) (fs : Fin dir.entries → List Factor)
    (ext scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    let places := atRanges (dest := dest) (H := head) G₀ ptr hf hs mem slot fs ext scratch burst external
    BitDelivery (fun j : (c : Fin C) × Fin ((places ⟨min c.val C,Nat.lt_succ_of_le (min_le_right ..)⟩).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => dir.description) recv incoming := by
  subst boxes
  intro places
  let entry := original.trans siteID
  let row := originalDelivery S L entry known sh lh priv rep arg x y cells off box
  let realDir := directory S L (originalBoxes entry known) sh lh priv rep arg x y cells off box
  let pos (c : Fin C) : (places ⟨min c.val C,Nat.lt_succ_of_le (min_le_right ..)⟩).boxes =
      realDir.cellBoxes c.castSucc := by
    have idx : (⟨min c.val C,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (C+1))=c.castSucc :=
      Fin.ext (min_eq_left c.isLt.le)
    rw [idx]
    rfl
  let castRows (c : Fin C) :=
    finCongr (congrArg (fun l : List (Source.Box (Fin dir.entries)) => (l.filterMap Sum.getRight?).length) (pos c))
  let localIndex := (Equiv.sigmaCongrRight castRows).toEmbedding
  let pp := NativeDemands.privatePair N cell edgeID portID dir original live gap
  let lp := NativeDemands.livePair N cell edgeID portID dir original live gap
  apply dir.privateBitDelivery pp lp _ (localIndex.trans row) Fin.valEmbedding recv incoming installed _ tail short
  intro j
  let i := row (localIndex j)
  have received : cells (entry i) = j.1 :=
    originalDelivery_receiver S L entry known sh lh priv rep arg x y cells off box (localIndex j)
  have actual : cells (entry i)=cell (original i) :=
    TerminalTable.cell_live F N cell siteID edgeID portID state cp physical (original i)
  change (pp i.val).1 = j.1.val
  change (if h : i.val < dir.entries then _ else (0,0)).1 = _
  rw [dite_eq_left i.isLt]
  exact congrArg Fin.val (actual.symm.trans received)

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedRowLocations.lean
section

/-! # The original demand ordinals in the installed private-placement output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    {s d k w word : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s ne np C d k w σ) (x : σ → Bool) (head origin : ℕ) (before after : ℕ → ℕ)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (width : ∀ p, bits (live p)=dir.block)
    (img : Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin ne C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin ne C dir.entries dir.description gap).Fits word before)
    (bounds : dir.DestinationBounds)

local notation3 (prettyPrint := false) "native" => rows N cell edgeID portID dir old live gap
local notation3 (prettyPrint := false) "recv" => receiver N cell edgeID portID dir old live gap bounds
local notation3 (prettyPrint := false) "span" => fun i : Fin (native).length => (native)[i.val].width
local notation3 (prettyPrint := false) "base" => bases origin ne C dir.entries
local notation3 (prettyPrint := false) "pp" => ISA.placement after (base).privatePairs
local notation3 (prettyPrint := false) "lp" => ISA.placement after (base).livePairs

include net code fit width img run room in
/-- Recover the locations of the native operands in the directory emitted by this
geometry and private placement. Its compacted row numbers are the original demand
ordinals even when one opaque descriptor occupies several rows. -/
noncomputable def publishedRowLocations :
    RowLocations (dir.directory pp lp) Fin.val recv span := by
  let loc (emitted : List Row) := RowLocations emitted Fin.val recv span
  have same := rows_eq_native N cell edgeID portID dir old live gap aux siteID F x head origin before after
    net code fit bounds width img run room
  exact (congrArg loc same).mp (rowLocations N cell edgeID portID dir old live gap bounds)

private theorem sameOrdinal {source target : List Row} {receiver : Fin source.length → Fin C}
    {size : Fin source.length → ℕ} (same : source=target) (origin : RowLocations source Fin.val receiver size)
    (ordered : ∀ i, (origin.ordinal i).val=i.val) (i : Fin target.length) :
    (((congrArg (fun data => RowLocations data Fin.val receiver size) same).mp origin).ordinal i).val=i.val := by
  subst target
  exact ordered i

/-- The physical output uses the native order on the occupied delivery rows. -/
theorem publishedRowLocations_ordinal (i : Fin (dir.directory pp lp).length) :
    ((publishedRowLocations N cell edgeID portID dir old live gap aux siteID F x head origin before after
      net code fit width img run room bounds).ordinal i).val=i.val :=
  sameOrdinal (rows_eq_native N cell edgeID portID dir old live gap aux siteID F x head origin before after
    net code fit bounds width img run room) (rowLocations N cell edgeID portID dir old live gap bounds) (fun _ => rfl) i

include net code fit width img run room in
/-- The two words actually written for a private descriptor are its original
cell number and its bank-relative destination, including a zero-width descriptor
which contributes no occupied directory row. -/
theorem publishedPrivatePlacement (j : Fin dir.entries) :
    pp j.val = ((cell (old j)).val,(destination N cell edgeID portID dir old live gap (.inl j)).2) :=
  placed_destination N cell edgeID portID dir old live gap aux siteID F x head origin before after
    net code fit width img run room (.inl j)

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryTerminalFeeds.lean
section

/-! # The terminal packet from the installed site program and genuine physical address fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape
open CellSparse Packet CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort
open PackedHistoryCircuit.Retained

variable {s : Shape} {n C d k w t : ℕ} {Z H R B E Orig : Type}
variable [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E]
variable (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : Frame (Z ⊕ H) (Pins R B t)) (fields : Frame (Z ⊕ H) (E × Fin w)) (valid : Z)

/-- Use the chronological, already post-sewn program together with the
absolute final bindings and the physical cell, bit, and box prefix scans. -/
noncomputable def feeds : Feeds (Z ⊕ H) R B (FinalTies.Row s.edges n)
    (FinalTies.Row s.edges n × Fin 9 × Fin w) E s.sites t d k w where
  history := old
  binding := lift (FinalTies.terminalTape F occupied portUsed)
  table := lift ((TerminalTable.bank F boxes).select fun z => TerminalTable.pin z.1 z.2)
  field := fields
  valid := .inl valid

local notation3 "f₀" => feeds F occupied portUsed boxes old fields valid
variable (z : Z → Bool) (h : H → Bool) (cp : 0<C)
local notation3 "x₀" => Sum.elim z h

/-- The three per-site numerical table assumptions of the packet reducer are
actual physical cell, bit and stable box scans. -/
theorem table_values (room : ∀ c, (BankBoxOrdinal.table (fun j => (TerminalTable.cell F cp z j).val) boxes c).length < 2^w) :
    (∀ i, value (fun j => (f₀).table.eval x₀ (i,.inl j)) = (TerminalTable.cell F cp z i).val) ∧
    (∀ i b, value (fun j => (f₀).table.eval x₀ (i,.inr (b,j))) =
      (if b then TerminalTable.boxStart F boxes cp z else TerminalTable.bitStart F z) i) := by
  constructor
  · intro i
    simp only [feeds,lift_eval,Frame.select_eval]
    exact TerminalTable.bank_cell F boxes cp z i
  · intro i b
    cases b
    · simp only [feeds,lift_eval,Frame.select_eval,Bool.false_eq_true,ite_false]
      exact TerminalTable.bank_bits F boxes z i
    · simp only [feeds,lift_eval,Frame.select_eval,ite_true]
      exact TerminalTable.bank_boxes F boxes cp z room i

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (rows : Rows s N) (ports : P ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable (rep : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

include rep sizeFit in
/-- The true, emitted absolute final incidence tape realizes the entire
site-local binding list of the same sorted network directory. -/
theorem bindings (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (one : 1<2^w)
    (live : ∀ i, z (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports) (ordinal : ∀ i, (F.sites i).val=i.val) :
    (FinalTies.tieSchema s.edges n w).Section ((f₀).binding.eval x₀) (rows.site.trans Fin.valEmbedding)
      (FinalCell.binding N (fun v => (cell v).val) rows.site rows.edge ports state) := by
  have eqn : (f₀).binding.eval x₀ = (FinalTies.terminalTape F occupied portUsed).eval z :=
    funext fun j => lift_eval _ _ _ j
  rw [eqn]
  exact FinalTies.terminal_bindings F occupied portUsed N rows ports cell state z rep sizeFit incoming one live used ordinal

include rep sizeFit in
/-- On every actual host the computed two offsets are precisely those used by
the semantic final directory, including the relabeling of inherited box IDs. -/
theorem starts (fs : Orig → List Factor)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    :
    (∀ v, TerminalTable.bitStart F z (rows.site v) =
      siteBase N (fun v => (cell v).val) (cell v).val rows.site (fun v => (state v).size) ⟨v,rfl⟩) ∧
    (∀ v, TerminalTable.boxStart F boxes cp z (rows.site v) =
      FinalCell.firstBox rows.site (fun j => (TerminalTable.cell F cp z j).val) state v) := by
  have same i : (boxes i).length = (FinalCell.slots rows.site (fun v => (state v).boxes) i).length :=
    (List.length_map ..).symm.trans (congrArg List.length (resolved i))
  exact ⟨TerminalTable.bitStart_live F N cell rows.site rows.edge ports state rep sizeFit,fun v => by
    simp only [TerminalTable.boxStart,FinalCell.firstBox,same]⟩

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryTerminalRate.lean
section

/-! # Charging the concrete retained-history feeds and physical site lookup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open LiveWords Packing.Inherited FrozenTape CellSparse Packet VPVNP.VerifierNetwork

/-- One sparse lookup with three packed payload fields costs a cubic factor
in the largest address, field, and sort depth, per true reserved row. -/
theorem siteCost_cubic (a slots q k w W : ℕ) (hb : Nat.clog 2 ((a+1)+slots) ≤ W)
    (hq : q≤W) (hk : k≤W) (hw : w≤W) :
    siteCost a slots q k w ≤ 2000*((a+1)+slots+1)*(W+1)^3 := by
  let b := Nat.clog 2 ((a+1)+slots)
  have h : b≤W := hb
  have u : k+2*w ≤ 3*W := by omega
  have work : (q+1+(k+2*w))*8 + (((k+2*w)+b)+1+q) + b^2*(24*(((k+2*w)+b)+1+q)+1) +
      (k+2*w)*(60*q+16*(k+2*w)+33) + b^2*(24*((k+2*w)+b)+1) ≤ 1000*(W+1)^3 := by
    calc
      _ ≤ (W+1+(3*W))*8 + (((3*W)+W)+1+W) + W^2*(24*(((3*W)+W)+1+W)+1) +
          (3*W)*(60*W+16*(3*W)+33) + W^2*(24*((3*W)+W)+1) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  exact (Nat.mul_le_mul (pow_clog_le ((a+1)+slots)) work).trans (by ring_nf; rfl)

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (boxes : Fin a → List (Source.Box Orig)) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
variable (base : Fin (roster a S L).length → Fin (C+1))
variable (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)
local notation3 "T₀" => template S L boxes sh lh priv rep
local notation3 "vol₀" => sourceVolume S L boxes rep

/-- The true chronological packet circuit, including its actual cell/bit/box
lookup, has only a cubic logarithmic overhead on the fixed public source
volume in addition to the producing frames themselves. -/
theorem Feeds.ordered_cubic (W : ℕ) (wk : k≤W) (ww : w≤W) (wq : q≤W)
    (wp : (T₀).publicDepth≤W) (wd : (T₀).chunkDepth≤W) (wb : (T₀).recordDepth≤W)
    (wh : Nat.clog 2 ((roster a S L).length+(C+1))≤W)
    (ws : Nat.clog 2 ((a+1)+(roster a S L).length)≤W) :
    (F.ordered S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H).size ≤
      F.history.size+F.binding.size+F.table.size+F.field.size+16006010*vol₀*(W+1)^3 := by
  have coarse := F.ordered_size S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H W wk ww wq wp wd wb wh
  have mass : (a+1)+(roster a S L).length+1≤3*vol₀ := by simp only [sourceVolume,roster,List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]; omega
  have slots : (roster a S L).length ≤ vol₀ := by simp only [sourceVolume,roster,List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]; omega
  have lookup := (siteCost_cubic a (roster a S L).length q k w W ws wq wk ww).trans
    (Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 2000 mass))
  have width : q ≤ (W+1)^3 := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have anchors := Nat.mul_le_mul_right 8 (Nat.mul_le_mul slots width)
  have pos : 0<vol₀ := by unfold sourceVolume; omega
  have one : 0 < vol₀*(W+1)^3 := Nat.mul_pos pos (pow_pos (Nat.succ_pos _) _)
  simp only [Nat.mul_assoc] at lookup ⊢
  rw [show 16000000*vol₀*(W+1)^3 = 16000000*(vol₀*(W+1)^3) from Nat.mul_assoc ..] at coarse
  omega

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalActualPacketCost.lean
section

/-! # Gate and output cost of the physically retained chronological packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork GeometryFrameEncoding
open CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.History CellPacketGeometry.History.Native
open Packing.Inherited.FrozenTape CellSparse.Packet

variable {I X Y Move H Row₀ Payload₀ Row₁ Payload₁ Field Orig : Type} [Fintype I] [Fintype X] [Fintype Y]
  [Fintype Move] [Fintype H] [Fintype Row₀] [Fintype Payload₀] [Fintype Row₁] [Fintype Payload₁] [Fintype Field]
  {q d V E C b w L R n J v reserve a cap k dh dt qa : ℕ}
  (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C≤2^b)
  (p : Params) (vf : V≤2^w) (host width : Fin n → ℕ) (name : ℕ → ℕ → ℕ)
  (hb : b≤w) (old : Fin J → Fin V) (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin V × Fin w))
  (read : RouteRows.Pins Move q (d+1) V E w → Y) (controls : Fin v → Fin (2^w))
  (keep : Frame ((X ⊕ Fin reserve) ⊕ Y) H)
  (F : Feeds ((Wires Move q d V E w b ⊕ Bool) ⊕ H) Row₀ Payload₀ Row₁ Payload₁ Field a dh dt k w)
  (S : Schema Row₀ Payload₀) (T : Schema Row₁ Payload₁) (boxes : Fin a → List (Source.Box Orig))
  (sh : ∀ r, (S.tags r).length≤cap) (th : ∀ r, (T.tags r).length≤cap)
  (priv : Fin (C+1) → Field) (rep : Fin (C+1) → List (List Field)) (hd : dh≤qa) (ht : dt≤qa)
  (room : a<2^qa) (croom : C<2^k) (hs : ∀ r, S.width r≤w) (hl : ∀ r, T.width r≤w)
  (base : Fin (roster a S T).length → Fin (C+1)) (pointer : Orig → (template S T boxes sh th priv rep).Fields)
  (pad : (roster a S T).length < 2^qa) (dest header : ℕ)

local notation3 (prettyPrint := false) "template₀" => template S T boxes sh th priv rep
local notation3 (prettyPrint := false) "packet₀" => F.ordered S T boxes sh th priv rep hd ht room croom hs hl base pointer pad dest header
local notation3 "cables" => E+p.slots
local notation3 "sites" => (p.R+1)*p.sites
local notation3 (prettyPrint := false) "src₀" => boundFrame enum number cf (Frame.initial (Sum.inr ∘ read)) aux
local notation3 (prettyPrint := false) "B₀" => FieldExport.fields (TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width) p name

omit [Fintype I] in
/-- Count every gate of the returned native terminal frame and every emitted
word bit. The four actual chronological producers, current auxiliary source,
and retained pin frame enter the shared term once. Their packet data include
the entire final binding table and signed report metadata. -/
theorem retainedFeed_bits (rows : 1+CellAddressCircuit.count V cables sites C+J+sites ≤ R)
    (key : keyWidth q (d+1) ≤ L) (widths : b≤L ∧ w≤L ∧ Nat.clog 2 R≤L)
    (wk : k≤L) (wa : qa≤L) (wp : (template₀).publicDepth≤L) (wd : (template₀).chunkDepth≤L)
    (wb : (template₀).recordDepth≤L) (wh : Nat.clog 2 ((roster a S T).length+(C+1))≤L)
    (wl : Nat.clog 2 ((a+1)+(roster a S T).length)≤L) :
    let o := Total (template₀).publicDepth (template₀).chunkDepth
    let out := cables*3+(RoutingOutputs.count cables C J sites+((C+(J+C))+(v+o)))
    let emit := Retained.emitter B₀ hb old id (Retained.privateControls B₀ old controls packet₀) (withSewnFields src₀) keep
    let shared := aux.size+keep.size+F.history.size+F.binding.size+F.table.size+F.field.size
    emit.size+out*w ≤ shared+(20000*R+16008000*sourceVolume S T boxes rep+v)*(L+1)^3 := by
  intro o out emit shared
  have packet := F.ordered_cubic S T boxes sh th priv rep hd ht room croom hs hl base pointer pad dest header L
    wk widths.2.1 wa wp wd wb wh wl
  have full := retainedPacket_bits enum number cf p vf host width name hb old aux read controls keep packet₀ rows key widths
  have count : o≤1280*sourceVolume S T boxes rep := (template₀).output_linear.trans
    ((Nat.mul_le_mul_left 20 (publicVolume_le_source S T boxes sh th priv rep)).trans_eq (by ring))
  have wide : w≤(L+1)^3 := widths.2.1.trans (by nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)])
  have bits := Nat.mul_le_mul (Nat.add_le_add_left count (3*R+v)) wide
  have positive : 4≤4*R*(L+1)^3 := by
    have hr : 1≤R := by omega
    have hL : 1≤(L+1)^3 := Nat.succ_le_of_lt (pow_pos (by omega) _)
    exact (by decide : 4≤4*1*1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hL)
  change emit.size+out*w ≤ aux.size+keep.size+(packet₀).size+16000*R*(L+1)^3+4+(3*R+v+o)*w at full
  change (packet₀).size ≤ F.history.size+F.binding.size+F.table.size+F.field.size+
    16006010*sourceVolume S T boxes rep*(L+1)^3 at packet
  dsimp only [shared]
  simp only [Nat.add_mul,Nat.mul_assoc] at bits positive full packet ⊢
  omega

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometrySignedReports.lean
section

/-! # The signed private packet's genuine count slots on the terminal network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports DiagonalTallyCellReports
open PackedHistoryCircuit.Retained
open private zero_value from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

variable {a m n C k w d entries cap t q : ℕ} {σ H R B U V : Type} [Fintype σ] [Fintype H]
variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box (Fin entries))) (entry : Fin entries → Fin a)
variable (arena stride gap desc g digits : ℕ)

/-- Expose the signed real and spare report fields and all genuine original
pointers on the same two-bus input as the final site programs. -/
noncomputable def liveFrame : Frame (σ ⊕ H) (Spare.Field C g digits (Fin entries) × Fin w) :=
  lift (frame F boxes entry arena stride gap desc g digits)

@[simp] theorem liveFrame_size :
    (liveFrame (H := H) F boxes entry arena stride gap desc g digits).size =
      (frame F boxes entry arena stride gap desc g digits).size := by simp [liveFrame]

variable (x : σ → Bool) (h : H → Bool)

theorem liveFrame_eval (p : Spare.Field C g digits (Fin entries)) (j : Fin w) :
    (liveFrame F boxes entry arena stride gap desc g digits).eval (Sum.elim x h) (p,j) =
      (frame F boxes entry arena stride gap desc g digits).eval x (p,j) := lift_eval ..

variable (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (y : Pins R B t → Bool) (z : Pins U V q → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "A₀" => fun (p : Spare.Field C g digits (Fin entries)) =>
  value (fun j => (liveFrame F boxes entry arena stride gap desc g digits).eval (Sum.elim x h) (p,j))
local notation3 (prettyPrint := false) "G₀" => directory S L boxes sh lh Spare.priv Spare.reports A₀ y z cells off box

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
variable (state : N.Site → Site) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
variable (physical : Represents N cell (fun v => (state v).size) sid edges ports F x)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)

include physical sizeFit in
/-- Exact physical count bank of the directory that the signed field-plus-pointer
frame supplies to the site-ordered packet compiler. -/
theorem directory_real (c : Fin C) (room : guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+
    suppliedSize N cell c+g*digits≤2^w) :
    (G₀).privateWires c.castSucc = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      (G₀).reports c.castSucc = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  have args : (A₀) = fun p => value (fun j =>
      (Spare.fields (g := g) (digits := digits) (CellAddressViews.frame F) (pointers F boxes entry arena stride gap desc)).eval x (p,j)) := by
    funext p
    simp only [liveFrame_eval,frame_eval]
  rw [args]
  exact Spare.emitted_real S L boxes sh lh y z cells off box N cell state sid edges ports F x physical sizeFit _ c room

/-- The skipped cell adds exactly one shared false word and an empty report list. -/
theorem directory_spare : (G₀).privateWires (Fin.last C)=0 ∧ (G₀).reports (Fin.last C)=[] := by
  obtain ⟨hp,hr⟩ := Spare.directory_spare S L boxes sh lh y z cells off box (A₀)
  rw [hp]
  refine ⟨?_,hr⟩
  simp only [liveFrame_eval,frame,Frame.subst_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_none]
  exact zero_value

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSignedProducerCost.lean
section

/-! # Gate counts of the genuine signed terminal packet producers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape
open CellSparse Packet CellAddressCircuit VPVNP.VerifierNetwork PackedHistoryCircuit.Retained

variable {s : Shape} {n C d k w t entries : ℕ} {Z H R₀ B : Type}
  [Fintype Z] [Fintype H] [Fintype R₀] [Fintype B]
  (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
  (boxes : Fin s.sites → List (Source.Box (Fin entries))) (entry : Fin entries → Fin s.sites)
  (old : Frame (Z ⊕ H) (Pins R₀ B t)) (valid : Z) (S : Schema R₀ B)
  (arena stride gap desc g digits : ℕ)

/-- Uniform size estimate for the cell addresses, scalar report words and
pointers in a terminal report frame. Both physical scalar field orders use
the same bound. -/
def ReportFieldBound (shape : Shape) (n C entries d k w g digits size : ℕ) : Prop :=
  ∀ R W, 1+CellAddressCircuit.count shape.sites shape.edges n C ≤ R → C+entries+1 ≤ R →
    d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W →
      size ≤ 8000*R*(W+1)^3+(C+C*g*digits)*w*(100*(w+1))+2

variable (fieldSource : Frame (Z ⊕ H) (FinalReports.Spare.Field C g digits (Fin entries) × Fin w))

local notation3 (prettyPrint := false) "feedAny" => feeds (s:=s) F occupied portUsed boxes old fieldSource valid
local notation3 (prettyPrint := false) "feed₀" => feeds (s:=s) F occupied portUsed boxes old
  (SignedFields.liveFrame F boxes entry arena stride gap desc g digits) valid
local notation3 "R₀₀" => 1+CellAddressCircuit.count s.sites s.edges n C+entries+n
local notation3 "report₀" => FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin entries)
local notation3 (prettyPrint := false) "volume₀" => sourceVolume S (FinalTies.tieSchema s.edges n w) boxes report₀

/-- Aggregate gate count for a physical terminal tape with either scalar field order. -/
theorem reportFeeds_size (bound : ReportFieldBound s n C entries d k w g digits fieldSource.size) (W : ℕ) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R₀₀≤W) :
    (feedAny).history.size+(feedAny).binding.size+(feedAny).table.size+(feedAny).field.size ≤
      old.size+(10000000*R₀₀+100*volume₀)*(W+1)^3 := by
  let R := R₀₀
  have base : 1+CellAddressCircuit.count s.sites s.edges n C ≤ R := by dsimp only [R]; omega
  have orig : C+entries+1 ≤ R := by dsimp only [R,CellAddressCircuit.count]; omega
  have second : 1+CellAddressCircuit.count s.sites s.edges n C+CellAddressCircuit.count s.sites s.edges n s.sites ≤ 8*R := by
    dsimp only [R,CellAddressCircuit.count]; omega
  have log : Nat.clog 2 (8*R) ≤ W+3 := by
    apply Nat.clog_le_of_le_pow
    have h := (Nat.le_pow_clog (by decide : 1<2) R).trans (Nat.pow_le_pow_right (by decide) widths.2.2.2)
    simpa only [pow_add,show (2:ℕ)^3=8 by decide,Nat.mul_comm 8] using Nat.mul_le_mul_left 8 h
  have b := FinalTies.terminalTape_cubic (shape:=s) F occupied portUsed second
    (W:=W+3) ⟨by omega,by omega,by omega,log⟩
  have cube : (W+3+1)^3 ≤ 64*(W+1)^3 := (Nat.pow_le_pow_left (by omega : W+3+1≤4*(W+1)) 3).trans_eq (by ring)
  have b' : (FinalTies.terminalTape (s:=s) F occupied portUsed).size ≤ 9472000*R*(W+1)^3 :=
    b.trans ((Nat.mul_le_mul_left (18500*(8*R)) cube).trans_eq (by ring))
  have tb := TerminalTable.bank_cubic F boxes R W base widths
  have fs := bound R W base orig widths
  have words : C+C*g*digits ≤ volume₀ := by rw [FinalReports.Spare.sourceVolume_eq]; omega
  have per : w*(100*(w+1))≤100*(W+1)^3 := by
    calc
      _ ≤ (W+1)*(100*(W+1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have fields : (C+C*g*digits)*w*(100*(w+1))≤100*volume₀*(W+1)^3 := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm 100] using Nat.mul_le_mul words per
  have rowPositive : 0 < R := by dsimp only [R]; omega
  have pos : 1 ≤ R*(W+1)^3 := Nat.mul_pos rowPositive (pow_pos (Nat.succ_pos W) 3)
  simp only [feeds,lift_size,Frame.select_size]
  change _ ≤ old.size+(10000000*R+100*volume₀)*(W+1)^3
  simp only [Nat.add_mul,Nat.mul_assoc] at b' tb fs fields ⊢
  omega

/-- Signed subtotal frame on the actual live inputs satisfies the packet field bound. -/
theorem signedReportFieldBound : ReportFieldBound s n C entries d k w g digits
    (SignedFields.liveFrame (H:=H) F boxes entry arena stride gap desc g digits).size := by
  intro R L base orig sizes
  simpa only [SignedFields.liveFrame_size] using
    SignedFields.frame_cubic F boxes entry arena stride gap desc g digits R L base orig sizes

/-- Cost of the actual site-key binding table, absolute-address and stable
box prefix scans, original pointers, and real signed subtotal fields. The
shared chronological frame enters exactly once. -/
theorem signedFeeds_size (W : ℕ) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R₀₀≤W) :
    (feed₀).history.size+(feed₀).binding.size+(feed₀).table.size+(feed₀).field.size ≤
      old.size+(10000000*R₀₀+100*volume₀)*(W+1)^3 := by
  exact reportFeeds_size (s:=s) F occupied portUsed boxes old valid S g digits _
    (signedReportFieldBound F boxes entry arena stride gap desc g digits) W widths

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSignedEmitterCost.lean
section

/-! # Full gate and output-bit count for the signed terminal packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open VPVNP.VerifierNetwork GeometryFrameEncoding CellPacketGeometry CellPacketGeometry.LiveWords
open CellPacketGeometry.History CellPacketGeometry.History.Native Packing.Inherited.FrozenTape CellSparse.Packet
open Shortening.PublicCapacity Packing.Inherited

variable {Γ Z H Row Payload : Type} [Fintype Γ] [Fintype Z] [Fintype H] [Fintype Row] [Fintype Payload]
  {s m n C d k w L J v cap dh qa : ℕ}
  (F : Fields s m n C d k w (Z ⊕ Bool)) (hk : k ≤ w) (old : Fin J → Fin s)
  (source : Frame Γ (Z ⊕ Bool)) (keep : Frame Γ H) (controls : Fin v → Fin (2^w))
  (S : Schema Row Payload) (boxes : Fin s → List (Source.Box (Fin J))) (arena stride gap desc g digits : ℕ)
  (occupied : Fin m → Z ⊕ Bool) (portUsed : Fin n → Bool)
  (historyTape : Frame ((Z ⊕ Bool) ⊕ H) (Pins Row Payload dh)) (valid : Z ⊕ Bool)
local notation "rows" => 1+CellAddressCircuit.count s m n C+J+n
local notation3 (prettyPrint := false) "feed₀" => Terminal.feeds (s:=⟨s,m⟩) F occupied portUsed boxes historyTape
  (SignedFields.liveFrame F boxes old arena stride gap desc g digits) valid
local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema m n w
local notation3 (prettyPrint := false) "rep₀" => FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "priv₀" => FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
variable (sh : ∀ r, (S.tags r).length ≤ cap) (th : ∀ r, ((FinalTies.tieSchema m n w).tags r).length ≤ cap)
  (hd : dh ≤ qa) (ht : d ≤ qa) (room : s<2^qa) (croom : C<2^k) (hs : ∀ r, S.width r ≤ w)
  (hl : ∀ r, (FinalTies.tieSchema m n w).width r ≤ w)
local notation3 (prettyPrint := false) "tpl" => template S lastTape boxes sh th priv₀ rep₀
variable (base : Fin (roster s S (FinalTies.tieSchema m n w)).length → Fin (C+1))
  (pointer : Fin J → (template S (FinalTies.tieSchema m n w) boxes sh th
    (FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)) FinalReports.Spare.reports).Fields)
  (pad : (roster s S (FinalTies.tieSchema m n w)).length < 2^qa) (dest header : ℕ)
local notation3 (prettyPrint := false) "packet" => (feed₀).ordered S lastTape boxes sh th priv₀ rep₀ hd ht room croom hs hl base pointer pad dest header

variable (fieldSource : Frame ((Z ⊕ Bool) ⊕ H) (FinalReports.Spare.Field C g digits (Fin J) × Fin w))
local notation3 (prettyPrint := false) "feedAny" => Terminal.feeds (s:=⟨s,m⟩) F occupied portUsed boxes historyTape fieldSource valid
local notation3 (prettyPrint := false) "packetAny" => (feedAny).ordered S lastTape boxes sh th priv₀ rep₀ hd ht room croom hs hl base pointer pad dest header

/-- Retaining the tape charges its gates once for any physical report field
frame satisfying the shared scalar bound. -/
theorem retainedReport_bits (bound : Terminal.ReportFieldBound ⟨s,m⟩ n C J d k w g digits fieldSource.size)
    (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 rows ≤ L)
    (wa : qa ≤ L) (wp : (tpl).publicDepth ≤ L) (wd : (tpl).chunkDepth ≤ L) (wb : (tpl).recordDepth ≤ L)
    (wh : Nat.clog 2 ((roster s S lastTape).length+(C+1)) ≤ L)
    (wl : Nat.clog 2 ((s+1)+(roster s S lastTape).length) ≤ L) :
    let o := Total (tpl).publicDepth (tpl).chunkDepth
    let out := m*3+(RoutingOutputs.count m C J n+((C+(J+C))+(v+o)))
    let emit := Retained.emitter F hk old id (Retained.privateControls F old controls packetAny) source keep
    emit.size+out*w ≤ source.size+keep.size+historyTape.size+
      (10020000*rows+16008100*sourceVolume S lastTape boxes rep₀+v)*(L+1)^3 := by
  let vol := sourceVolume S lastTape boxes rep₀
  intro o out emit
  let view := (packetAny).subst (Frame.initial (Sum.elim id (fun _ : H => Sum.inr false)))
  have routing := full_size_le F hk old (id : Fin n → Fin n) view (R:=rows) le_rfl widths
  have shares : emit.size = source.size+keep.size+(full F hk old id (withPrivateViews F old view)).size := by
    dsimp only [emit]
    rw [Retained.emitter_size,Retained.privateControls_size]
    simp [RoutingOutputs.full,withPrivateViews,view]
    omega
  have viewSize : view.size=(packetAny).size := by simp [view]
  have ordered := (feedAny).ordered_cubic S lastTape boxes sh th priv₀ rep₀ hd ht room croom hs hl base pointer pad dest header
    L widths.2.1 widths.2.2.1 wa wp wd wb wh wl
  have produce := Terminal.reportFeeds_size (s:=⟨s,m⟩) F occupied portUsed boxes historyTape valid S g digits fieldSource bound L widths
  have volume : o ≤ 1280*vol := (tpl).output_linear.trans
    ((Nat.mul_le_mul_left 20 (publicVolume_le_source S lastTape boxes sh th priv₀ rep₀)).trans_eq (by ring))
  have arity : out ≤ 3*rows+v+o := by
    dsimp only [out]
    rw [Nat.mul_comm m 3]
    exact output_count (v:=v) (o:=o) (R:=rows) le_rfl
  have hcube : w ≤ (L+1)^3 := by nlinarith only [widths.2.2.1,Nat.zero_le (L^3),Nat.zero_le (L^2)]
  have bits : out*w ≤ (3*rows+v+1280*vol)*(L+1)^3 :=
    Nat.mul_le_mul (arity.trans (Nat.add_le_add_left volume _)) hcube
  have gateSum : 15000*rows*(L+1)^3+16006010*vol*(L+1)^3+(10000000*rows+100*vol)*(L+1)^3+
      (3*rows+v+1280*vol)*(L+1)^3 ≤ (10020000*rows+16008100*vol+v)*(L+1)^3 := by
    calc
      _ = (10015003*rows+16007390*vol+v)*(L+1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  change (feedAny).history.size+(feedAny).binding.size+(feedAny).table.size+(feedAny).field.size ≤
    historyTape.size+(10000000*rows+100*vol)*(L+1)^3 at produce
  change (packetAny).size ≤ (feedAny).history.size+(feedAny).binding.size+(feedAny).table.size+(feedAny).field.size+
    16006010*vol*(L+1)^3 at ordered
  change emit.size+out*w ≤ source.size+keep.size+historyTape.size+(10020000*rows+16008100*vol+v)*(L+1)^3
  omega

set_option maxHeartbeats 1400000 in
/-- The actual signed emitter pays for the chronological source, prior
field computation, retained pins, and every physical output bit. It uses the
routing, pointer, binding and report frames on the supplied physical fields,
including when the staged fields have been widened to the terminal word. -/
theorem retainedSigned_bits (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 rows ≤ L)
    (wa : qa ≤ L) (wp : (tpl).publicDepth ≤ L) (wd : (tpl).chunkDepth ≤ L) (wb : (tpl).recordDepth ≤ L)
    (wh : Nat.clog 2 ((roster s S lastTape).length+(C+1)) ≤ L)
    (wl : Nat.clog 2 ((s+1)+(roster s S lastTape).length) ≤ L) :
    let o := Total (tpl).publicDepth (tpl).chunkDepth
    let out := m*3+(RoutingOutputs.count m C J n+((C+(J+C))+(v+o)))
    let emit := Retained.emitter F hk old id (Retained.privateControls F old controls packet) source keep
    emit.size+out*w ≤ source.size+keep.size+historyTape.size+
      (10020000*rows+16008100*sourceVolume S lastTape boxes rep₀+v)*(L+1)^3 := by
  exact retainedReport_bits F hk old source keep controls S boxes g digits occupied portUsed historyTape valid
    sh th hd ht room croom hs hl base pointer pad dest header
    (SignedFields.liveFrame (H:=H) F boxes old arena stride gap desc g digits)
    (Terminal.signedReportFieldBound (s:=⟨s,m⟩) (H:=H) F boxes old arena stride gap desc g digits) widths wa wp wd wb wh wl

end PackedHistoryCircuit.TerminalCells

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

/-- Convert the actual measured signed packet bound to a single rectangular
polylogarithmic charge. The output word may have the processor's larger power
of the logarithm, while the chronological input retains its compact width. -/
theorem signedEmitter_charge {emit out w hist mult shared R H vol v L : ℕ}
    (A B K v₀ d j t : ℕ) (rpos : 1 ≤ R) (hpos : 1 ≤ H)
    (measured : emit+out*w ≤ shared+(10020000*R+16008100*vol+v)*(L+1)^3)
    (source : shared ≤ (mult-1)*hist+B*R*H^t) (hm : 1 ≤ mult)
    (volume : vol ≤ A*R*H^d) (control : v ≤ v₀) (width : L ≤ K*H^j) :
    hist+emit+out*w ≤ mult*hist+((10020000+16008100*A+v₀)*(K+1)^3+B)*R*H^(max (d+3*j) t) := by
  have hp (i : ℕ) : 1 ≤ H^i := Nat.one_le_pow _ _ hpos
  have rle : R ≤ R*H^d := Nat.le_mul_of_pos_right _ (hp _)
  have c : v ≤ v₀*(R*H^d) := control.trans (Nat.le_mul_of_pos_right _ (rpos.trans rle))
  have lhs : 10020000*R+16008100*vol+v ≤ (10020000+16008100*A+v₀)*R*H^d := by
    calc
      _ ≤ 10020000*(R*H^d)+16008100*(A*R*H^d)+v₀*(R*H^d) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ rle) (Nat.mul_le_mul_left _ volume)) c
      _ = _ := by ring
  have hi : L+1 ≤ (K+1)*H^j := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add width (hp _)
  let coeff := (10020000+16008100*A+v₀)*(K+1)^3
  have rhs : (10020000*R+16008100*vol+v)*(L+1)^3 ≤ coeff*R*H^(d+3*j) := by
    apply (Nat.mul_le_mul lhs (Nat.pow_le_pow_left hi 3)).trans_eq
    dsimp only [coeff]
    rw [pow_add,mul_pow,←pow_mul,Nat.mul_comm j 3]
    ring
  have total := rhs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (le_max_left (d+3*j) t)))
  have rest := Nat.mul_le_mul_left (B*R) (Nat.pow_le_pow_right hpos (le_max_right (d+3*j) t))
  have counts : hist+(mult-1)*hist=mult*hist := by
    rw [Nat.add_comm,←Nat.succ_mul]
    exact congrArg (·*hist) (by omega)
  change hist+emit+out*w ≤ mult*hist+(coeff+B)*R*H^(max (d+3*j) t)
  rw [Nat.add_mul,Nat.add_mul]
  omega

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometrySignedPlacements.lean
section

/-! # The actual ordered signed descriptor operand at every packet placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse CellSparse.Packet
open CellSparse.Packet.Source FinalReports SiteWords VPVNP.BurstRAM RoutingISA CellPacket
open Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork

variable {s : Shape} {n C d k w t J : ℕ} {Z H R B : Type} [Fintype Z] [Fintype H] [Fintype R] [Fintype B]
    (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
    (boxes : Fin s.sites → List (Source.Box (Fin J)))
    (old : Frame (Z ⊕ H) (FrozenTape.Pins R B t))
    (entry : Fin J → Fin s.sites) (arena stride gap desc g digits : ℕ) (valid : Z)
    (z : Z → Bool) (saved : H → Bool)

local notation3 (prettyPrint := false) "src" => liveFrame (H:=H) F boxes entry arena stride gap desc g digits
local notation3 (prettyPrint := false) "feed" => Terminal.feeds (s:=s) F occupied portUsed boxes old src valid
local notation3 (prettyPrint := false) "args" => (feed).arguments (Sum.elim z saved)
local notation3 (prettyPrint := false) "slot" => fun j : Fin J => value (fun b => (frame F boxes entry arena stride gap desc g digits).eval z (.inr j,b))

variable {a : ℕ} {I : Type} (T : LiveWords.Template (Spare.Field C g digits (Fin J)) I (Fin J) a (C+1))
    (read : Fin a → I → ℕ)
local notation3 (prettyPrint := false) "ref" => (fun j : Fin J => Sum.inl (Sum.inr j) : Fin J → T.Fields)

/-- The dynamic input read by each opaque reference is the actual signed
pointer selected by the address circuit. This identity includes zero and
does not require the factor body at this key to pass its later checks. -/
theorem sourcePointer (i : Fin J) : T.arguments args read (ref i) = slot i := by
  apply congrArg value
  funext b
  exact liveFrame_eval F boxes entry arena stride gap desc g digits z saved (.inr i) b

variable {p chunk dest header : ℕ} (mem : ℕ → ℕ) (dir : Directory (Fin a) (Fin J) (C+1))
    (fs : Fin J → List Factor) (ext scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool)

/-- Read the distinct markers, original descriptor pointer columns, and
cell metadata directly from the jointly published signed words. The
external, scratch and burst addresses come from the real task table. -/
theorem sourcePlacements (published : Published dir p chunk dest header ref (T.arguments args read) mem) :
    ∃ fit : C+1+dir.words.length+(C+1) ≤ 2^p,
    ∃ space : C+1+(Schema.coords (dir.referenceRows ref).length).length+(C+1) ≤ 2^chunk,
      let cells := atRanges (dest:=dest) (H:=header) dir ref fit space mem slot fs ext scratch burst external
      TypedBatch.SourceShape cells dir ∧
        ∀ c, CellMemory (cells c) ((cells c).publicBase+((Supplement.prefixParts (cells c)).flatMap Part.publicBuffer).length)
          (descriptorBank dest p+mem (descriptorBank dest p+(2^chunk+(Markers.stop space c).val))) mem := by
  exact published.places dir ref mem slot fs ext scratch burst external
    (sourcePointer F occupied portUsed boxes old entry arena stride gap desc g digits valid z saved T read)

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryTerminalReturn.lean
section

/-! # The single retained terminal execution publishes every actual cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs

variable {s : Shape} {n C d k w t cap q J P active reserve control : ℕ}
variable {X Y Z H R B E Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (fields : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (E × Fin w)) (valid : Z ⊕ Bool)
variable (S : FrozenTape.Schema R B)
local notation3 "L₀" => FinalTies.tieSchema s.edges n w
local notation3 "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
variable (priv : Fin (C+1) → E) (reports : Fin (C+1) → List (List E))
local notation3 (prettyPrint := false) "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (original : Fin J → Fin s.sites) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local notation3 "y₀" => Retained.branch aug ord fit x word
local notation3 "z₀" => src.eval y₀
local notation3 "h₀" => keep.eval y₀
local notation3 "read₀" => Sum.elim z₀ h₀
local notation3 "c₀" => TerminalTable.cell F cp z₀
local notation3 "off₀" => TerminalTable.bitStart F z₀
local notation3 "box₀" => TerminalTable.boxStart F boxes cp z₀
local notation3 "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local notation3 (prettyPrint := false) "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 "packetAt" => Retained.packetBase dest s.edges C J P control
local notation3 (prettyPrint := false) "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- The semantic memory image at this stage is determined by exactly its returned packet words. -/
theorem published_ram (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (ram : ℕ → ℕ) (words : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), ram (packetAt+i.val) =
      value (fun j => (emit₀).eval read₀ (.inl (i,j)))) :
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      ram ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) := by
  have last := bindings F occupied portUsed boxes old fields valid z₀ h₀ N rows ports cell state physical sizeFit
    incoming (by omega) live used ordinal
  have room c : (BankBoxOrdinal.table (fun j => (c₀ j).val) boxes c).length < 2^w := by
    rw [BankBoxOrdinal.table_length]
    exact (Finset.sum_le_sum (fun i _ => by split <;> simp)).trans_lt boxRoom
  obtain ⟨tc,ts⟩ := table_values F occupied portUsed boxes old fields valid z₀ h₀ cp room
  obtain ⟨bits,ids⟩ := starts F boxes z₀ cp N rows ports cell state physical sizeFit fs resolved
  constructor
  · exact (f₀).buffers S (L₀) boxes sh lh priv reports read₀ c₀ off₀ box₀ N (fun v => (cell v).val)
      rows.site rows.edge ports state oldKey bindKey siteRoom keyRoom hs (fun _ => le_rfl) base pointer pad packetAt hdr
      fs hist last resolved bits ids tc ts wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom
      bounds sourceRoom descRoom header _ words
  · intro c slot pb db eb sb bb ext
    exact placed_directory S (L₀) boxes sh lh priv reports ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀)
      c₀ off₀ box₀ N (fun v => (cell v).val) rows.site rows.edge ports state c hdr slot fs pb db eb sb bb ext
      hist last resolved bits ids

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- The contiguous packet result words identify every descriptor and every
real cell's network directory. This also applies after a longer native
preparation whose RAM contains these same words. -/
theorem published_words (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (words : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), readings result (packetAt+i.val) =
      value (fun j => (emit₀).eval read₀ (.inl (i,j)))) :
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      (readings result) ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) :=
  published_ram F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey
    siteRoom keyRoom base pointer pad hdr (control:=control) src keep aug ord fit x word cp N rows ports cell state
    fs hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known
    reportRows vectors limit limitRoom bounds sourceRoom descRoom header (readings result) words

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- For the same native trace, expose the routing image and all per-cell packet
buffers, with exact identification of each real packet's network directory. -/
theorem returned (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W) (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) es after result) :
    Image F original livePorts z₀ dest (readings result) ∧
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      (readings result) ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) := by
  obtain ⟨img,words⟩ := Retained.packet_return hk original livePorts keep aug ord fit x word F controls emit₀ src width run
  refine ⟨img,?_⟩
  exact published_words F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr (control := control) src keep aug ord fit x word cp N rows ports cell state fs hist physical
    resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom
    bounds sourceRoom descRoom header words

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeTerminalCell.lean
section

/-! # Restoring the true owned cell from the native terminal geometry return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs DiagonalTallyCellReports RoutingISA.SparseExterior RoutingISA.CompactMachine

variable {s : Shape} {n C d k w t cap q J P active reserve control : ℕ}
variable {X Y Z H R B E Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (fields : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (E × Fin w)) (valid : Z ⊕ Bool)
variable (S : FrozenTape.Schema R B)
local notation3 "L₀" => FinalTies.tieSchema s.edges n w
local notation3 "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
variable (priv : Fin (C+1) → E) (reports : Fin (C+1) → List (List E))
local notation3 (prettyPrint := false) "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (original : Fin J → Fin s.sites) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local notation3 "y₀" => Retained.branch aug ord fit x word
local notation3 "z₀" => src.eval y₀
local notation3 "h₀" => keep.eval y₀
local notation3 "read₀" => Sum.elim z₀ h₀
local notation3 "c₀" => TerminalTable.cell F cp z₀
local notation3 "off₀" => TerminalTable.bitStart F z₀
local notation3 "box₀" => TerminalTable.boxStart F boxes cp z₀
local notation3 "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local notation3 (prettyPrint := false) "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 "packetAt" => Retained.packetBase dest s.edges C J P control
local notation3 (prettyPrint := false) "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- A single genuine geometry return fixes both the public routing image and the
private packet directory for every real cell. After the sparse byte decoder, that
cell's input comprises its original private wires, full restored supply, and the
actual count-and-use tail of its owning team's report. -/
theorem returned_owned_cell (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W) (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) es after result)
    (places : Fin (C+1) → CellPacket.Placed Orig) (shape : TypedBatch.SourceShape places G₀)
    (c : Fin C) (originalTables : (places c.castSucc).factors=fs)
    (l : ReportLayout) (r : ReportCell l) (cursor : LocalReportCursor)
    (reportFields : (G₀).privateWires c.castSucc = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      (G₀).reports c.castSucc=countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) l.gadgets l.countWidth)
    (field : SparseExterior.Field) (supply : List Bool) (restored : field.values=supply++r.bits) :
    logicalCell (places c.castSucc) (bindingRows r.bundles cursor) field =
      FinalCell.withWiring
        (FinalCell.cellInput N (fun v => (cell v).val) rows.site rows.edge ports (fun i => (c₀ i).val) state c.val
          l.gadgets l.countWidth (supply++r.bits)) (bindingRows r.bundles cursor) := by
  obtain ⟨_,_,actual⟩ := returned F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr hk original livePorts controls src keep aug ord fit x word cp N rows ports cell state fs
    hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit
    limitRoom bounds sourceRoom descRoom header width run
  let p := places c.castSucc
  have canonical := actual c (fun _ => 0) 0 0 0 0 0 []
  have placed : p.directory=((G₀).placed c.castSucc hdr (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk (p.boxes.map (Source.factors p.factors)) p.rows p.reports =
      CellSparse.Directory.mk (((G₀).cellBoxes c.castSucc).map (Source.factors fs)) ((G₀).cellRecords c.castSucc)
        ((G₀).reports c.castSucc)
    simp only [p,shape.boxes,shape.records,shape.reports,originalTables]
  have target := placed.trans canonical
  rw [reportFields.2] at target
  have privateBits := (shape.privateWires c.castSucc).trans reportFields.1
  change CellInput.mk (BottomReports.appendRows p.directory _) (places c.castSucc).privateWires field.values = _
  rw [target,privateBits,restored]
  rfl

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end
