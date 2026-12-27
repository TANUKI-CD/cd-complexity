-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedFrozenOldPorts
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.GeometryFrameEncoding
import OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.PackedBottomScalarWiring
import OAI.Computability.BorderVNP.PackedHistoryEvaluation

-- OAI/Computability/BorderVNP/PackedInheritedProfileObserve.lean
section

/-! # Intrinsic profile observations on every finite bank

At birth the complete native site returns its empty observation list exactly
when the guessed work equals the canonical padded word and the actual sewn
factor is one. The physical wires are read from the tail of the intrinsic bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite BankJoint BankCircuit BankPacket CellSparse CellAddresses
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (a : S)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "v₀" => seedSite e p bin perm positive first q a
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "orig₀" => originSite e p bin perm positive first q a siteID edgeID portID
local notation3 "pack₀" => output e p bin perm positive first q

/-- The unique intrinsic origin staging vector determined by the physical assignment. -/
noncomputable def originWork (y : (G₀).Assignment) : Fin ((orig₀).work) → Bool :=
  fun k => paddedBank (originLayout (Fin D × Bool) j₀ e.count)
    (fun u i l => finTwoEquiv (selectors e p bin perm positive first q a y u i l)) k.val

variable (ext : Ports bits) (bank : ℕ → Bool)

/-- The physical three-block origin semantics gives the native finite-bank observation. -/
theorem origin_observe :
    let v := v₀ (.inl ())
    let y := (cellView G₀ work₀ bank).wires edgeID portID v
    (orig₀).observe bank = if (fun k : Fin ((orig₀).work) => bank k.val) =
      originWork e p bin perm positive first q a siteID edgeID portID y ∧
      (G₀).read (pack₀).table y ext v = 1 then some [] else none := by
  intro v y
  let W := cellView G₀ work₀ bank
  have hl := origin_local e p bin perm positive first q a siteID edgeID portID bank (W.read v)
    (fun _ h => (view_read G₀ v work₀ bank h).symm)
  have h := physical_origin_iff e p bin perm positive first q a id work₀ siteID edgeID portID (fun _ => 0) W [] ext rfl
  dsimp only at h
  have hv : (∀ r ∈ (orig₀).rows,r.Valid [] (W.read v)) ↔
      (fun k : Fin ((orig₀).work) => bank k.val) = originWork e p bin perm positive first q a siteID edgeID portID y ∧
        (G₀).read (pack₀).table y ext v = 1 := by
    simp only [originSite,Site.rows,List.reverse_cons,List.reverse_nil,List.nil_append,List.flatten_cons,List.flatten_nil,
      List.append_nil]
    apply h.trans
    apply and_congr_left'
    have hk := view_stage G₀ v work₀ siteID (profile_empty e p bin perm positive first q a (.inl ())) bank
    constructor
    · intro hwork
      funext k
      exact (hk k).symm.trans (hwork k)
    · intro hwork k
      exact (hk k).trans (congrFun hwork k)
  rw [hl,observe_empty_boxes _ rfl]
  by_cases hc : ∀ r ∈ (orig₀).rows,r.Valid [] (W.read v)
  · rw [ite_eq_left hc,ite_eq_left (hv.mp hc)]
  · rw [ite_eq_right hc,ite_eq_right (mt hv.mpr hc)]

variable (binName : S → ℕ)
local notation3 "term₀" => terminalSite e p bin perm positive first q a siteID edgeID portID binName

/-- The true gathered hook word and the physical bank cables determine the terminal work vector. -/
noncomputable def terminalWork (t : Fin D × Bool) (y : (G₀).Assignment) : Fin ((term₀ t).work) → Bool :=
  fun k => paddedBank (terminalLayout j₀ m (q a).val)
    (terminalData (q a).val (selectors e p bin perm positive first q a y t)
      (feederBlocks e p bin perm positive first q a y t)
      ((bundle p.layout bin perm m positive a).gather (cuts e p bin perm positive first q a y) t)) k.val

/-- The intrinsic terminal checks exactly its unique work vector and sewn physical factor. -/
theorem terminal_observe (t : Fin D × Bool) :
    let v := v₀ (.inr (.inl t))
    let y := (cellView G₀ work₀ bank).wires edgeID portID v
    (term₀ t).observe bank = if (fun k : Fin ((term₀ t).work) => bank k.val) =
      terminalWork e p bin perm positive first q a siteID edgeID portID binName t y ∧
      (G₀).read (pack₀).table y ext v = 1 then some [] else none := by
  intro v y
  let W := cellView G₀ work₀ bank
  have hl := terminal_local e p bin perm positive first q a siteID edgeID portID binName t bank (W.read v)
    (fun _ h => (view_read G₀ v work₀ bank h).symm)
  have h := physical_terminal_iff e p bin perm positive first q a id work₀ siteID edgeID portID (fun _ => 0) W []
    ext binName (fun _ => 0) t rfl
  dsimp only at h
  have hv : (∀ r ∈ (term₀ t).rows,r.Valid [] (W.read v)) ↔
      (fun k : Fin ((term₀ t).work) => bank k.val) = terminalWork e p bin perm positive first q a siteID edgeID portID binName t y ∧
        (G₀).read (pack₀).table y ext v = 1 := by
    simp only [terminalSite,Site.rows,List.reverse_cons,List.reverse_nil,List.nil_append,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.forall_mem_append]
    rw [hookRows_valid_iff e p bin perm positive first q a siteID edgeID portID binName (fun _ => 0)]
    apply h.trans
    apply and_congr_left'
    have hk := view_stage G₀ v work₀ siteID (profile_empty e p bin perm positive first q a (.inr t)) bank
    constructor
    · intro hwork
      funext k
      exact (hk k).symm.trans (hwork k)
    · intro hwork k
      exact (hk k).trans (congrFun hwork k)
  rw [hl,observe_empty_boxes _ rfl]
  by_cases hc : ∀ r ∈ (term₀ t).rows,r.Valid [] (W.read v)
  · rw [ite_eq_left hc,ite_eq_left (hv.mp hc)]
  · rw [ite_eq_right hc,ite_eq_right (mt hv.mpr hc)]

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnWireFragments.lean
section

/-! # Public gates for the retained wire intervals of exterior sewing

Every old cable has two potential sparse rows. A live, positive-width cable
contributes at each incident site, with a single source row for a self-loop.
The two singleton scans supply its local start before and after sewing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing PackedHistogram CellAddressCircuit CellAddressViews Inherited ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open private eqWord eqWord_eval eqWord_size from OAI.Computability.BorderVNP.GeometryFrameEncoding
open private zero_value from OAI.Computability.BorderVNP.ShortenPublicRelative
open scoped Classical

/-- Stable raw slot of an old row and its endpoint selector. The true selector denotes the source. -/
def ordinal {m : ℕ} : (Fin m × Bool) ≃ Fin (2*m) :=
  ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm m 2))

variable {s m n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (before : Fields s m n C w k w σ) (after : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)

private abbrev Pins (τ : Type) (s m n M N w : ℕ) :=
  τ ⊕ ((View s m n s × Fin w) ⊕ (View s M N s × Fin w))

private noncomputable def starts : Frame τ (Pins τ s m n M N w) :=
  (parallelFrame ((Views.frame before).subst (Frame.initial old)) (Views.frame after)).withInput

private def ptr (i : Fin m) (src : Bool) (j : Fin w) : Expr (Pins τ s m n M N w) :=
  .input (.inl (old (before.ptr (Layer.edgeEnd i src) j)))

private def width (i : Fin m) (j : Fin w) : Expr (Pins τ s m n M N w) :=
  .input (.inl (old (before.edgeWidth i j)))

private def live (i : Fin m) (src : Bool) : Expr (Pins τ s m n M N w) :=
  let nonzero := .not (eqWord (width before old i) (fun _ => .const false))
  let keep := if src then .const true else .not (eqWord (ptr before old i true) (ptr before old i false))
  .and (.input (.inl (old (present i)))) (.and nonzero keep)

private def select (i : Fin m) (src : Bool) : Fragment.Column w → Expr (Pins τ s m n M N w)
  | .inl false => live before old present i src
  | .inl true => .const true
  | .inr (field,j) =>
    match field.val with
    | 0 => ptr before old i src j
    | 1 => .input (.inr (.inl (.inl (Layer.edgeEnd i src),j)))
    | 2 => width before old i j
    | _ => .input (.inr (.inr (.inl (Layer.edgeEnd (retained i) src),j)))

/-- Executable four-word rows on the actual old and sewn cable tables. -/
noncomputable def frame : Frame τ (Fragment.Pin (2*m) w) :=
  (starts before after old).step fun z => select before old present retained (ordinal.symm z.1).1 (ordinal.symm z.1).2 z.2

private theorem raw {x : τ → Bool} (z : τ) : (starts before after old).eval x (.inl z) = x z :=
  Frame.withInput_eval_inl ..

/-- The flags test actual occupancy, positive width and distinct endpoint pointers. -/
theorem frame_active (x : τ → Bool) (i : Fin m) (src : Bool) :
    Fragment.active ((frame before after old present retained).eval x) (ordinal (i,src)) = true ↔
    x (old (present i)) = true ∧ 0 < value (x ∘ old ∘ before.edgeWidth i) ∧
    (src=true ∨ value (x ∘ old ∘ before.ptr (Layer.edgeEnd i true)) ≠ value (x ∘ old ∘ before.ptr (Layer.edgeEnd i false))) := by
  let z := (starts before after old).eval x
  have ptrEq : (eqWord (ptr (M := M) (N := N) before old i true) (ptr before old i false)).eval z = true ↔
      value (x ∘ old ∘ before.ptr (Layer.edgeEnd i true)) = value (x ∘ old ∘ before.ptr (Layer.edgeEnd i false)) := by
    rw [eqWord_eval]
    simp only [wordValue,ptr,StatementCircuit.Expr.eval,z,raw,Function.comp_def]
  have zeroEq : (eqWord (width (M := M) (N := N) before old i) (fun _ => .const false)).eval z = true ↔
      value (x ∘ old ∘ before.edgeWidth i) = 0 := by
    rw [eqWord_eval]
    simp only [wordValue,width,StatementCircuit.Expr.eval,z,raw,Function.comp_def,zero_value]
  cases src <;> simp [Fragment.active,frame,select,live,StatementCircuit.Expr.eval,raw,z,←Bool.not_eq_true,ptrEq,zeroEq,Nat.pos_iff_ne_zero]

/-- The four decoded scalar fields use the raw owner pointer, the old and new
singleton incidence starts, and the live old word width. -/
theorem frame_parse (x : τ → Bool) (i : Fin m) (src : Bool) :
    Fragment.parse ((frame before after old present retained).eval x) (ordinal (i,src)) =
      ⟨value (x ∘ old ∘ before.ptr (Layer.edgeEnd i src)),
        ⟨value (fun j => (Views.frame before).eval (x ∘ old) (.inl (Layer.edgeEnd i src),j)),
         value (x ∘ old ∘ before.edgeWidth i),
         some (value (fun j => (Views.frame after).eval x (.inl (Layer.edgeEnd (retained i) src),j)))⟩⟩ := by
  have projection : (Frame.initial old).eval x = x ∘ old := funext (Frame.initial_eval old x)
  simp [Fragment.parse,Fragment.parseRow,Fragment.word,frame,select,ptr,width,starts,StatementCircuit.Expr.eval,projection,Function.comp_def]

/-- The only additional gates after the two scans are the word comparisons and sparse output pins. -/
theorem frame_size :
    (frame before after old present retained).size ≤ (Views.frame before).size+(Views.frame after).size+
      (2*m)*(2+4*w)*(60*w+20) := by
  have cmp {u v : Fin w → Expr (Pins τ s m n M N w)} (hu : ∀ j, (u j).size ≤ 1) (hv : ∀ j, (v j).size ≤ 1) :=
    eqWord_size u v hu hv
  have bound (i : Fin m) (b : Bool) : (live (M := M) (N := N) before old present i b).size ≤ 60*w+20 := by
    have p := cmp (u := ptr before old i true) (v := ptr before old i false) (fun _ => le_rfl) (fun _ => le_rfl)
    have z := cmp (u := width before old i) (v := fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
    cases b <;> simp only [live,Bool.false_eq_true,ite_false,ite_true,StatementCircuit.Expr.size] <;> omega
  have all (z : Fragment.Pin (2*m) w) :
      (select before old present retained (ordinal.symm z.1).1 (ordinal.symm z.1).2 z.2 :
        Expr (Pins τ s m n M N w)).size ≤ 60*w+20 := by
    rcases z with ⟨i,b|⟨f,j⟩⟩
    · cases b
      · exact bound _ _
      · simp [select,StatementCircuit.Expr.size]
    · fin_cases f <;> simp [select,ptr,width,StatementCircuit.Expr.size]
  have h := Frame.step_size_le (starts before after old) _ (60*w+20) all
  simpa only [frame,starts,Frame.withInput_size,parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add,
    Fragment.Pin,Fragment.Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,Nat.mul_assoc] using h

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnWireRoster.lean
section

/-! # The true old-wire incidence roster in the exterior sewing fragment rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Inherited CellAddressCircuit CellAddressPhysical ParseBatchSort
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D : ℕ} {A : Type} {bits : A → ℕ} (L : Network D A bits)

/-- One live source interval for each positive-width old cable at a physical site. -/
abbrev Incidences := Σ v : L.Site, {z : Incident L v // 0 < L.width z.val}

variable {m : ℕ} (edgeID : L.Edge ↪ Fin m)

/-- The source owns a loop's unique row. Every other cable has two distinct physical ends. -/
noncomputable def index (a : Incidences L) : Fin (2*m) :=
  ordinal (edgeID a.2.val.val,decide (L.src a.2.val.val = a.1))

/-- Different positive physical incidences get different source slots. -/
theorem index_injective : Function.Injective (index L edgeID) := by
  rintro ⟨v,⟨⟨e,he⟩,we⟩⟩ ⟨u,⟨⟨f,hf⟩,wf⟩⟩ eq
  have pair := ordinal.injective eq
  have ef : e=f := edgeID.injective (congrArg Prod.fst pair)
  subst f
  have side : decide (L.src e=v) = decide (L.src e=u) := congrArg Prod.snd pair
  have loc : v=u := by
    by_cases h : L.src e=v
    · have h' : L.src e=u := of_decide_eq_true (side.symm.trans (decide_eq_true h))
      exact h.symm.trans h'
    · have h' : L.src e≠u := of_decide_eq_false (side.symm.trans (decide_eq_false h))
      exact (he.resolve_left h).symm.trans (hf.resolve_left h')
  subst u
  rfl

variable {s n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C w k w σ) (B : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)
variable (siteID : L.Site ↪ Fin s) (portID : A ↪ Fin n) (x : τ → Bool)
variable (beforeOK : Views.EndpointData L F siteID edgeID portID (x ∘ old))
variable (occupied : ∀ i, x (old (present i)) = true ↔ i ∈ Set.range edgeID)

include beforeOK occupied in
/-- The active set of the actual sparse gate frame is precisely the image of the
positive physical incidences, including on padded directories with empty slots. -/
theorem active_range (i : Fin (2*m)) :
    Fragment.active ((frame F B old present retained).eval x) i = true ↔ i ∈ Set.range (index L edgeID) := by
  obtain ⟨⟨a,src⟩,rfl⟩ := ordinal.surjective i
  rw [frame_active]
  constructor
  · rintro ⟨occ,pos,side⟩
    obtain ⟨e,rfl⟩ := (occupied a).mp occ
    have hp : 0<L.width e := (beforeOK.edge e) ▸ pos
    cases src with
    | true => exact ⟨⟨L.src e,⟨⟨e,Or.inl rfl⟩,hp⟩⟩,by simp [index]⟩
    | false =>
      have unequal := side.resolve_left (by decide)
      have diff : L.src e ≠ L.dst e := by
        intro h
        apply unequal
        change value ((x ∘ old) ∘ F.ptr (.inl (.inl (edgeID e)))) =
          value ((x ∘ old) ∘ F.ptr (.inl (.inr (edgeID e))))
        rw [beforeOK.src,beforeOK.dst,h]
      exact ⟨⟨L.dst e,⟨⟨e,Or.inr rfl⟩,hp⟩⟩,by simp [index,diff]⟩
  · rintro ⟨⟨v,⟨⟨e,hv⟩,hp⟩⟩,eq⟩
    have same := ordinal.injective eq
    have ea : edgeID e=a := congrArg Prod.fst same
    have sa : decide (L.src e=v)=src := congrArg Prod.snd same
    subst a
    subst src
    refine ⟨(occupied _).mpr ⟨e,rfl⟩,(beforeOK.edge e).symm ▸ hp,?_⟩
    by_cases hs : L.src e=v
    · exact Or.inl (decide_eq_true hs)
    · right
      have hd := hv.resolve_left hs
      change value ((x ∘ old) ∘ F.ptr (.inl (.inl (edgeID e)))) ≠ value ((x ∘ old) ∘ F.ptr (.inl (.inr (edgeID e))))
      rw [beforeOK.src,beforeOK.dst]
      exact fun h => hs ((siteID.injective (F.sites.injective (Fin.ext h))).trans hd)

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnWireImage.lean
section

/-! # Exact physical cable intervals in the actual exterior-sewn directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Inherited CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C k w : ℕ} {A : Type} [Fintype A] {bits : A → ℕ} (L : Network D A bits)
variable (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m) (portID : A ↪ Fin n)
variable {σ : Type} [Fintype σ] (F : Fields s m n C w k w σ) (p : Params) (name : ℕ → ℕ → ℕ)
variable (present : Fin m → σ)

/-- The stable appended cable rectangle begins after all retained cable slots. -/
def retainedRow (m extra : ℕ) (i : Fin m) : Fin (m+extra) := finSumFinEquiv (.inl i : Fin m ⊕ Fin extra)

/-- The public four-word fragment rows on the concrete pre-sew and appended post-sew fields. -/
noncomputable def sewnFrame : Frame (σ ⊕ Bool) (Fragment.Pin (2*m) w) :=
  frame F (FieldExport.fields F p name) Sum.inl present (retainedRow m p.slots)

variable (hp : p.Valid) {P : Type} (lane : P ↪ Σ a, Fin (bits a))
variable {physical : PublicPort p.R p.processors p.literal p.link ≃ P}
variable (hosts : BlockHosts (FineView.layout L lane) physical p.g)
variable (x : σ ⊕ Bool → Bool)
variable (pre : Views.EndpointData L F siteID edgeID portID (x ∘ Sum.inl))
variable (post : Views.EndpointData (finalLayout p hosts) (FieldExport.fields F p name)
    siteID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding x)
variable (oldFit : ∀ v, incoming L v < 2^w) (newFit : ∀ v, incoming (finalLayout p hosts) v < 2^w)

local notation3 (prettyPrint := false) "interval" => wireInterval L lane hosts.bundle (fun _ : FreeBlock p.R p.sites => p.g)
  hosts.groupOwner edgeID portID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding

include pre post oldFit newFit in
/-- At its genuine row the decoded fragment is exactly the old cable's affine interval,
with the source ordinal taken at the same site's new sparse cable slot. -/
theorem sewn_parse (v : L.Site) (z : Incident L v) :
    Fragment.parse ((sewnFrame F p name present).eval x) (ordinal (edgeID z.val,decide (L.src z.val=v))) =
      ⟨(F.sites (siteID v)).val,interval v z⟩ := by
  let src := decide (L.src z.val=v)
  let output := finalLayout p hosts
  let rows := mergedEdges p hp edgeID
  let newWire : Incident output v := ⟨.inl z.val,z.property⟩
  have oldStart := Views.incident_value L F siteID edgeID portID pre oldFit v z
  have newStart := Views.incident_value output (FieldExport.fields F p name) siteID rows finProdFinEquiv.toEmbedding
    post newFit v newWire
  have owner : value ((x ∘ Sum.inl) ∘ F.ptr (Layer.edgeEnd (edgeID z.val) src)) = (F.sites (siteID v)).val := by
    by_cases h : L.src z.val=v
    · simpa only [src,h,decide_true,Layer.edgeEnd,ite_true] using (pre.src z.val).trans (congrArg (fun u => (F.sites (siteID u)).val) h)
    · simpa only [src,h,decide_false,Layer.edgeEnd,Bool.false_eq_true,ite_false] using (pre.dst z.val).trans
        (congrArg (fun u => (F.sites (siteID u)).val) (z.property.resolve_left h))
  have moved : rows newWire.val = retainedRow m p.slots (edgeID z.val) := rfl
  change value (fun j => (Views.frame (FieldExport.fields F p name)).eval x
    (.inl (Layer.edgeEnd (rows newWire.val) src),j)) = wireStart output rows finProdFinEquiv.toEmbedding v newWire at newStart
  rw [moved] at newStart
  rw [sewnFrame,frame_parse]
  change Fragment.Parsed.mk (value ((x ∘ Sum.inl) ∘ F.ptr (Layer.edgeEnd (edgeID z.val) src)))
    ⟨value (fun j => (Views.frame F).eval (x ∘ Sum.inl) (.inl (Layer.edgeEnd (edgeID z.val) src),j)),
     value ((x ∘ Sum.inl) ∘ F.edgeWidth (edgeID z.val)),some (value (fun j => (Views.frame (FieldExport.fields F p name)).eval x
      (.inl (Layer.edgeEnd (retainedRow m p.slots (edgeID z.val)) src),j)))⟩ = _
  rw [owner,oldStart,pre.edge,newStart]
  rfl

private theorem projected {n w : ℕ} (y : Fragment.Pin n w → Bool) (v : ℕ) :
    Fragment.siteRuns v (Fragment.list y) =
      ((List.finRange n).filter (fun i => Fragment.active y i && decide ((Fragment.parse y i).site=v))).map
        (fun i => (Fragment.parse y i).run) := by
  unfold Fragment.siteRuns Fragment.list
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    cases h : Fragment.active y i <;> by_cases hs : (Fragment.parse y i).site=v <;> simp [h,hs,ih]

variable (live : ∀ i, x (.inl (present i)) = true ↔ i ∈ Set.range edgeID)

include pre post oldFit newFit live in
/-- Filtering the actual enabled rows at one named site gives precisely its positive-width
old cable intervals in any duplicate-free enumeration of that site's true incident cables. -/
theorem sewn_siteRuns (v : L.Site) (wires : List (Incident L v)) (nodup : wires.Nodup)
    (all : ∀ z, z ∈ wires) :
    (Fragment.siteRuns (F.sites (siteID v)).val (Fragment.list ((sewnFrame F p name present).eval x))).Perm
      ((wires.filter (fun z => decide (0<L.width z.val))).map (interval v)) := by
  let y := (sewnFrame F p name present).eval x
  let owner := (F.sites (siteID v)).val
  let key (z : Incident L v) := ordinal (edgeID z.val,decide (L.src z.val=v))
  let on := (List.finRange (2*m)).filter (fun i => Fragment.active y i && decide ((Fragment.parse y i).site=owner))
  let pos := wires.filter fun z => decide (0<L.width z.val)
  have unique : Function.Injective key := fun a b h => Subtype.ext (edgeID.injective (congrArg Prod.fst (ordinal.injective h)))
  have enabled := active_range L edgeID F (FieldExport.fields F p name) Sum.inl present (retainedRow m p.slots)
    siteID portID x pre live
  have parse := sewn_parse L siteID edgeID portID F p name present hp lane hosts x pre post oldFit newFit
  have mem (i) : i ∈ on ↔ i ∈ pos.map key := by
    simp only [on,List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq,List.mem_map,pos]
    constructor
    · rintro ⟨h,here⟩
      obtain ⟨⟨u,⟨z,hz⟩⟩,rfl⟩ := (enabled i).mp h
      have pz := parse u z
      have he : (F.sites (siteID u)).val = owner := (congrArg Fragment.Parsed.site pz).symm.trans here
      have eq : u=v := siteID.injective (F.sites.injective (Fin.ext he))
      subst u
      exact ⟨z,⟨all z,hz⟩,rfl⟩
    · rintro ⟨z,⟨_,hz⟩,rfl⟩
      exact ⟨(enabled (key z)).mpr ⟨⟨v,⟨z,hz⟩⟩,rfl⟩,congrArg Fragment.Parsed.site (parse v z)⟩
  have eq := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ((nodup.filter _).map unique)).mpr mem
  rw [projected]
  change (on.map (fun i => (Fragment.parse y i).run)).Perm (pos.map (interval v))
  have out := eq.map fun i => (Fragment.parse y i).run
  rw [List.map_map] at out
  exact out.trans (List.Perm.of_eq (List.map_congr_left fun z _ => congrArg Fragment.Parsed.run (parse v z)))

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnWireOwners.lean
section

/-! # Every live retained-cable fragment has a genuine terminal site owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Inherited CellAddressCircuit CellAddressPhysical ParseBatchSort
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C k w : ℕ} {A P : Type} {bits : A → ℕ} (L : Network D A bits)
variable (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m)
variable {σ : Type} [Fintype σ] (F : Fields s m n C w k w σ) (p : Params) (name : ℕ → ℕ → ℕ)
variable (present : Fin m → σ) (hp : p.Valid) (lane : P ↪ Σ a, Fin (bits a))
variable {physical : PublicPort p.R p.processors p.literal p.link ≃ P} (hosts : BlockHosts (FineView.layout L lane) physical p.g)
variable (x : σ ⊕ Bool → Bool)
variable (post : Views.EndpointData (finalLayout p hosts) (FieldExport.fields F p name)
    siteID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding x)

include post in
/-- The already represented sewn geometry identifies the site of every active old-wire
fragment. Unused rectangular slots cannot emit a fragment, since their width is zero. -/
theorem owners_of_sewn (a : Fragment.Parsed)
    (member : a ∈ Fragment.list ((sewnFrame F p name present).eval x)) :
    ∃ v, a.site = (F.sites (siteID v)).val := by
  let B := FieldExport.fields F p name
  let y := (sewnFrame F p name present).eval x
  change a ∈ (List.finRange (2*m)).filterMap (fun i => if Fragment.active y i then some (Fragment.parse y i) else none) at member
  obtain ⟨i,_,hm⟩ := List.mem_filterMap.mp member
  obtain ⟨⟨row,side⟩,rfl⟩ := ordinal.surjective i
  split at hm
  next enabled =>
    obtain rfl := Option.some.inj hm
    have live := (frame_active F B Sum.inl present (retainedRow m p.slots) x row side).mp enabled
    have occupied : row ∈ Set.range edgeID := by
      by_contra h
      have empty : retainedRow m p.slots row ∉ Set.range (mergedEdges p hp edgeID) := by
        rintro ⟨e,eq⟩
        cases e with
        | inl e => exact h ⟨e,Sum.inl.inj (finSumFinEquiv.injective eq)⟩
        | inr c =>
          have impossible : (Sum.inr (p.ordinal hp c) : Fin m ⊕ Fin p.slots) = .inl row := finSumFinEquiv.injective eq
          cases impossible
      have width := post.edgeHole _ empty
      simp only [fields,retainedRow,Equiv.symm_apply_apply,Sum.elim_inl,Function.comp_def] at width
      exact (Nat.ne_of_gt live.2.1) width
    obtain ⟨e,rfl⟩ := occupied
    have actual := frame_parse F B Sum.inl present (retainedRow m p.slots) x (edgeID e) side
    change ∃ v, (Fragment.parse y _).site = (F.sites (siteID v)).val
    have label : (Fragment.parse y (ordinal (edgeID e,side))).site = value (x ∘ Sum.inl ∘ F.ptr (Layer.edgeEnd (edgeID e) side)) :=
      congrArg Fragment.Parsed.site actual
    rw [label]
    cases side with
    | false =>
      refine ⟨L.dst e,?_⟩
      have ptr := post.dst (.inl e)
      change value (x ∘ B.ptr (.inl (.inr (finSumFinEquiv (Sum.inl (edgeID e) : Fin m ⊕ Fin p.slots))))) =
        (F.sites (siteID (L.dst e))).val at ptr
      simpa only [Layer.edgeEnd, Bool.false_eq_true, ite_false, B, fields, Equiv.symm_apply_apply,
        Sum.elim_inl,Function.comp_def] using ptr
    | true =>
      refine ⟨L.src e,?_⟩
      have ptr := post.src (.inl e)
      change value (x ∘ B.ptr (.inl (.inl (finSumFinEquiv (Sum.inl (edgeID e) : Fin m ⊕ Fin p.slots))))) =
        (F.sites (siteID (L.src e))).val at ptr
      simpa only [Layer.edgeEnd, ite_true, B, fields, Equiv.symm_apply_apply,Sum.elim_inl,Function.comp_def] using ptr
  next => cases hm

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentOwners.lean
section

/-! # Real owners of the joined exterior fragment passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork (Frame)

/-- Every enabled descriptor in the published array is the parse of an occupied slot. -/
theorem exists_slot_of_mem {n w : ℕ} {x : Pin n w → Bool} {p : Parsed} (hp : p ∈ list x) :
    ∃ i, active x i = true ∧ parse x i = p := by
  obtain ⟨i,_,eq⟩ := List.mem_filterMap.mp hp
  cases live : active x i <;> simp [live] at eq
  exact ⟨i,live,eq⟩

/-- The two physical operand arrays share the same named site keys. -/
theorem joinFrame_owners {σ V : Type} [Fintype σ] {n m w : ℕ} (left : Frame σ (Pin n w))
    (right : Frame σ (Pin m w)) (x : σ → Bool) (key : V → ℕ)
    (h₁ : ∀ p ∈ list (left.eval x), ∃ v, p.site=key v) (h₂ : ∀ p ∈ list (right.eval x), ∃ v, p.site=key v) :
    ∀ p ∈ list ((joinFrame left right).eval x), ∃ v, p.site=key v := by
  rw [joinFrame_list]
  intro p hp
  exact (List.mem_append.mp hp).elim (h₁ p) (h₂ p)

end Packing.SewnField.Fragment

namespace Packing.SewnField.WireFragments

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort Inherited
open scoped Classical

variable {D s m n M N C k w : ℕ} {A σ τ : Type} [Fintype A] [Fintype σ] [Fintype τ]
    {bits : A → ℕ} (L : Network D A bits) (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m) (portID : A ↪ Fin n)
variable (F : Fields s m n C w k w σ) (B : Fields s M N C w k w τ) (old : σ → τ)
    (present : Fin m → σ) (retained : Fin m → Fin M) (x : τ → Bool)

omit [Fintype A] in
/-- An enabled wire fragment's owner is the true old source or destination site; a
self-loop supplies just its source-end occurrence. This uses only the old incidence scan. -/
theorem owners (beforeOK : Views.EndpointData L F siteID edgeID portID (x ∘ old))
    (occupied : ∀ i, x (old (present i)) = true ↔ i ∈ Set.range edgeID) :
    ∀ a ∈ Fragment.list ((frame F B old present retained).eval x), ∃ v, a.site = (F.sites (siteID v)).val := by
  intro a ha
  obtain ⟨i,live,rfl⟩ := Fragment.exists_slot_of_mem ha
  obtain ⟨⟨v,⟨e,_⟩⟩,rfl⟩ := (active_range L edgeID F B old present retained siteID portID x beforeOK occupied i).mp live
  refine ⟨v,?_⟩
  rw [index,frame_parse]
  by_cases src : L.src e.val=v
  · simpa only [src,decide_true,Layer.edgeEnd,ite_true,Function.comp_def] using
      (beforeOK.src e.val).trans (congrArg (fun u => (F.sites (siteID u)).val) src)
  · simpa only [decide_eq_false src,Layer.edgeEnd,Bool.false_eq_true,ite_false,Function.comp_def] using
      (beforeOK.dst e.val).trans (congrArg (fun u => (F.sites (siteID u)).val) (e.property.resolve_left src))

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnFieldUnique.lean
section

/-! # Uniqueness of source lanes under concatenation of sparse staging descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical

/-- A source ordinal belongs to this row's half-open old interval. -/
def Interval.Hits (p : Interval) (k : ℕ) : Prop := p.oldStart ≤ k ∧ k < p.oldStart+p.width

/-- Two descriptor occurrences share no original lane. This includes empty rows at any offset. -/
def Interval.Separate (p q : Interval) : Prop := ∀ k, p.Hits k → q.Hits k → False

/-- A separated cover selects exactly one physical list index, even when some descriptors
are empty or have equal source fields. -/
theorem Covers.unique_index {old next : ℕ} {xs : List Interval} {read : Fin old → Option (Fin next)}
    (covered : Covers xs read) (disjoint : xs.Pairwise Interval.Separate) (k : Fin old) :
    ∃! i : Fin xs.length, (xs.get i).Hits k.val := by
  obtain ⟨p,hp,j,hj,hk⟩ := covered.covers k
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp hp
  have hit : (xs.get i).Hits k.val := by rw [eq]; unfold Interval.Hits; omega
  refine ⟨i,hit,?_⟩
  intro a ha
  rcases lt_trichotomy a i with h|h|h
  · exact False.elim ((List.pairwise_iff_get.mp disjoint a i h) _ ha hit)
  · exact h
  · exact False.elim ((List.pairwise_iff_get.mp disjoint i a h) _ hit ha)

/-- Filtering the reservations with zero physical width preserves the source map. -/
theorem Covers.keep_positive {old next : ℕ} {xs : List Interval} {read : Fin old → Option (Fin next)}
    (covered : Covers xs read) : Covers (xs.filter (fun p => decide (0 < p.width))) read := by
  refine ⟨fun p hp => covered.oldFit p (List.mem_filter.mp hp).1,
    fun p hp => covered.newFit p (List.mem_filter.mp hp).1,
    fun p hp => covered.agrees p (List.mem_filter.mp hp).1,?_⟩
  intro k
  obtain ⟨p,hp,j,hj,eq⟩ := covered.covers k
  exact ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true (Nat.zero_lt_of_lt hj)⟩,j,hj,eq⟩

/-- Relocating all rows by the same base preserves disjointness. -/
theorem Interval.Separate.atOffset {p q : Interval} (h : p.Separate q) (base : ℕ) :
    (SewnField.atOffset base p).Separate (SewnField.atOffset base q) := by
  intro k ha hb
  change base+p.oldStart ≤ k ∧ k < base+p.oldStart+p.width at ha
  change base+q.oldStart ≤ k ∧ k < base+q.oldStart+q.width at hb
  exact h (k-base) (by unfold Interval.Hits; omega) (by unfold Interval.Hits; omega)

/-- Assemble independently ordered source words. Their physical bases must identify a unique
word for every shared ordinal. Each word's internal row order is unrestricted. -/
theorem offsetBlocks_separate {ι : Type*} [Fintype ι] (width start : ι → ℕ) (chunks : ι → List Interval)
    (within : ∀ a p, p ∈ chunks a → p.oldStart+p.width ≤ width a)
    (unique : ∀ a b (i : Fin (width a)) (j : Fin (width b)), start a+i.val = start b+j.val → a=b)
    (each : ∀ a, (chunks a).Pairwise Interval.Separate) :
    (Finset.univ.toList.flatMap fun a => (chunks a).map (atOffset (start a))).Pairwise Interval.Separate := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => List.pairwise_map.mpr ((each a).imp fun h => h.atOffset _),?_⟩
  apply (Finset.univ.nodup_toList : (Finset.univ : Finset ι).toList.Pairwise (·≠·)).imp
  intro a b ne p hp q hq k hk hl
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp hp
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hq
  have pc := within a p pm
  have qc := within b q qm
  change start a+p.oldStart ≤ k ∧ k < start a+p.oldStart+p.width at hk
  change start b+q.oldStart ≤ k ∧ k < start b+q.oldStart+q.width at hl
  exact ne (unique a b ⟨k-start a,by omega⟩ ⟨k-start b,by omega⟩ (by simp only; omega))

/-- The copy-major grouping of physical rows is disjoint on the whole old port word. -/
theorem copyIntervals_separate {copies width : ℕ} (chunks : Fin copies → List Interval)
    (within : ∀ a p, p ∈ chunks a → p.oldStart+p.width ≤ width) (each : ∀ a, (chunks a).Pairwise Interval.Separate) :
    (copyIntervals copies width chunks).Pairwise Interval.Separate := by
  apply offsetBlocks_separate (fun _ => width) (fun a => a.val*width) chunks within _ each
  intro a b i j h
  have eq : finProdFinEquiv (a,i) = finProdFinEquiv (b,j) := Fin.ext (by
    change i.val+width*a.val = j.val+width*b.val
    simpa only [Nat.add_comm,Nat.mul_comm] using h)
  exact congrArg Prod.fst (finProdFinEquiv.injective eq)

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnPortWordDisjoint.lean
section

/-! # Distinct physical cable and grouped-port input intervals at one real sewn site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (v : N.Site)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port v

local notation "wr" => wireInterval N lane B gw owner oldEdge oldPort edge port v
local notation "pr" => portStart N oldEdge oldPort v

omit [Fintype P] in
/-- The source enumeration distinguishes both ends at distinct hosts, one incidence for a
loop, and all attached grouped words. Translating their internal fragments to this same
old ordinal numbering gives pairwise disjoint descriptors over the entire site. -/
theorem port_words_separate (chunks : Attached N v → List Interval)
    (within : ∀ a q, q ∈ chunks a → q.oldStart+q.width ≤ width a.val)
    (separate : ∀ a, (chunks a).Pairwise Interval.Separate) :
    ((Finset.univ.toList.map wr) ++ (Finset.univ.toList.flatMap fun a => (chunks a).map (atOffset (pr a)))).Pairwise
      Interval.Separate := by
  have wireHit (e : Incident N v) (k : ℕ) (hit : (wr e).Hits k) :
      ∃ i : Fin (N.width e.val), (ord (.inl ⟨e,i⟩)).val = k := by
    let start := wireStart N oldEdge oldPort v e
    change start ≤ k ∧ k < start+N.width e.val at hit
    refine ⟨⟨k-start,by omega⟩,?_⟩
    rw [wireOrdinal]
    change start+(k-start)=k
    omega
  have attachedHit (a : Attached N v) (q : Interval) (hq : q ∈ chunks a) (k : ℕ)
      (hit : (atOffset (pr a) q).Hits k) :
      ∃ i : Fin (width a.val), (ord (.inr ⟨a,i⟩)).val = k := by
    let start := pr a
    change start+q.oldStart ≤ k ∧ k < start+q.oldStart+q.width at hit
    have cap := within a q hq
    refine ⟨⟨k-start,by omega⟩,?_⟩
    rw [portOrdinal]
    change start+(k-start)=k
    omega
  apply List.pairwise_append.mpr
  constructor
  · apply List.pairwise_map.mpr
    apply (Finset.univ.nodup_toList : (Finset.univ : Finset (Incident N v)).toList.Pairwise (·≠·)).imp
    intro a b ne k ha hb
    obtain ⟨i,ai⟩ := wireHit a k ha
    obtain ⟨j,bj⟩ := wireHit b k hb
    have eq := (ord).injective (Fin.ext (ai.trans bj.symm))
    exact ne (congrArg Sigma.fst (Sum.inl.inj eq))
  constructor
  · apply offsetBlocks_separate (fun a : Attached N v => width a.val) pr chunks within _ separate
    intro a b i j eq
    have ordEq := (portOrdinal N oldEdge oldPort v a i).trans (eq.trans (portOrdinal N oldEdge oldPort v b j).symm)
    exact congrArg Sigma.fst (Sum.inr.inj ((ord).injective (Fin.ext ordEq)))
  · intro a ha b hb k h₁ h₂
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,_,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨q,hm,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,eq₁⟩ := wireHit e k h₁
    obtain ⟨j,eq₂⟩ := attachedHit p q hm k h₂
    cases (ord).injective (Fin.ext (eq₁.trans eq₂.symm))

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalTileFree.lean
section

/-! # Convexity of the free literal and pin lanes within one initial block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

variable {R r w link g : ℕ}
local notation "stride" => 2*w+R*link

private theorem free_outside (f : FreePort R r w) (p : Fin r) :
    (teamOrdinal (port R r w link g (.inl f))).val < p.val*stride+w ∨
    p.val*stride+w+R*link ≤ (teamOrdinal (port R r w link g (.inl f))).val := by
  obtain ⟨u,t,z⟩ := f
  have before (h : t < p) : (t.val+1)*stride ≤ p.val*stride :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
  have after (h : p < t) : (p.val+1)*stride ≤ t.val*stride :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
  rcases z with z | z
  · change (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inl z)))).val < _ ∨ _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inl z)))).val
    rw [publicPortEquiv_literal,teamOrdinal_val]
    dsimp only
    have hz := z.isLt
    rcases lt_trichotomy t p with h | rfl | h
    · have hb := before h; rw [Nat.succ_mul] at hb; omega
    · omega
    · have hb := after h; rw [Nat.succ_mul] at hb; omega
  · change (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inr z)))).val < _ ∨ _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inr z)))).val
    rw [publicPortEquiv_pin,teamOrdinal_val]
    dsimp only
    have hz := z.isLt
    rcases lt_trichotomy t p with h | rfl | h
    · have hb := before h; rw [Nat.succ_mul] at hb; omega
    · omega
    · have hb := after h; rw [Nat.succ_mul] at hb; omega

private theorem cable_inside (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    let a := (teamOrdinal (port R r w link g (.inr (s,⟨c,j⟩)))).val
    c.1.2.val*stride+w ≤ a ∧ a < c.1.2.val*stride+w+R*link := by
  change _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val ∧
    (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val < _
  rw [publicPortEquiv_exterior,teamOrdinal_val]
  have rank := Nat.mul_le_mul_right link (Nat.succ_le_of_lt (fieldRank c.1.1 s).isLt)
  rw [Nat.succ_mul] at rank
  have hj := (pieceOffset _ _ c j).isLt
  dsimp only
  omega

/-- Literal and pin ranges form at most one free run inside a tile no wider than a partner field.
The pin suffix of one processor and the literal prefix of the next use consecutive free lanes. -/
theorem free_between (small : g ≤ link) (u : Fin (R+1)) (tile : ℕ) {i j k : Fin g} (hi : i ≤ j) (hk : j ≤ k)
    (a b : FreePort R r w)
    (ha : lookup (link := link) u tile i = some (.inl a)) (hb : lookup (link := link) u tile k = some (.inl b)) :
    ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f) := by
  obtain ⟨_,eA⟩ := (lookup_some ..).mp ha
  obtain ⟨_,eB⟩ := (lookup_some ..).mp hb
  have hi' : i.val ≤ j.val := hi
  have hk' : j.val ≤ k.val := hk
  cases H : lookup (r := r) (w := w) (link := link) u tile j with
  | none =>
    have h := (lookup_none ..).mp H
    have hB := (teamOrdinal (port R r w link g (.inl b))).isLt
    omega
  | some f =>
    rcases f with f | ⟨s,c,t⟩
    · exact ⟨f,rfl⟩
    obtain ⟨_,eT⟩ := (lookup_some ..).mp H
    obtain ⟨t₁,t₂⟩ := cable_inside s c t
    obtain left | left := free_outside (link := link) (g := g) a c.1.2 <;>
      obtain right | right := free_outside (link := link) (g := g) b c.1.2
    all_goals
      have hR := (fieldRank c.1.1 s).isLt
      have cap := Nat.mul_le_mul_right link (show 1 ≤ R by omega)
      rw [Nat.one_mul] at cap
      have fit := k.isLt
      omega

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalTileRuns.lean
section

/-! # A bounded list of physical source intervals for one retained team tile

Each directed cable end is a positive affine range. The literal and pin lanes
form one free range, and the tail beyond the processor array is a zero range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical
variable {R r w link g : ℕ}

/-- Which source is used throughout one run in the original site word. -/
inductive Kind (R r w link g : ℕ)
  | zero
  | free
  | cable (side : Bool) (piece : Cables R r w link g)

/-- The genuine fine physical slot read at within-run offset `i`. Free slots use the old tile lane unchanged. -/
def Reads (u : Fin (R+1)) (tile : ℕ) (kind : Kind R r w link g) (i : ℕ) (k : Fin g) : Prop :=
  match kind with
  | .zero => lookup (r := r) (w := w) (link := link) u tile k = none
  | .free => ∃ f : FreePort R r w, lookup (link := link) u tile k = some (.inl f)
  | .cable side piece => ∃ j : Fin (cableWidth piece), j.val = i ∧
      lookup u tile k = some (.inr (side,⟨piece,j⟩))

/-- One affine or zero-clamped interval on a particular tile of the old input. -/
structure Run (R r w link g : ℕ) (u : Fin (R+1)) (tile : ℕ) where
  /-- First lane in the original grouped tile. -/
  first : ℕ
  /-- Number of consecutive original input lanes. -/
  width : ℕ
  /-- Physical source of this consecutive range. -/
  kind : Kind R r w link g
  /-- The exclusive end of the interval fits the original tile. -/
  fit : first+width ≤ g
  /-- Exact fine slot at every lane of the interval. -/
  read : ∀ i < width, ∀ k : Fin g, k.val = first+i → Reads u tile kind i k

local notation "stride" => 2*w+R*link
variable (u : Fin (R+1)) (tile : ℕ)

private theorem cable_block (hg : 0 < g) (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c))
    (hc : fieldBlock w stride link g c s = (u,tile)) :
    fieldTeam c.1.1 s = u ∧ tile*g ≤ cableStart s c+j.val ∧ cableStart s c+j.val < tile*g+g := by
  rw [fieldBlock_bit w stride link g c s j] at hc
  obtain ⟨ht,hb⟩ := Prod.mk.inj hc
  obtain ⟨hl,hr⟩ := (Nat.div_eq_iff hg).mp hb
  have he := pieceOffset_eq_start_add _ _ hg c j
  rw [he] at hl hr
  dsimp only [cableStart]
  exact ⟨ht,by omega,by omega⟩

private noncomputable def cableRun (hg : 0 < g) (s : Bool) (c : Cables R r w link g)
    (hc : fieldBlock w stride link g c s = (u,tile)) : Run R r w link g u tile := by
  have pos : 0 < cableWidth c := pieceWidth_pos _ _ c
  let last : Fin (cableWidth c) := ⟨cableWidth c-1,by omega⟩
  have team := (cable_block u tile hg s c ⟨0,pos⟩ hc).1
  have first := (cable_block u tile hg s c ⟨0,pos⟩ hc).2.1
  have endFit := (cable_block u tile hg s c last hc).2.2
  simp only [Nat.add_zero] at first
  change cableStart s c+(cableWidth c-1) < tile*g+g at endFit
  refine ⟨cableStart s c-tile*g,cableWidth c,.cable s c,by omega,?_⟩
  intro i hi k hk
  refine ⟨⟨i,hi⟩,rfl,(lookup_some ..).mpr ⟨(cable_team s c _).trans team,?_⟩⟩
  rw [cable_ordinal hg]
  dsimp only
  omega

private noncomputable def freeSet : Finset (Fin g) :=
  Finset.univ.filter (fun j => ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f))

private theorem free_mem (j : Fin g) :
    j ∈ freeSet (r := r) (w := w) (link := link) u tile ↔
      ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f) := by simp [freeSet]

private noncomputable def freeRun (small : g ≤ link) : Run R r w link g u tile := by
  let S := freeSet (r := r) (w := w) (link := link) (g := g) u tile
  by_cases pos : S.Nonempty
  · let lo := S.min' pos
    let hi := S.max' pos
    have sorted : lo.val ≤ hi.val := S.min'_le_max' pos
    have bound := hi.isLt
    refine ⟨lo.val,hi.val+1-lo.val,.free,by omega,?_⟩
    intro i fit k eqn
    obtain ⟨a,ha⟩ := (free_mem u tile lo).mp (S.min'_mem pos)
    obtain ⟨b,hb⟩ := (free_mem u tile hi).mp (S.max'_mem pos)
    exact free_between small u tile (show lo.val ≤ k.val by omega) (show k.val ≤ hi.val by omega) a b ha hb
  · exact ⟨0,0,.free,by omega,fun i hi => (Nat.not_lt_zero i hi).elim⟩

private theorem freeRun_covers (small : g ≤ link) (k : Fin g) (f : FreePort R r w)
    (h : lookup (link := link) u tile k = some (.inl f)) :
    let q := freeRun (r := r) (w := w) u tile small
    ∃ i < q.width, k.val = q.first+i := by
  let S := freeSet (r := r) (w := w) (link := link) (g := g) u tile
  have hm : k ∈ S := (free_mem u tile _).mpr ⟨f,h⟩
  have pos : S.Nonempty := ⟨k,hm⟩
  have lo : (S.min' pos).val ≤ k.val := S.min'_le k hm
  have hi : k.val ≤ (S.max' pos).val := S.le_max' k hm
  dsimp only [S] at pos lo hi
  simp only [freeRun,dite_eq_left pos]
  exact ⟨k.val-(S.min' pos).val,by dsimp only [S]; omega,by dsimp only [S]; omega⟩

private def zeroRun : Run R r w link g u tile := by
  let a := min g (r*stride-tile*g)
  have fit : a ≤ g := min_le_left ..
  refine ⟨a,g-a,.zero,by omega,?_⟩
  intro i hi k hk
  apply (lookup_none ..).mpr
  dsimp only [a] at *
  omega

private def ends := Finset.univ.filter fun x : Bool × Cables R r w link g => fieldBlock w stride link g x.2 x.1 = (u,tile)

/-- At most six intervals cover the whole initial tile, including a partially occupied last block. -/
noncomputable def runs (hg : 0 < g) (small : g ≤ link) : List (Run R r w link g u tile) :=
  let S := ends (r := r) (w := w) (link := link) (g := g) u tile
  zeroRun u tile :: freeRun u tile small :: S.attach.toList.map fun x =>
    cableRun u tile hg x.val.1 x.val.2 (by simpa only [S,ends,Finset.mem_filter,Finset.mem_univ,true_and] using x.property)

/-- At most four of the tile's six physical intervals are cable ends. -/
theorem runs_length (hg : 0 < g) (small : g ≤ link) :
    (runs (r := r) (w := w) u tile hg small).length ≤ 6 := by
  have bound := physical_ends_per_block (r := r) w stride link g (by omega) hg small u tile
  simp only [runs,List.length_cons,List.length_map,Finset.length_toList,Finset.card_attach]
  exact Nat.add_le_add_right (Nat.add_le_add_right bound 1) 1

/-- Every old tile lane belongs to a listed interval whose recorded source is its actual sewn input. -/
theorem runs_cover (hg : 0 < g) (small : g ≤ link) (k : Fin g) :
    ∃ q ∈ runs (r := r) (w := w) u tile hg small, ∃ i < q.width, k.val = q.first+i := by
  cases H : lookup (r := r) (w := w) (link := link) u tile k with
  | none =>
    have hn := (lookup_none ..).mp H
    refine ⟨zeroRun u tile,by simp [runs],k.val-(zeroRun (r := r) (w := w) (link := link) (g := g) u tile).first,?_,?_⟩
    all_goals dsimp only [zeroRun]; have := k.isLt; omega
  | some x =>
    rcases x with f | ⟨s,c,j⟩
    · exact ⟨freeRun u tile small,by simp [runs],freeRun_covers u tile small k f H⟩
    have hc := lookup_fieldBlock u tile k s c j H
    have member : (s,c) ∈ ends (r := r) (w := w) (link := link) (g := g) u tile := by simp [ends,hc]
    let x : ↥(ends (r := r) (w := w) (link := link) (g := g) u tile) := ⟨(s,c),member⟩
    refine ⟨cableRun u tile hg s c hc,?_,j.val,j.isLt,?_⟩
    · apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      exact ⟨x,by simp,rfl⟩
    · obtain ⟨_,hj⟩ := (lookup_some ..).mp H
      rw [cable_ordinal hg] at hj
      have first := (cable_block u tile hg s c ⟨0,pieceWidth_pos _ _ c⟩ hc).2.1
      change k.val = (cableStart s c-tile*g)+j.val
      simp only [Nat.add_zero] at first
      omega

/-- Each source kind occurs once, including the individual directed cable ends. -/
theorem runs_nodup_kind (hg : 0 < g) (small : g ≤ link) :
    ((runs (r := r) (w := w) u tile hg small).map Run.kind).Nodup := by
  let S := ends (r := r) (w := w) (link := link) (g := g) u tile
  let mark (x : ↥S) := Kind.cable (R := R) (r := r) (w := w) (link := link) (g := g) x.val.1 x.val.2
  have free : (freeRun (r := r) (w := w) u tile small).kind = .free := by
    by_cases h : (freeSet (r := r) (w := w) (link := link) (g := g) u tile).Nonempty <;> simp [freeRun,h]
  have eq : (runs (r := r) (w := w) u tile hg small).map Run.kind = .zero :: .free :: S.attach.toList.map mark := by
    simp only [runs,List.map_cons,List.map_map,free]
    rfl
  rw [eq,List.nodup_cons,List.nodup_cons]
  have inject : Function.Injective mark := by
    intro a b he
    obtain ⟨hs,hc⟩ := Kind.cable.inj he
    exact Subtype.ext (Prod.ext hs hc)
  refine ⟨?_,?_,S.attach.nodup_toList.map inject⟩ <;> simp [mark]


end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalTileRows.lean
section

/-! # Length-dependent frozen operands for reconstructing one grouped input tile

A previous group packs `copies` old teams into each of its ports. A retained free
interval uses the ordinary new team/tile port. A physical exterior interval uses
the actual appended cable ID and its genuine low or high endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

variable {R r w link g V : ℕ}

/-- The sparse directory coordinate needed by a site's interval record. -/
inductive Target
  /-- Pin the old range to zero. -/
  | zero
  /-- Copy an interval in an actual free port of the new network. -/
  | port (ordinal : ℕ)
  /-- Copy a range at the specified end of the appended cable. -/
  | wire (side : Bool) (ordinal : ℕ)
  deriving DecidableEq

/-- Numeric metadata for a single tile-copy range. All positions are relative to their respective port or edge. -/
structure CopyRow where
  /-- ID of the old grouped port in copy-group then tile order. -/
  oldPort : ℕ
  /-- Which original team within the grouped port. -/
  copy : ℕ
  /-- First original lane in the complete grouped port. -/
  oldOffset : ℕ
  /-- Number of consecutive original lanes reconstructed by this row. -/
  width : ℕ
  /-- Sparse port or wire coordinate in the sewn layout. -/
  target : Target
  /-- First lane within that new port or wire. -/
  newOffset : ℕ
  deriving DecidableEq

variable (u : Fin (R+1)) (tile : Fin V) (copies old : ℕ) (hg : 0 < g) (small : g ≤ link)
    (room : r*(2*w+R*link) ≤ V*g)

/-- Encode the physically named new cable or port in the frozen range descriptor. -/
def copyRow (q : Run R r w link g u tile.val) : CopyRow :=
  let tgt := match q.kind with
    | .zero => Target.zero
    | .free => Target.port (u.val*V+tile.val)
    | .cable s c => Target.wire s (FourSlot.pieceOrdinal old V hg small (by omega) room c).val
  let dst := match q.kind with
    | .free => q.first
    | _ => 0
  ⟨u.val/copies*V+tile.val,u.val%copies,u.val%copies*g+q.first,q.width,tgt,dst⟩

/-- The bounded frozen row list for one actual old group-port copy. -/
noncomputable def copyRows : List CopyRow :=
  (runs u tile.val hg small).map (copyRow u tile copies old hg small room)

/-- Six rows suffice even for a tile that straddles a processor boundary. -/
theorem copyRows_length : (copyRows u tile copies old hg small room).length ≤ 6 := by
  rw [copyRows,List.length_map]
  exact runs_length u tile.val hg small

/-- All encoded offsets fit the full port of the previous copy group. -/
theorem copyRow_oldFit (positive : 0 < copies) (q : Run R r w link g u tile.val) :
    let row := copyRow u tile copies old hg small room q
    row.oldOffset+row.width ≤ copies*g := by
  have fit := q.fit
  have bound := Nat.mul_le_mul_right g (Nat.succ_le_of_lt (Nat.mod_lt u.val positive))
  rw [Nat.succ_mul] at bound
  change u.val%copies*g+q.first+q.width ≤ copies*g
  omega

/-- The frozen free-port ordinal is the real port name and each offset is the authentic delivered lane. -/
theorem copyRow_free (q : Run R r w link g u tile.val) (h : q.kind = .free)
    (i : ℕ) (hi : i < q.width) (k : Fin g) (hk : k.val = q.first+i) :
    let row := copyRow u tile copies old hg small room q
    ∃ f : FreePort R r w, lookup (link := link) u tile.val k = some (.inl f) ∧
      freeLane hg room f = ⟨(u,tile),k⟩ ∧
      row.target = .port (finProdFinEquiv (u,tile)).val ∧ row.newOffset+i = k.val := by
  have read := q.read i hi k hk
  rw [h] at read
  obtain ⟨f,hf⟩ := read
  refine ⟨f,hf,lookup_free_lane hg room u tile k f hf,?_,?_⟩
  · simp only [copyRow,h,finProdFinEquiv_apply_val]
    congr 1
    ac_rfl
  · simpa only [copyRow,h] using hk.symm

/-- The appended sparse cable and its side identify the actual bit copied into the old grouped port. -/
theorem copyRow_cable (q : Run R r w link g u tile.val) (s : Bool) (c : Cables R r w link g)
    (h : q.kind = .cable s c) (i : ℕ) (hi : i < q.width) (k : Fin g) (hk : k.val = q.first+i) :
    let row := copyRow u tile copies old hg small room q
    ∃ j : Fin (cableWidth c), lookup u tile.val k = some (.inr (s,⟨c,j⟩)) ∧
      row.target = .wire s (FourSlot.pieceOrdinal old V hg small (by omega) room c).val ∧ row.newOffset+i=j.val := by
  have read := q.read i hi k hk
  rw [h] at read
  obtain ⟨j,hj,hj'⟩ := read
  exact ⟨j,hj',by simp [copyRow,h],by simp [copyRow,h,hj]⟩

/-- A zero-clamp descriptor only covers positions outside the genuine processor array. -/
theorem copyRow_zero (q : Run R r w link g u tile.val) (h : q.kind = .zero)
    (i : ℕ) (hi : i < q.width) (k : Fin g) (hk : k.val = q.first+i) :
    lookup (r := r) (w := w) (link := link) u tile.val k = none ∧ (copyRow u tile copies old hg small room q).target = .zero := by
  have read := q.read i hi k hk
  rw [h] at read
  exact ⟨read,by simp [copyRow,h]⟩

/-- The old copy-index and within-copy offset account for every original grouped input lane. -/
theorem copyRows_cover (k : Fin g) :
    ∃ q ∈ runs (r := r) (w := w) u tile.val hg small, ∃ row ∈ copyRows u tile copies old hg small room,
      row = copyRow u tile copies old hg small room q ∧ ∃ i < row.width,
        u.val%copies*g+k.val = row.oldOffset+i ∧ Reads u tile.val q.kind i k := by
  obtain ⟨q,mem,i,hi,eq⟩ := runs_cover (r := r) (w := w) u tile.val hg small k
  exact ⟨q,mem,_,List.mem_map.mpr ⟨q,mem,rfl⟩,rfl,i,hi,by change _ = _+q.first+i; omega,q.read i hi k eq⟩

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalTileDisjoint.lean
section

/-! # Nonoverlap of the frozen positive old-word fragments within a retained tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical
variable {R r w link g V : ℕ}

private def slotKind : Option (Slot R r w link g) → Kind R r w link g
  | none => .zero
  | some (.inl _) => .free
  | some (.inr (s,⟨c,_⟩)) => .cable s c

private theorem kind_read {u : Fin (R+1)} {tile : ℕ} {q : Kind R r w link g} {i : ℕ} {k : Fin g}
    (h : Reads u tile q i k) : slotKind (lookup u tile k) = q := by
  cases q with
  | zero => exact congrArg slotKind h
  | free => obtain ⟨f,e⟩ := h; exact congrArg slotKind e
  | cable s c => obtain ⟨j,_,e⟩ := h; exact congrArg slotKind e

variable (u : Fin (R+1)) (tile : Fin V) (copies old : ℕ) (hg : 0 < g) (small : g ≤ link)
    (room : r*(2*w+R*link) ≤ V*g)
local notation "rs" => runs (r := r) (w := w) u tile.val hg small

private theorem disjoint_run {a b : Run R r w link g u tile.val} (ha : a ∈ rs) (hb : b ∈ rs)
    (ne : a ≠ b) (pa : 0 < a.width) (pb : 0 < b.width) :
    a.first+a.width ≤ b.first ∨ b.first+b.width ≤ a.first := by
  by_contra! overlap
  let j := max a.first b.first
  have ja : a.first ≤ j := le_max_left ..
  have jb : b.first ≤ j := le_max_right ..
  have ja' : j < a.first+a.width := max_lt (by omega) overlap.1
  have jb' : j < b.first+b.width := max_lt overlap.2 (by omega)
  let k : Fin g := ⟨j,ja'.trans_le a.fit⟩
  have eA := kind_read (a.read (j-a.first) (by omega) k (by change j = _; omega))
  have eB := kind_read (b.read (j-b.first) (by omega) k (by change j = _; omega))
  exact ne (List.inj_on_of_nodup_map (runs_nodup_kind u tile.val hg small) ha hb (eA.symm.trans eB))

/-- Only positive-length operands are sent to the public fragment sorter. -/
noncomputable def occupiedRows : List CopyRow :=
  ((rs).filter (fun q => 0 < q.width)).map (copyRow u tile copies old hg small room)

/-- Deleting empty clamp or free runs preserves the six-row capacity. -/
theorem occupiedRows_length : (occupiedRows u tile copies old hg small room).length ≤ 6 := by
  simp only [occupiedRows,List.length_map]
  exact (List.length_filter_le ..).trans (runs_length u tile.val hg small)

/-- All enabled range operands are positive. -/
theorem occupiedRows_positive {a : CopyRow} (h : a ∈ occupiedRows u tile copies old hg small room) :
    0 < a.width := by
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp h
  change 0 < q.width
  simpa only [decide_eq_true_eq] using (List.mem_filter.mp mem).2

/-- The authentic old-port ranges are disjoint in their frozen producer order, before sorting. -/
theorem occupiedRows_disjoint : (occupiedRows u tile copies old hg small room).Pairwise fun a b =>
    a.oldOffset+a.width ≤ b.oldOffset ∨ b.oldOffset+b.width ≤ a.oldOffset := by
  rw [occupiedRows,List.pairwise_map]
  have uniq := (runs_nodup_kind (r := r) (w := w) u tile.val hg small).of_map Run.kind
  have keep := uniq.filter (fun q => decide (0 < q.width))
  apply keep.imp_of_mem
  intro a b ha hb hn
  obtain ⟨am,ap⟩ := List.mem_filter.mp ha
  obtain ⟨bm,bp⟩ := List.mem_filter.mp hb
  have e := disjoint_run u tile hg small am bm hn (of_decide_eq_true ap) (of_decide_eq_true bp)
  change u.val%copies*g+a.first+a.width ≤ u.val%copies*g+b.first ∨
    u.val%copies*g+b.first+b.width ≤ u.val%copies*g+a.first
  omega

/-- Every original lane is retained after suppression of zero-width operands. -/
theorem occupiedRows_cover (k : Fin g) :
    ∃ q ∈ rs, ∃ row ∈ occupiedRows u tile copies old hg small room,
      row = copyRow u tile copies old hg small room q ∧ ∃ i < row.width,
        u.val%copies*g+k.val = row.oldOffset+i ∧ Reads u tile.val q.kind i k := by
  obtain ⟨q,hm,i,hi,hk⟩ := runs_cover (r := r) (w := w) u tile.val hg small k
  have positive : 0 < q.width := Nat.zero_lt_of_lt hi
  refine ⟨q,hm,_,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hm,decide_eq_true positive⟩,rfl⟩,rfl,i,hi,?_,q.read i hi k hk⟩
  change u.val%copies*g+k.val = u.val%copies*g+q.first+i
  omega

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteSewnTileCovers.lean
section

/-! # At most six exterior staging intervals per original tile and copy

The true physical pieces, contiguous free region, and clamped tail of one
tile give a complete interval cover of the sparse executable site's old
input. Their source ordinals use the new physical wire and port rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site) (a : Attached N v) (i : Fin copies)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "u" => Equiv.symm tm (Prod.fst (Subtype.val a),i)
local notation "slots" => TileRuns.Slot R r literalWidth link g

local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i
local notation "tileRun" => TileRuns.Run R r literalWidth link g u (Fin.val (Prod.snd (Subtype.val a)))

/-- Convert a genuine tile fragment into its physical source interval. Empty
fragments at the upper endpoint have no source, and do not access the bank. -/
noncomputable def fragment (q : tileRun) : Interval :=
  ⟨q.first,q.width,if h : q.first<g then (readAt ⟨q.first,h⟩).map Fin.val else none⟩

local notation "fr" => fragment G hV count N h hg oldEdge oldPort edge port v a i

private theorem fragment_agrees (q : tileRun) (j : ℕ) (hj : j<q.width) (k : Fin g) (hk : k.val=q.first+j) :
    (readAt k).map Fin.val = (fr q).source.map (·+j) := by
  have fit := q.fit
  let first : Fin g := ⟨q.first,by omega⟩
  have hfirst : q.first<g := first.isLt
  rw [fragment]
  simp only [dite_eq_left hfirst]
  change (readAt k).map Fin.val = ((readAt first).map Fin.val).map (·+j)
  have r₀ := q.read 0 (by omega) first (Nat.add_zero _).symm
  have r₁ := q.read j hj k hk
  cases kind : q.kind with
  | zero =>
    rw [kind] at r₀ r₁
    rw [copyRead_zero G hV count N h hg oldEdge oldPort edge port v a i first r₀,
      copyRead_zero G hV count N h hg oldEdge oldPort edge port v a i k r₁]
    rfl
  | «free» =>
    rw [kind] at r₀ r₁
    obtain ⟨f₀,h₀⟩ := r₀
    obtain ⟨f₁,h₁⟩ := r₁
    obtain ⟨p₀,v₀,b₀⟩ := copyRead_free G hV count N h hg oldEdge oldPort edge port v a i first f₀ h₀
    obtain ⟨p₁,v₁,b₁⟩ := copyRead_free G hV count N h hg oldEdge oldPort edge port v a i k f₁ h₁
    have same : p₁ = p₀ := Subtype.ext (v₁.trans v₀.symm)
    rw [b₀,b₁,same,hk]
    simp [first,Nat.add_assoc]
  | cable side c =>
    rw [kind] at r₀ r₁
    obtain ⟨j₀,v₀,h₀⟩ := r₀
    obtain ⟨j₁,v₁,h₁⟩ := r₁
    obtain ⟨e₀,ve₀,b₀⟩ := copyRead_cable G hV count N h hg oldEdge oldPort edge port v a i first side c j₀ h₀
    obtain ⟨e₁,ve₁,b₁⟩ := copyRead_cable G hV count N h hg oldEdge oldPort edge port v a i k side c j₁ h₁
    have same : e₁=e₀ := Subtype.ext (ve₁.trans ve₀.symm)
    simp [b₀,b₁,same,v₀,v₁]

/-- The physical field, pin and cable pieces cover every live or clamped
old lane in this copy of the retained tile word. -/
theorem tile_cover (small : g ≤ link) :
    Covers ((TileRuns.runs (r:=r) (w:=literalWidth) u a.val.2.val hg small).map fr) readAt := by
  constructor
  · intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact q.fit
  · intro p hp z hz
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    by_cases positive : 0<q.width
    · have fit := q.fit
      let last : Fin g := ⟨q.first+(q.width-1),by omega⟩
      have eqn := fragment_agrees G hV count N h hg oldEdge oldPort edge port v a i q (q.width-1) (by omega) last rfl
      rw [hz] at eqn
      cases he : readAt last with
      | none => simp [he] at eqn
      | some s =>
        simp [he] at eqn
        have hs := s.isLt
        change z+q.width ≤ _
        omega
    · have zero : q.width=0 := by omega
      change (if h : q.first<g then (readAt ⟨q.first,h⟩).map Fin.val else none) = some z at hz
      change z+q.width ≤ _
      rw [zero,Nat.add_zero]
      split at hz
      next hl =>
        cases hs : readAt ⟨q.first,hl⟩ with
        | none => simp [hs] at hz
        | some s =>
          simp [hs] at hz
          exact hz ▸ Nat.le_of_lt s.isLt
      next => cases hz
  · intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact fragment_agrees G hV count N h hg oldEdge oldPort edge port v a i q
  · intro k
    obtain ⟨q,hq,j,hj,hk⟩ := TileRuns.runs_cover (r:=r) (w:=literalWidth) u a.val.2.val hg small k
    exact ⟨fr q,List.mem_map.mpr ⟨q,hq,rfl⟩,j,hj,hk⟩

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomGridRowSize.lean
section

/-! # Public row sizes and references at the actual grid birth sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
variable (copies capFine capReport : ℕ)

local notation "s" => born N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules copies capFine capReport

/-- The bottom-grid row list has one five-field box reference at index zero,
followed only by nine-field equalities. This is the base case of the fixed
row bound carried through all crossing rounds. -/
theorem born_schema_rowBound : (s).Schema ∧ (s).RowBound 9 := by
  have rows (r : Record) (hr : r ∈ (s).rows) :
      (r.BoxRefFits (s).boxes.length ∧ r.ProfileWidthOK) ∧ (Packet.record r).length ≤ 9 := by
    simp only [born,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.singleton_append,List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨⟨by change 0 < 1; decide,trivial⟩,by change 5 ≤ 9; decide⟩
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
      exact ⟨⟨trivial,trivial⟩,Nat.le_refl 9⟩
  exact ⟨fun r hr => (rows r hr).1,fun r hr => (rows r hr).2⟩

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end
