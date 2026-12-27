-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedSewnTileFragments
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import Mathlib.Data.Prod.Lex
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.FragmentRows
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import OAI.Computability.BorderVNP.CubeTeamOwnedGeometryWords
import OAI.Computability.BorderVNP.PackedGridPadding
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.PackedGridWidthBudget
import OAI.Computability.BorderVNP.PackedInitialLayout
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.PackedBankProfileRowSize
import OAI.Computability.BorderVNP.DiagonalTallyCountChecked
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
import OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec
import OAI.Computability.BorderVNP.DiagonalNativeChosenEntry
import OAI.Computability.BorderVNP.CoverDeckChildFrames

-- OAI/Computability/BorderVNP/PackedInheritedHookBlock.lean
section

/-! # All and only the hook rows of the immutable terminal block

The reserved rectangles can contain holes and both ends of every live selected
cable. Reading the enable and destination columns leaves exactly the rows of
the requested terminal. Sorting these by the original sparse cable row gives
the saved verifier's hook order, including its empty-span equalities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G e p bin perm positive first q).Site → Fin C) (aux : (G e p bin perm positive first q).Site → ℕ)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "sID" => siteRows e p oldSite seed
local notation3 "eID" => outputRows e p bin perm positive first q oldEdge seed
local notation3 "prog" => native e seed F counts cut occupied
variable {x : σ → Bool} (rep : Represents (G e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
    (outputRows e p bin perm positive first q oldEdge seed) portID F x)

private theorem source_of_side (src positive side : Bool)
    (h : (if src then positive else !positive) = side) : src = decide (positive = side) := by
  cases src <;> cases positive <;> cases side <;> simp_all

include rep in
omit [Fintype P] in
/-- The enable and destination columns are an exact membership test for the actual
hook rows of each terminal, even when both ends of an old self-loop are live. -/
theorem terminal_rows (mask : ∀ k, x (occupied k) = true ↔ k ∈ Set.range eID)
    (a : S) (t : Fin D × Bool) (r : Row old D) :
    ((prog).eval x (r,.inl ()) = true ∧ value (fun k => (prog).eval x (r,.inr (.inl k))) =
        (terminalIndex e seed F (a,t)).val) ↔
      ∃ z : {z : p.layout.Edge // bin z = some (perm t.1 a)},
        r = (oldEdge z.val,t.1,decide (positive z.val = t.2)) := by
  have ho := (exists_frame e seed F counts cut occupied).choose_spec.2 x r
  have hp : value (fun k => (prog).eval x (r,.inr (.inl k))) = value (x ∘ F.ptr (.inl (.inr (candidate e r)))) :=
    congrArg value (funext ho.2.1)
  rw [native_enabled,mask,hp]
  constructor
  · rintro ⟨hr,hd⟩
    have hm := (bandCandidate_mem_iff e p bin perm oldEdge seed (if r.2.2 then 0 else 1)
      r.1 (some (r.2.1,true))).mp hr
    obtain ⟨z,hz,hsel⟩ := hm
    have hk : (if r.2.2 then (0 : Fin 3) else 1).val < 2 := by cases r.2.2 <;> decide
    have charged := ((selected_iff (m := m) p bin perm z (some (r.2.1,true))).mp (hsel.mpr hk)).1
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp charged
    let a' := (perm r.2.1).symm s
    have hbin : bin z = some (perm r.2.1 a') := by rw [Equiv.apply_symm_apply]; exact hs
    let z' : {u : p.layout.Edge // bin u = some (perm r.2.1 a')} := ⟨z,hbin⟩
    have hh := (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a' r.2.1 z' r.2.2).1
    have hrow : (oldEdge z'.val,r.2.1,r.2.2) = r := Prod.ext hz rfl
    rw [hrow] at hh
    have he := (terminalIndex e seed F).injective (Fin.ext (hh.symm.trans hd))
    obtain ha : a' = a := congrArg Prod.fst he
    have ht : (r.2.1,if r.2.2 then positive z else !(positive z)) = t := congrArg Prod.snd he
    have hdir := congrArg (fun y : Fin D × Bool => y.1) ht
    have hside := congrArg (fun y : Fin D × Bool => y.2) ht
    have hsrc : r.2.2 = decide (positive z = t.2) := source_of_side _ _ _ hside
    exact ⟨⟨z,by rw [← ha,← hdir]; exact hbin⟩,Prod.ext hz.symm (Prod.ext hdir hsrc)⟩
  · rintro ⟨z,rfl⟩
    let src := decide (positive z.val = t.2)
    refine ⟨⟨seedHook e p bin perm a t.1 z src,(candidate_hook e seed p bin perm positive first q oldEdge a t.1 z src).symm⟩,?_⟩
    have hh := (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a t.1 z src).1
    have hs : (if src then positive z.val else !(positive z.val)) = t.2 := by
      cases hz : positive z.val <;> cases ht : t.2 <;> simp [src,hz,ht]
    rw [hs] at hh
    exact hh

omit [NeZero D] [Fintype P] [Field K] [Fintype S] in
/-- In the actually saved pack, the terminal's enumeration is strictly increasing
in the original public row number, including sparse old layouts. -/
theorem eligible_sparse_order (a : S) (i : Fin D) :
    (eligible (densePack p oldEdge) (CutCircuit.denseBin p.layout oldEdge bin) perm a i).Pairwise
      (fun u v => CutCircuit.denseRows p.layout oldEdge u.val < CutCircuit.denseRows p.layout oldEdge v.val) := by
  let p' := densePack p oldEdge
  let T := {z : p'.layout.Edge // CutCircuit.denseBin p.layout oldEdge bin z = some (perm i a)}
  have hs := eligible_increasing p' (CutCircuit.denseBin p.layout oldEdge bin) perm a i
  refine hs.imp ?_
  intro u v huv
  have h := (Names.denseName_lt p.layout oldEdge ((Names.denseSlot p.layout oldEdge).symm u.val)
    ((Names.denseSlot p.layout oldEdge).symm v.val)).mp
  apply h
  rw [(Names.denseSlot p.layout oldEdge).apply_symm_apply u.val,(Names.denseSlot p.layout oldEdge).apply_symm_apply v.val]
  exact huv

/-- Extract all nine serialized words from the native hook row. -/
noncomputable def payload (f : Frame σ (Row old D × Column d w)) (x : σ → Bool) (r : Row old D) : List ℕ :=
  List.ofFn fun j : Fin 9 => value (fun k => f.eval x (r,.inr (.inr (j,k))))

include rep in
/-- In the terminal's old-cable order the native rectangle supplies the complete list of
nine-word records expected by its persistent block, with neither a width nor a length cutoff. -/
theorem terminal_payloads (room : ∀ v,incoming G₀ v < 2^w)
    (names : S → ℕ) (a : S) (t : Fin D × Bool) (hone : 1 < 2^w)
    (hcount : value (fun k => counts.eval x (a,none,k)) = blocks p.layout bin perm m a)
    (hcut : ∀ z : {z : p.layout.Edge // bin z = some (perm t.1 a)}, ∀ col,
      value (fun k => cut.eval x ((oldEdge z.val,some (t.1,true)),col,k)) =
        CutCircuit.Result.read (descriptor p.layout bin perm m names z (some (t.1,true))) col)
    (fit : ∀ z : {z : p.layout.Edge // bin z = some (perm t.1 a)},
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*blocks p.layout bin perm m a +
        incoming G₀ ((G₀).dst (seedHook e p bin perm a t.1 z (decide (positive z.val = t.2)))) +
        count p.layout bin (perm t.1 a) < 2^w) :
    (eligible p bin perm a t.1).map (fun z => payload prog x (oldEdge z.val,t.1,decide (positive z.val = t.2))) =
      (InheritedProfile.hookRows e p bin perm positive first q a sID eID portID names t).map Packet.record := by
  unfold InheritedProfile.hookRows
  rw [List.map_map]
  apply List.map_congr_left
  intro z _
  let src := decide (positive z.val = t.2)
  let data := Packet.record (terminalHook e p bin perm positive first q a id (workAt e p bin perm positive first q)
    sID eID portID names t.1 z src)
  have hn : data.length = 9 := rfl
  have h := (native_live e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID
    cell aux rep room names a t.1 z src hcount (hcut z) hone (fit z)).2
  change payload prog x (oldEdge z.val,t.1,src) = data
  apply List.ext_getElem
  · rw [payload,List.length_ofFn,hn]
  · intro j hj hk
    have hj' : j < 9 := hk.trans_eq hn
    refine (List.getElem_ofFn (f := fun l : Fin 9 => value (fun k => (prog).eval x
      ((oldEdge z.val,t.1,src),.inr (.inr (l,k))))) hj).trans ?_
    exact (h ⟨j,hj'⟩).trans (by change data[j]?.getD 0 = _; rw [List.getElem?_eq_getElem hk]; rfl)

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenHookOrder.lean
section

/-! # Stable order and complete filtering of the frozen hook rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open InheritedHook
open scoped Classical

variable {old D : ℕ}

/-- Old cable row first, then direction, then source/destination flag. -/
private def orderKey (r : Row old D) : Fin old ×ₗ (Fin D ×ₗ Bool) := toLex (r.1,toLex r.2)

private abbrev Key (old D : ℕ) := Fin old ×ₗ (Fin D ×ₗ Bool)
private def unpack (r : Key old D) : Row old D := (ofLex r |>.1,ofLex (ofLex r).2)

/-- One reserved row per old cable, direction, and orientation in public old-row order. -/
noncomputable def rows (old D : ℕ) : List (Row old D) :=
  (Finset.univ : Finset (Key old D)).sort.map unpack

theorem mem_rows (r : Row old D) : r ∈ rows old D :=
  List.mem_map.mpr ⟨orderKey r,by simp,rfl⟩

/-- The fixed rectangle has exactly two orientations for every old row and direction. -/
theorem rows_length : (rows old D).length = old*(D*2) := by
  simp [rows,Key,Fintype.card_prod]

private theorem sorted_rows : (rows old D).Pairwise (fun u v => orderKey u < orderKey v) := by
  rw [rows,List.pairwise_map]
  exact (Finset.univ : Finset (Key old D)).sortedLT_sort.pairwise

/-- A terminal mask selects exactly its eligible sorted cable list from the
static rectangle. Width zero and unused old cable slots require no exceptions. -/
theorem filtered {Z : Type*} (cables : List Z) (slot : Z ↪ Fin old) (d : Fin D) (src : Z → Bool)
    (p : Row old D → Bool) (hp : ∀ r, p r = true ↔ ∃ z ∈ cables, r = (slot z,d,src z))
    (hs : cables.Pairwise (fun u v => slot u < slot v)) :
    (rows old D).filter p = cables.map fun z => (slot z,d,src z) := by
  let f (z : Z) : Row old D := (slot z,d,src z)
  have hright : (cables.map f).Pairwise (fun u v => orderKey u < orderKey v) := by
    rw [List.pairwise_map]
    exact hs.imp (fun huv => Prod.Lex.toLex_lt_toLex.mpr (Or.inl huv))
  have hleft := (sorted_rows (old := old) (D := D)).sublist (List.filter_sublist (p := p))
  have hperm : ((rows old D).filter p).Perm (cables.map f) := by
    have hl := hleft.imp (fun h e => (ne_of_lt h) (congrArg orderKey e))
    have hr := hright.imp (fun h e => (ne_of_lt h) (congrArg orderKey e))
    apply (List.perm_ext_iff_of_nodup hl hr).mpr
    intro r
    simp only [List.mem_filter,mem_rows,true_and,hp,List.mem_map]
    exact ⟨fun ⟨z,hz,he⟩ => ⟨z,hz,he.symm⟩,fun ⟨z,hz,he⟩ => ⟨z,hz,he.symm⟩⟩
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ huv hvu => False.elim (lt_asymm huv hvu)) hleft hright hperm

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentCableOrder.lean
section

/-! # Physical ordering of the two crossing-end passes inside each supplied bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses
open private endRow from OAI.Computability.BorderVNP.DiagonalPostInputMap
open private end_le_start from OAI.Computability.BorderVNP.DiagonalPostInputMap
open scoped Classical

variable {D C m n : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Source in pass zero or destination in pass one of an actual crossing wire. -/
def endpointCell (side : Bool) (e : N.CrossingEdge cell) : Fin C :=
  if side then cell (N.dst e.val) else cell (N.src e.val)

/-- The actual supplied-word index in the indicated receiving cell. -/
def endpointWord (c : Fin C) (side : Bool) (e : N.CrossingEdge cell)
    (here : endpointCell N cell side e = c) : Supplied N cell c :=
  .inl ⟨e,by cases side; exact Or.inl here; exact Or.inr here⟩

/-- Physical start of the word in the compact supplied slab of its endpoint's cell. -/
noncomputable def endpointRow [Fintype P] (side : Bool) (e : N.CrossingEdge cell) : ℕ :=
  let c := endpointCell N cell side e
  CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
    (endpointWord N cell c side e rfl)

/-- The ordinal entering the slab prefix scan is exactly the sparse cable ID,
shifted by the whole source rectangle for a destination. -/
theorem endpointWord_id (c : Fin C) (side : Bool) (e : N.CrossingEdge cell)
    (here : endpointCell N cell side e = c) :
    suppliedRow N cell c edgeID portID (endpointWord N cell c side e here) =
      (if side then m else 0) + (edgeID e.val).val := by
  subst c
  cases side
  · let c := cell (N.src e.val)
    let b : Boundary N cell c := ⟨e,Or.inl rfl⟩
    have select : endRow N cell c edgeID b = .inl (edgeID e.val) := by simp [endRow,b,c]
    change (finSumFinEquiv (endRow N cell c edgeID b)).val = 0+(edgeID e.val).val
    rw [select,finSumFinEquiv_apply_left,Fin.val_castAdd,Nat.zero_add]
  · let c := cell (N.dst e.val)
    let b : Boundary N cell c := ⟨e,Or.inr rfl⟩
    have select : endRow N cell c edgeID b = .inr (edgeID e.val) := by simp [endRow,b,c,e.property]
    change (finSumFinEquiv (endRow N cell c edgeID b)).val = m+(edgeID e.val).val
    rw [select,finSumFinEquiv_apply_right,Fin.val_natAdd]

variable [Fintype P]

/-- Any proved common cell can be used to compare these dependent slab starts. -/
theorem endpointRow_at (c : Fin C) (side : Bool) (e : N.CrossingEdge cell)
    (here : endpointCell N cell side e = c) :
    endpointRow N cell edgeID portID side e =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
        (endpointWord N cell c side e here) := by subst c; rfl

/-- Two ordered physical endpoint row numbers give disjoint supplied intervals. -/
theorem endpointRow_le (a b : Bool) (e f : N.CrossingEdge cell)
    (same : endpointCell N cell a e = endpointCell N cell b f)
    (lt : (if a then m else 0)+(edgeID e.val).val < (if b then m else 0)+(edgeID f.val).val) :
    endpointRow N cell edgeID portID a e + N.width e.val ≤ endpointRow N cell edgeID portID b f := by
  let c := endpointCell N cell b f
  let first := endpointWord N cell c a e same
  let last := endpointWord N cell c b f rfl
  have order : suppliedRow N cell c edgeID portID first < suppliedRow N cell c edgeID portID last := by
    rw [endpointWord_id,endpointWord_id]
    exact lt
  rw [endpointRow_at N cell edgeID portID c a e same]
  exact end_le_start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) order

/-- All source rows in a cell precede all destination rows in that cell. -/
theorem endpoint_source_before_dest (e f : N.CrossingEdge cell)
    (same : endpointCell N cell false e = endpointCell N cell true f) :
    endpointRow N cell edgeID portID false e + N.width e.val ≤ endpointRow N cell edgeID portID true f := by
  apply endpointRow_le N cell edgeID portID false true e f same
  simpa only [Bool.false_eq_true,ite_false,ite_true,Nat.zero_add] using
    (edgeID e.val).isLt.trans_le (Nat.le_add_right m (edgeID f.val).val)

/-- The entire cable word lies inside the actual supplied bank of its receiving cell. -/
theorem endpointRow_fits (side : Bool) (e : N.CrossingEdge cell) :
    endpointRow N cell edgeID portID side e + N.width e.val ≤ suppliedSize N cell (endpointCell N cell side e) := by
  let c := endpointCell N cell side e
  let u := endpointWord N cell c side e rfl
  have h := CellSlabs.end_le_capacity (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) u
  refine h.trans_eq ?_
  unfold suppliedSize
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Fintype.elems _) (Subsingleton.elim _ _)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentCandidates.lean
section

/-! # The exact private and live candidate positions in the sparse fragment stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Packing.Directory RoutingISA
open private liveReencode from OAI.Computability.BorderVNP.PackedDirectoryBudget

/-- Exhaustive decoding of a raw public index in the compacting scan. The
field ranges can be empty, in which case there are no live candidates. -/
theorem candidate_cases (d : Layout) (pp lp : ℕ → ℕ × ℕ) (i : Fin d.candidates) :
    (∃ (j : Fin d.entries) (k : Fin 2), i.val = privateIndex j k ∧ d.row pp lp i = d.privateRow pp j k) ∨
      ∃ (t : Fin d.teams) (p : Fin d.processors) (f : Fin d.fields) (k : Fin (d.literal/d.block+2)),
        i.val = d.liveIndex t p f k ∧ d.row pp lp i = d.liveRow lp t p f k := by
  by_cases priv : i.val < 2*d.entries
  · let j : Fin d.entries := ⟨i.val/2,(Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)⟩
    let k : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩
    have eq : privateIndex j k = i.val := Nat.div_add_mod i.val 2
    exact Or.inl ⟨j,k,eq.symm,(congrArg (d.row pp lp) eq.symm).trans (d.row_privateIndex pp lp j k).2⟩
  · let q := i.val-2*d.entries
    let count := d.literal/d.block+2
    let u := q/count
    let a := u/d.fields
    have hq : q < d.teams*d.processors*d.fields*count := by
      have hi := i.isLt
      change i.val < 2*d.entries+d.teams*d.processors*d.fields*count at hi
      dsimp [q]; omega
    have hc : 0 < count := Nat.zero_lt_succ _
    have hf : 0 < d.fields := by
      by_contra! h
      rw [Nat.le_zero.mp h,Nat.mul_zero,Nat.zero_mul] at hq
      omega
    have hp : 0 < d.processors := by
      by_contra! h
      rw [Nat.le_zero.mp h,Nat.mul_zero,Nat.zero_mul,Nat.zero_mul] at hq
      omega
    have hu : u < d.teams*d.processors*d.fields := (Nat.div_lt_iff_lt_mul hc).mpr hq
    have ha : a < d.teams*d.processors := (Nat.div_lt_iff_lt_mul hf).mpr hu
    let t : Fin d.teams := ⟨a/d.processors,(Nat.div_lt_iff_lt_mul hp).mpr ha⟩
    let p : Fin d.processors := ⟨a%d.processors,Nat.mod_lt _ hp⟩
    let f : Fin d.fields := ⟨u%d.fields,Nat.mod_lt _ hf⟩
    let k : Fin count := ⟨q%count,Nat.mod_lt _ hc⟩
    have eq : d.liveIndex t p f k = i.val := liveReencode d i.val (by omega)
    exact Or.inr ⟨t,p,f,k,eq.symm,(congrArg (d.row pp lp) eq.symm).trans (d.row_liveIndex pp lp t p f k).2⟩

/-- The native private prefix pass puts every description after the actual
supplied width, before adding the reserved report gap and earlier descriptions. -/
theorem private_after_of_image {w : ℕ} (l : PrivatePlacement.Layout) (before after supplied : ℕ → ℕ)
    (image : l.Image before l.entries after) (fit : l.Fits w before)
    (counts : ∀ j : Fin l.entries, before (l.supplied+l.owner before j.val) = supplied (l.owner before j.val))
    (j : Fin l.entries) :
    supplied (ISA.placement after l.raw j.val).1 ≤ (ISA.placement after l.raw j.val).2 := by
  have owner := image.owner_eq fit j.isLt
  have slot := image.slots j.val j.isLt
  change supplied (after (l.raw+j.val*2)) ≤ after (l.raw+j.val*2+1)
  rw [Nat.mul_comm j.val 2,owner,slot,counts]
  omega

/-- Every private-tail candidate is rejected by the supplied-bank boundary test. -/
theorem live_private_none (d : Layout) (pp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (privateAfter : ∀ j : Fin d.entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (j : Fin d.entries) (k : ℕ) :
    live supplied base (d.privateRow pp j k) = none := by
  unfold live
  rw [ite_eq_right]
  rintro ⟨h,_⟩
  change (pp j.val).2 + _ < supplied (pp j.val).1 at h
  have := privateAfter j
  omega

/-- A retained data candidate has its true live source ordinals and within-field
step; the raw index can therefore be compared in its original traversal order. -/
theorem retained_live_candidate (d : Layout) (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (privateAfter : ∀ j : Fin d.entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (i : Fin d.candidates) {q : Quad} (hq : live supplied base (d.row pp lp i) = some q) :
    ∃ (t : Fin d.teams) (p : Fin d.processors) (f : Fin d.fields) (k : Fin (d.literal/d.block+2)),
      i.val = d.liveIndex t p f k ∧ d.row pp lp i = d.liveRow lp t p f k := by
  rcases candidate_cases d pp lp i with ⟨j,k,_,hj⟩ | h
  · rw [hj,live_private_none d pp supplied base privateAfter] at hq
    cases hq
  · exact h

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridBoxRead.lean
section

/-! # Exact contraction of the sparse one-copy private box

The supplied bank places all guessed and boundary bits at their canonical offsets.
Bits for the unary reports can follow them or be supplied elsewhere by the enclosing
bundle. A passing assignment contributes one in the guard contraction, including
characteristic two. Summing all private wire assignments computes the actual cell entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} [Fintype C] (cell : N.Site → C) (c : C)
variable {m n s : ℕ} (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (rules : ∀ v : N.Site, Rule N v)
variable {R : Type*} [CommSemiring R]

omit [Fintype C] in
/-- On the exact physical cell bank, the Boolean success of the sparse directory
is the semiring-valued product of all the actual local guards. -/
theorem oneCopy_product (use : Port → Bool) (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (bank : ℕ → Bool)
    (hread : ∀ i : Fin (stride N cell c), bank i.val = copyBits N cell c g x i)
    (huse : ∀ v : {v : N.Site // cell v = c}, ∀ l p, rules v.val = .unary l p →
      bank (p.atBit 0 0) = use p) :
    (if ((directory N cell c siteID edgeID portID (fun v => rules v.val) 1).observations bank).isSome
      then (1:R) else 0) =
      CellAddresses.factor N cell c edgeID portID (guardedTable N rules use) g x := by
  unfold CellAddresses.factor guardedTable
  rw [Fintype.prod_boole]
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  apply propext
  rw [directory_accepts]
  have atSite (v : {v : N.Site // cell v = c}) :
      accepts N cell c edgeID portID v bank 0 0 (rules v.val) =
      (rules v.val).passes (fun
        | .inl ⟨e,k⟩ => (wire N cell c edgeID portID v e k).elim g x
        | .inr ⟨p,k⟩ => x (port N cell c edgeID portID v p k)) use := by
    rw [accepts_passes]
    have hl : (fun l => bank (0+(lane N cell c edgeID portID v l).val)) = (fun
        | .inl ⟨e,k⟩ => (wire N cell c edgeID portID v e k).elim g x
        | .inr ⟨p,k⟩ => x (port N cell c edgeID portID v p k)) := by
      funext l
      rw [Nat.zero_add, hread]
      rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> simp only [lane,copyBits,Equiv.symm_apply_apply,Sum.elim_inr]
    rw [hl]
    cases hv : rules v.val with
    | truth => rfl
    | unary l p => rw [Rule.passes,Rule.passes,huse v l p hv]
  constructor
  · intro h v
    convert! (atSite v).symm.trans (by simpa using h 0 (by decide) v) using 2
    funext l
    rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> rfl
  · intro h i hi v
    have he : i = 0 := by omega
    subst i
    simp only [Nat.zero_mul]
    apply (atSite v).trans
    convert! h v using 2
    funext l
    rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> rfl

/-- The private directory with one guessed vector per cell gives exactly the
`cellTables` entry on the exposed cable and external words, for any commutative semiring. -/
theorem sum_privateBox (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (use : Port → Bool) (w : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (args : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool)
    (bank : (Fin (guessedSize N cell c) → Bool) → ℕ → Bool)
    (hread : ∀ g i, bank g i.val = copyBits N cell c g
      ((suppliedWords N cell c edgeID portID).symm (fun u =>
        match u with | .inl e => w e | .inr p => args p)) i)
    (huse : ∀ g (v : {v : N.Site // cell v = c}) l p,
      rules v.val = .unary l p → bank g (p.atBit 0 0) = use p) :
    (∑ g, if ((directory N cell c siteID edgeID portID (fun v => rules v.val) 1).observations (bank g)).isSome
      then (1:R) else 0) =
      N.cellTables cell position (guardedTable N rules use) c w args := by
  rw [← CellAddresses.sum_factor N cell c edgeID portID position (guardedTable N rules use) w args]
  exact Finset.sum_congr rfl fun g _ => oneCopy_product N cell c siteID edgeID portID rules
    use g _ (bank g) (hread g) (huse g)

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryAddressWidth.lean
section

/-! # Word width of the real native directory traversal

The public array bases lie in the allocated workspace. Private descriptions occupy
reserved processor tails, and the cell report address gap is at most quadratic in the
processor size. These bounds suffice at the logarithmic native word width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open TeamScales

private theorem rounded_le_length {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ≤ 1) : width n a ≤ n := by
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ha).trans_eq (Real.rpow_one _)

/-- The scalar room, including every original placement offset and live lookup,
follows from the actual rounded field lengths, the reserved directory tails, and the
two public workspace base addresses. -/
theorem directory_slot_word_room {slots : ℕ} {n r pb lb gap W : ℕ} {α ξ : ℝ} (dir : Layout) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (teams : dir.teams ≤ n) (proc : dir.processors = r)
    (fields : dir.fields ≤ 2) (lit : dir.literal = literal α n) (linkEq : dir.link = link ξ dir.teams n)
    (sites : r ≤ dir.sites) (cover : dir.sites ≤ r*n) (block : dir.block = Packing.blockWidth slots dir.sites)
    (posSlots : 0 < slots) (literalSlots : r*dir.literal ≤ slots) (slotCap : slots ≤ r*n)
    (desc : dir.description ≤ dir.literal/2) (entries : dir.entries ≤ dir.teams*dir.sites)
    (tails : dir.entries*dir.description ≤ dir.teams*r*(dir.literal/2))
    (bases : pb ≤ 2*r*n ∧ lb ≤ 2*r*n) (extra : gap ≤ n^2) (word : 16*(logWidth r n+2) ≤ W) :
    let extent := 3*(r*n)^2
    width n (1/5)+gap+dir.entries*dir.description ≤ extent ∧
      wordBound (placementBound dir pb lb extent) < 2^W := by
  intro extent
  let U := r*n
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le hr hn
  have nU : n ≤ U := Nat.le_mul_of_pos_left _ hr
  have u2 : U ≤ U^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hu
  have n2 : n^2 ≤ U^2 := Nat.pow_le_pow_left nU _
  have literalBound : dir.literal ≤ n := lit ▸ rounded_le_length hn (by linarith : 1-α/3 ≤ 1)
  have descBound := desc.trans (Nat.div_le_self ..)
  have tailN := (Nat.div_le_self dir.literal 2).trans literalBound
  have linkBound : (dir.teams-1)*dir.link ≤ n := linkEq ▸
    (exterior_links_le ξ dir.teams n).trans (rounded_le_length hn (by linarith))
  have stride : dir.stride ≤ 3*U := by
    have h := Nat.mul_le_mul fields (literalBound.trans nU)
    change dir.fields*dir.literal+(dir.teams-1)*dir.link ≤ _
    omega
  have teamSites : dir.teams*dir.sites ≤ U^2 := by rw [sq]; exact Nat.mul_le_mul (teams.trans nU) cover
  have total : dir.entries*dir.description ≤ U^2 := by
    refine tails.trans ?_
    rw [Nat.mul_assoc,sq]
    exact Nat.mul_le_mul (teams.trans nU) (Nat.mul_le_mul_left r tailN)
  have sitesPos : 0 < dir.sites := hr.trans sites
  have blockBounds : 0 < dir.block ∧ dir.block ≤ U := by
    rw [block]
    have fits : slots ≤ dir.sites * Packing.blockWidth slots dir.sites := (ceilDiv_le_iff_le_mul sitesPos).mp le_rfl
    have pos : 0 < Packing.blockWidth slots dir.sites := by
      by_contra! h
      have : Packing.blockWidth slots dir.sites = 0 := by omega
      rw [this,Nat.mul_zero] at fits
      omega
    exact ⟨pos,(ceilDiv_le_iff_le_mul sitesPos).mpr (slotCap.trans (Nat.le_mul_of_pos_left _ sitesPos))⟩
  have candidate : dir.candidates ≤ 8*U^2 := by
    apply (dir.candidates_le blockBounds.1 fields ?_ (proc ▸ sites) entries).trans (Nat.mul_le_mul_left _ teamSites)
    rw [proc,block]
    exact literalSlots.trans ((ceilDiv_le_iff_le_mul sitesPos).mp le_rfl)
  have locals : width n (1/5)+gap+dir.entries*dir.description ≤ extent := by
    have wsmall := rounded_le_length hn (by norm_num : (1/5:ℝ) ≤ 1)
    change _ ≤ 3*U^2
    omega
  refine ⟨locals,?_⟩
  have bb : placementBound dir pb lb extent ≤ 32*U^2 := by
    dsimp only [placementBound]
    have hp : pb ≤ 2*U := by simpa only [U,Nat.mul_assoc] using bases.1
    have hl : lb ≤ 2*U := by simpa only [U,Nat.mul_assoc] using bases.2
    have ext : extent = 3*U^2 := rfl
    rw [ext]
    omega
  let L := logWidth r n
  have ul : U ≤ 2^L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show U ≤ 2*n*r by dsimp [U]; nlinarith).trans (Nat.le_pow_clog (by decide) _)
  have small : placementBound dir pb lb extent < 2^(2*L+6) := by
    have square := Nat.pow_le_pow_left ul 2
    rw [←pow_mul,Nat.mul_comm L 2] at square
    rw [pow_add]
    norm_num
    have pos := Nat.two_pow_pos (2*L)
    omega
  exact placement_word_room small (by change 16*(L+2) ≤ W at word; omega)

/-- The full rectangular processor slot reservation also satisfies the native word bound. -/
theorem directory_word_room {n r pb lb gap W : ℕ} {α ξ : ℝ} (dir : Layout) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (teams : dir.teams ≤ n) (proc : dir.processors = r)
    (fields : dir.fields ≤ 2) (lit : dir.literal = literal α n) (linkEq : dir.link = link ξ dir.teams n)
    (sites : r ≤ dir.sites) (cover : dir.sites ≤ r*n) (block : dir.block = Packing.blockWidth (r*n) dir.sites)
    (desc : dir.description ≤ dir.literal/2) (entries : dir.entries ≤ dir.teams*dir.sites)
    (tails : dir.entries*dir.description ≤ dir.teams*r*(dir.literal/2))
    (bases : pb ≤ 2*r*n ∧ lb ≤ 2*r*n) (extra : gap ≤ n^2) (word : 16*(logWidth r n+2) ≤ W) :
    let extent := 3*(r*n)^2
    width n (1/5)+gap+dir.entries*dir.description ≤ extent ∧
      wordBound (placementBound dir pb lb extent) < 2^W := by
  have hLit : dir.literal ≤ n := lit ▸ rounded_le_length hn (by linarith : 1-α/3 ≤ 1)
  exact directory_slot_word_room dir hn hr hα hξ teams proc fields lit linkEq sites cover block
    (Nat.mul_pos hr hn) (Nat.mul_le_mul_left r hLit) le_rfl desc entries tails bases extra word

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRowsPass.lean
section

/-! # Iterating one stable pass of the native sparse fragment row writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.BottomReports.Writer (write write_append write_outside)

/-- Source rows accepted by the first `i` iterations of a single pass. -/
def Pass.rows (l : Layout) (before : ℕ → ℕ) (p : Pass) (i : ℕ) : List Quad :=
  (List.range i).filterMap (p.row l before)

@[simp] theorem Pass.rows_zero (l : Layout) (before : ℕ → ℕ) (p : Pass) : p.rows l before 0 = [] := rfl

theorem Pass.rows_succ (l : Layout) (before : ℕ → ℕ) (p : Pass) (i : ℕ) :
    p.rows l before (i+1) = p.rows l before i ++ (p.row l before i).toList := by
  simp [rows,List.range_succ]
  cases h : p.row l before i <;> simp [h]

theorem Pass.rows_length (l : Layout) (before : ℕ → ℕ) (p : Pass) (i : ℕ) :
    (p.rows l before i).length ≤ i := by simpa [rows] using
      (List.length_filterMap_le (f := p.row l before) (l := List.range i))

/-- Each accepted row occupies exactly four consecutive scalar words. -/
theorem quadWords_length (qs : List Quad) : (qs.flatMap Quad.words).length=4*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [Quad.words,ih,Nat.mul_succ]

/-- Exact cumulative register and memory state after any prefix of the three scans. -/
def Layout.Emitted (l : Layout) (before : ℕ → ℕ) (qs : List Quad) (z : NatState) : Prop :=
  l.Ready z ∧ z.reg 14=qs.length ∧ z.mem=write before l.quads (qs.flatMap Quad.words)

private theorem frozen_of_emitted {l : Layout} {before : ℕ → ℕ} {qs : List Quad} {z : NatState}
    {w : ℕ} (fit : l.Fits w before) (cap : qs.length ≤ 2*l.host.count+l.count)
    (h : l.Emitted before qs z) : l.Frozen before z.mem := by
  intro a ha
  rw [h.2.2]
  apply write_outside
  rw [quadWords_length]
  rcases fit.outside a ha with h | h <;> omega

/-- Run the actual finite loop from an already emitted prefix. At each iteration the
complete memory image protects the original input rows and supplies the next free slot. -/
theorem pass_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (p : Pass) (prior : List Quad)
    (fit : l.Fits w before) (start : l.Emitted before prior (.ofWords r m))
    (room : prior.length+p.count l ≤ 2*l.host.count+l.count)
    (one : ∀ (t : Bank w) (mt : Memory w) (i used : ℕ), l.Ready (.ofWords t mt) →
      l.Frozen before (readings mt) → readings t 15=i → readings t 14=used → i<p.count l →
      used<2*l.host.count+l.count → BoundedRun pub mac p.step t mt p.step.slots
        (StepResult l (readings mt) i used (p.row l before i))) :
    BoundedRun pub mac (FragmentBucket.forEach 15 p.boundReg p.step) r m (2+p.count l*(p.step.slots+1))
      (l.Emitted before (prior++p.rows l before (p.count l))) := by
  let Q := fun i => prior++p.rows l before i
  let I := fun i (z : NatState) => l.Emitted before (Q i) z ∧ z.reg 15=i
  apply (FragmentBucket.forEach_run pub mac 15 p.boundReg p.step (p.count l) p.step.slots I r m ?_ ?_ ?_).mono
    le_rfl (fun _ h => h.1)
  · obtain ⟨ready,used,mem⟩ := start
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro j hj
      have ne : j≠15 := by intro eq; subst j; norm_num at hj
      simpa [Code.fixedEval,Code.evalNat,Function.update,ne] using ready j hj
    · simpa [Q,Code.fixedEval,Code.evalNat,Function.update] using used
    · simpa [Q,Code.fixedEval] using mem
    · simp [Code.fixedEval,Code.evalNat]
  · rintro i z ⟨⟨ready,_,_⟩,idx⟩
    exact ⟨idx,by cases p with
      | cable _ => exact ready 7 (by decide)
      | data => exact ready 9 (by decide)⟩
  · rintro i t mt ⟨old,idx⟩
    have hl := p.rows_length l before i.val
    have hi := i.isLt
    have count : (Q i.val).length<2*l.host.count+l.count := by simp only [Q,List.length_append]; omega
    have frozen := frozen_of_emitted fit count.le old
    have step := one t mt i.val _ old.1 frozen idx old.2.1 hi count
    apply step.mono le_rfl
    rintro z ⟨ready,next,used,mem⟩
    have qs : Q (i.val+1) = Q i.val ++ (p.row l before i.val).toList := by
      simp [Q,Pass.rows_succ,List.append_assoc]
    refine ⟨⟨ready,by rwa [qs,List.length_append],?_⟩,next⟩
    have old_mem : readings mt = write before l.quads ((Q i.val).flatMap Quad.words) := old.2.2
    rw [mem,old_mem,qs]
    conv_rhs => rw [List.flatMap_append,write_append,quadWords_length]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRowsCable.lean
section

/-! # Actual native transition for a sparse cable end -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments Cube.HostScatter VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem keeps_ready (p : Pass) (j : Reg) (hj : j.val ≤ 13 ∨ j.val = 16) : p.step.keeps j = true := by
  revert j
  cases p with
  | cable side => cases side <;> decide
  | data => decide

/-- Preserve the fixed source registers and install the three verified scalar
and memory outputs of a straight-line step. -/
theorem run_step_of_eval {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (p : Pass) (i used : ℕ) (o : Option Quad)
    (ready : l.Ready (.ofWords r m))
    (safe : p.step.fixedSafe w (readings pub) (.ofWords r m))
    (ok : let z := p.step.fixedEval (readings pub) (.ofWords r m)
          z.reg 15 = i+1 ∧ z.reg 14 = used+o.toList.length ∧
          z.mem = Packing.BottomReports.Writer.write (readings m) (l.quads+4*used) (o.toList.flatMap Quad.words)) :
    BoundedRun pub mac p.step r m p.step.slots (StepResult l (readings m) i used o) := by
  obtain ⟨es,t,mt,run,ticks,eq⟩ := p.step.runFixed pub mac r m safe
  exact ⟨es,t,mt,run,ticks,fun j h => (congrArg Fin.val (run.keepsReg (keeps_ready p j h))).trans (ready j h),eq ▸ ok⟩

set_option maxHeartbeats 3000000 in
/-- Scan the actual three-word cable, skip padding and same-cell ends, and
append the addressed crossing interval for the selected endpoint. -/
theorem cable_step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (side : Bool) (i used : ℕ)
    (fit : l.Fits w before) (ready : l.Ready (.ofWords r m)) (freeze : l.Frozen before (readings m))
    (idx : readings r 15 = i) (cnt : readings r 14 = used) (hi : i < l.host.count)
    (room : used < 2*l.host.count+l.count) :
    BoundedRun pub mac (cableStep side) r m (cableStep side).slots
      (StepResult l (readings m) i used (cable l.host before side i)) := by
  have hreg (j : Reg) (hj : j.val ≤ 13 ∨ j.val = 16) : readings r j = l.regValue j.val := ready j hj
  have tri (j : ℕ) (hj : j < 3) : readings m (l.host.cables+3*i+j) = before (l.host.cables+3*i+j) :=
    freeze _ (Or.inl ⟨by omega,by omega⟩)
  have t0 := tri 0 (by decide)
  have t1 := tri 1 (by decide)
  have t2 := tri 2 (by decide)
  simp only [Nat.add_zero] at t0
  have ends := fit.cableEnd
  have capacity := fit.quadEnd
  by_cases same : before (l.host.cables+3*i) = before (l.host.cables+3*i+1)
  · apply run_step_of_eval pub mac r m l (.cable side) i used _ ready
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t0,t1,same]
      omega
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,same,cable,Cube.HostScatter.Layout.cell,
        Packing.BottomReports.Writer.write]
  by_cases zero : before (l.host.cables+3*i+2) = 0
  · apply run_step_of_eval pub mac r m l (.cable side) i used _ ready
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t0,t1,t2,same,zero]
      omega
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,t2,same,zero,cable,
        Cube.HostScatter.Layout.cell,Cube.HostScatter.Layout.width,Packing.BottomReports.Writer.write]
  have cFit := fit.cableCell i hi side zero (by simpa [Cube.HostScatter.Layout.cell] using same)
  have sFit := fit.cableSource i hi side zero (by simpa [Cube.HostScatter.Layout.cell] using same)
  have relFit := fit.relativeEnd
  have bankFit := fit.cellEnd
  have offs := freeze (l.host.relative+2*i+side.toNat) (Or.inr (Or.inr (Or.inl ⟨by omega,by
    dsimp [Layout.supplied]; cases side <;> simp <;> omega⟩)))
  let cell := l.host.cell before i side
  have absBase := freeze (l.host.cells+2*cell+1) (Or.inr (Or.inr (Or.inr ⟨by omega,by change cell < l.cells at cFit; omega⟩)))
  dsimp only [cell] at absBase
  dsimp only [Layout.supplied] at relFit
  cases side <;> simp [Cube.HostScatter.Layout.cell,Cube.HostScatter.Layout.dest] at cFit sFit offs absBase <;>
    apply run_step_of_eval pub mac r m l (.cable _) i used _ ready
  all_goals first
    | simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,t2,same,zero,
        offs,absBase,appendQuad]
      omega
    | simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,t2,same,zero,offs,absBase,appendQuad,cable,
        Cube.HostScatter.Layout.cell,Cube.HostScatter.Layout.width,Cube.HostScatter.Layout.dest,
        Quad.words,Packing.BottomReports.Writer.write]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRowsStep.lean
section

/-! # Native transition for each actual populated delivery or cable -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

set_option maxHeartbeats 3000000 in
/-- Emit one positive interval precisely when its row points into the supplied
bank. Private-description deliveries are skipped at their actual offset. -/
theorem data_step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (i used : ℕ)
    (fit : l.Fits w before) (ready : l.Ready (.ofWords r m)) (freeze : l.Frozen before (readings m))
    (idx : readings r 15 = i) (cnt : readings r 14 = used) (hi : i < l.count)
    (room : used < 2*l.host.count+l.count) :
    BoundedRun pub mac dataStep r m dataStep.slots
      (StepResult l (readings m) i used (l.liveRow before i)) := by
  have hreg (j : Reg) (hj : j.val ≤ 13 ∨ j.val = 16) : readings r j = l.regValue j.val := ready j hj
  have atRow (j : ℕ) (hj : j < 7) : readings m (l.deliveries+7*i+j) = before (l.deliveries+7*i+j) :=
    freeze _ (Or.inr (Or.inl ⟨by omega,by omega⟩))
  have t4 := atRow 4 (by decide)
  have t5 := atRow 5 (by decide)
  have t6 := atRow 6 (by decide)
  have cFit : before (l.deliveries+7*i+4) < l.cells := fit.dataCell i hi
  have supplied := freeze (l.supplied+before (l.deliveries+7*i+4)) (Or.inr (Or.inr (Or.inl ⟨by
    dsimp [Layout.supplied]; omega,by omega⟩)))
  have absBase := freeze (l.host.cells+2*before (l.deliveries+7*i+4)+1) (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩)))
  have ends := fit.dataEnd
  have capacity := fit.quadEnd
  have supEnd := fit.relativeEnd
  have bankEnd := fit.cellEnd
  by_cases small : before (l.deliveries+7*i+5) < before (l.supplied+before (l.deliveries+7*i+4))
  · by_cases zero : before (l.deliveries+7*i+6) = 0
    · apply run_step_of_eval pub mac r m l .data i used _ ready
      · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedSafe,Code.fixedEval,
          Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t4,t5,t6,supplied,small,zero]
        omega
      · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedEval,Code.evalNat,
          NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t4,t5,t6,supplied,small,zero,
          Layout.liveRow,live,Layout.row,Packing.BottomReports.Writer.write]
    have pos : 0 < before (l.deliveries+7*i+6) := Nat.pos_of_ne_zero zero
    let q : Quad := ⟨before (l.deliveries+7*i+4),before (l.deliveries+7*i+5),
      before (l.host.cells+2*before (l.deliveries+7*i+4)+1)+before (l.deliveries+7*i+5),
      before (l.deliveries+7*i+6)⟩
    have src := fit.dataSource i hi q (by simp [q,Layout.liveRow,live,Layout.row,small,pos])
    dsimp only [q] at src
    apply run_step_of_eval pub mac r m l .data i used _ ready
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,cnt,
        t4,t5,t6,supplied,small,zero,absBase,appendQuad]
      omega
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t4,t5,t6,supplied,small,zero,pos,absBase,
        appendQuad,Layout.liveRow,live,Layout.row,Quad.words,Packing.BottomReports.Writer.write]
  · apply run_step_of_eval pub mac r m l .data i used _ ready
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t4,t5,supplied,small]
      omega
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t4,t5,supplied,small,Layout.liveRow,
        live,Layout.row,Packing.BottomReports.Writer.write]

/-- One verified iteration of any of the three fixed native passes. -/
theorem step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (p : Pass) (i used : ℕ)
    (fit : l.Fits w before) (ready : l.Ready (.ofWords r m)) (freeze : l.Frozen before (readings m))
    (idx : readings r 15 = i) (cnt : readings r 14 = used) (hi : i < p.count l)
    (room : used < 2*l.host.count+l.count) :
    BoundedRun pub mac p.step r m p.step.slots (StepResult l (readings m) i used (p.row l before i)) := by
  cases p with
  | cable side => exact cable_step_run pub mac r m l before side i used fit ready freeze idx cnt hi room
  | data => exact data_step_run pub mac r m l before i used fit ready freeze idx cnt hi room

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRowsProgram.lean
section

/-! # The complete native sparse external fragment directory producer

The three scans run in source-endpoint, destination-endpoint, and data-delivery
order. Word 29 of the indirect control table publishes the resulting row count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.BottomReports.Writer (write write_read)

/-- Chronological quadruple stores followed by the published occupied row count. -/
def Layout.image (l : Layout) (m : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (write m l.quads ((l.stream m).flatMap Quad.words)) (l.control+29) (l.stream m).length

@[simp] theorem Layout.image_count (l : Layout) (m : ℕ → ℕ) :
    l.image m (l.control+29)=(l.stream m).length := Function.update_self ..

/-- Every scalar of every live quadruple survives the publication of the count. -/
theorem Layout.image_quads (l : Layout) (m : ℕ → ℕ) {w : ℕ} (fit : l.Fits w m) :
    CellPacket.WordsAt (l.image m) l.quads ((l.stream m).flatMap Quad.words) := by
  intro i
  have len : (l.stream m).length ≤ 2*l.host.count+l.count := by
    simpa [Layout.stream] using stream_length l.host m (fun c => m (l.supplied+c)) ((List.range l.count).map (l.row m))
  have bound := i.isLt.trans_le (quadWords_length (l.stream m)).le
  have ne : l.quads+i.val ≠ l.control+29 := by rcases fit.controlOutside with h|h <;> omega
  rw [Layout.image,Function.update_of_ne ne]
  exact write_read _ _ _ i

private theorem finish_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before)
    (ready : l.Emitted before (l.stream before) (.ofWords s m)) :
    BoundedRun pub mac finish s m finish.slots (fun z => z.mem=l.image before) := by
  let z := NatState.ofWords s m
  have ctl : z.reg 12=l.control := ready.1 _ (by decide)
  have used : z.reg 14=(l.stream before).length := ready.2.1
  have mem : z.mem=write before l.quads ((l.stream before).flatMap Quad.words) := ready.2.2
  have hc := fit.control
  have safe : finish.fixedSafe w (readings pub) z := by
    simp [finish,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,Code.safeReadOnly,addressOpFits,ctl]
    omega
  apply (finish.runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change (finish.fixedEval (readings pub) z).mem=_
  simp [finish,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,ctl,used,mem,Layout.image]

/-- All three native passes produce the specified stable stream, using at most
256 ticks per potential input row including fixed setup and publication. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout)
    (layout : l=Layout.fromFrame (readings pub 0) (readings m)) (fit : l.Fits w (readings m)) :
    BoundedRun pub mac program s m (256*(2*l.host.count+l.count+1)) (fun z => z.mem=l.image (readings m)) := by
  let before := readings m
  let a := Pass.cable false
  let b := Pass.cable true
  let d := Pass.data
  let qs := a.rows l before l.host.count
  let rs := b.rows l before l.host.count
  have aSize : qs.length≤l.host.count := a.rows_length l before l.host.count
  have bSize : rs.length≤l.host.count := b.rows_length l before l.host.count
  have complete : (qs++rs)++d.rows l before l.count=l.stream before := by
    simp [qs,rs,a,b,d,Pass.rows,Pass.row,Layout.stream,stream,List.filterMap_map]
    rfl
  have pass (p : Pass) (prior : List Quad) (r : Bank w) (mr : Memory w)
      (input : l.Emitted before prior (.ofWords r mr)) (room : prior.length+p.count l≤2*l.host.count+l.count) :=
    pass_run pub mac r mr l before p prior fit input room
      (fun t mt i used h₁ h₂ h₃ h₄ h₅ h₆ => step_run pub mac t mt l before p i used fit h₁ h₂ h₃ h₄ h₅ h₆)
  have start := setup_run pub mac s m l layout fit
  have first (r : Bank w) (mr : Memory w) (input : l.Emitted before [] (.ofWords r mr)) :
      BoundedRun pub mac (FragmentBucket.forEach 15 7 (cableStep false)) r mr (2+l.host.count*((cableStep false).slots+1))
        (l.Emitted before qs) := by
    simpa [a,qs,Pass.count,Pass.boundReg,Pass.step] using pass a [] r mr input (by change 0+l.host.count≤_; omega)
  have whole := start.seq fun r mr hr =>
    (first r mr hr).seq fun t mt ht =>
      (pass b qs t mt ht (by change qs.length+l.host.count≤_; omega)).seq fun u mu hu =>
        (pass d (qs++rs) u mu hu (by change (qs++rs).length+l.count≤_; simp only [List.length_append]; omega)).seq
          fun v mv hv => finish_run pub mac v mv l before fit (complete ▸ hv)
  apply whole.mono _ (fun _ h => h)
  change setup.slots + ((2+l.host.count*((cableStep false).slots+1)) +
    ((2+l.host.count*((cableStep true).slots+1)) + ((2+l.count*(dataStep.slots+1))+finish.slots))) ≤ _
  have hs : setup.slots≤200 := by decide
  have ha : (cableStep false).slots+1≤256 := by decide
  have hb : (cableStep true).slots+1≤256 := by decide
  have hd : dataStep.slots+1≤256 := by decide
  have hf : finish.slots≤20 := by decide
  have h₁ := Nat.mul_le_mul_left l.host.count ha
  have h₂ := Nat.mul_le_mul_left l.host.count hb
  have h₃ := Nat.mul_le_mul_left l.count hd
  omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRowsBucketInput.lean
section

/-! # The native fragment producer supplies the counting sort's tagged input

The bucket pass reads the cell tag and three payload scalars directly from
the published quadruple array. Each accepted tag names a genuine cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments

private theorem cable_cell_lt {l : Layout} {w : ℕ} {m : ℕ → ℕ} (fit : l.Fits w m)
    {i : ℕ} (hi : i<l.host.count) (side : Bool) {q : Quad} (eq : cable l.host m side i=some q) :
    q.cell<l.cells := by
  unfold cable at eq
  split at eq
  · contradiction
  · rename_i h
    obtain ⟨cross,wide⟩ := not_or.mp h
    cases eq
    exact fit.cableCell i hi side wide cross

/-- Every accepted source row carries an in-range destination cell. -/
theorem Layout.stream_cell {l : Layout} {w : ℕ} {m : ℕ → ℕ} (fit : l.Fits w m)
    {q : Quad} (mem : q ∈ l.stream m) : q.cell<l.cells := by
  simp only [Layout.stream,Diagonal.ExternalSew.Fragments.stream,List.mem_append,List.mem_filterMap] at mem
  rcases mem with (⟨i,hi,eq⟩|⟨i,hi,eq⟩)|⟨r,hr,eq⟩
  · exact cable_cell_lt fit (List.mem_range.mp hi) false eq
  · exact cable_cell_lt fit (List.mem_range.mp hi) true eq
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    unfold live at eq
    split at eq
    · cases eq
      exact fit.dataCell i (List.mem_range.mp hi)
    · contradiction

/-- Address a whole quadruple by its row ordinal in the flat scalar array. -/
theorem quad_at (m : ℕ → ℕ) (base : ℕ) (qs : List Quad)
    (rows : CellPacket.WordsAt m base (qs.flatMap Quad.words)) (i : Fin qs.length) :
    CellPacket.WordsAt m (base+4*i.val) qs[i.val].words := by
  induction qs generalizing base with
  | nil => exact i.elim0
  | cons q qs ih =>
    change CellPacket.WordsAt m base (q.words++qs.flatMap Quad.words) at rows
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using rows.left
    · have tail := ih (base+q.words.length) rows.right k
      simpa [Quad.words,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tail

/-- Exact payload consumed by the native bucketer in its three field positions. -/
def fieldValue (q : Quad) (j : Fin 3) : ℕ := q.words[1+j.val]'(by simp [Quad.words]; omega)

/-- The source row of the stream at an ordinal of the published bucket array. -/
def Layout.bucketRow (l : Layout) (m : ℕ → ℕ) (b : FragmentBucket.Layout)
    (count : b.rows=(l.stream m).length) (i : Fin b.rows) : Quad := (l.stream m)[(i.cast count).val]

/-- In-range tagged cell of the actual stream row used in the bucket scan. -/
def Layout.bucketTag {l : Layout} {m : ℕ → ℕ} {w : ℕ} (fit : l.Fits w m)
    (b : FragmentBucket.Layout) (count : b.rows=(l.stream m).length) (cells : b.cells=l.cells)
    (i : Fin b.rows) : Fin b.cells :=
  ⟨(l.bucketRow m b count i).cell,cells ▸ Layout.stream_cell fit (List.getElem_mem _)⟩

/-- After the fragment producer, the actual quadruple bank satisfies the typed bucket
program's complete input contract, including when no row survived the scans. -/
theorem Layout.bucket_input {l : Layout} {m : ℕ → ℕ} {w : ℕ} (fit : l.Fits w m)
    (b : FragmentBucket.Layout) (base : b.quads=l.quads) (count : b.rows=(l.stream m).length)
    (cells : b.cells=l.cells) :
    b.Input (l.bucketTag fit b count cells) (fun i => fieldValue (l.bucketRow m b count i)) (l.image m) := by
  have row (i : Fin b.rows) : CellPacket.WordsAt (l.image m) (b.quads+4*i.val) (l.bucketRow m b count i).words :=
    base ▸ quad_at _ _ _ (l.image_quads m fit) (i.cast count)
  constructor
  · intro i
    simpa [Layout.bucketTag,Quad.words] using row i ⟨0,by simp [Quad.words]⟩
  · intro i j
    simpa only [fieldValue,Nat.add_assoc] using row i ⟨1+j.val,by simp [Quad.words]; omega⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorNativeBucket.lean
section

/-! # Feeding the actual stable-bucket output to the native sparse writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM FragmentBucket Diagonal.ExternalSew.Fragments

/-- The chronological stable-bucket subsequence of the three producer passes
is the span list passed to the private restoration proof. -/
theorem span_list {l : FragmentBucket.Layout} (tag : Fin l.rows → Fin l.cells)
    (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool) (c : Fin l.cells) (qs : List Quad)
    (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell) :
    ((List.finRange l.rows).filter (fun i => tag i=c)).map (fun i => (q i).span data) =
      spans qs data c.val := by
  rw [← enumeration,spans,List.ofFn_eq_map,List.filter_map,List.map_map]
  congr 2
  funext i
  change decide (tag i=c)=decide ((q i).cell=c.val)
  rw [← owner]
  by_cases e : tag i=c
  · simp [e]
  · simp [e]; exact fun h => e (Fin.ext h)

/-- The actual physical cell base and count, read from the two-word header
after the native stable scatter, are the start and length of its true spans. -/
theorem cell_header {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells} {before z : NatState}
    (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool) (c : Fin l.cells) (qs : List Quad)
    (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before z) :
    z.mem (l.pairs+2*c.val)=start tag c.val ∧
    z.mem (l.pairs+2*c.val+1)=(spans qs data c.val).length := by
  refine ⟨result.starts c,?_⟩
  rw [result.counts,←span_list tag q data c qs enumeration owner,←stable_cell]
  simp

/-- All three fields at every sorted word address are the actual logical
offset, physical source and length. Reading those true inputs gives precisely
the spans of the genuine emitted stream in their original order. -/
theorem rows_from_bucket {w : ℕ} {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells}
    {before : NatState} {s : Bank w} {m : Memory w} (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool)
    (c : Fin l.cells) (qs : List Quad) (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before (.ofWords s m))
    : ∀ i : Fin (spans qs data c.val).length,
      Row m (l.triples+3*start tag c.val+3*i.val) (spans qs data c.val)[i] := by
  let P (rs : List Span) := ∀ i : Fin rs.length, Row m (l.triples+3*start tag c.val+3*i.val) rs[i]
  change P (spans qs data c.val)
  rw [←span_list tag q data c qs enumeration owner,←stable_cell]
  let atSlot (k : Fin (count tag c)) := (dest tag).symm (cellPos tag c k)
  intro i
  let k : Fin (count tag c) := ⟨i.val,by simpa using i.isLt⟩
  have field (j : Fin 3) : readings m (l.triples+3*start tag c.val+3*i.val+j.val)=FragmentRows.fieldValue (q (atSlot k)) j := by
      have h := result.fields (atSlot k) j
      change readings m (l.triples+3*(dest tag (atSlot k)).val+j.val)=_ at h
      simpa [atSlot,cellPos_val,k,Nat.mul_add,Nat.add_assoc] using h
  have idx : ((List.finRange (count tag c)).map (fun k => (q (atSlot k)).span data))[i.val]
        =(q (atSlot k)).span data := by simp [k]
  change Row m _ (((List.finRange (count tag c)).map (fun k => (q (atSlot k)).span data))[i.val])
  rw [idx]
  exact ⟨field 0,field 1,(field 2).trans (by simp [FragmentRows.fieldValue,Quad.span,Quad.words])⟩

/-- All three fields at every sorted word address are the actual logical
offset, physical source and length. Reading those true inputs gives precisely
the spans of the genuine emitted stream in their original order. -/
theorem stored_from_bucket {w : ℕ} {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells}
    {before : NatState} {s : Bank w} {m : Memory w} (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool)
    (c : Fin l.cells) (qs : List Quad) (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before (.ofWords s m))
    (reads : ∀ r ∈ spans qs data c.val, r.Reads m)
    (tb : ℕ) (tail : List Bool) (report : CompactWrite.Source m tb tail) :
    Stored m (l.triples+3*start tag c.val) tb (spans qs data c.val) tail :=
  ⟨rows_from_bucket q data c qs enumeration owner result,reads,report⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorNativeArena.lean
section

/-! # Numeric room and source preservation for real compressed cell windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM FragmentBucket Diagonal.ExternalSew.Fragments

/-- The length-only fragment allocation makes every sorted descriptor, live
bit, report and output cursor fit. The compact cell extent can be bounded
using the binary gap encoding independently of the global number of cells. -/
theorem room_from_arena {w : ℕ} (a : FragmentArena.Layout) (c first tb outLen : ℕ)
    (ss : List Span) (tail : List Bool) (cell : c<a.cells) (rows : first+ss.length≤a.capacity)
    (sources : ∀ r ∈ ss, r.source+r.bits.length≤a.start) (reports : tb+tail.length≤a.start)
    (extent : outLen≤a.stride) (fits : a.limit≤2^w) :
    Room w (a.triples+3*first) tb (a.external+c*a.stride) outLen ss tail := by
  have prod := Nat.mul_le_mul_right a.stride (Nat.succ_le_of_lt cell)
  rw [Nat.succ_mul] at prod
  have scale := Nat.mul_le_mul_left 3 rows
  rw [Nat.mul_add] at scale
  have endTable : a.triples+3*first+3*ss.length≤a.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors]; omega
  have low : a.start≤a.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]; omega
  have endDst : a.external+c*a.stride+outLen<a.limit := by
    dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts]; omega
  have output := endDst.trans_le fits
  refine ⟨by omega,fun r hr => ?_,by omega,output,Or.inl (by omega),fun r hr => Or.inl ?_,Or.inl (by omega)⟩
  · have := sources r hr; omega
  · have := sources r hr; omega

/-- Every live and report bit preceding the bucket's three writable arrays
survives the full native count, prefix and scatter program. -/
theorem stored_from_initial {w : ℕ} {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells}
    {before : NatState} {s : Bank w} {m : Memory w} (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool)
    (c : Fin l.cells) (qs : List Quad) (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before (.ofWords s m))
    (reads : ∀ r ∈ spans qs data c.val, ∀ j : Fin r.bits.length, before.mem (r.source+j.val)=r.bits[j].toNat)
    (tb : ℕ) (tail : List Bool) (report : ∀ i : Fin tail.length, before.mem (tb+i.val)=tail[i].toNat)
    (bankEnd : ℕ) (banks : ∀ r ∈ spans qs data c.val, r.source+r.bits.length≤bankEnd) (reportEnd : tb+tail.length≤bankEnd)
    (separation : bankEnd≤l.pairs ∧ bankEnd≤l.triples ∧ bankEnd≤l.cursors) :
    Stored m (l.triples+3*start tag c.val) tb (spans qs data c.val) tail := by
  have keep (j : ℕ) (hj : j<bankEnd) : (m j).val=before.mem j :=
    result.other j (Or.inl (hj.trans_le separation.1)) (Or.inl (hj.trans_le separation.2.1))
      (Or.inl (hj.trans_le separation.2.2))
  apply stored_from_bucket q data c qs enumeration owner result _ tb tail
  · intro i hi
    rw [keep _ (by omega)]
    exact report ⟨i,hi⟩
  · intro r hr i hi
    have := banks r hr
    rw [keep _ (by omega)]
    exact reads r hr ⟨i,hi⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockSparse.lean
section

/-! # The physical sparse exterior directory clock

The fragment producer rereads both cable endpoints and the actual compacted
delivery directory. The stable bucket scans one quadruple per occupied span
and a header for each cell. Their combined clock is bounded by the descriptor
charge at the same row counts, including vacant cable and delivery rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Diagonal.ExternalSew.Fragments

/-- The actual public fragment and bucket loop bounds. -/
def fragmentDirectoryTicks (f : FragmentRows.Layout) (m : ℕ → ℕ) :=
  256*(2*f.host.count+f.count+1)+(31+19*f.cells+38*(f.stream m).length)

/-- Each physical input row and occupied stream row fits a constant number
of the original descriptor scan's steps. -/
theorem fragmentDirectory_le (f : FragmentRows.Layout) (m : ℕ → ℕ)
    (l : LabelIndex.Layout) (before : ℕ → ℕ) (z a : ℕ) (g : GroupWeights.Layout) (t : TeamNative.Layout)
    (cables : f.host.count ≤ l.cableCount) (rows : f.count ≤ l.deliveryCount) (cells : f.cells ≤ l.cells) :
    fragmentDirectoryTicks f m ≤ 32*descriptorTicks l before z a g t := by
  have compact : (f.stream m).length ≤ 2*f.host.count+f.count := by
    simpa only [FragmentRows.Layout.stream,List.length_map,List.length_range] using
      stream_length f.host m (fun c => m (f.supplied+c)) ((List.range f.count).map (f.row m))
  unfold fragmentDirectoryTicks descriptorTicks
  change _ ≤ 32*(LabelIndex.directoryTicks l z before+
    (28+(4*l.labels^2+2)+(2+l.cableCount*23))+_+_+_+
    (CellBanks.setup.slots+l.cells*15+1)+_+(41+l.deliveryCount*43+5)+_)
  omega

/-- The two passes use the physically emitted quadruple bank. The tag of
each occupied row comes from that bank, and the second pass starts at the
exact memory produced by the first. -/
theorem fragmentDirectory_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : FragmentRows.Layout) (b : FragmentBucket.Layout) (ctl : ℕ)
    (layout : f=FragmentRows.Layout.fromFrame (readings pub 0) (readings m))
    (fit : f.Fits w (readings m)) (base : b.quads=f.quads) (rows : b.rows=(f.stream (readings m)).length)
    (cells : b.cells=f.cells) (room : b.Fits w)
    (header : b.Header (readings pub 0) ctl (f.image (readings m)))
    (frame : readings pub 0+92 < 2^w) (control : ctl+33 < 2^w) :
    BoundedRun pub mac (.seq FragmentRows.program FragmentBucket.program) s m (fragmentDirectoryTicks f (readings m))
      (fun _ => True) := by
  let tag := f.bucketTag fit b rows cells
  let fields := fun i => FragmentRows.fieldValue (f.bucketRow (readings m) b rows i)
  have first := FragmentRows.program_run pub mac s m f layout fit
  have finish (u : Bank w) (mu : Memory w) (image : readings mu=f.image (readings m)) :=
    FragmentBucket.program_runs pub mac u mu b tag fields (readings pub 0) ctl room
      (image ▸ f.bucket_input fit b base rows cells) rfl (image ▸ header) frame control
  apply (first.seq (Q:=fun _ => True) (t:=31+19*b.cells+38*b.rows)
    (fun u mu image => (finish u mu image).mono le_rfl (fun _ _ => True.intro))).mono
  · simp only [fragmentDirectoryTicks,cells,rows,le_refl]
  · exact fun _ _ => True.intro

/-- The charged event stream is the unique returned stream of both native passes. -/
theorem fragmentDirectory_return {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    {f : FragmentRows.Layout} (real : BoundedRun pub mac (.seq FragmentRows.program FragmentBucket.program) s m
      (fragmentDirectoryTicks f (readings m)) (fun _ => True))
    (run : Runs pub mac (.seq FragmentRows.program FragmentBucket.program) s m es t mt) :
    traceCost es ≤ fragmentDirectoryTicks f (readings m) := by
  obtain ⟨fs,u,mu,replay,cost,_⟩ := real
  exact (run.unique_of_deterministic (by decide) replay).1 ▸ cost

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorUnique.lean
section

/-! # Uniqueness of the logical signed input on an occupied physical call row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellSparse CellMacro CellDispatch CompactMachine Evaluator
open private record_unique from OAI.Computability.BorderVNP.CoverDeckChildFrames
open private value value_bits from OAI.Computability.BorderVNP.CellPacketReadTags

private theorem natBits_inj {x y : ℕ} (h : x.bits=y.bits) : x=y :=
  (value_bits x).1.symm.trans ((congrArg (fun ds : List Bool => value 0 ds.reverse) h).trans (value_bits y).1)

private theorem words_inj {xs ys : List ℕ}
    (same : Generator.records (xs.map Nat.bits) = Generator.records (ys.map Nat.bits)) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Generator.records]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Generator.records] at same
    | cons y ys =>
      simp only [List.map_cons,Generator.records,List.cons.injEq,true_and] at same
      obtain ⟨front,tail⟩ := record_unique _ _ _ _ same
      exact congrArg₂ List.cons (natBits_inj front) (ih tail)

/-- Two encodings read by the private sparse expander can differ in their
physical source addresses. Equal transmitted bytes recover the same
dense logical wires and the same trailing report. -/
theorem expand_of_encode {width width' p p' : ℕ} {tail tail' : List Bool} (xs ys : List Span)
    (same : encode width tail p xs = encode width' tail' p' ys) :
    expand width tail p xs = expand width' tail' p' ys := by
  induction xs generalizing width width' p p' tail tail' ys with
  | nil =>
    cases ys with
    | cons y ys => simp [encode] at same
    | nil =>
      obtain ⟨size,last⟩ := record_unique _ _ _ _ (List.cons.inj same).2
      exact congrArg₂ List.append (congrArg (fun k => List.replicate k false) (natBits_inj size)) last
  | cons x xs ih =>
    cases ys with
    | nil => simp [encode] at same
    | cons y ys =>
      simp only [encode,List.append_assoc,List.cons.injEq,true_and] at same
      obtain ⟨size,more⟩ := record_unique _ _ _ _ same
      obtain ⟨values,endOfRun⟩ := record_unique _ _ _ _ more
      simp only [expand,natBits_inj size,values,ih ys endOfRun]

private theorem unique_frame (xs ys a b : List Bool)
    (h : FieldDecoder.frame xs++a=FieldDecoder.frame ys++b) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [FieldDecoder.frame]
  | cons x xs ih =>
    cases ys with
    | nil => simp [FieldDecoder.frame] at h
    | cons y ys =>
      simp only [FieldDecoder.frame,List.cons_append,List.cons.injEq,true_and] at h
      exact congrArg₂ List.cons h.1 (ih ys h.2)

private theorem unpack_eq {w : ℕ} (hw : 0<w) {xs ys : List Bool} (h : CompactFrame.pack w xs = CompactFrame.pack w ys) :
    xs=ys := by
  have bits := congrArg TeamPrivateCall.inputBits h
  rw [CompactFrame.inputBits_pack hw,CompactFrame.inputBits_pack hw] at bits
  exact unique_frame xs ys _ _ bits

/-- The self-delimiting packet recovers the true private-wire count, every
original directory operand, and every decoded external bit. -/
theorem logical_input_unique {D D' : Directory} {p p' : ℕ} {u v : Field}
    (same : Packet.input D p u.bytes = Packet.input D' p' v.bytes) :
    (⟨D,p,u.values⟩ : CellInput) = ⟨D',p',v.values⟩ := by
  obtain ⟨front,ext⟩ := record_unique _ _ _ _ same
  have words := words_inj front
  have decoded := congrArg Packet.parse words
  rw [Packet.parse_words,Packet.parse_words] at decoded
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj decoded)
  exact congrArg (fun data => CellInput.mk D p data) (expand_of_encode u.spans v.spans ext)

/-- Choosing a different completing joint tuple for the same local native
prefix leaves the input of each owned cell uniquely determined by the
burst actually fetched from its row. This includes rejected private assignments. -/
theorem owned_input_unique {w n : ℕ} {pub : Arg → Word w} {m : Memory w}
    (A B : Evaluator.GeneratedCells driver n pub m) (i : ℕ)
    (fit : i<(Frame.ofMemory pub m).count) (mine : readings m ((Frame.ofMemory pub m).address i)=(Frame.ofMemory pub m).team)
    {D D' : Directory} {p p' : ℕ} {u v : Field}
    (left : A.payload i = Packet.input D p u.bytes) (right : B.payload i = Packet.input D' p' v.bytes)
    (first : A.cell i = ⟨D,p,u.values⟩) (next : B.cell i = ⟨D',p',v.values⟩) : A.cell i=B.cell i := by
  have h := (A.packed.words i fit mine).symm.trans (B.packed.words i fit mine)
  rw [left,right] at h
  exact first.trans ((logical_input_unique (unpack_eq A.packed.width h)).trans next.symm)

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end
