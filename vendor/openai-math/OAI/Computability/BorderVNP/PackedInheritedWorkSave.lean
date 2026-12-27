-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.PackedCompilerRows
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Computability.BorderVNP.ShortenDenseFitted
import OAI.Computability.BorderVNP.DiagonalSpecializedFlatReplay
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.PackedInheritedWorkJointImage
import OAI.Computability.BorderVNP.PackedInheritedWorkPortPath

-- OAI/Computability/BorderVNP/PackedInheritedHookPhysical.lean
section

/-! # The live immutable hook frame writes the physical terminal row

The stable query reads the selected seed count, the actual successor cable
base, and the old band's clipped ordinal. The word bound includes the full
bin count: an empty clipped band may encode an unused ordinal past the end
of its gathered word. The record remains a zero-span equality in that case.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

private theorem ordinal_le_bin {D m : ℕ} [NeZero D] {P : Type*} {A : Type} {bits : P → ℕ} (N : Network D P bits)
    (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (names : A → ℕ) (a : A)
    (z : {z : N.Edge // bin z = some a}) (b : Band D) :
    (descriptor N bin perm m names z b).ordinal ≤ count N bin a := by
  let T := {z : N.Edge // bin z = some a}
  let w (u : T) := N.width u.val
  have total : count N bin a = ∑ u : T, w u := by
    simp only [SeedIntervals.count,BinBits,Fintype.card_sigma,Fintype.card_fin]
    rfl
  have one : (∑ u : T,if u = z then w z else 0) = w z := by
    simpa only [Finset.mem_univ,ite_true] using Finset.sum_ite_eq' (Finset.univ : Finset T) z (fun _ => w z)
  have he : cableOffset N bin a z.val + N.width z.val ≤ count N bin a := by
    rw [total]
    change (∑ u : T,if cableName N u.val < cableName N z.val then w u else 0) + w z ≤ _
    apply (congrArg (fun x => (∑ u : T,if cableName N u.val < cableName N z.val then w u else 0)+x) one.symm).le.trans
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    by_cases h : u = z
    · subst u
      simp
    · by_cases hl : cableName N u.val < cableName N z.val <;> simp [h,hl]
  let d := descriptor N bin perm m names z b
  have hl : d.localStart ≤ N.width z.val := Nat.min_le_left _ _
  change d.start + d.localStart - d.lo ≤ _
  exact (Nat.sub_le _ _).trans ((Nat.add_le_add_left hl d.start).trans he)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)

/-- The fixed native hook program, including its enable and destination columns. -/
noncomputable def native := (exists_frame e seed F counts cut occupied).choose

omit [NeZero D] in
/-- Number of gates in the fixed hook frame, with the dynamic count join, cut pass,
virtual endpoint pass and arithmetic serialization all charged. -/
theorem native_size : (native e seed F counts cut occupied).size ≤ counts.size +
    PackedDeckScore.queryCost (PackedDeckScore.batchBits (S × (Fin D × Bool)) (Row old D)) d w +
    cut.size + (Views.frame F).size + 1 + Fintype.card (Row old D)*(nodes e*(100*(w+1)^2)) := by
  have hf := (exists_frame e seed F counts cut occupied).choose_spec.1
  have hsize := operands_size e seed F counts cut
  have hm := matched_size e seed F counts
  exact hf.trans (by omega)

omit [NeZero D] in
/-- The native program carries the successor's live enable verbatim, including empty live intervals. -/
theorem native_enabled (x : σ → Bool) (r : Row old D) :
    (native e seed F counts cut occupied).eval x (r,.inl ()) = x (occupied (candidate e (n := n) r)) :=
  ((exists_frame e seed F counts cut occupied).choose_spec.2 x r).1

variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G e p bin perm positive first q).Site → Fin C) (aux : (G e p bin perm positive first q).Site → ℕ)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "sID" => siteRows e p oldSite seed
local notation3 "eID" => outputRows e p bin perm positive first q oldEdge seed
variable {x : σ → Bool} (rep : Represents (G e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
  (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (room : ∀ v, incoming (G e p bin perm positive first q) v < 2^w)
variable (names : S → ℕ) (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool)
local notation3 "r₀" => ((oldEdge z.val,i,src) : Row old D)
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "desc₀" => descriptor p.layout bin perm m names z (some (i,true))
local notation3 "u₀" => seedHook e p bin perm a i z src
local notation3 "v₀" => (G₀).dst u₀
local notation3 "wire₀" => wireStart G₀ eID portID v₀ ⟨u₀,.inr rfl⟩
variable (hcount : value (fun j => counts.eval x (a,none,j)) = blocks p.layout bin perm m a)
variable (hcut : ∀ field, value (fun j => cut.eval x ((oldEdge z.val,some (i,true)),field,j)) =
  CutCircuit.Result.read (descriptor p.layout bin perm m names z (some (i,true))) field)

include rep room hcount hcut in
/-- The four source words of the native program are exactly the matched count, physical
span and ordinal, and destination incidence word start. -/
theorem operands_live (arg : Arg) :
    value (fun j => (operands e seed F counts cut).eval x (r₀,arg,j)) = fields j₀ (desc₀).span (desc₀).ordinal wire₀ arg := by
  cases arg with
  | matched =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inl]
    exact (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a i z src).2.trans hcount
  | span =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inr,parallelFrame_eval_inl]
    exact hcut .span
  | ordinal =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inr,parallelFrame_eval_inl]
    exact hcut .ordinal
  | wire =>
    simp only [operands,Frame.select_eval,parallelFrame_eval_inr]
    rw [candidate_hook e seed p bin perm positive first q oldEdge a i z src]
    exact Views.dest_value F G₀ cell aux sID eID portID rep room u₀

include rep room hcount hcut in
/-- Every occupied terminal hook candidate emits the native site address and exact
nine-word equality payload on the immutable branch, for both orientations. -/
theorem native_live (hone : 1 < 2^w)
    (fit : Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j₀ +
      incoming G₀ v₀ + count p.layout bin (perm i a) < 2^w) :
    value (fun j => (native e seed F counts cut occupied).eval x (r₀,.inr (.inl j))) =
      (F.sites (sID v₀)).val ∧
    ∀ j : Fin 9, value (fun k => (native e seed F counts cut occupied).eval x (r₀,.inr (.inr (j,k)))) =
      (Packet.record (terminalHook e p bin perm positive first q a id (workAt e p bin perm positive first q)
        sID eID portID names i z src))[j.val]?.getD 0 := by
  obtain ⟨_,hp,hw⟩ := (exists_frame e seed F counts cut occupied).choose_spec.2 x r₀
  constructor
  · apply (congrArg value (funext hp)).trans
    rw [candidate_hook e seed p bin perm positive first q oldEdge a i z src]
    exact rep.dst u₀
  · intro j
    let input := fun arg => value (fun l => (operands e seed F counts cut).eval x (r₀,arg,l))
    let data := fields j₀ (desc₀).span (desc₀).ordinal wire₀
    have hd : input = data := funext (operands_live e seed F counts cut p bin perm positive first q
      oldSite oldEdge portID cell aux rep room names a i z src hcount hcut)
    have hdata (arg : Arg) : data arg < 2^w := (congrFun hd arg).symm.trans_lt (value_lt _)
    let cap := Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*j₀
    have hs : originalScale e*j₀ ≤ cap := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin e.count) (.inr (.inl ()))).isLt.le)
    have ho := ordinal_le_bin (m := m) p.layout bin perm names (perm i a) z (some (i,true))
    have hv : wire₀ ≤ incoming G₀ v₀ := (Nat.le_add_right _ _).trans (wireEnd_le G₀ eID portID _ _)
    have hstage : originalScale e * data .matched + data .ordinal < 2^w :=
      ((Nat.add_le_add hs ho).trans (Nat.add_le_add_right (Nat.le_add_right cap _) _)).trans_lt fit
    have hwire : Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*data .matched + data .wire < 2^w :=
      ((Nat.add_le_add_left hv cap).trans (Nat.le_add_right _ _)).trans_lt fit
    have hw' := hw j
    change (wordExpr e j).Fits w input → _ at hw'
    have safe : (wordExpr e j).Fits w data :=
      words_fit e w data hdata hone hstage hwire _ (List.getElem_mem (j.isLt.trans_eq (code_length e).symm))
    have hout := hw' (hd.symm ▸ safe)
    change value _ = (Packet.record ((code e).read input))[j.val]?.getD 0 at hout
    rw [hd,show (code e).read data = _ from read_record e p bin perm positive first q a sID eID portID names i z src] at hout
    exact hout

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalProfileGuardTags.lean
section

/-! # Local tagged observation fiber for a profile selector or terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Packing.Inherited BankSite CellSparse Diagonal.CellEntries
open private bits_left bits_right from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
open private exterior read_inputs from OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
open scoped Classical

/-- A field and a tagged table with the same Boolean indicator agree on success, and
the passing tagged indicator has zero scalar multiplicity at every position. -/
theorem guard_agrees {K Param Gadget : Type*} [Field K] (check : Prop) [Decidable check] :
    let f := if check then (1 : K) else 0
    let z := if check then (1 : Entry Param Gadget) else 0
    (f = 1 ↔ z ≠ 0) ∧ ∀ a, (counters z).2 a = 0 := by
  by_cases h : check <;> simp only [h,ite_true,ite_false,ne_eq,zero_ne_one,one_ne_zero,
    not_false_eq_true,not_true_eq_false,eq_self,iff_self,true_and]
  all_goals intro a; rfl

/-- Read a guard on the actual incident and exterior inputs. Its unique work vector
depends only on those inputs. Its successful native report is empty. -/
theorem guard_tag_read {D ne np : ℕ} {P K Param Gadget : Type} [Fintype P] [Field K]
    {bits : P → ℕ} (N : Network D P bits) (v : N.Site)
    (aux : N.Site → ℕ) (rows : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (site : Site) (work : site.work = aux v) (inc : site.incoming = incoming N v)
    (noLoop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val)
    (table : N.Tables K) (target : N.Assignment → Fin site.work → Bool)
    (observe : ∀ ext bank,
      let y := (cellView N aux bank).wires rows ports v
      site.observe bank = if (fun k : Fin site.work => bank k.val) = target y ∧
        N.read table y ext v = 1 then some [] else none)
    (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ a : Attached N v, Fin (bits a.val) → Bool)
    (tag : Entry Param Gadget) (number : Gadget ↪ ℕ)
    (agree : (table v z x = 1 ↔ tag ≠ 0) ∧ ∀ a, (counters tag).2 a = 0) :
    Nonempty (site.TagRead (inputWords N rows ports v z x ∘ Fin.cast inc) (fun _ => True) tag number) := by
  let raw := inputWords N rows ports v z x
  let inp := raw ∘ Fin.cast inc
  let zero := fun _ : Fin (aux v) => false
  let base := Inherited.bits zero raw
  let y := (cellView N aux base).wires rows ports v
  let ext := exterior N v x
  have ht : N.read table y ext v = table v z x := read_inputs N rows ports v aux noLoop zero z x table
  refine ⟨⟨target y,[],trivial,?_,?_⟩⟩
  · intro g os _
    let b := Inherited.bits g inp
    have hw : (cellView N aux b).wires rows ports v = y := by
      apply view_wires_eq N v aux rows ports noLoop b base
      intro i
      calc
        b (aux v+i.val) = b (site.work+(Fin.cast inc.symm i).val) := congrArg b (by rw [work]; rfl)
        _ = inp (Fin.cast inc.symm i) := bits_right g inp _
        _ = raw i := rfl
        _ = base (aux v+i.val) := (bits_right zero raw i).symm
    have hg : (fun i : Fin site.work => b i.val) = g := funext (bits_left g inp)
    have h := observe ext b
    dsimp only at h
    rw [hw,hg,ht,agree.1] at h
    change site.observe b = some os ↔ _
    rw [h]
    by_cases ok : g = target y ∧ tag ≠ 0
    · simp [ok,eq_comm]
    · rw [ite_eq_right ok]
      simp only [reduceCtorEq,false_iff]
      tauto
  · intro _ a
    rw [agree.2 a]
    rfl

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalStageBirthTags.lean
section

/-! # Pointwise tags of the actual newly installed private programs at a dense stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Cover Crossing Shortening Adaptive CombiningStep StaticRows Packing Packing.Inherited PackedHistoryCircuit.Normalized
open Packing.InheritedProfile Packing.BankSite
open scoped Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {D m k d next exp : ℕ} [NeZero D] {P I K B E : Type} [Fintype P] [Fintype I] [Fintype B]
    [Field K] [Field E] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    {Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    (s : Stage m B next child) (input : ∀ j, Tracked Team Param Gadget exp (child j).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (next+1)) × B) → ℕ)

local notation3 "G₀" => (s.result e q).pack.layout
local notation3 "tags₀" => (stageOutput s input e y hy pos q).tags
local notation3 (prettyPrint := false) "programs₀" => s.privatePrograms e q old siteID edgeID portID seedName (num ∘ pos)

/-- All three kinds of fresh sites have their true sparse observation fiber on the
same sorted stage and histogram as the specialized tagged history. -/
theorem stage_birth_tagModel (a : (I → Deck (next+1)) × B) (v : TemplateSite e) :
    Site.Lineage.TagModel G₀ edgeID portID (.inr ⟨a,v⟩) (programs₀ (.inr ⟨a,v⟩))
      (fun _ => True) tags₀ num := by
  rcases v with ⟨⟩ | t | ⟨i,v⟩
  · intro z x
    let aux := workAt e s.input s.label s.perm s.orient (0,false) q
    let site := originSite e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID
    apply guard_tag_read G₀ (.inr ⟨a,.inl ()⟩) aux edgeID portID site rfl rfl
      (profile_noLoop e s.input s.label s.perm s.orient (0,false) q a (.inl ()))
      (s.result e q).pack.table (originWork e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID)
      (origin_observe e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID) z x _ num
    exact guard_agrees _
  · intro z x
    let aux := workAt e s.input s.label s.perm s.orient (0,false) q
    let site := terminalSite e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID seedName t
    apply guard_tag_read G₀ (.inr ⟨a,.inr (.inl t)⟩) aux edgeID portID site rfl rfl
      (profile_noLoop e s.input s.label s.perm s.orient (0,false) q a (.inr t))
      (s.result e q).pack.table (terminalWork e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID seedName t)
      (fun ext bank => terminal_observe e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID ext bank seedName t)
      z x _ num
    exact guard_agrees _
  · intro z x
    let src : Pack D (Fin k × P) (fun p => bits p.2) (Entry Param Gadget) :=
      ⟨s.input.layout,(ordered s input).tags⟩
    exact PaidSite.tag_read e src s.input.table s.label s.perm s.orient (0,false) q pos num a i v edgeID portID z x

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalStageTagModels.lean
section

/-! # Complete pointwise tagged models of a physically normalized crossing stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Diagonal.CellEntries

/-- Equal numerical sparse edge names give exactly the same physical input
and tagged work predicate, even when the capacity is presented differently. -/
theorem TagModel.numbered {D m n np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
    (N : Network D P bits) (old : N.Edge ↪ Fin m) (new : N.Edge ↪ Fin n) (ports : P ↪ Fin np) (v : N.Site)
    (p : Lineage (Inherited.incoming N v)) (compatible : (Fin p.birth.work → Bool) → Prop)
    (t : N.Tables (Entry Param Gadget)) (number : Gadget ↪ ℕ) (cap : n=m) (rows : ∀ z, (new z).val=(old z).val)
    (model : TagModel N old ports v p compatible t number) : TagModel N new ports v p compatible t number := by
  subst n
  obtain rfl : new=old := DFunLike.ext _ _ fun z => Fin.ext (rows z)
  exact model

/-- Pointwise equivalent predicates select identical original private work. -/
theorem TagModel.congrPred {D m np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
    {N : Network D P bits} {rows : N.Edge ↪ Fin m} {ports : P ↪ Fin np} {v : N.Site}
    {p : Lineage (Inherited.incoming N v)} {pred next : (Fin p.birth.work → Bool) → Prop}
    {tags : N.Tables (Entry Param Gadget)} {number : Gadget ↪ ℕ}
    (old : TagModel N rows ports v p pred tags number) (eq : ∀ g, pred g ↔ next g) :
    TagModel N rows ports v p next tags number :=
  (funext fun g => propext (eq g)) ▸ old

end Packing.Inherited.Site.Lineage

namespace Diagonal.CellEntries.DenseReplay

open Cover Crossing Shortening Adaptive PublicParallel Packing Packing.Inherited PackedHistoryCircuit.Normalized
open Diagonal.ExternalSew Site.Programs
open scoped Classical

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {D m k d next exp : ℕ} [NeZero D] {P I K B E : Type} [Fintype P] [Fintype I] [Fintype B]
    [Field K] [Field E] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    {Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    (s : Stage m B next child) (input : ∀ j, Tracked Team Param Gadget exp (child j).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np cap : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (seed : ((I → Deck (next+1)) × B) → ℕ) (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin cap)
    (hcap : s.rowCount=k*cap) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (pred : ∀ j, (child j).pack.layout.Site → (ℕ → Bool) → Prop)
    (models : ∀ j, TagModels (child j).pack.layout (rows j) port (old j) (input j).tags num (pred j))

local notation3 "ports" => Parallel.portRows k port
local notation3 "tagged" => (fun j : Fin k => (⟨(child j).pack.layout,(input j).tags⟩ : Pack D P bits (Entry Param Gadget)))
local notation3 "before" => CutCircuit.denseRows (raw child).layout s.slot

omit [Field K] in
include hcap hslot models in
/-- The physically ordered input carries the old birth program at each
child vertex, with the same prescribed independent choices. -/
theorem ordered_tagModel (i : Fin k) (v : (child i).pack.layout.Site) :
    Site.Lineage.TagModel s.input.layout before ports ⟨i,v⟩ ((old i v).castWidth (s.input_incoming i v).symm)
      (fun g => pred i v (extendWork g)) (ordered s input).tags num := by
  let p := old i v
  let parallel := parallelPacks tagged
  let t := p.castWidth (Parallel.incoming_eq (fun j => (child j).pack.layout) i v).symm
  let test := fun (g : Fin p.birth.work → Bool) => pred i v (extendWork g)
  have h := Site.Lineage.TagModel.parallel tagged rows port i v p test num (models i v)
  have atRows := Site.Lineage.TagModel.numbered parallel.layout (parallelName rows) s.slot ports ⟨i,v⟩ t test parallel.table
    num hcap hslot h
  exact Site.Lineage.TagModel.dense parallel s.slot ports ⟨i,v⟩ t test num atRows

include hcap hslot models in
/-- The entire actual stage, before the second dense save, preserves the
pointwise signed observation fiber on the specialized tags. Only retained
old sites carry independent bottom-work predicates. -/
theorem stage_tagModels :
    TagModels (s.result e q).pack.layout edgeID ports
      (s.privatePrograms e q old siteID edgeID ports seed (num ∘ pos)) (stageOutput s input e y hy pos q).tags num
      (carryPred (normalizedStage e s q).site (fun v => pred v.1 v.2)) := by
  intro v
  rcases v with v | ⟨a,v⟩
  · let prior := (old v.1 v.2).castWidth (s.input_incoming v.1 v.2).symm
    have hm := ordered_tagModel s input num old port rows hcap hslot pred models v.1 v.2
    have src := Site.Lineage.TagModel.orderedLayer e y hy s.input s.label s.perm seed s.orient (0,false) q v before
      edgeID ports prior (fun g => pred v.1 v.2 (extendWork g)) (ordered s input).tags pos num hm
    exact Site.Lineage.TagModel.congrPred src (fun g =>
      (carryPred_old (normalizedStage e s q).site (fun u => pred u.1 u.2) v (extendWork g)).symm)
  · have src := stage_birth_tagModel s input e y hy pos num q old siteID edgeID ports seed a v
    exact Site.Lineage.TagModel.congrPred src (fun g => ⟨fun _ =>
      carryPred_new (normalizedStage e s q).site _ (fun _ eq => Sum.inl_ne_inr eq) (extendWork g),fun _ => True.intro⟩)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalStageSavedTags.lean
section

/-! # The pointwise tagged fibers after a normalized stage's actual dense save -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Adaptive PublicParallel Packing Packing.Inherited Epoch.Round
open Diagonal.CellEntries Diagonal.ExternalSew Site.Programs
open scoped Classical
attribute [local instance] portFintype

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

/-- Sort the true result cables and transport both the original work predicate and
the tag table to the physical stored state. -/
theorem carryPrivatePrograms_tagModels {D d ne nf np : ℕ} {K Q I Param Gadget : Type}
    [Fintype I] {fin fin' : Fintype Q} {bits : Q → ℕ}
    (p saved : PlacedPack D Q bits K I d) (edge : p.pack.layout.Edge ↪ Fin ne)
    (port : Q ↪ Fin np) (stored : saved = p.dense edge)
    (old : @Site.Programs D Q fin bits p.pack.layout)
    (tags : p.pack.layout.Tables (Entry Param Gadget)) (num : Gadget ↪ ℕ)
    (pred : p.pack.layout.Site → (ℕ → Bool) → Prop)
    (model : @TagModels D ne np Q fin bits Param Gadget p.pack.layout edge port old tags num pred)
    (dest : saved.pack.layout.Edge ↪ Fin nf) (cap : nf = ne)
    (names : HEq dest (CutCircuit.denseRows p.pack.layout edge)) :
    let storage := privateStorage p saved edge stored
    @TagModels D nf np Q fin' bits Param Gadget saved.pack.layout dest port
      (carryPrivatePrograms p saved edge stored (fin' := fin') old) (storage.tables tags) num
      (carryPred (Retains.store storage).site pred) := by
  subst saved
  subst nf
  have enum : fin' = fin := Subsingleton.elim _ _
  subst fin'
  obtain rfl := eq_of_heq names
  let _ := fin
  intro storage v
  let host := (Retains.store storage).site
  have agrees : carryPred host pred v = pred v := by
    funext g
    exact propext (carryPred_old host pred v g)
  rw [agrees]
  exact Site.Lineage.TagModel.dense (⟨p.pack.layout,tags⟩ : Pack D Q bits (Entry Param Gadget)) edge port v
    (old v) _ num (model v)

namespace Program

variable {D m k b exp : ℕ} [NeZero D] {K I P E Team Param Gadget : Type}
    [Field K] [Field E] [Fintype I] [Fintype P] [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows)
    (layout : F.SiteModelRows store rows) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)

/-- Child tags indexed by the same enumeration of original teams as the public replay. -/
abbrev ReplayInput (n : ℕ) (x : A n) := by
  letI : Fintype (Port k Team n) := Replay.batchFinite k Team n
  exact Tracked (Port k Team n) Param Gadget exp (view n x).pack.layout

/-- The public and private normalized updates use the same result histogram, row
injections and second sort. This includes the original work predicate at every retained host. -/
theorem savePrivatePrograms_tagModels (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (input : ∀ j, ReplayInput (k := k) (Team := Team) (Param := Param) (Gadget := Gadget) (exp := exp) (view := view) i.val (c j))
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (pred : ∀ j, (view i.val (c j)).pack.layout.Site → (ℕ → Bool) → Prop)
    (models : ∀ j, TagModels (view i.val (c j)).pack.layout (layout.edges i.val (c j)) (rows.ports i.val)
      (old j) (@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team i.val) _ _ _ (input j)) num (pred j)) :
    let st := F.stage i c
    let state := F.advance i c q
    let save := namesStorage F store
    TagModels (view (i.val+1) state).pack.layout (layout.edges (i.val+1) state) (rows.ports (i.val+1))
      (F.savePrivatePrograms store rows (num ∘ pos) i c q old)
      (@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team (i.val+1)) _ _ _
        (DenseReplay.move F y hy pos save i.val i.isLt c input q)) num
      (carryPred ((normalizedStage e st q).trans (Retains.store (save i c q))).site (fun v => pred v.1 v.2)) := by
  intro st state save
  let _ : Fintype (Port k Team i.val) := Replay.batchFinite k Team i.val
  let edge := store.number i c q
  let outPort := rows.ports (i.val+1)
  let fresh := st.privatePrograms e q old (rows.sites i c q) edge outPort (rows.seeds i) (num ∘ pos)
  let atStage := DenseReplay.stageOutput st input e y hy pos q
  let test := carryPred (normalizedStage e st q).site (fun v => pred v.1 v.2)
  have ports {nf : ℕ} (dest : (Fin k × Port k P i.val) ↪ Fin nf)
      (cap : nf = k*rows.nPort i.val)
      (ids : ∀ u, (dest u).val = (Parallel.portRows k (rows.ports i.val) u).val) :
      TagModels (st.result e q).pack.layout edge dest
        (st.privatePrograms e q old (rows.sites i c q) edge dest (rows.seeds i) (num ∘ pos)) atStage.tags num test := by
    subst nf
    obtain rfl : dest = Parallel.portRows k (rows.ports i.val) := DFunLike.ext _ _ fun u => Fin.ext (ids u)
    exact DenseReplay.stage_tagModels st input e y hy pos num q old (rows.sites i c q) edge
      (rows.ports i.val) (rows.seeds i) (fun j => layout.edges i.val (c j)) (layout.inputCap i c)
      (layout.inputRows i c) pred models
  have h := ports outPort (layout.portCap i) (layout.portRows i)
  have saved := carryPrivatePrograms_tagModels (fin' := portFintype (k := k) (P := P) (b := i.val+1)) (st.result e q) (view (i.val+1) state) edge outPort
    (store.stored i c q) fresh atStage.tags num test h (layout.edges _ state) (layout.savedCap i c q)
    (layout.savedRows i c q)
  dsimp only [test] at saved
  rw [carryPred_trans] at saved
  exact saved

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalInnerTagModels.lean
section

/-! # All pointwise sparse observations on the selected normalized inner history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Diagonal.ExternalSew

/-- In a parallel disjoint union, retaining an original private predicate reads only
the matching child, even when different copies have equal public descriptions. -/
theorem carryPred_parallel {D k : ℕ} {P : Type} {bits : P → ℕ}
    {N M : Fin k → Network D P bits} (r : ∀ j, Retains (N j) (M j))
    (pred : ((j : Fin k) × (N j).Site) → (ℕ → Bool) → Prop) :
    @carryPred ((j : Fin k) × (N j).Site) ((j : Fin k) × (M j).Site) (Retains.parallel r).site pred =
      fun (v : (j : Fin k) × (M j).Site) b => @carryPred (N v.1).Site (M v.1).Site
        (r v.1).site (fun u => pred ⟨v.1,u⟩) v.2 b := by
  funext v b
  obtain ⟨j,v⟩ := v
  apply propext
  constructor
  · intro h u eq
    exact h ⟨j,u⟩ (congrArg (Sigma.mk j) eq)
  · rintro h ⟨i,u⟩ eq
    change (⟨i,(r i).site u⟩ : (a : Fin k) × (M a).Site) = ⟨j,v⟩ at eq
    obtain rfl : i = j := congrArg Sigma.fst eq
    exact h u (eq_of_heq (Sigma.mk.inj eq).2)

end Packing.Inherited.Site.Programs

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Adaptive Packing Packing.Inherited Epoch.Round
open Diagonal.CellEntries Diagonal.ExternalSew Site.Programs
open scoped Classical
attribute [local instance] portFintype

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {D m k b exp : ℕ} [NeZero D] {K I P E Team Param Gadget : Type}
    [Field K] [Field E] [Fintype I] [Fintype P] [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows)
    (layout : F.SiteModelRows store rows) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)

local notation3 "leaf₀" => (fun a => (view 0 a).pack)
local notation3 "net₀" => (fun n a => (view n a).pack.layout)
local notation3 "move₀" => DenseReplay.move (Team := Team) (Param := Param) (exp := exp) F y hy pos (namesStorage F store)

/-- Replaying any height of the real public histogram tree preserves the sparse
observation fiber for every locally assigned input and every original private choice. -/
theorem joined_replay_tagModels (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (input : ∀ i, Tracked Team Param Gadget exp (view 0 (flat i)).pack.layout)
    (pred : ∀ i, (view 0 (flat i)).pack.layout.Site → (ℕ → Bool) → Prop)
    (models : ∀ i, TagModels (view 0 (flat i)).pack.layout (layout.edges 0 (flat i)) (rows.ports 0)
      (initial i) (input i).tags num (pred i))
    (q : (F.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    let a := leavesEquiv k _ n flat
    let state := RowTrace.state F.system n hn a q
    let tracked := Replay.publicReplay F.system net₀ move₀ n hn a (Replay.flatInputs (net₀ 0) n flat input) q
    TagModels (view n state).pack.layout (layout.edges n state) (rows.ports n)
      (F.replayPrivatePrograms store rows (num ∘ pos) n hn a (nestedPrivatePrograms leaf₀ n flat initial) q)
      (@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team n) _ _ _ tracked) num
      (carryPred (normalizedAncestry F (namesStorage F store) n hn a q).site
        (fun v => let u := originalNames leaf₀ n flat v; pred u.1 u.2)) := by
  induction n with
  | zero =>
    intro a state tracked v
    apply (models 0 v).congrPred
    intro g
    exact (carryPred_old (Function.Embedding.refl _) (pred 0) v (extendWork g)).symm
  | succ n ih =>
    intro a state tracked
    let hj := Nat.lt_of_succ_le hn
    let index : Fin b := ⟨n,hj⟩
    let sub (j : Fin k) (l : Fin (k^n)) := flat (copyIndex k n (j,l))
    let c (j : Fin k) := RowTrace.state F.system n hj.le (a j) (q.1 j)
    let childTags (j : Fin k) := Replay.publicReplay F.system net₀ move₀ n hj.le (a j)
      (Replay.flatInputs (net₀ 0) n (sub j) (fun l => input (copyIndex k n (j,l)))) (q.1 j)
    let bank := nestedPrivatePrograms leaf₀ (n+1) flat initial
    let old (j : Fin k) := F.replayPrivatePrograms store rows (num ∘ pos) n hj.le (a j)
      (subInitial (view := view) n a bank j) (q.1 j)
    let host (j : Fin k) := normalizedAncestry F (namesStorage F store) n hj.le (a j) (q.1 j)
    let choices (v : (parallelLeaves leaf₀ (n+1) a).layout.Site) :=
      let u := originalNames leaf₀ (n+1) flat v
      pred u.1 u.2
    let tests (j : Fin k) := carryPred (host j).site (fun u => choices ⟨j,u⟩)
    have each (j : Fin k) : TagModels (view n (c j)).pack.layout (layout.edges n (c j)) (rows.ports n)
        (old j) (@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team n) _ _ _ (childTags j)) num (tests j) := by
      dsimp only [old]
      rw [subInitial_nested]
      exact ih hj.le (sub j) (fun l => initial (copyIndex k n (j,l))) (fun l => input (copyIndex k n (j,l)))
        (fun l => pred (copyIndex k n (j,l))) (fun l => models (copyIndex k n (j,l))) (q.1 j)
    have step := F.savePrivatePrograms_tagModels store rows layout y hy pos num index c q.2 childTags old tests each
    have lifted : (fun v : (raw (fun j => view n (c j))).layout.Site => tests v.1 v.2) =
        carryPred (Retains.parallel host).site choices := (carryPred_parallel host choices).symm
    let nextHost := ((normalizedStage e (F.stage index c) q.2).trans
      (Retains.store (namesStorage F store index c q.2))).site
    have composed := (congrArg (carryPred nextHost) lifted).trans
      (carryPred_trans (Retains.parallel host).site nextHost choices)
    intro v
    exact (step v).congrPred fun g => Iff.of_eq (congrFun (congrFun composed v) (extendWork g))

/-- All normalized inner updates, followed by the actual flattening of copy and port
rows, preserve the prescribed work at every original site and the pre-specialization
scalar counts of each realized sparse report. -/
theorem flatPrivatePrograms_tagModels (flat : Fin (k^b) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (input : ∀ i, Tracked Team Param Gadget exp (view 0 (flat i)).pack.layout)
    (pred : ∀ i, (view 0 (flat i)).pack.layout.Site → (ℕ → Bool) → Prop)
    (models : ∀ i, TagModels (view 0 (flat i)).pack.layout (layout.edges 0 (flat i)) (rows.ports 0)
      (initial i) (input i).tags num (pred i)) (q : F.Hist flat) :
    let state := RowTrace.state F.system b le_rfl (leavesEquiv k _ b flat) q
    let tracked := Replay.publicFlat F.system net₀ move₀ b le_rfl flat input q
    TagModels (flattenPack b (F.terminal flat q).pack).layout (layout.edges b state) (Flat.portRows b (rows.ports b))
      (F.flatPrivatePrograms store rows (num ∘ pos) flat initial q) tracked.tags num
      (carryPred (normalizedHosts F (namesStorage F store) flat q).site (fun v => pred v.1 v.2)) := by
  intro state tracked
  let a := leavesEquiv k _ b flat
  let prior := F.replayPrivatePrograms store rows (num ∘ pos) b le_rfl a
    (nestedPrivatePrograms leaf₀ b flat initial) q
  let tags := Replay.publicReplay F.system net₀ move₀ b le_rfl a (Replay.flatInputs (net₀ 0) b flat input) q
  let p : Pack D (Port k P b) (width bits k b) (Entry Param Gadget) :=
    ⟨(view b state).pack.layout,@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team b) _ _ _ tags⟩
  let choices := fun v : (parallelPacks fun i => leaf₀ (flat i)).layout.Site => pred v.1 v.2
  have model := F.joined_replay_tagModels store rows layout y hy pos num b le_rfl flat initial input pred models q
  have h := TagModels.flatten b p (layout.edges b state) (rows.ports b) prior num
    (carryPred (normalizedAncestry F (namesStorage F store) b le_rfl a q).site
      (choices ∘ originalNames leaf₀ b flat)) model
  have eq := carryPred_normalizedHosts F (namesStorage F store) flat q choices
  intro v
  exact (h v).congrPred fun g => Iff.of_eq (congrFun (congrFun eq v) (extendWork g))

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedEpochTags.lean
section

/-! # Private birth observations after one entire compiled enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Programs PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

universe u

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E] [Fintype P]
    [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (F : Epoch.{u} deep ht good V w) (rows : F.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (layout : F.FieldRows rows oldPort nextPort)
    (y : e.Entry → E) (hy : ∀ p : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry p = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y p = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)


include layout in
/-- All retained private tapes in the active outer epoch implement the
specialized tag on every local input, while enforcing precisely the original
independent choices at its retained child hosts. -/
theorem privatePrograms_tagModels (tag : ∀ j : Fin (fan S), @Tracked _ _ _ (Port (fan S) Team t) Param Gadget (Replay.batchFinite (fan S) Team t) inferInstance exp ((c j).val.pack.layout))
    (pred : ∀ j : Fin (fan S), (c j).val.pack.layout.Site → (ℕ → Bool) → Prop)
    (prior : ∀ j, TagModels (c j).val.pack.layout (c j).val.rows.edge oldPort (old j) (@Tracked.tags _ _ _ (Port (fan S) Team t) Param Gadget (Replay.batchFinite (fan S) Team t) inferInstance exp _ (tag j)) num (pred j)) (q : F.F.Hist (F.run c).flat) :
    TagModels (F.term c q).val.pack.layout (F.term c q).val.rows.edge nextPort
      (F.privatePrograms rows c old (num ∘ pos) q) (@Tracked.tags _ _ _ (Port (fan S) Team (t+1)) Param Gadget (Replay.batchFinite (fan S) Team (t+1)) inferInstance exp _ (EnrichedOuterReplay.emit F y hy pos c tag q)) num
      (carryPred (enrichedEpochHosts (F.run c) F.saveNames q).site (fun v => pred v.1 v.2)) := by
  let : Fintype (Port (fan S) Team t) := Replay.batchFinite (fan S) Team t
  let : Fintype (Port (fan S) Team (t+1)) := Replay.batchFinite (fan S) Team (t+1)
  let run := F.run c
  let initial := F.installedPrivatePrograms rows c old
  let input i := EnrichedSiteReplay.installed run i (tag i)
  let kept i := enrichedInstalledHosts run.flat run.initialSites run.originalPack i
  let p i := carryPred (kept i).site (pred i)
  have model := F.F.flatPrivatePrograms_tagModels F.saveNames rows layout.layout y hy pos num run.flat initial input p
    (F.installedPrivatePrograms_tagModels rows oldPort nextPort layout c old num tag pred prior) q
  let keep := normalizedHosts F.F (namesStorage F.F F.saveNames) run.flat q
  have joint : carryPred keep.site (fun v => p v.1 v.2) =
      carryPred (enrichedEpochHosts run F.saveNames q).site (fun v => pred v.1 v.2) :=
    (congrArg (carryPred keep.site) (carryPred_parallel kept (fun v => pred v.1 v.2)).symm).trans
      (carryPred_trans (Retains.parallel kept).site keep.site (fun v => pred v.1 v.2))
  have changed := TagModels.changePrivate (instFintypeProd (Fin (fan S)) (Port (fan S) P t))
    (portFintype (k:=fan S) (P:=P) (b:=t+1)) (F.term c q).val.pack.layout (layout.layout.edges S.rounds (run.root q))
    (Flat.portRows S.rounds (rows.ports S.rounds)) (F.F.flatPrivatePrograms F.saveNames rows (num ∘ pos) run.flat initial q)
    (@Tracked.tags _ _ _ (Port (fan S) Team (t+1)) Param Gadget (Replay.batchFinite (fan S) Team (t+1)) inferInstance exp _ (EnrichedOuterReplay.emit F y hy pos c tag q)) num _ model
  have result := TagModels.renumber (F.term c q).val.pack.layout (layout.layout.edges S.rounds (run.root q)) (Flat.portRows S.rounds (rows.ports S.rounds))
    (F.privatePrograms rows c old (num ∘ pos) q) (@Tracked.tags _ _ _ (Port (fan S) Team (t+1)) Param Gadget (Replay.batchFinite (fan S) Team (t+1)) inferInstance exp _ (EnrichedOuterReplay.emit F y hy pos c tag q)) num _ changed
    (F.term c q).val.rows.edge nextPort layout.outputCap layout.outputPortCap (layout.outputRows c q) layout.outputPorts
  intro v
  exact (result v).congrPred fun g => Iff.of_eq (congrFun (congrFun joint v) (extendWork g))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedHistoryTags.lean
section

/-! # All original work predicates and birth observations on the terminal history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Programs PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
open private move from OAI.Computability.BorderVNP.DiagonalExternalTileLookup
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

universe u

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget Hidden : Type} [Field K] [Field E] [Fintype P]
    [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    {V : ℕ → ℕ → Type} [∀ j i, Fintype (V j i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ t ht, (M t ht).F.SiteRows) {cap : ℕ → ℕ}
    (ports : ∀ t, Port (fan S) P t ↪ Fin (cap t))
    (layout : ∀ t ht, (M t ht).FieldRows (rows t ht) (ports t) (ports (t+1)))
    (y : e.Entry → E) (hy : ∀ p : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry p = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y p = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)


include layout in
/-- One actual machine step transports its private programs, specialized tags
and retained host map together along the very same dependent profile choice. -/
theorem stepPrivatePrograms_tagModels {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (tags : ∀ j, @Tracked _ _ _ (Port (fan S) Team n) Param Gadget (Replay.batchFinite (fan S) Team n) inferInstance exp ((c j).val.pack.layout))
    (pred : ∀ j, (c j).val.pack.layout.Site → (ℕ → Bool) → Prop)
    (prior : ∀ j, TagModels (c j).val.pack.layout (c j).val.rows.edge (ports n) (old j) (@Tracked.tags _ _ _ (Port (fan S) Team n) Param Gadget (Replay.batchFinite (fan S) Team n) inferInstance exp _ (tags j)) num (pred j))
    (q : (M.epoch n c).Index) :
    TagModels ((M.epoch n c).term q).val.pack.layout ((M.epoch n c).term q).val.rows.edge (ports (n+1))
      (M.stepPrivatePrograms rows (num ∘ pos) hn c old q) (@Tracked.tags _ _ _ (Port (fan S) Team (n+1)) Param Gadget (Replay.batchFinite (fan S) Team (n+1)) inferInstance exp _ (EnrichedOuterReplay.advance M y hy pos n c tags q)) num
      (carryPred (enrichedStepHosts M hn c q).site (fun v => pred v.1 v.2)) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  let tracks := fun z : Admissible good (n+1) => @Tracked _ _ _ (Port (fan S) Team (n+1)) Param Gadget (Replay.batchFinite (fan S) Team (n+1)) inferInstance exp (z.val.pack.layout)
  let models (z : ProfileSum (Admissible good (n+1))) (p : family z) (h : hosts z) (a : ∀ j, tracks (z.term j)) :=
    ∀ j, TagModels (z.term j).val.pack.layout (z.term j).val.rows.edge (ports (n+1)) (p j) (@Tracked.tags _ _ _ (Port (fan S) Team (n+1)) Param Gadget (Replay.batchFinite (fan S) Team (n+1)) inferInstance exp _ (a j)) num
      (carryPred (h j).site (fun v => pred v.1 v.2))
  have carry {z t : ProfileSum (Admissible good (n+1))} (e : z=t) (p : family t) (h : hosts t)
      (a : ∀ j, tracks (t.term j)) (ok : models t p h a) :
      models z ((congrArg family e).mpr p) ((congrArg hosts e).mpr h) (move (V:=tracks) e.symm a) := by
    subst t
    exact ok
  have eqn : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  unfold EnrichedOuterReplay.advance
  rw [dite_eq_left hn]
  exact carry eqn ((M n hn).privatePrograms (rows n hn) c old (num ∘ pos))
    (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames) (EnrichedOuterReplay.emit (M n hn) y hy pos c tags)
    ((M n hn).privatePrograms_tagModels (rows n hn) (ports n) (ports (n+1)) (layout n hn) y hy pos num c old tags pred prior) q

variable (bottom : Admissible good 0) (progs : Site.Programs bottom.val.pack.layout)
    (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)
    (condition : Hidden → bottom.val.pack.layout.Site → (ℕ → Bool) → Prop)
    (seed : ∀ h, TagModels bottom.val.pack.layout bottom.val.rows.edge (ports 0) progs (base h).tags num (condition h))

include layout seed in
/-- Every original private birth obeys exactly its own copy's predicate throughout
the complete attained public history, on the physical sparse edge and port names. -/
theorem historyPrivatePrograms_tagModels (n : ℕ) (hn : n≤T) (q : (packHistory bottom M.epoch n).Index)
    (z : Fin ((fan S)^n) → Hidden) :
    let state := ((packHistory bottom M.epoch n).term q).val
    let tag := Outer.term (fun _ (s : Admissible good _) => s.val.pack.layout) bottom M.epoch base
      (EnrichedOuterReplay.advance M y hy pos) n z q
    let names := originalNames (k:=fan S) (fun _ : Unit => bottom.val.pack) n (fun _ => ())
    let pred := fun v => condition (z (names v).1) (names v).2
    TagModels state.pack.layout state.rows.edge (ports n) (M.historyPrivatePrograms rows (num ∘ pos) bottom progs n hn q)
      (@Tracked.tags _ _ _ (Port (fan S) Team n) Param Gadget (Replay.batchFinite (fan S) Team n) inferInstance exp _ tag) num (carryPred (enrichedNestedHosts M bottom n hn q).site pred) := by
  induction n with
  | zero =>
    intro state tag names pred v
    exact (seed (z 0) v).congrPred fun g => (carryPred_old (Retains.id bottom.val.pack.layout).site pred v (extendWork g)).symm
  | succ n ih =>
    intro state tag names pred
    let h := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c i := H.term (q.1 i)
    let old i := M.historyPrivatePrograms rows (num ∘ pos) bottom progs n h.le (q.1 i)
    let block (i : Fin (fan S)) (j : Fin ((fan S)^n)) := z (copyIndex (fan S) n (i,j))
    let child i := Outer.term (fun _ (s : Admissible good _) => s.val.pack.layout) bottom M.epoch base
      (EnrichedOuterReplay.advance M y hy pos) n (block i) (q.1 i)
    let orig := originalNames (k:=fan S) (fun _ : Unit => bottom.val.pack) n (fun _ => ())
    let keep i := enrichedNestedHosts M bottom n h.le (q.1 i)
    let childPred i := carryPred (keep i).site (fun v => condition (block i (orig v).1) (orig v).2)
    have next := M.stepPrivatePrograms_tagModels rows ports layout y hy pos num h c old child childPred
      (fun i => ih h.le (q.1 i) (block i)) q.2
    have lifts : carryPred (Retains.parallel keep).site pred = (fun v => childPred v.1 v.2) :=
      carryPred_parallel keep pred
    have join := (congrArg (carryPred (enrichedStepHosts M h c q.2).site) lifts.symm).trans
      (carryPred_trans (Retains.parallel keep).site (enrichedStepHosts M h c q.2).site pred)
    intro v
    exact (next v).congrPred fun g => Iff.of_eq (congrFun (congrFun join v) (extendWork g))

include layout seed in
/-- The row-major flattened terminal presents every original independent work
predicate on its actual retained physical host, and every scalar read belongs
to the specialized tag at that site's exact incidence input. -/
theorem terminalPrivatePrograms_tagModels (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((fan S)^T) → Hidden) :
    let state := ((packHistory bottom M.epoch T).term q).val
    TagModels (flattenPack T state.pack).layout state.rows.edge (Flat.portRows T (ports T))
      (M.terminalPrivatePrograms rows (num ∘ pos) bottom progs q)
      (@Tracked.tags _ _ _ (Port (fan S) Team T) Param Gadget (Replay.batchFinite (fan S) Team T) inferInstance exp _ (@Tracked.flat _ _ _ _ _ _ _ (Replay.batchFinite (fan S) Team T) inferInstance _ _ _ (EnrichedOuterReplay.terminal M y hy pos bottom base q z))) num
      (carryPred (enrichedOuterHosts M bottom q).site (fun v => condition (z v.1) v.2)) := by
  intro state
  let orig := originalNames (k:=fan S) (fun _ : Unit => bottom.val.pack) T (fun _ => ())
  let nested := enrichedNestedHosts M bottom T le_rfl q
  let pred := fun v : (parallelPacks fun _ : Fin ((fan S)^T) => bottom.val.pack).layout.Site =>
    condition (z v.1) v.2
  let tag := EnrichedOuterReplay.terminal M y hy pos bottom base q z
  let p : Pack D _ _ (Entry Param Gadget) := ⟨state.pack.layout,@Tracked.tags _ _ _ (Port (fan S) Team T) Param Gadget (Replay.batchFinite (fan S) Team T) inferInstance exp _ tag⟩
  have old := M.historyPrivatePrograms_tagModels rows ports layout y hy pos num bottom progs base condition seed T le_rfl q z
  have flat := TagModels.flatten T p state.rows.edge (ports T)
    (M.historyPrivatePrograms rows (num ∘ pos) bottom progs T le_rfl q) num (carryPred nested.site (pred ∘ orig)) old
  have same : carryPred nested.site (pred ∘ orig) = carryPred (enrichedOuterHosts M bottom q).site pred := by
    rw [←carryPred_equiv orig pred]
    exact carryPred_trans orig.symm.toEmbedding nested.site pred
  intro v
  exact (flat v).congrPred fun g => Iff.of_eq (congrFun (congrFun same v) (extendWork g))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTrackedPowerRead.lean
section

/-! # Reading an original unary bit through one actual sorted crossing step

The tagged output reads its old bands at their selected cut or hook, inverts the
source's dense cable order and selects the correct child. The input may come from
one particular endpoint of a routed packet. Only incidence words of the chosen
owner site enter the result.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Shortening.Adaptive Packing Packing.Inherited
open PackedHistoryCircuit.Normalized Diagonal.ExternalSew
open private extendWires extendPorts from OAI.Computability.BorderVNP.PackedSewnTileColumnReads
open scoped Classical
set_option maxHeartbeats 1800000

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Complete edge and port words used to read one specified physical owner. -/
structure PowerInput (N : Network D P bits) where
  /-- The assigned cable lanes, used at the selected endpoint. -/
  edges : N.Assignment
  /-- The grouped exterior word at each attached port. -/
  ports : Ports bits

/-- Extend the supplied local words at a single host, including one word for each incident
loop. The extension is used solely to evaluate tables at this same host. -/
noncomputable def PowerInput.atHost (N : Network D P bits) (v : N.Site)
    (z : ∀ u : Incident N v, Fin (N.width u.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) : PowerInput N :=
  ⟨extendWires N v z,extendPorts N v x⟩

variable {Team Param Gadget : Type} [Fintype Team] [Fintype Param] {exp : ℕ}

/-- Evaluate one original binary power slot at its current physical owner. -/
noncomputable def Tracked.powerRead {N : Network D P bits} (t : Tracked Team Param Gadget exp N)
    (w : PowerSlot Team Param exp) (x : PowerInput N) : Bool :=
  N.read t.words.selected x.edges x.ports (t.words.site w) w

/-- The genuine path tally's endpoint-specific selected bit is exactly this local table read. -/
theorem Tracked.localUse_atHost {N : Network D P bits} (t : Tracked Team Param Gadget exp N)
    (w : PowerSlot Team Param exp) (z : PowerSites.LocalEdges N) (x : PowerSites.LocalPorts N) :
    t.words.localUse z x w.1 w.2.1 w.2.2 =
      t.powerRead w (PowerInput.atHost N (t.words.site w) (z _) (x _)) := by
  rcases w with ⟨team,p,j⟩
  let v := t.words.site (team,p,j)
  have hz : (fun u : Incident N v => (PowerInput.atHost N v (z v) (x v)).edges u.val) = z v := by
    funext u k
    simp only [PowerInput.atHost,extendWires,dite_eq_left u.property]
  have hx : (fun u : Attached N v => (PowerInput.atHost N v (z v) (x v)).ports u.val) = x v := by
    funext u k
    simp only [PowerInput.atHost,extendPorts,dite_eq_left u.property]
  exact (congrFun (congrArg₂ (t.words.selected v) hz hx) (team,p,j)).symm

/-- Pull complete words back along the actual storage cable and port maps. -/
def Storage.powerInput {N M : Network D P bits} (store : Storage N M) (x : PowerInput M) : PowerInput N :=
  ⟨store.assignment x.edges,x.ports⟩

theorem Storage.powerRead {N M : Network D P bits} (store : Storage N M) (t : Tracked Team Param Gadget exp N)
    (w : PowerSlot Team Param exp) (x : PowerInput M) :
    (store.tracked t).powerRead w x = t.powerRead w (store.powerInput x) := by
  have h := store.read t.words.selected x.edges x.ports (store.site (t.words.site w))
  rw [store.site.symm_apply_apply] at h
  exact congrFun h w

namespace DenseReplay

variable {m k d d' : ℕ} [NeZero D] {I B K E : Type} [Fintype I] [Fintype B] [Field K] [Field E]
    {child : Fin k → PlacedPack D P bits K I d} (s : Stage m B d' child)
    (input : ∀ j, Tracked Team Param Gadget exp (child j).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
    (q : s.Index e)

/-- Original sorted input cable words at this chosen inherited site, reconstructed
from the actual cut, hook and residual positions of the selected histogram. -/
noncomputable def cutPowerInput (v : s.input.layout.Site) (x : PowerInput (s.result e q).pack.layout) :
    PowerInput s.input.layout :=
  ⟨extendWires s.input.layout v (oldWireWords e s.input s.label s.perm s.orient (0,false) q x.edges v),x.ports⟩

/-- Undo the first dense save and take exactly the old cables and exterior ports of
the indicated child. -/
noncomputable def childPowerInput (v : (raw child).layout.Site) (x : PowerInput (s.result e q).pack.layout) :
    PowerInput (child v.1).pack.layout :=
  let old := (Storage.dense (raw child).layout s.slot).powerInput (cutPowerInput s e q v x)
  ⟨fun z => old.edges ⟨v.1,z⟩,fun p => old.ports (v.1,p)⟩

/-- The bit read from the selected tagged stage equals the original child's bit on
its physically reassembled old endpoint, for either truth value. -/
theorem stage_power_read (w : PowerSlot (Fin k × Team) Param exp)
    (x : PowerInput (s.result e q).pack.layout) :
    (stageOutput s input e y hy pos q).powerRead w x =
      (input w.1.1).powerRead (w.1.2,w.2) (childPowerInput s e q ⟨w.1.1,(input w.1.1).words.site (w.1.2,w.2)⟩ x) := by
  let v := (ordered s input).words.site w
  let t := (ordered s input).words.selected
  let z := oldWireWords e s.input s.label s.perm s.orient (0,false) q x.edges v
  have hz : (fun u : Incident s.input.layout v => (cutPowerInput s e q v x).edges u.val) = z := by
    funext u j
    simp only [cutPowerInput,extendWires,dite_eq_left u.property,z]
  have h := sewn_table_read e s.input s.label s.perm s.orient (0,false) q t (fun _ _ _ _ => false) x.edges x.ports v
  refine (congrFun h w).trans ?_
  have orderedRead : (ordered s input).powerRead w (cutPowerInput s e q v x) =
      t v z (oldPortWords s.input x.ports v) w := congrArg (fun z' => t v z' (oldPortWords s.input x.ports v) w) hz
  refine orderedRead.symm.trans (((Storage.dense (raw child).layout s.slot).powerRead
    (merged input) w (cutPowerInput s e q v x)).trans ?_)
  simp only [merged,Tracked.powerRead,PowerWords.parallel,Network.read]
  rfl

end DenseReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeBirthInputs.lean
section

/-! # The physical birth input at a retained site

The private program consumes incidence words in its actual sorted order.
A site that survives parallel composition, a cable sort and a selected crossing
reads the same original input lanes as the inverse transport of its local table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening DirectoryCircuit Diagonal.CellEntries Site.Programs
open scoped Classical

variable {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
  (N : Network D P bits) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np) (v : N.Site)
  (s : Lineage (Inherited.incoming N v))

/-- The exact word delivered to the immutable birth site, extended by zero
beyond its true input extent so that transport never depends on a width cast. -/
noncomputable def birthInput (x : PowerInput N) : ℕ → Bool :=
  extendWork (s.retention.readInput (inputWords N edges ports v (fun i => x.edges i.val) (fun p => x.ports p.val) ∘ Fin.cast s.size))

/-- Sorting physical cables reuses the old birth checker on the same input vector. -/
theorem birthInput_dense (x : PowerInput (Names.denseLayout N edges)) :
    birthInput (Names.denseLayout N edges) (CutCircuit.denseRows N edges) ports v
      (s.castWidth (dense_incoming N edges v).symm) x =
    birthInput N edges ports v s ((Storage.dense N edges).powerInput x) := by
  apply congrArg (fun a => extendWork (s.retention.readInput a))
  funext j
  exact dense_inputWords N edges ports v (fun u => x.edges u.val) (fun u => x.ports u.val) (Fin.cast s.size j)

/-- The selected child's raw edge and port words retain their ordinals
inside the disjoint union. -/
theorem birthInput_parallel {k : ℕ} (child : Fin k → Network D P bits) (rows : ∀ i, (child i).Edge ↪ Fin ne)
    (i : Fin k) (a : (child i).Site) (p : Lineage (Inherited.incoming (child i) a))
    (x : PowerInput (Network.parallel child)) :
    birthInput (Network.parallel child) (PublicParallel.parallelName rows) (Parallel.portRows k ports) ⟨i,a⟩
      (p.castWidth (Parallel.incoming_eq child i a).symm) x =
    birthInput (child i) (rows i) ports a p ⟨fun c => x.edges ⟨i,c⟩,fun b => x.ports (i,b)⟩ := by
  apply congrArg (fun z => extendWork (p.retention.readInput z))
  funext j
  exact parallel_inputWords child rows ports i a (fun u => x.edges u.val) (fun u => x.ports u.val) (Fin.cast p.size j)

/-- Renumbering through equal numerical rows preserves every physical birth lane. -/
theorem birthInput_numbered {ne' : ℕ} (edges' : N.Edge ↪ Fin ne') (cap : ne'=ne)
    (num : ∀ c, (edges' c).val = (edges c).val) (x : PowerInput N) :
    birthInput N edges' ports v s x = birthInput N edges ports v s x := by
  subst ne'
  obtain rfl : edges' = edges := DFunLike.ext _ _ fun c => Fin.ext (num c)
  rfl

section Layer

open Shortening.CombiningStep
open private extendWires from OAI.Computability.BorderVNP.PackedSewnTileColumnReads
variable {m next : ℕ} [NeZero D] {K : Type} [Field K]
    (e : PaidIdentity K D m) (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (name : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (b : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)
    (prior : Lineage (Inherited.incoming p.layout b))

/-- A physically retained checker reads each old cable band at the selected
successor hook and each external bit at its original port. -/
theorem birthInput_orderedLayer (x : PowerInput (output e p bin perm positive first q).layout) :
    birthInput (output e p bin perm positive first q).layout nextID ports (.inl b)
      (orderedLayer e p bin perm name positive first q b oldID nextID ports prior) x =
    birthInput p.layout oldID ports b prior
      ⟨extendWires p.layout b (oldWireWords e p bin perm positive first q x.edges b),x.ports⟩ := by
  let z := oldWireWords e p bin perm positive first q x.edges b
  have hz : (fun c : Incident p.layout b => extendWires p.layout b z c.val) = z := by
    funext c j
    exact dite_eq_left c.property
  have lanes := layerRead_inputs e p bin perm positive first q b oldID nextID ports x.edges x.ports
  let staged := successorInput e p bin perm positive first q b nextID ports x.edges x.ports
  let sourceLane := layerRead e p bin perm positive first q b oldID nextID ports
  change extendWork (prior.retention.readInput ((staged ∘ sourceLane) ∘ Fin.cast prior.size)) =
    extendWork (prior.retention.readInput ((inputWords p.layout oldID ports b
      (fun c => extendWires p.layout b z c.val) (oldPortWords p x.ports b)) ∘ Fin.cast prior.size))
  rw [hz]
  exact congrArg (fun a => extendWork (prior.retention.readInput (a ∘ Fin.cast prior.size))) lanes

end Layer

end Packing.Inherited.Site.Lineage

namespace Diagonal.CellEntries.DenseReplay

open Cover Crossing Shortening Adaptive PublicParallel Packing Packing.Inherited PackedHistoryCircuit.Normalized
open Diagonal.ExternalSew Site.Programs Site.Lineage
open private extendWires from OAI.Computability.BorderVNP.PackedSewnTileColumnReads
open scoped Classical
set_option maxHeartbeats 1800000

variable {D m k d next : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B]
    [Field K] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B next child) (e : PaidIdentity K D m) (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np cap : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (seed : ((I → Deck (next+1)) × B) → ℕ) (position : e.Entry → ℕ) (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin cap)
    (hcap : s.rowCount=k*cap) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)

include hcap hslot in
/-- On the chosen actual histogram, the bank's retained input agrees with
the endpoint and band words reconstructed by the selected mathematical site. -/
theorem stage_birthInput (v : (raw child).layout.Site) (x : PowerInput (s.result e q).pack.layout) :
    let progs := s.privatePrograms e q old siteID edgeID (Parallel.portRows k port) seed position
    birthInput (s.result e q).pack.layout edgeID (Parallel.portRows k port) (.inl v) (progs (.inl v)) x =
      birthInput (child v.1).pack.layout (rows v.1) port v.2 (old v.1 v.2) (childPowerInput s e q v x) := by
  intro progs
  let p := old v.1 v.2
  let ports := Parallel.portRows k port
  let before := CutCircuit.denseRows (raw child).layout s.slot
  let parallel := p.castWidth (Parallel.incoming_eq (fun j => (child j).pack.layout) v.1 v.2).symm
  let atInput := p.castWidth (s.input_incoming v.1 v.2).symm
  let y := cutPowerInput s e q v x
  have h := birthInput_orderedLayer ports e s.input s.label s.perm seed s.orient (0,false) q v before edgeID atInput x
  let rawInput := (Storage.dense (raw child).layout s.slot).powerInput y
  exact h.trans ((birthInput_dense (raw child).layout s.slot ports v parallel y).trans
    ((birthInput_numbered (raw child).layout (parallelName rows) ports v parallel s.slot hcap hslot rawInput).trans
      (birthInput_parallel port (fun j => (child j).pack.layout) rows v.1 v.2 p rawInput)))

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFlatBirthInput.lean
section

/-! # Exact physical birth input under the final flat port numbering -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening Shortening.Adaptive Diagonal.CellEntries Site.Programs

variable {k D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {R : Type*} (b : ℕ)
    [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) R)
    (edges : p.layout.Edge ↪ Fin ne) (ports : Port k P b ↪ Fin np) (v : p.layout.Site)
    (s : Lineage (Inherited.incoming p.layout v))

/-- Flattening the public exterior rows retains the original site checker and
its complete input vector on the true inverse row-major port labeling. -/
theorem birthInput_flat (x : PowerInput (flattenPack b p).layout) :
    birthInput (flattenPack b p).layout edges (Flat.portRows b ports) v
      (s.castWidth (Flat.incoming_eq b p v).symm) x =
      birthInput p.layout edges ports v s ⟨x.edges,nestedPorts bits k b x.ports⟩ := by
  apply congrArg (fun a => extendWork (s.retention.readInput a))
  funext j
  exact flat_inputWords b p edges ports v (fun u => x.edges u.val) (fun u => x.ports u.val) (Fin.cast s.size j)

end Packing.Inherited.Site.Lineage

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSavedBirthInputs.lean
section

/-! # The original input word after the real second cable sort -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Adaptive PublicParallel Packing Packing.Inherited Epoch.Round
open Diagonal.CellEntries Diagonal.ExternalSew Site.Programs Site.Lineage
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- Equality of actual complete input lanes after the public state has sorted
its cables and carried the inherited bank to the saved state. -/
theorem carryPrivatePrograms_birthInput {D d ne nf np : ℕ} {K Q I : Type} [Fintype I]
    {fin fin' : Fintype Q} {bits : Q → ℕ} (p saved : PlacedPack D Q bits K I d)
    (edge : p.pack.layout.Edge ↪ Fin ne) (port : Q ↪ Fin np) (stored : saved = p.dense edge)
    (old : @Site.Programs D Q fin bits p.pack.layout) (dest : saved.pack.layout.Edge ↪ Fin nf)
    (cap : nf = ne) (names : HEq dest (CutCircuit.denseRows p.pack.layout edge))
    (v : p.pack.layout.Site) (x : PowerInput saved.pack.layout) :
    let storage := privateStorage p saved edge stored
    let next := carryPrivatePrograms p saved edge stored (fin' := fin') old
    @birthInput D nf np Q fin' bits saved.pack.layout dest port (storage.site v) (next (storage.site v)) x =
      @birthInput D ne np Q fin bits p.pack.layout edge port v (old v) (storage.powerInput x) := by
  subst saved
  subst nf
  have enum : fin' = fin := Subsingleton.elim _ _
  subst fin'
  obtain rfl := eq_of_heq names
  let _ := fin
  exact birthInput_dense p.pack.layout edge port v (old v) x

namespace Program

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows)
    (layout : F.SiteModelRows store rows) (number : e.Entry → ℕ)

/-- The actual old host's immutable birth input agrees before and after a whole
normalized stage, on the physically reassembled cable/hook/port words. -/
theorem savePrivatePrograms_birthInput (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (v : (raw (fun j => view i.val (c j))).layout.Site)
    (x : PowerInput (view (i.val+1) (F.advance i c q)).pack.layout) :
    let s := F.stage i c
    let state := F.advance i c q
    let save := namesStorage F store
    let host := ((normalizedStage e s q).trans (Retains.store (save i c q))).site v
    birthInput (view (i.val+1) state).pack.layout (layout.edges (i.val+1) state) (rows.ports (i.val+1))
      host (F.savePrivatePrograms store rows number i c q old host) x =
    birthInput (view i.val (c v.1)).pack.layout (layout.edges i.val (c v.1)) (rows.ports i.val) v.2 (old v.1 v.2)
      (DenseReplay.childPowerInput s e q v ((save i c q).powerInput x)) := by
  intro s state save host
  let edge := store.number i c q
  let outPort := rows.ports (i.val+1)
  let fresh := s.privatePrograms e q old (rows.sites i c q) edge outPort (rows.seeds i) number
  let oldInput := (save i c q).powerInput x
  have ports {nf : ℕ} (dest : (Fin k × Port k P i.val) ↪ Fin nf)
      (cap : nf = k*rows.nPort i.val)
      (ids : ∀ u, (dest u).val = (Parallel.portRows k (rows.ports i.val) u).val) :
      birthInput (s.result e q).pack.layout edge dest (.inl v)
          (s.privatePrograms e q old (rows.sites i c q) edge dest (rows.seeds i) number (.inl v)) oldInput =
      birthInput (view i.val (c v.1)).pack.layout (layout.edges i.val (c v.1)) (rows.ports i.val) v.2 (old v.1 v.2)
        (DenseReplay.childPowerInput s e q v oldInput) := by
    subst nf
    obtain rfl : dest = Parallel.portRows k (rows.ports i.val) := DFunLike.ext _ _ fun u => Fin.ext (ids u)
    exact DenseReplay.stage_birthInput s e q old (rows.sites i c q) edge (rows.ports i.val) (rows.seeds i) number
      (fun j => layout.edges i.val (c j)) (layout.inputCap i c) (layout.inputRows i c) v oldInput
  have saved := carryPrivatePrograms_birthInput (fin' := portFintype (k := k) (P := P) (b := i.val+1))
    (s.result e q) (view (i.val+1) state) edge outPort (store.stored i c q) fresh (layout.edges _ state)
    (layout.savedCap i c q) (layout.savedRows i c q) (.inl v) x
  exact saved.trans (ports outPort (layout.portCap i) (layout.portRows i))

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTrackedReplayRead.lean
section

/-! # Reading a power slot of the original leaf through a complete normalized epoch

An arbitrary terminal assignment is pulled back along the selected history, using
the cable words at the chosen slot's actual owner. The same row-major leaf number
selects the input tag and the original team at every depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Shortening.Adaptive Packing PackedHistoryCircuit.Normalized Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1800000

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget K E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field K] [Field E]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) (save : Saved F)

/-- The nested team positions are the row-major batch digits. -/
local instance replayPowerTeams {n : ℕ} : Fintype (Port k Team n) := Replay.batchFinite k Team n

private noncomputable abbrev replayNet := fun n (z : A n) => (view n z).pack.layout

/-- Read the original leaf's incident words using the actual selected histograms,
stable cable renumberings and chosen branch at each depth. -/
noncomputable def replayPowerInput :
    (n : ℕ) → (hn : n ≤ steps) → (a : Fin (k^n) → A 0) →
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout) →
    (q : (F.system.histories n hn (leavesEquiv k _ n a)).Index) →
    (w : PowerSlot (Port k Team n) Param exp) →
    PowerInput (replayNet (view := view) n ((F.system.layer n).state
      ((F.system.histories n hn (leavesEquiv k _ n a)).term q))) →
      PowerInput (view 0 (a (portEquiv k Team n w.1).1)).pack.layout
  | 0, _, _, _, _, _, x => x
  | n+1, hn, a, t, q, w, x => by
    let h := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,h⟩
    let sub := fun (j : Fin k) (z : Fin (k^n)) => a (copyIndex k n (j,z))
    let lower := fun (j : Fin k) (z : Fin (k^n)) => t (copyIndex k n (j,z))
    let H := fun j : Fin k => F.system.histories n h.le (leavesEquiv k _ n (sub j))
    let c := fun j : Fin k => (F.system.layer n).state ((H j).term (q.1 j))
    let tag := fun j : Fin k => Replay.publicReplay F.system (replayNet (view := view)) (move F y hy pos save)
      n h.le (leavesEquiv k _ n (sub j)) (Replay.flatInputs (replayNet (view := view) 0) n (sub j) (lower j)) (q.1 j)
    let child := w.1.1
    let v := (tag child).words.site (w.1.2,w.2)
    let restored := (save i c q.2).powerInput x
    exact replayPowerInput n h.le (sub child) (lower child) (q.1 child) (w.1.2,w.2)
      (childPowerInput (F.stage i c) e q.2 ⟨child,v⟩ restored)

/-- Each publicly selected stored summand reads the same bit as its original
leaf on its reconstructed input, including when the bit is zero. -/
theorem replay_power_read (n : ℕ) (hn : n ≤ steps) (a : Fin (k^n) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (q : (F.system.histories n hn (leavesEquiv k _ n a)).Index) (w : PowerSlot (Port k Team n) Param exp)
    (x : PowerInput (replayNet (view := view) n ((F.system.layer n).state
      ((F.system.histories n hn (leavesEquiv k _ n a)).term q)))) :
    let leaf := portEquiv k Team n w.1
    (Replay.publicReplay F.system (replayNet (view := view)) (move F y hy pos save) n hn (leavesEquiv k _ n a)
      (Replay.flatInputs (replayNet (view := view) 0) n a t) q).powerRead w x =
      (t leaf.1).powerRead (leaf.2,w.2) (replayPowerInput F y hy pos save n hn a t q w x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,h⟩
    let sub := fun (j : Fin k) (z : Fin (k^n)) => a (copyIndex k n (j,z))
    let lower := fun (j : Fin k) (z : Fin (k^n)) => t (copyIndex k n (j,z))
    let H := fun j : Fin k => F.system.histories n h.le (leavesEquiv k _ n (sub j))
    let c := fun j : Fin k => (F.system.layer n).state ((H j).term (q.1 j))
    let tag := fun j : Fin k => Replay.publicReplay F.system (replayNet (view := view)) (move F y hy pos save)
      n h.le (leavesEquiv k _ n (sub j)) (Replay.flatInputs (replayNet (view := view) 0) n (sub j) (lower j)) (q.1 j)
    let child := w.1.1
    let v := (tag child).words.site (w.1.2,w.2)
    let restored := (save i c q.2).powerInput x
    let old := childPowerInput (F.stage i c) e q.2 ⟨child,v⟩ restored
    exact ((save i c q.2).powerRead (stageOutput (F.stage i c) tag e y hy pos q.2) w x).trans
      ((stage_power_read (F.stage i c) tag e y hy pos q.2 w restored).trans
        (ih h.le (sub child) (lower child) (q.1 child) (w.1.2,w.2) old))

/-- Reassemble the source words of a particular flattened batch/parameter/bit.
Only the external ports change when passing back to the nested terminal. -/
noncomputable def flatPowerInput (a : Fin (k^steps) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (q : F.Hist a) (w : PowerSlot (Fin (k^steps) × Team) Param exp)
    (x : PowerInput (Replay.flatLayout steps (replayNet (view := view) steps ((F.system.layer steps).state
      ((F.system.histories steps le_rfl (leavesEquiv k _ steps a)).term q))))) : PowerInput (view 0 (a w.1.1)).pack.layout :=
  let index := portEquiv k Team steps
  let z := replayPowerInput F y hy pos save steps le_rfl a t q (index.symm w.1,w.2)
    ⟨x.edges,nestedPorts bits k steps x.ports⟩
  Eq.mp (congrArg (fun j : Fin (k^steps) × Team => PowerInput (view 0 (a j.1)).pack.layout) (index.apply_symm_apply w.1)) z

/-- The public flattened epoch reads precisely the original input bit on the
actual words pulled back from its incident cables and exterior ports. -/
theorem flat_power_read (a : Fin (k^steps) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (q : F.Hist a) (w : PowerSlot (Fin (k^steps) × Team) Param exp)
    (x : PowerInput (Replay.flatLayout steps (replayNet (view := view) steps ((F.system.layer steps).state
      ((F.system.histories steps le_rfl (leavesEquiv k _ steps a)).term q))))) :
    (Replay.publicFlat F.system (replayNet (view := view)) (move F y hy pos save) steps le_rfl a t q).powerRead w x =
      (t w.1.1).powerRead (w.1.2,w.2) (flatPowerInput F y hy pos save a t q w x) := by
  let idx := portEquiv k Team steps
  let old := (idx.symm w.1,w.2)
  let input : PowerInput (replayNet (view := view) steps ((F.system.layer steps).state
      ((F.system.histories steps le_rfl (leavesEquiv k _ steps a)).term q))) := ⟨x.edges,nestedPorts bits k steps x.ports⟩
  have castRead (j j' : Fin (k^steps) × Team) (h : j = j') (z : PowerInput (view 0 (a j.1)).pack.layout) :
      (t j.1).powerRead (j.2,w.2) z =
      (t j'.1).powerRead (j'.2,w.2) (Eq.mp (congrArg (fun l : Fin (k^steps) × Team => PowerInput (view 0 (a l.1)).pack.layout) h) z) := by
    subst j'
    rfl
  exact (replay_power_read F y hy pos save steps le_rfl a t q old input).trans
    (castRead _ w.1 (idx.apply_symm_apply w.1) _)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkSave.lean
section

/-! # Private bank budget and static port headers at the second dense save -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Cover Epoch Epoch.Round PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D lev V E np : ℕ} {P K : Type} {bits : P → ℕ} (p saved : PlacedPack D P bits K (Cube D) lev)
variable (dir : Directory p V E) (names : Directory saved V E) (eq : saved = p.dense dir.cables)

include eq in
/-- Each represented static exterior port still has the same numeric row
and width on the actual saved named state. -/
theorem Ports.Reads.stored (ports : Ports np) (port : P ↪ Fin np) (hn : HEq names dir.dense)
    (h : ports.Reads p.pack.layout dir.sites port) : ports.Reads saved.pack.layout names.sites port := by
  subst saved
  cases eq_of_heq hn
  exact ⟨h.attach,h.size,h.hole⟩

/-- The same tile cap covers the transported true private programs. It
uses the public descriptors and separately charged private work in the
precise finite-port instance of the saved state. -/
theorem bankWithin_stored {fin fin' : Fintype P}
    (programs : @Site.Programs D P fin bits p.pack.layout) (ex : Bool) (bound : ℕ)
    (h : @RecordsWithin D lev P (Cube D) fin _ bits K p (@Site.Programs.bankFields D P fin bits _ programs) ex bound) :
    let installed := carryPrivatePrograms p saved dir.cables eq (fin' := fin') programs
    @RecordsWithin D lev P (Cube D) fin' _ bits K saved (@Site.Programs.bankFields D P fin' bits _ installed) ex bound := by
  cases Subsingleton.elim fin fin'
  subst saved
  intro installed t
  have sorted := @Names.localRecords_denseLayout D E P bits p.pack.layout dir.cables fin ex
    programs.bankFields.prior programs.bankFields.payload (fun v => productAddress lev (p.site v) = t)
  exact (congrArg (1+·) sorted).le.trans (h t)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end
