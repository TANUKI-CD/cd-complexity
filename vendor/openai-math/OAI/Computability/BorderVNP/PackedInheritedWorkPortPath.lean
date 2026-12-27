-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.PackedSewnFragmentPairSize
import OAI.Computability.BorderVNP.ShortenPublicParallelNames
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.ShortenEpochSampleMean
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
import OAI.Computability.BorderVNP.ShortenEnrichedNamedProgram
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.PackedGridPadding
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
import OAI.Computability.BorderVNP.PackedHistoryRectangleRange

-- OAI/Computability/BorderVNP/PackedInheritedBirthRaw.lean
section

/-! # Intrinsic raw words shared by all new seed sites

The site-local packet starts with its own work region. Every named physical
source follows that region at its virtual-cell incidence address. Paid sites
reserve their two complete one-copy staging blocks, and origin and terminal
sites reserve their padded profile banks. All box IDs are local to the new site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite BankJoint BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The multiplicity word which allocates the work at a particular fixed seed site. -/
def workCount : TemplateSite e → Option (Fin e.count)
  | .inl _ | .inr (.inl _) => none
  | .inr (.inr ⟨a,_⟩) => some a

/-- Fixed number of work bits per occurrence at a new physical site. -/
noncomputable def workScale : TemplateSite e → ℕ
  | .inl _ => Fintype.card (Fin D × Bool)*(Fintype.card (Fin D × Bool)*Nat.clog 2 e.count)
  | .inr (.inl _) => Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count + 2*m)
  | .inr (.inr ⟨a,v⟩) => 2 * PaidBox.arity e a v

/-- Actual immutable site's local work length at the accepted multiplicities. -/
noncomputable def intrinsicWork (j : ℕ) (p : Fin e.count → ℕ) (v : TemplateSite e) : ℕ :=
  workScale e v * (workCount e v).elim j p

/-- Intrinsic work agrees with the whole padded bank at both profile site kinds. -/
theorem work_profile (j : ℕ) (p : Fin e.count → ℕ) (hp : ∑ i,p i = j) (r : Unit ⊕ (Fin D × Bool)) :
    intrinsicWork e j p (profileNode e r) = BankCharges.volume e j p (profileNode e r) := by
  rcases r with ⟨⟩ | t
  · simp only [intrinsicWork,workScale,workCount,profileNode,BankCharges.volume,Option.elim,originStride]
    ac_rfl
  · simp only [intrinsicWork,workScale,workCount,profileNode,BankCharges.volume,Option.elim,terminalStride j m p hp]
    ac_rfl

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S) {ne np : ℕ} (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a

/-- The two possible endpoint starts in the immutable new incidence array. -/
noncomputable def newEnd (z : TemplateEdge e) (src : Bool) : ℕ :=
  let u : (G₀).Edge := .inr (.inr ⟨a,z⟩)
  if src then wireStart G₀ edgeID portID ((G₀).src u) ⟨u,.inl rfl⟩
  else wireStart G₀ edgeID portID ((G₀).dst u) ⟨u,.inr rfl⟩

/-- Complete immutable operands for the shared origin/terminal/paid packet emitters. -/
noncomputable def relativeRaw : Raw e → ℕ
  | .inl i => i.elim j₀ (q a).val
  | .inr ⟨_,none⟩ | .inr ⟨_,some none⟩ => 0
  | .inr ⟨v,some (some r)⟩ => (reference e v r).elim 0 fun u =>
    intrinsicWork e j₀ (q a).val v + newEnd e p bin perm positive first q a edgeID portID u.1 u.2

/-- A real physical input uses the immutable work prefix and the true stable endpoint start. -/
theorem relative_raw_ref (v : TemplateSite e) (r : Bases e v) (u : TemplateEdge e) (src : Bool)
    (h : reference e v r = some (u,src)) :
    relativeRaw e p bin perm positive first q a edgeID portID (.inr ⟨v,some (some r)⟩) =
      intrinsicWork e j₀ (q a).val v + newEnd e p bin perm positive first q a edgeID portID u src := by
  simp [relativeRaw,h]

variable {ns : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)

/-- On the origin or terminal's own prepared pins, the intrinsic raw operand
vector is precisely the one used by its proved birth state. -/
theorem relative_profile_words (r : Unit ⊕ (Fin D × Bool)) :
    let v := profileNode e r
    let trueRaw := raw e p bin perm positive first q a siteID edgeID portID
    let rel := relativeRaw e p bin perm positive first q a edgeID portID
    ∀ i : Operands e v, word e rel (pin e v i) = word e trueRaw (pin e v i) := by
  intro v trueRaw rel
  have hoff : trueRaw (.inr ⟨v,none⟩) = 0 := profile_start e p bin perm positive first q a siteID r
  have href (b : Bases e v) : rel (.inr ⟨v,some (some b)⟩) = trueRaw (.inr ⟨v,some (some b)⟩) := by
    cases hr : reference e v b with
    | none => simp [rel,trueRaw,relativeRaw,raw,physicalRaw,hr]
    | some pair =>
      obtain ⟨u,src⟩ := pair
      let z : (G₀).Edge := .inr (.inr ⟨a,u⟩)
      let endSite := incidentSite G₀ z src
      let fine := seedSite e p bin perm positive first q a v
      have hsite : endSite = fine := reference_site e p bin perm positive first q a v b u src hr
      have hn : ∀ z : Incident G₀ endSite, (G₀).src z.val ≠ (G₀).dst z.val :=
        hsite.symm ▸ profile_noLoop e p bin perm positive first q a r
      have hh := singleton_wire G₀ endSite (workAt e p bin perm positive first q) edgeID portID hn (incidentWire G₀ z src)
      have workeq : intrinsicWork e j₀ (q a).val v = workAt e p bin perm positive first q endSite :=
        (work_profile e j₀ (q a).val (profileCounts_total e _ q a) r).trans
          (congrArg (workAt e p bin perm positive first q) hsite).symm
      simp only [rel,trueRaw,raw,physicalRaw,relativeRaw,hr,Option.elim_some]
      change intrinsicWork e j₀ (q a).val v + newEnd e p bin perm positive first q a edgeID portID u src =
        cableBase G₀ id (workAt e p bin perm positive first q) edgeID portID z src
      rw [workeq]
      apply Eq.trans _ hh.symm
      cases src <;> rfl
  rcases r with ⟨⟩ | t <;> intro i <;> rcases i with _ | h | b
  all_goals first | exact hoff.symm | rfl | exact href _

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedBirthAdjust.lean
section

/-! # Shared word circuit for intrinsic work prefixes

The immutable seed packet reads its multiplicities and canonical virtual
endpoints. Its location fields use zero offsets and zero local box IDs.
Every occupied endpoint obtains one site-work addition, with a fixed scale
determined by the paid template. Absent fields share the zero expression.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening.StaticRows BankJoint ParseBatchSort VPVNP.VerifierNetwork Word
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Intrinsic arithmetic at one pin of the complete shared paid-site directory. -/
noncomputable def adjust : Raw e → WidthExpr (Raw e)
  | .inl i => .field (.inl i)
  | .inr ⟨_,none⟩ | .inr ⟨_,some none⟩ => .const 0
  | .inr ⟨v,some (some b)⟩ =>
    match reference e v b with
    | none => .const 0
    | some _ => .binary .add (PoolCircuit.scaleExpr (.inl (workCount e v)) (workScale e v))
        (.field (.inr ⟨v,some (some b)⟩))

/-- Once the final nonnegative operand fits, the repeated scaling and its final addition fit too. -/
theorem adjust_fits (w : ℕ) (source : Raw e → ℕ) (h : ∀ i, source i < 2^w) (r : Raw e)
    (hout : (adjust e r).eval source < 2^w) : (adjust e r).Fits w source := by
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · exact h _
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _
  · cases he : reference e v b with
    | none => simp [adjust,he,WidthExpr.Fits]
    | some u =>
      simp only [adjust,he,WidthExpr.eval,Op.apply,PoolCircuit.scale_eval] at hout
      simp only [adjust,he,WidthExpr.Fits,WidthExpr.eval,Op.apply,PoolCircuit.scale_eval]
      exact ⟨PoolCircuit.scale_fits w source _ _ (h _) (by omega),h _,hout⟩

/-- Static cost coefficient of all relative address computations at one seed. -/
noncomputable def adjustNodes := ∑ r : Raw e, (adjust e r).nodes

/-- The common adjustment frame returns all origin, terminal and paid-site
relative operands from one shared source, for every fitting input setting. -/
theorem exists_adjustFrame {S σ : Type*} [Fintype S] [Fintype σ] (w : ℕ)
    (source : Frame σ (S × Raw e × Fin w)) :
    ∃ f : Frame σ (S × Raw e × Fin w), f.size ≤ source.size + 1 +
      Fintype.card S * (adjustNodes e * (100*(w+1)^2)) ∧
      ∀ x s r, let raw := fun i => value (fun j => source.eval x (s,i,j))
        (adjust e r).eval raw < 2^w → value (fun j => f.eval x (s,r,j)) = (adjust e r).eval raw := by
  let leaf (z : S × Raw e) := ((adjust e z.2).frame w).subst
    (Frame.initial (fun i : Raw e × Fin w => (z.1,i)))
  obtain ⟨joint,hs,he⟩ := exists_parallelFrames leaf
  let picks (i : S × Raw e × Fin w) : Σ _ : S × Raw e, Fin w := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select picks).subst source,?_,?_⟩
  · have hl (z : S × Raw e) : (leaf z).size ≤ (adjust e z.2).nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (adjust e z.2).frame_size w
    have ht := Finset.sum_le_sum (s := Finset.univ) fun z _ => hl z
    have hsum : (∑ z : S × Raw e, (adjust e z.2).nodes*(100*(w+1)^2)) =
        Fintype.card S * (adjustNodes e*(100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
        adjustNodes,← Finset.sum_mul,Nat.mul_assoc]
    rw [hsum] at ht
    simp only [Frame.subst_size,Frame.select_size]
    omega
  · intro x s r raw hout
    let localBits := fun i : Raw e × Fin w => source.eval x (s,i)
    have hval : (fun j => ((joint.select picks).subst source).eval x (s,r,j)) = ((adjust e r).frame w).eval localBits := by
      funext j
      simp [picks,he,leaf,localBits]
      congr 1
      funext i
      simp
    rw [hval]
    exact (adjust e r).frame_value w localBits (adjust_fits e w raw (fun _ => value_lt _) r hout)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkWords.lean
section

/-! # Arithmetic words for the permanent per-site private areas

Fixed gate frames evaluate one expression per named row from shared input
columns. Birth sites read their accepted multiplicities. Work and current
incidence are kept as distinct fields until the next retention step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows InheritedProfile ParseBatchSort VPVNP.VerifierNetwork Word
open scoped Classical

variable {A B I σ : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype σ] {w : ℕ}

/-- Read a fixed arithmetic expression at each requested source row, sharing
the circuit that produced all the input words. -/
theorem exists_words (source : Frame σ (A × I × Fin w)) (row : B → A) (expr : B → WidthExpr I) :
    ∃ f : Frame σ (B × Fin w), f.size ≤ source.size + 1 + (∑ b, (expr b).nodes) * (100*(w+1)^2) ∧
      ∀ x b, let args := fun i => value (fun j => source.eval x (row b,i,j))
        (expr b).Fits w args → value (fun j => f.eval x (b,j)) = (expr b).eval args := by
  let leaf (b : B) := ((expr b).frame w).subst (Frame.initial (fun i : I × Fin w => (row b,i)))
  obtain ⟨joint,hs,he⟩ := exists_parallelFrames leaf
  let pick (i : B × Fin w) : Σ _ : B, Fin w := ⟨i.1,i.2⟩
  refine ⟨(joint.select pick).subst source,?_,?_⟩
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      show (leaf b).size ≤ (expr b).nodes * (100*(w+1)^2) by
        simpa only [leaf,Frame.subst_size,Frame.initial_size,zero_add] using (expr b).frame_size w
    rw [← Finset.sum_mul] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    omega
  · intro x b args h
    let bits := fun i : I × Fin w => source.eval x (row b,i)
    have hb : (fun j => ((joint.select pick).subst source).eval x (b,j)) = ((expr b).frame w).eval bits := by
      funext j
      simp [pick,he,leaf,bits]
      congr 1
      funext i
      simp
    rw [hb]
    exact (expr b).frame_value w bits h

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- One complete template's arithmetic cost is fixed by the crossing identity. -/
noncomputable def birthNodes := ∑ v : TemplateSite e, (PoolCircuit.scaleExpr (workCount e v) (workScale e v)).nodes

/-- The immutable origin, terminal and paid work fields are computed directly
from the branch's matched count and selected histogram. -/
theorem exists_birth (counts : Frame σ (A × Option (Fin e.count) × Fin w)) :
    ∃ f : Frame σ ((A × TemplateSite e) × Fin w), f.size ≤ counts.size + 1 +
      Fintype.card A * birthNodes e * (100*(w+1)^2) ∧
      ∀ x a v, let cnt := fun i => value (fun j => counts.eval x (a,i,j))
        intrinsicWork e (cnt none) (cnt ∘ some) v < 2^w →
        value (fun j => f.eval x ((a,v),j)) = intrinsicWork e (cnt none) (cnt ∘ some) v := by
  let expr (z : A × TemplateSite e) := PoolCircuit.scaleExpr (workCount e z.2) (workScale e z.2)
  obtain ⟨f,hs,hf⟩ := exists_words counts Prod.fst expr
  refine ⟨f,?_,?_⟩
  · simpa only [expr,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,birthNodes] using hs
  · intro x a v cnt fit
    have eval : (expr (a,v)).eval cnt = intrinsicWork e (cnt none) (cnt ∘ some) v := by
      simp only [expr,PoolCircuit.scale_eval,intrinsicWork]
      cases workCount e v <;> rfl
    rw [← eval] at fit ⊢
    apply hf x (a,v)
    apply PoolCircuit.scale_fits w cnt (workCount e v) (workScale e v) (value_lt _)
    simpa only [expr,PoolCircuit.scale_eval] using fit

/-- A frame covers a live word in each genuine row and produces zero at
every unused slot of the same fixed rectangle. -/
structure Covers {V : Type*} {s : ℕ} (id : V ↪ Fin s) (n : V → ℕ) (f : Frame σ (Fin s × Fin w))
    (x : σ → Bool) : Prop where
  live : ∀ v, value (fun j => f.eval x (id v,j)) = n v
  hole : ∀ i, i ∉ Set.range id → value (fun j => f.eval x (i,j)) = 0

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedExtent.lean
section

/-! # Exact staged site extent from the live endpoints

The virtual scan groups incoming bits by their actual site row and the binary
addition includes its old private work. A hole receives zero from both inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Word
open private virtual_rep from OAI.Computability.BorderVNP.PackedSewnTileColumnReads
open private literals capacity from OAI.Computability.BorderVNP.PackedSewnFragmentPairSize
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- No live endpoints touch a row outside the image of the physical site table.
The virtual scan returns a zero incidence sum there. -/
theorem incoming_hole {x : σ → Bool} (h : Views.EndpointData N F siteID edgeID portID x)
    (fit : ∀ v, incoming N v < 2^w) (i : Fin s) (hi : i ∉ Set.range siteID) :
    value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) = 0 := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (Views.fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) i 2
  have outside (v : N.Site) : siteID v ≠ i := fun he => hi ⟨v,he⟩
  let : IsEmpty (N.InsideEdge siteID i) := ⟨fun z => outside _ z.property.1⟩
  let : IsEmpty (Supplied N siteID i) := ⟨fun z => by
    rcases z with e | p
    · exact e.property.elim (outside _) (outside _)
    · exact outside _ p.property⟩
  simpa [Views.frame,guessedSize,siteSize,suppliedSize] using hv

variable (work : Frame σ (Fin s × Fin w))

private noncomputable def operands : Frame σ (Fin s × Bool × Fin w) :=
  (parallelFrame work (Views.frame F)).select fun z =>
    if z.2.1 then .inr (.inr (.inr (2,z.1)),z.2.2) else .inl (z.1,z.2.2)

/-- Fixed arithmetic circuit producing every work-plus-incoming width at once.
Endpoint pins suffice to determine the incidence area before any staging
columns or owning cells have been assigned. -/
theorem exists_extent : ∃ f : Frame σ (Fin s × Fin w),
    f.size ≤ work.size + (Views.frame F).size + 1 + s*3*(100*(w+1)^2) ∧
    ∀ x i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,j)) = a+b := by
  let expr : WidthExpr Bool := .binary .add (.field false) (.field true)
  obtain ⟨f,hs,hf⟩ := exists_words (operands F work) id (fun _ => expr)
  refine ⟨f,?_,?_⟩
  · simpa [operands,expr,WidthExpr.nodes] using hs
  · intro x i a b fit
    let args := fun t => value (fun j => (operands F work).eval x (i,t,j))
    have ha : args false = a := by simp [args,a,operands]
    have hb : args true = b := by simp [args,b,operands]
    have hev : expr.eval args = a+b := by simp [expr,WidthExpr.eval,Op.apply,ha,hb]
    rw [← hev]
    apply hf x i
    exact ⟨value_lt _,value_lt _,(show expr.eval args < 2^w from hev.trans_lt fit)⟩

/-- The incidence scan and extent addition produce a hole-free row image of
the full current site bank, including self-loops and external ports. -/
theorem extent_covers {x : σ → Bool} (rep : Views.EndpointData N F siteID edgeID portID x)
    (state : N.Site → Site) (hin : ∀ v, (state v).incoming = incoming N v)
    (old : Covers siteID (fun v => (state v).work) work x) (room : ∀ v, (state v).size < 2^w)
    (f : Frame σ (Fin s × Fin w))
    (hf : ∀ i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,j)) = a+b) :
    Covers siteID (fun v => (state v).size) f x := by
  have fit (v : N.Site) : incoming N v < 2^w := by
    rw [← hin v]
    exact (Nat.le_add_left _ _).trans_lt (room v)
  constructor
  · intro v
    have h := hf (siteID v)
    dsimp only at h
    rw [old.live,Views.input_size N F siteID edgeID portID rep fit,← hin v] at h
    exact h (room v)
  · intro i hi
    have h := hf i
    dsimp only at h
    rw [old.hole i hi,incoming_hole N F siteID edgeID portID rep fit i hi,Nat.zero_add] at h
    exact h (Nat.two_pow_pos _)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkRouting.lean
section

/-! # Routing previous extents and birth words to their permanent site rows

The full old rectangle is reused verbatim. The new part contains one template
per public seed name. Vacant seed slots read a common zero gate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows ParseBatchSort VPVNP.VerifierNetwork BankJoint
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private zero zero_size false_word from OAI.Computability.BorderVNP.ShortenPublicParallelNames
open scoped Classical

variable {σ B : Type*} {A : Type} [Fintype σ] [Fintype A] [Fintype B] {s n w : ℕ}

/-- Pad a publicly named source table to its full rectangle. Every missing
row uses the same zero gate, independently of its number of pins. -/
noncomputable def pad (name : A ↪ Fin n) (f : Frame σ (A × B)) : Frame σ (Fin n × B) :=
  (parallelFrame f zero).select fun z =>
    if h : z.1 ∈ Set.range name then .inl (h.choose,z.2) else .inr ()

theorem pad_size (name : A ↪ Fin n) (f : Frame σ (A × B)) : (pad name f).size ≤ f.size+1 := by
  simpa [pad] using Nat.add_le_add_left (zero_size (σ := σ)) f.size

theorem pad_live (name : A ↪ Fin n) (f : Frame σ (A × B)) (x : σ → Bool) (a : A) (j : B) :
    (pad name f).eval x (name a,j) = f.eval x (a,j) := by
  have h : name a ∈ Set.range name := ⟨a,rfl⟩
  simp only [pad,Frame.select_eval,dite_eq_left h,parallelFrame_eval_inl,name.injective h.choose_spec]

theorem pad_hole (name : A ↪ Fin n) (f : Frame σ (A × B)) (x : σ → Bool) (i : Fin n)
    (hi : i ∉ Set.range name) (j : B) : (pad name f).eval x (i,j) = false := by
  simp only [pad,Frame.select_eval,dite_eq_right hi,parallelFrame_eval_inr,zero,Frame.step_eval,StatementCircuit.Expr.eval]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (seed : A ↪ Fin n) (old : Frame σ (Fin s × Fin w))
variable (birth : Frame σ ((A × TemplateSite e) × Fin w))

private noncomputable def seeded := pad seed (birth.select fun z : A × TemplateSite e × Fin w => ((z.1,z.2.1),z.2.2))

/-- Concatenate the old extents and the actual birth work in precisely the
same row order as the physical sewn network. -/
noncomputable def route : Frame σ (Fin (siteCapacity e s n) × Fin w) :=
  (parallelFrame old (seeded e seed birth)).select fun z =>
    match finSumFinEquiv.symm z.1 with
    | .inl i => .inl (i,z.2)
    | .inr r =>
      let h := finProdFinEquiv.symm r
      .inr (h.1,(Fintype.equivFin (TemplateSite e)).symm h.2,z.2)

theorem route_size : (route e seed old birth).size ≤ old.size+birth.size+1 := by
  have h := pad_size seed (birth.select fun z : A × TemplateSite e × Fin w => ((z.1,z.2.1),z.2.2))
  simp only [Frame.select_size] at h
  simp only [route,Frame.select_size,parallelFrame_size,seeded]
  omega

theorem route_old (x : σ → Bool) (v : Fin s) (j : Fin w) :
    (route e seed old birth).eval x (finSumFinEquiv (.inl v),j) = old.eval x (v,j) := by
  simp [route]

theorem route_birth (x : σ → Bool) (a : A) (v : TemplateSite e) (j : Fin w) :
    (route e seed old birth).eval x (siteSlot e s (seed a) v,j) = birth.eval x ((a,v),j) := by
  simp only [route,siteSlot,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inr,seeded,pad_live]

/-- For any sparse set of old sites, the routed words cover the same live
rows as the physical site names. -/
theorem route_covers {P : Type} {bits : P → ℕ} (p : Pack D P bits K) (siteID : p.layout.Site ↪ Fin s)
    (x : σ → Bool) (prev : p.layout.Site → ℕ) (fresh : A → TemplateSite e → ℕ)
    (hp : Covers siteID prev old x)
    (hf : ∀ a v, value (fun j => birth.eval x ((a,v),j)) = fresh a v) :
    Covers (siteRows e p siteID seed) (Sum.elim prev fun z => fresh z.1 z.2) (route e seed old birth) x := by
  constructor
  · rintro (v | ⟨a,v⟩)
    · change value (fun j => (route e seed old birth).eval x (finSumFinEquiv (.inl (siteID v)),j)) = prev v
      simpa only [route_old] using hp.live v
    · change value (fun j => (route e seed old birth).eval x (siteSlot e s (seed a) v,j)) = fresh a v
      simpa only [route_birth] using hf a v
  · intro i hi
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective i
    cases u with
    | inl i =>
      have hv : i ∉ Set.range siteID := by rintro ⟨v,rfl⟩; exact hi ⟨.inl v,rfl⟩
      simpa only [route_old] using hp.hole i hv
    | inr r =>
      obtain ⟨⟨a,k⟩,rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨v,rfl⟩ := (Fintype.equivFin (TemplateSite e)).surjective k
      have ha : a ∉ Set.range seed := by rintro ⟨b,rfl⟩; exact hi ⟨.inr ⟨b,v⟩,rfl⟩
      simpa only [route,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inr,seeded,
        pad_hole _ _ _ _ ha] using false_word (w := w)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkDirectory.lean
section

/-! # Shared permanent work and extent columns

One shared work circuit and one virtual endpoint scan feed all row additions.
Their old-work outputs are retained directly alongside the computed extent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork Word

open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ]
variable (F : Fields s m n C d k w σ) (work : Frame σ (Fin s × Fin w))

/-- The current generation stores the work prefix and full extent in each
named site row. The work gates and incidence scan are run only once. -/
theorem exists_directory :
    ∃ f : Frame σ (Fin s × Bool × Fin w),
      f.size ≤ work.size + (Views.frame F).size + 1 + s*3*(100*(w+1)^2) ∧
      (∀ x i j, f.eval x (i,false,j) = work.eval x (i,j)) ∧
      ∀ x i, let a := value (fun j => work.eval x (i,j))
        let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
        a+b < 2^w → value (fun j => f.eval x (i,true,j)) = a+b := by
  let args := operands F work
  let expr : WidthExpr Bool := .binary .add (.field false) (.field true)
  obtain ⟨add,hs,hf⟩ := exists_words (Frame.initial (id : Fin s × Bool × Fin w → _)) id (fun _ => expr)
  let pick (z : Fin s × Bool × Fin w) : (Fin s × Bool × Fin w) ⊕ (Fin s × Fin w) :=
    if z.2.1 then .inr (z.1,z.2.2) else .inl z
  let f := (add.withInput.select pick).subst args
  have cost : add.size ≤ 1+s*3*(100*(w+1)^2) := by simpa [expr,WidthExpr.nodes] using hs
  refine ⟨f,?_,?_,?_⟩
  · simp only [f,args,operands,Frame.subst_size,Frame.select_size,Frame.withInput_size,parallelFrame_size]
    omega
  · intro x i j
    simp [f,pick,args,operands]
  · intro x i a b fit
    let env (t : Bool) := value (fun j => args.eval x (i,t,j))
    have ha : env false = a := by simp [env,args,a,operands]
    have hb : env true = b := by simp [env,args,b,operands]
    have he : expr.eval env = a+b := by simp [expr,WidthExpr.eval,Op.apply,ha,hb]
    have h := hf (args.eval x) i
    simp only [Frame.initial_eval,id_eq] at h
    have hg : expr.Fits w env := ⟨value_lt _,value_lt _,he.trans_lt fit⟩
    simpa only [f,pick,Frame.subst_eval,Frame.select_eval,ite_true,Frame.withInput_eval_inr] using (h hg).trans he

/-- Read the two stored fields as separate gate outputs without recompiling them. -/
noncomputable def column (f : Frame σ (Fin s × Bool × Fin w)) (extent : Bool) : Frame σ (Fin s × Fin w) :=
  f.select fun z => (z.1,extent,z.2)

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Live and vacant words of both columns agree with the actual sparse site
program and physical endpoints. -/
theorem directory_covers {x : σ → Bool} (rep : Views.EndpointData N F siteID edgeID portID x)
    (state : N.Site → Site) (hin : ∀ v, (state v).incoming = incoming N v)
    (old : Covers siteID (fun v => (state v).work) work x) (room : ∀ v, (state v).size < 2^w)
    (f : Frame σ (Fin s × Bool × Fin w)) (hw : ∀ i j, f.eval x (i,false,j) = work.eval x (i,j))
    (he : ∀ i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,true,j)) = a+b) :
    Covers siteID (fun v => (state v).work) (column f false) x ∧
      Covers siteID (fun v => (state v).size) (column f true) x := by
  constructor
  · constructor
    · intro v; simpa only [column,Frame.select_eval,hw] using old.live v
    · intro i hi; simpa only [column,Frame.select_eval,hw] using old.hole i hi
  · exact extent_covers N F siteID edgeID portID work rep state hin old room (column f true)
      (by simpa only [column,Frame.select_eval] using he)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedPaidEmit.lean
section

/-! # Shared relative-address emitter writes the actual paid birth history

The seed compiler receives the virtual endpoint columns before any relocation.
At each paid site the emitted rows and all address marks equal the permanent
local history used in the observation and field models.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint InheritedProfile
open scoped Classical

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : S) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (position : e.Entry → ℕ)

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "tag₀" => (Sum.inr (Sum.inr ⟨a,v⟩) : TemplateSite e)
local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "cp₀" => Subtype.val (q s) a
local notation3 "start₀" => starts e p bin perm positive first q s a v edgeID portID
local notation3 "raw₀" => relativeRaw e p bin perm positive first q s edgeID portID
local notation3 "state₀" => physical e p bin perm positive first q s a v edgeID portID position

omit [NeZero D] in
/-- Work in the compiler is exactly the two input and staging blocks of the paid program. -/
theorem raw_work (j : ℕ) (hist : Fin e.count → ℕ) :
    intrinsicWork e j hist tag₀ = work ws (hist a) := by
  change 2*(∑ r,ws r)*hist a = hist a*(∑ r,ws r)+hist a*(∑ r,ws r)
  ring

/-- Each genuine intrinsic seed operand is the actual base of the paid-site cable in its finite bank. -/
theorem raw_base (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) :
    raw₀ (.inr ⟨tag₀,some (some r)⟩) = work ws cp₀ + start₀ r := by
  obtain ⟨u,side,href,hs⟩ := referenced_start e p bin perm positive first q s a v edgeID portID r
  rw [relative_raw_ref e p bin perm positive first q s edgeID portID tag₀ r u side href,raw_work]
  exact congrArg (work ws cp₀ + ·) hs

/-- The new paid-site rows installed in the attained history are the actual output
of the common public seed-packet encoder, including every private staging and bundle tie. -/
theorem relative_emitted :
    emitted e first raw₀ tag₀ = (state₀).rows :=
  emitted_rows e p bin perm positive first q s a v edgeID portID position raw₀ rfl rfl rfl
    (raw_base e p bin perm positive first q s a v edgeID portID)

/-- Its persistent address/ID relocation marks are emitted in precisely the recorded order. -/
theorem relative_marks :
    ((rows e first tag₀).flatMap markedCode).map
      (fun z => (z.1,z.2.eval (fun i => word e raw₀ (pin e tag₀ i)))) = (state₀).markedWords :=
  emitted_marks e p bin perm positive first q s a v edgeID portID position raw₀
    (relative_emitted e p bin perm positive first q s a v edgeID portID position)

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedSeedCapacity.lean
section

/-! # Intrinsic seed locations fit in the selected physical tile budget

The incident area of one site is bounded by its tile's expanded records.
The two copied paid banks or padded profile work prefix is bounded by the
same record budget times the frozen seed multiplier. Together they bound
all input addresses of the intrinsic packet compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open Inherited BankSite BankJoint CellAddresses
open scoped Classical
open private localRecords_mono from OAI.Computability.BorderVNP.ShortenEpochSampleMean

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Intrinsic seed work is covered by the full expanded physical charge. -/
theorem intrinsic_work_le (j : ℕ) (h : Fin e.count → ℕ) (total : ∑ i,h i = j) (v : TemplateSite e) :
    intrinsicWork e j h v ≤ BankCharges.volume e j h v := by
  rcases v with ⟨⟩ | t | ⟨i,v⟩
  · exact (work_profile e j h total (.inl ())).le
  · exact (work_profile e j h total (.inr t)).le
  · rw [PaidSite.raw_work]
    change h i*PaidBox.arity e i v + h i*PaidBox.arity e i v ≤ h i*(1+2*PaidBox.arity e i v)
    ring_nf
    omega

variable [NeZero D] {P S : Type} [Fintype P] [Fintype S] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm)
local notation3 "G₀" => (output e p bin perm positive first q).layout

variable {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : ∀ t, localRecords (output e p bin perm positive first q).layout true
      (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)

include cap in
/-- Every virtual-cell incidence bank is bounded by the actual physical tile cap. -/
theorem incoming_le_cap (v : (G₀).Site) : incoming G₀ v ≤ M := by
  let prev : (G₀).Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : (G₀).Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  have h := wireCapacity_le G₀ id v prev pay
  exact h.trans ((localRecords_mono G₀ true prev pay (fun u hu => congrArg tile (show u = v from hu))).trans (cap (tile v)))

include cap in
/-- Full work and physical input slab, including loops, fit the chosen word budget. -/
theorem seed_slab_le (a : S) (v : TemplateSite e) :
    intrinsicWork e (blocks p.layout bin perm m a) (q a).val v +
      incoming G₀ (seedSite e p bin perm positive first q a v) ≤ BankCharges.bound e*M+M := by
  have hw := BankCharges.site_le e p bin perm positive first q tile prior payload M cap a v
  exact Nat.add_le_add ((intrinsic_work_le e _ _ (profileCounts_total e _ q a) v).trans ((Nat.le_add_left _ _).trans hw))
    (incoming_le_cap e p bin perm positive first q tile prior payload M cap _)

variable {ne np : ℕ} (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

include cap in
/-- Each actual intrinsic location field of the frozen public seed encoder fits that same slab bound. -/
theorem relative_location_le (a : S) (z : Σ v : TemplateSite e, Location e v) :
    relativeRaw e p bin perm positive first q a edgeID portID (.inr z) ≤ BankCharges.bound e*M+M := by
  rcases z with ⟨v,(_ | _ | r)⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · cases hr : reference e v r with
    | none => simp [relativeRaw,hr]
    | some pair =>
      obtain ⟨u,side⟩ := pair
      rw [relative_raw_ref e p bin perm positive first q a edgeID portID v r u side hr]
      have hv := reference_site e p bin perm positive first q a v r u side hr
      apply (Nat.add_le_add_left _ _).trans (seed_slab_le e p bin perm positive first q tile prior payload M cap a v)
      cases side
      · exact (Nat.le_add_right _ _).trans ((wireEnd_le G₀ edgeID portID _ ⟨.inr (.inr ⟨a,u⟩),.inr rfl⟩).trans_eq (congrArg (incoming G₀) hv))
      · exact (Nat.le_add_right _ _).trans ((wireEnd_le G₀ edgeID portID _ ⟨.inr (.inr ⟨a,u⟩),.inl rfl⟩).trans_eq (congrArg (incoming G₀) hv))

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkParallel.lean
section

/-! # Concatenating child work rows at a normalized sewing node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {σ : Type*} [Fintype σ] {w : ℕ}
variable {fan V : ℕ}

/-- Concatenate the site words at the input of the next normalized stage.
The preceding frame has already shared all child computations. -/
noncomputable def parallelRows (children : Frame σ (Fin fan × Fin V × Fin w)) : Frame σ (Fin (fan*V) × Fin w) :=
  children.select fun z => let i := finProdFinEquiv.symm z.1; (i.1,i.2,z.2)

/-- Holes in the parallel row numbering come from the corresponding child
rectangle. All other entries retain the exact previous extent. -/
theorem parallel_covers {X : Fin fan → Type*} (names : ∀ i, X i ↪ Fin V) (amount : ∀ i, X i → ℕ)
    (children : Frame σ (Fin fan × Fin V × Fin w)) (x : σ → Bool)
    (h : ∀ i, Covers (names i) (amount i) (children.select fun z => (i,z)) x) :
    Covers (parallelName names) (fun z => amount z.1 z.2) (parallelRows children) x := by
  have atRow (i : Fin fan) (r : Fin V) (j : Fin w) :
      (parallelRows children).eval x (flat i r,j) = children.eval x (i,r,j) := by
    simp only [parallelRows,Frame.select_eval,unflat_flat]
  constructor
  · rintro ⟨i,v⟩
    change value (fun j => (parallelRows children).eval x (flat i (names i v),j)) = amount i v
    simpa only [atRow,Frame.select_eval] using (h i).live v
  · intro i hi
    obtain ⟨⟨a,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hr : r ∉ Set.range (names a) := fun he => hi ((parallelName_mem names a r).mpr he)
    change value (fun j => (parallelRows children).eval x (flat a r,j)) = 0
    simpa only [atRow,Frame.select_eval] using (h a).hole r hr

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkRound.lean
section

/-! # Arithmetic widths of the actual selected sewing step

The previous full extents are the work fields of retained sites. Origin,
terminal and paid sites instead receive the intrinsic work of their accepted
histogram. The same fixed circuit works for every physical stage and every
selected branch in its rectangles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals
open InheritedProfile BankJoint ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s n ne np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
variable (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ)
variable (oldID : p.layout.Site ↪ Fin s)
local notation3 "G₀" => (output e p bin perm positive first q).layout
variable (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

local notation3 "installed" => roundSites e p bin perm positive first q binName position (siteRows e p oldID seed)
  edgeID portID old cuts

/-- For every physical site, its program's literal work prefix is exactly the
routed previous extent or the template work computed from this histogram. -/
theorem installed_work (v : (G₀).Site) : (installed v).work =
    Sum.elim (fun t => (old t).size) (fun z => intrinsicWork e (blocks p.layout bin perm m z.1) (q z.1).val z.2) v := by
  rcases v with t | ⟨a,⟨⟩ | t | ⟨i,t⟩⟩
  · rfl
  · exact (work_profile e _ _ (profileCounts_total e _ q a) (.inl ())).symm
  · exact (work_profile e _ _ (profileCounts_total e _ q a) (.inr t)).symm
  · exact (PaidSite.raw_work e i t _ _).symm

variable {σ : Type*} [Fintype σ] (prev : Frame σ (Fin s × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))

/-- Construct the actual work table using only the previous extent words and
the current matched/profile count words. The gates precede every choice of
physical pack, saved histogram, cut ordering and installed site program. -/
theorem exists_round :
    ∃ f : Frame σ (Fin (siteCapacity e s n) × Fin w),
      f.size ≤ prev.size + counts.size + 2 + Fintype.card A * birthNodes e * (100*(w+1)^2) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
        (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
        (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ) (oldID : p.layout.Site ↪ Fin s)
        {ne np : ℕ} (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
        (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice) (x : σ → Bool),
        let state := roundSites e p bin perm positive first q binName position (siteRows e p oldID seed)
          edgeID portID old cuts
        Covers oldID (fun v => (old v).size) prev x →
        (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
        (∀ v, (state v).size < 2^w) → Covers (siteRows e p oldID seed) (fun v => (state v).work) f x := by
  obtain ⟨born,hs,hborn⟩ := exists_birth e counts
  refine ⟨route e seed prev born,?_,?_⟩
  · have h := route_size e seed prev born
    omega
  · intro P _ bits p bin perm positive first q binName position oldID ne np edgeID portID old cuts x state hp hc room
    let newWork (a : A) (v : TemplateSite e) := intrinsicWork e (blocks p.layout bin perm m a) (q a).val v
    have hwork (v) : (state v).work = Sum.elim (fun t => (old t).size) (fun z => newWork z.1 z.2) v :=
      installed_work e seed p bin perm positive first q binName position oldID edgeID portID old cuts v
    have hnew (a : A) (v : TemplateSite e) : value (fun j => born.eval x ((a,v),j)) = newWork a v := by
      have h := hborn x a v
      dsimp only [Function.comp_def] at h
      simp only [hc,Option.elim_none,Option.elim_some] at h
      apply h
      have hwork' := hwork (.inr ⟨a,v⟩)
      change (state (.inr ⟨a,v⟩)).work = newWork a v at hwork'
      exact hwork'.symm.trans_lt ((Nat.le_add_right _ _).trans_lt (room (.inr ⟨a,v⟩)))
    exact (funext hwork).symm ▸ route_covers e seed prev born p oldID x (fun t => (old t).size) newWork hp hnew

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryBankBirth.lean
section

/-! # The common geometry templates of the installed crossing sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open BankPacket Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedBank InheritedProfile CellSparse Word
open scoped Classical

variable {D m ns ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm)
    (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (binName : S → ℕ) (position : e.Entry → ℕ) (old : p.layout.Site → Site)
    (cuts : p.layout.Site → List Inherited.Slice)

local notation3 "rel(" s ")" => relativeRaw e p bin perm positive first q s edgeID portID
local notation3 "site(" s "," v ")" =>
  roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts (.inr ⟨s,v⟩)

/-- After rewiring into the common frame, a profile site's birth block still
reads its true virtual singleton-cell input and its actual histogram words. -/
theorem profile_emitted (s : S) (r : Unit ⊕ (Fin D × Bool)) :
    emitted e first (rel(s)) (profileNode e r) =
      emitted e first (InheritedProfile.raw e p bin perm positive first q s siteID edgeID portID) (profileNode e r) := by
  have fields := relative_profile_words e p bin perm positive first q s edgeID portID siteID r
  unfold emitted
  rw [funext fields]

/-- All complete fixed-format seed records, with the extra terminal hook rows in
their actual per-terminal order. This is the physical successor site installed by
the combining step, including all its merged box ordinals and shifted bit slots. -/
theorem placed_birth (s : S) (v : TemplateSite e) (off idx : ℕ) :
    let x := Sum.elim (fun b => if b then idx else off) (word e (rel(s)))
    let hooks := match v with
      | .inr (.inl t) => hookRows e p bin perm positive first q s siteID edgeID portID binName t
      | _ => []
    (placedRowsCode e first v).map (RecordCode.read x) ++ hooks.map (fun r => (r.shift off).rebaseBox idx) =
      (site(s,v)).placedRows off idx := by
  intro x hooks
  rw [placedRowsCode_read]
  rcases v with ⟨⟩ | t | ⟨a,v⟩
  · have eqn := profile_emitted e p bin perm positive first q siteID edgeID portID s (.inl ())
    change emitted e first (rel(s)) (.inl ()) = _ at eqn
    rw [eqn]
    simp [hooks,roundSites,originSite,Site.placedRows,Site.rows,profileNode]
  · have eqn := profile_emitted e p bin perm positive first q siteID edgeID portID s (.inr t)
    change emitted e first (rel(s)) (.inr (.inl t)) = _ at eqn
    rw [eqn]
    simp [hooks,roundSites,terminalSite,Site.placedRows,Site.rows,profileNode]
  · rw [PaidSite.relative_emitted e p bin perm positive first q s a v edgeID portID position]
    simp [hooks,roundSites,Site.placedRows]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkHistogram.lean
section

/-! # Work operands from the actual named histogram guess

The total count used by the origin and terminal programs is the sum of the
selected histogram. The individual paid counts are already wires of the
branch encoder. No new matched-count advice is required.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing ParseBatchSort VPVNP.VerifierNetwork Word Shortening Epoch Cover
open PackedHistoryCircuit.Normalized
open private totalExpr total_fits total_value total_nodes from OAI.Computability.BorderVNP.PackedBankProfiles
open private zero zero_size from OAI.Computability.BorderVNP.ShortenPublicParallelNames
open scoped Classical

variable {S σ : Type*} [Fintype S] [Fintype σ] {count w : ℕ} (hist : Frame σ (S × Fin count × Fin w))

private noncomputable def optional (z : S × Option (Fin count) × Fin w) : (S × Fin count × Fin w) ⊕ Unit :=
  match z.2.1 with
  | none => .inr ()
  | some i => .inl (z.1,i,z.2.2)

/-- Recover the matched total and every paid multiplicity from the shared
physical guess columns. The total needs only the width of the accepted word. -/
theorem exists_counts :
    ∃ f : Frame σ (S × Option (Fin count) × Fin w), f.size ≤ hist.size + 2 +
      Fintype.card S*(2*count+1)*(100*(w+1)^2) ∧
      ∀ x a, let h := fun i => value (fun j => hist.eval x (a,i,j))
        (∑ i, h i) < 2^w → ∀ i : Option (Fin count),
          value (fun j => f.eval x (a,i,j)) = i.elim (∑ t, h t) h := by
  let src := (parallelFrame hist zero).select optional
  let expr := totalExpr (List.finRange count)
  obtain ⟨sum,hs,hf⟩ := exists_words (Frame.initial (id : S × Option (Fin count) × Fin w → _)) id (fun _ => expr)
  let pick (z : S × Option (Fin count) × Fin w) : (S × Option (Fin count) × Fin w) ⊕ (S × Fin w) :=
    z.2.1.elim (.inr (z.1,z.2.2)) (fun _ => .inl z)
  let f := (sum.withInput.select pick).subst src
  have hsrc : src.size ≤ hist.size+1 := by
    simpa only [src,Frame.select_size,parallelFrame_size] using Nat.add_le_add_left (zero_size (σ := σ)) hist.size
  have cost : sum.size ≤ 1 + Fintype.card S*(2*count+1)*(100*(w+1)^2) := by simpa [expr,total_nodes] using hs
  refine ⟨f,?_,?_⟩
  · simp only [f,Frame.subst_size,Frame.select_size,Frame.withInput_size]
    omega
  · intro x a h fit i
    cases i with
    | some i => simp [f,pick,src,optional,h]
    | none =>
      let env := fun i => value (fun j => src.eval x (a,i,j))
      have he (i : Fin count) : env (some i) = h i := by simp [env,h,src,optional]
      have hsum : ((List.finRange count).map (env ∘ some)).sum = ∑ t,h t := by
        rw [← List.ofFn_id,List.map_ofFn,List.sum_ofFn]
        exact Finset.sum_congr rfl fun i _ => he i
      have hg := hf (src.eval x) a
      simp only [Frame.initial_eval,id_eq] at hg
      have hh := hg (total_fits env _ (hsum.trans_lt fit))
      simpa only [f,pick,Frame.subst_eval,Frame.select_eval,Option.elim_none,Frame.withInput_eval_inr]
        using hh.trans ((total_value env _).trans hsum)

variable {D m k lev old : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {I B P : Type} [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I old}
variable (s : Stage m B lev child) (room : ∀ a, s.matched a < 2^w) (q : s.Index e)

/-- On the selected real histogram, the sum gate reads the matched count and
each paid template reads its own multiplicity. -/
theorem named_counts {src : Frame σ (((I → Deck (lev+1)) × B) × Fin e.count × Fin w)} {x : σ → Bool}
    (read : src.eval x = NamedReceipt.word s room q)
    (f : Frame σ (((I → Deck (lev+1)) × B) × Option (Fin e.count) × Fin w))
    (hf : ∀ a, let h := fun i => value (fun j => src.eval x (a,i,j))
      (∑ i, h i) < 2^w → ∀ t : Option (Fin e.count), value (fun j => f.eval x (a,t,j)) = t.elim (∑ i, h i) h) :
    ∀ a (t : Option (Fin e.count)), value (fun j => f.eval x (a,t,j)) = t.elim (s.matched a) (q a).val := by
  intro a t
  have h (i : Fin e.count) : value (fun j => src.eval x (a,i,j)) = (q a).val i := by
    rw [read]
    exact (NamedReceipt.word_value s room q a i).symm
  have ht : ∑ i, (q a).val i = s.matched a := (profile_iff_total (q a).val).mp (q a).property
  have hh := hf a
  dsimp only at hh
  simp only [h,ht] at hh
  exact hh (room a) t

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkReturn.lean
section

/-! # Returning the root's work and extent at the scheduled row indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.PublicCapacity PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {k oldV rootV newV w : ℕ}

/-- A public site state together with its work and extent words. -/
abbrev WithWidths (Geo : Type) (V w : ℕ) := Geo ⊕ (Fin V × Bool × Fin w)

/-- Read an assigned work or extent word without any gates. -/
noncomputable def assignedColumn {Geo : Type} [Fintype Geo] {V w : ℕ} (extent : Bool) :
    Frame (WithWidths Geo V w) (Fin V × Fin w) := Frame.initial fun z => .inr (z.1,extent,z.2)

private def geometryPin : (Fin k × X) ⊕ Y → (Fin k × WithWidths X oldV w) ⊕ WithWidths Y rootV w :=
  Sum.map (fun z => (z.1,.inl z.2)) Sum.inl

variable (geom : Frame ((Fin k × X) ⊕ Y) Z) (h : newV = rootV)

/-- Execute the terminal placement on the geometric inputs. Both width columns of its root
are returned at their scheduled row numbers by aliasing the root inputs. -/
noncomputable def returnFrame :
    Frame ((Fin k × WithWidths X oldV w) ⊕ WithWidths Y rootV w) (WithWidths Z newV w) :=
  (geom.subst (Frame.initial geometryPin)).withInput.select
    (Sum.elim Sum.inr (fun z => .inl (.inr (.inr (Fin.cast h z.1,z.2)))))

/-- Passing the two arrays through the post-frame has zero additional gate cost. -/
theorem returnFrame_size : (returnFrame (oldV := oldV) (w := w) geom h).size = geom.size := by simp [returnFrame]

variable (x : Fin k × WithWidths X oldV w → Bool) (y : WithWidths Y rootV w → Bool)

/-- The geometric columns use exactly the original terminal placement. -/
theorem returnFrame_geom (j : Z) : (returnFrame geom h).eval (Sum.elim x y) (.inl j) =
    geom.eval (Sum.elim (fun a => x (a.1,.inl a.2)) (y ∘ Sum.inl)) j := by
  have wire : (Frame.initial geometryPin).eval (Sum.elim x y) =
      Sum.elim (fun a : Fin k × X => x (a.1,.inl a.2)) (y ∘ Sum.inl) := by
    funext z; cases z <;> simp [geometryPin]
  simp only [returnFrame,Frame.select_eval,Sum.elim_inl,Frame.withInput_eval_inr,Frame.subst_eval,wire]

/-- The literal root bits are available at the successor's physical row number. -/
theorem returnFrame_width (i : Fin newV) (b : Bool) (j : Fin w) :
    (returnFrame geom h).eval (Sum.elim x y) (.inr (i,b,j)) = y (.inr (Fin.cast h i,b,j)) := by
  simp [returnFrame]

/-- Every occupied or vacant successor row carries the word from the identical terminal
directory row, after transporting the rectangle. -/
theorem returnFrame_covers {D : ℕ} {P : Type} {K : Type*} {bits : P → ℕ} {p : Pack D P bits K}
    {s : Shape} {E : ℕ} (hs : s = ⟨rootV,E⟩) (rows : Rows ⟨rootV,E⟩ p.layout)
    (n : p.layout.Site → ℕ) (b : Bool) (read : Covers rows.site n (assignedColumn b) y) :
    Covers (returnedRows (p := p) hs rows).site n (assignedColumn b)
      ((returnFrame geom (congrArg Shape.sites hs)).eval (Sum.elim x y)) := by
  subst s
  constructor
  · intro v
    simpa only [returnedRows,assignedColumn,Frame.initial_eval,returnFrame_width,Fin.cast_refl,id_eq] using read.live v
  · intro i hi
    simpa only [returnedRows,assignedColumn,Frame.initial_eval,returnFrame_width,Fin.cast_refl,id_eq] using read.hole i hi

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkStep.lean
section

/-! # Permanent work/extent output of the actual named crossing node

The circuit reads the extents in the child rectangles, the physical guess
bits, and the stored cable rows. Its choice depends only on the static row
shapes and the port naming. Every attained dense output then has both
arithmetic words at its genuine site number.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m k V E n np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A B σ : Type} [Fintype A] [Fintype σ] (seed : A ↪ Fin n)
local notation3 "sites" => siteCapacity e (k*V) n

/-- Pin aliases and static port attachment fields of the common gate input.
The geometry front-end and its validity bit may have been produced jointly
with other retained block operands. -/
structure NodeFields (B σ : Type) where
  /-- Input pin for one bit of the program extent at a given child site row. -/
  child : Fin k × Fin V × Fin w → σ
  /-- Input pin for a bit of the guessed multiplicity of a summand at a given seed. -/
  guess : A × Fin e.count × Fin w → σ
  /-- Input pins carrying the saved directory, including cable endpoints and widths. -/
  saved : Inputs B (siteCapacity e (k*V) n) E w w → σ
  /-- Site row to which each occupied external port slot is attached. -/
  host : Fin np → ℕ
  /-- Bit width of each external port slot, with zero width for unused slots on a valid input. -/
  width : Fin np → ℕ
  siteFit : siteCapacity e (k*V) n ≤ 2^w

variable (a : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B σ)

private noncomputable abbrev childRows := Frame.initial (Sum.inl ∘ a.child : Fin k × Fin V × Fin w → σ ⊕ Bool)
private noncomputable abbrev guesses := Frame.initial (Sum.inl ∘ a.guess : A × Fin e.count × Fin w → σ ⊕ Bool)
private noncomputable abbrev counts := (exists_counts (guesses e a)).choose
private noncomputable abbrev work := (exists_round e seed (parallelRows (childRows e a)) (counts e a)).choose
private abbrev physical := TerminalCells.endpointFields a.siteFit a.saved a.host a.width
private noncomputable abbrev words := (exists_directory (physical e a) (work e seed a)).choose

/-- Literal arithmetic side output for the common selected history node. -/
noncomputable def node : Frame σ (Fin (siteCapacity e (k*V) n) × Bool × Fin w) :=
  (words e seed a).subst (constants σ)

/-- Only one copy of the work circuit and the virtual incidence scan is charged. -/
theorem node_size : (node e seed a).size ≤ 7 +
    Fintype.card A*((2*e.count+1) + birthNodes e)*(100*(w+1)^2) +
    (Views.frame (physical e a)).size + sites*3*(100*(w+1)^2) := by
  have hc := (exists_counts (guesses e a)).choose_spec.1
  have hw := (exists_round e seed (parallelRows (childRows e a)) (counts e a)).choose_spec.1
  have he := (exists_directory (physical e a) (work e seed a)).choose_spec.1
  have hz := constants_size σ
  change (counts e a).size ≤ _ at hc
  change (work e seed a).size ≤ _ at hw
  change (words e seed a).size ≤ _ at he
  simp only [guesses,childRows,parallelRows,Frame.initial_size,Frame.select_size,zero_add] at hc hw
  rw [Nat.mul_add (Fintype.card A) (2*e.count+1) (birthNodes e),Nat.add_mul]
  simp only [node,Frame.subst_size]
  omega

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {lev d : ℕ} {Bin P : Type} [Fintype Bin] [Fintype P] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
local notation3 "seeds" => ((Cube D → Deck (lev+1)) × Bin)
variable (s : Stage m Bin lev child) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (q : s.Index e) (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (seedID : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (src : NodeFields (A := ((Cube D → Deck (lev+1)) × Bin)) (k := k) (V := V) (E := E)
    (n := n) (np := np) (w := w) e B σ)
variable (port : (Fin k × P) ↪ Fin np) (position : e.Entry → ℕ) (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ)
variable (old : ∀ i, (child i).pack.layout.Site → Site) (cuts : s.input.layout.Site → List Slice)
local notation3 "site" => siteRows e s.input (parallelName names) seedID
local notation3 "program" => roundSites e s.input s.label s.perm s.orient (0,false) q binName position
  pdir.sites pdir.cables port (fun z => old z.1 z.2) cuts
local notation3 "savedN" => ((s.result e q).dense pdir.cables).pack.layout

/-- Specialization to the actual named branch, including its dense cable save.
The external site pointers, widths and holes come from the static public
port rectangle. No private work word is supplied for the successor. -/
theorem node_covers (room : ∀ t, s.matched t < 2^w) (x : σ → Bool)
    (hsite : pdir.sites = site)
    (childOK : ∀ i, Covers (names i) (fun v => (old i v).size)
      (Frame.initial fun z => src.child (i,z)) x)
    (hist : x ∘ src.guess = NamedReceipt.word s room q)
    (ready : PublicEndpoints.Represents savedN pdir.dense.sites pdir.dense.cables pdir.dummy (x ∘ src.saved))
    (addr : ∀ p, src.host (port p) = (pdir.dense.sites ((savedN).attach p)).val)
    (sizes : ∀ p, src.width (port p) = bits p.2) (fits : ∀ i, src.width i < 2^w)
    (holes : ∀ i ∉ Set.range port, src.width i = 0) (space : ∀ v, (program v).size < 2^w) :
    Covers pdir.dense.sites (fun v => (program v).work) (column (node e seedID src) false) x ∧
      Covers pdir.dense.sites (fun v => (program v).size) (column (node e seedID src) true) x := by
  let y := (constants σ).eval x
  have prev := parallel_covers names (fun i v => (old i v).size) (childRows e src) y
    (fun i => by
      obtain ⟨hl,hh⟩ := childOK i
      constructor
      · simpa only [childRows,Frame.select_eval,Frame.initial_eval,Function.comp_apply,y,constants_eval,
          Sum.elim_inl] using hl
      · simpa only [childRows,Frame.select_eval,Frame.initial_eval,Function.comp_apply,y,constants_eval,
          Sum.elim_inl] using hh)
  have gg : (guesses e src).eval y = NamedReceipt.word s room q := by
    funext i
    simpa only [guesses,Frame.initial_eval,Function.comp_apply,y,constants_eval,Sum.elim_inl] using congrFun hist i
  have hh := named_counts e s room q gg (counts e src) ((exists_counts (guesses e src)).choose_spec.2 y)
  have cw := (exists_round e seedID (parallelRows (childRows e src)) (counts e src)).choose_spec.2 s.input s.label
    s.perm s.orient (0,false) q binName position (parallelName names) pdir.cables port _ cuts y prev hh (hsite ▸ space)
  have cp := TerminalCells.named_endpoints src.siteFit src.saved src.host src.width savedN pdir.dense.sites
    pdir.dense.cables pdir.dummy port x ready addr sizes fits holes
  simp only [Directory.dense_sites] at cp ⊢
  have hin (v) : (program v).incoming = incoming savedN v :=
    (roundSites_incoming e s.input s.label s.perm s.orient (0,false) q binName position pdir.sites pdir.cables port
      (fun z => old z.1 z.2) cuts v).trans (dense_incoming (s.result e q).pack.layout pdir.cables v).symm
  rw [← hsite] at cw
  have ⟨_,hw,he⟩ := (exists_directory (physical e src) (work e seedID src)).choose_spec
  have ok := directory_covers (physical e src) (work e seedID src) savedN pdir.sites pdir.dense.cables port cp
    program hin cw space (words e seedID src) (hw y) (he y)
  have transfer (b : Bool) (length : (savedN).Site → ℕ)
      (h : Covers pdir.sites length (column (words e seedID src) b) y) :
      Covers pdir.sites length (column (node e seedID src) b) x := by
    obtain ⟨live,unused⟩ := h
    constructor
    · simpa only [column,node,Frame.select_eval,Frame.subst_eval,y] using live
    · simpa only [column,node,Frame.select_eval,Frame.subst_eval,y] using unused
  exact ⟨transfer false _ ok.1,transfer true _ ok.2⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkPorts.lean
section

/-! # Static port columns throughout the work-width replay

An argument keeps its host row through a subdivision and dense save. When
child rectangles are concatenated its new public host row acquires only
the child's rectangle offset. Thus the incidence scan can use constant
argument pointer/width columns fixed before any histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicCapacity
open Shortening.Adaptive Cover Epoch Epoch.Round PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- Public exterior pointer and width columns, independent of the selected histogram. -/
structure Ports (n : ℕ) where
  /-- Site row stored as the attachment pointer for each port slot. -/
  host : Fin n → ℕ
  /-- Width in bits of the port at each slot, including zero-width vacant slots. -/
  width : Fin n → ℕ

/-- Physical correctness of the static port columns, including unoccupied
slots. The host field of an empty port is irrelevant to the virtual scan. -/
structure Ports.Reads {n V D : ℕ} (p : Ports n) {P : Type} {bits : P → ℕ}
    (N : Network D P bits) (sites : N.Site ↪ Fin V) (id : P ↪ Fin n) : Prop where
  attach : ∀ a, p.host (id a) = (sites (N.attach a)).val
  size : ∀ a, p.width (id a) = bits a
  hole : ∀ i, i ∉ Set.range id → p.width i = 0

/-- The fixed port header of a parallel/sewn stage. The child pointer
offsets use the entire public site rectangle, including holes. -/
def Ports.parallel {n : ℕ} (p : Ports n) (k V : ℕ) : Ports (k*n) where
  host i := let z := finProdFinEquiv.symm i; z.1.val*V+p.host z.2
  width i := p.width (finProdFinEquiv.symm i).2

variable {D m k V E n np d lev : ℕ} [NeZero D] {K Bin P : Type} [Field K] [Fintype Bin] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (p : Ports np) (id : P ↪ Fin np)

/-- Static exterior words of the selected dense output, obtained entirely
from the input columns and the fixed row-major placement. -/
theorem Ports.sewn (hs : pdir.sites = siteRows e s.input (parallelName names) seed)
    (old : ∀ i, p.Reads (child i).pack.layout (names i) id)
    (holes : ∀ i, i ∉ Set.range id → p.width i = 0) :
    (p.parallel k V).Reads ((s.result e q).dense pdir.cables).pack.layout pdir.dense.sites (Parallel.portRows k id) := by
  have pair (i : Fin k) (a : P) : finProdFinEquiv.symm (Parallel.portRows k id (i,a)) = (i,id a) :=
    finProdFinEquiv.symm_apply_apply _
  constructor
  · rintro ⟨i,a⟩
    simp only [Ports.parallel,pair,(old i).attach,Directory.dense_sites,hs]
    change i.val*V+(names i ((child i).pack.layout.attach a)).val = (names i ((child i).pack.layout.attach a)).val+V*i.val
    ac_rfl
  · rintro ⟨i,a⟩
    simpa only [Ports.parallel,pair] using (old i).size a
  · intro z hz
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective z
    have hr : r ∉ Set.range id := by rintro ⟨a,rfl⟩; exact hz ⟨(i,a),rfl⟩
    simpa only [Ports.parallel,Equiv.symm_apply_apply] using holes r hr

variable {s₀ : Shape} (N : Network D P bits) (rows : Rows s₀ N) (route : N.WireRoutes)
    (extra : ℕ) (fits : ∀ e, route.interior e ≤ extra)

omit [NeZero D] in
/-- Subdivision leaves the argument pointers at the original retained sites. -/
theorem Ports.subdivide (old : p.Reads N rows.site id) :
    p.Reads (N.subdivide route) (rows.subdivide route extra fits).site id := by
  exact ⟨old.attach,old.size,old.hole⟩

omit [NeZero D] [Field K] in
/-- Flattening an inner epoch only changes the exterior argument type. Its
source header and all its numerical row values are reused. -/
theorem Ports.flatten {b : ℕ} (pack : Pack D (Port k P b) (Adaptive.width bits k b) K)
    (sites : pack.layout.Site ↪ Fin V) (port : Port k P b ↪ Fin np) (old : p.Reads pack.layout sites port) :
    p.Reads (flattenPack b pack).layout sites (Flat.portRows b port) := by
  constructor
  · intro a; exact old.attach ((portEquiv k P b).symm a)
  · intro a
    change p.width (port ((portEquiv k P b).symm a)) = bits a.2
    simpa only [Equiv.apply_symm_apply] using (old.size ((portEquiv k P b).symm a)).trans (width_portEquiv bits k b _)
  · intro i hi
    apply old.hole i
    rintro ⟨u,rfl⟩
    apply hi
    exact ⟨portEquiv k P b u,congrArg port ((portEquiv k P b).symm_apply_apply u)⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkPortPath.lean
section

/-! # Fixed argument columns on all stages of an epoch

The public port directory at a stage consists of one copy of the previous
directory for every child. Only the static site rectangle size determines
its host displacements. Flattening retains the same integers and changes
their argument labels.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening Shortening.Adaptive
open scoped Classical

/-- A length-only port header with its public argument enumeration. -/
structure PortTable (P : Type) where
  /-- Number of allocated rows in the argument directory, including vacant rows. -/
  count : ℕ
  /-- Assign each argument its distinct public directory row. -/
  row : P ↪ Fin count
  /-- Stored attachment pointer and bit width for every allocated row. -/
  fields : Ports count

/-- Concatenate argument directories in the stage's child order. -/
def PortTable.parallel {P : Type} (p : PortTable P) (fan sites : ℕ) : PortTable (Fin fan × P) :=
  ⟨fan*p.count,Parallel.portRows fan p.row,p.fields.parallel fan sites⟩

/-- Fixed header for each of the recursively nested internal-stage argument types. -/
def PortTable.path {P : Type} (p : PortTable P) (fan : ℕ) (sites : ℕ → ℕ) :
    (j : ℕ) → PortTable (Port fan P j)
  | 0 => p
  | j+1 => (p.path fan sites j).parallel fan (sites j)

/-- Reindex the root's port labels by their row-major leaf, preserving its
physical slot header for the next outer epoch. -/
def PortTable.flatten {P : Type} {k : ℕ} (b : ℕ) (p : PortTable (Port k P b)) : PortTable (Fin (k^b) × P) :=
  ⟨p.count,Flat.portRows b p.row,p.fields⟩

/-- Static width words, including the unique zero width at each unused row. -/
structure PortTable.Widths {P : Type} (p : PortTable P) (bits : P → ℕ) (w : ℕ) : Prop where
  live : ∀ a, p.fields.width (p.row a) = bits a
  holes : ∀ i, i ∉ Set.range p.row → p.fields.width i = 0
  fit : ∀ i, p.fields.width i < 2^w

/-- Repeating argument headers preserves their physical width and all holes. -/
theorem PortTable.Widths.parallel {P : Type} {p : PortTable P} {bits : P → ℕ} {w : ℕ} (h : p.Widths bits w)
    (k V : ℕ) : (p.parallel k V).Widths (fun a => bits a.2) w := by
  constructor
  · rintro ⟨i,a⟩
    change p.fields.width ((finProdFinEquiv.symm (finProdFinEquiv (i,p.row a))).2) = bits a
    simpa only [Equiv.symm_apply_apply] using h.live a
  · intro i hi
    obtain ⟨⟨j,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hv : r ∉ Set.range p.row := by rintro ⟨a,rfl⟩; exact hi ⟨(j,a),rfl⟩
    change p.fields.width ((finProdFinEquiv.symm (finProdFinEquiv (j,r))).2) = 0
    simpa only [Equiv.symm_apply_apply] using h.holes r hv
  · exact fun i => h.fit (finProdFinEquiv.symm i).2

/-- All nested width words are therefore known before a child or branch is selected. -/
theorem PortTable.Widths.path {P : Type} {p : PortTable P} {bits : P → ℕ} {w : ℕ} (h : p.Widths bits w)
    (k : ℕ) (V : ℕ → ℕ) (n : ℕ) : (p.path k V n).Widths (width bits k n) w := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.parallel k (V n)

/-- The original widths and all unused slots survive flattening. -/
theorem PortTable.Widths.flatten {P : Type} {k b w : ℕ} {p : PortTable (Port k P b)} {bits : P → ℕ}
    (h : p.Widths (width bits k b) w) : (p.flatten b).Widths (fun a => bits a.2) w := by
  constructor
  · intro a
    change p.fields.width (p.row ((portEquiv k P b).symm a)) = bits a.2
    simpa only [Equiv.apply_symm_apply] using (h.live ((portEquiv k P b).symm a)).trans (width_portEquiv bits k b _)
  · intro i hi
    apply h.holes i
    rintro ⟨v,rfl⟩
    exact hi ⟨portEquiv k P b v,congrArg p.row ((portEquiv k P b).symm_apply_apply _)⟩
  · exact h.fit

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end
