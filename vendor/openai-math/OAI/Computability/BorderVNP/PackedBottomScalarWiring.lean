-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBankPacket
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.PackedGridRoutedUse
import OAI.Computability.BorderVNP.PackedBottomGridBank
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.CellProfileWeaken
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows

-- OAI/Computability/BorderVNP/PackedBottomGridRepeat.lean
section

/-! # Public strided incidence ties at an original bottom box

Each public cable or grouped external port contributes a single record. That
record routes every copy's complete subword into the copy's padded private box.
The work area can therefore use copy-major order while the public incident
words use cable-major order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse BottomReports
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- The public bottom network with all internal and grouped external widths repeated. -/
abbrev wide (copies : ℕ) : Network D A (fun p => copies*width p) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width e := copies*N.width e
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- A public cable end or a grouped port attached to this site. -/
abbrev Row := Incident N v ⊕ Attached N v

/-- The one-copy width of the physical incidence word. -/
def rowWidth : Row N v → ℕ := Sum.elim (fun e => N.width e.val) (fun a => width a.val)

/-- Base of the word in a one-copy canonical virtual site. -/
noncomputable def oneStart : Row N v → ℕ :=
  Sum.elim (wireStart N edges ports v) (portStart N edges ports v)

/-- Base in the repeated incidence area immediately following the private work slab. -/
noncomputable def wideStart (copies : ℕ) : Row N v → ℕ :=
  Sum.elim (wireStart (wide N copies) edges ports v) (portStart (wide N copies) edges ports v)

/-- The single public record for all copies and lanes of one physical word. -/
noncomputable def tie (copies capFine stride : ℕ) (r : Row N v) : Record :=
  .equal copies (rowWidth N v r)
    ⟨capFine+oneStart N edges ports v r,stride,1⟩
    ⟨copies*stride+wideStart N edges ports v copies r,rowWidth N v r,1⟩

/-- The public row directory contains exactly one record per physical incidence word. -/
noncomputable def ties (copies capFine stride : ℕ) : List Record :=
  Finset.univ.toList.map (tie N edges ports v copies capFine stride)

/-- The sparse public description is independent of the number of copies and widths. -/
@[simp] theorem ties_length (copies capFine stride : ℕ) :
    (ties N edges ports v copies capFine stride).length = Fintype.card (Row N v) := by
  simp [ties]

/-- The public equality reader fixes each staged word to its copy slice of the
current input, counting loop wires only once. -/
theorem ties_valid (copies capFine stride : ℕ) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ ties N edges ports v copies capFine stride, r.Valid boxes bank) ↔
    ∀ r : Row N v, ∀ i : Fin copies, ∀ k : Fin (rowWidth N v r),
      bank (i.val*stride+capFine+oneStart N edges ports v r+k.val) =
        bank (copies*stride+wideStart N edges ports v copies r+i.val*rowWidth N v r+k.val) := by
  simp only [ties,List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,forall_true_left,
    tie,Record.Valid,equalValid,Port.atBit,Nat.mul_one]
  constructor
  · intro h r i k
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h r i.val i.isLt k.val k.isLt
  · intro h r i hi k hk
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h r ⟨i,hi⟩ ⟨k,hk⟩

/-- The exact repeated input lane from which the staged one-copy bit is read. -/
def repeatInput (copies : ℕ) (i : Fin copies) : InputLane N v → InputLane (wide N copies) v
  | .inl ⟨e,k⟩ => .inl ⟨e,finProdFinEquiv (i,k)⟩
  | .inr ⟨p,k⟩ => .inr ⟨p,finProdFinEquiv (i,k)⟩

/-- Every one-copy incidence lane, in the virtual-site ordering of the true
allocator, reads the slice for the same physical endpoint and copy. -/
theorem tie_reads (copies capFine stride : ℕ) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (h : ∀ r ∈ ties N edges ports v copies capFine stride, r.Valid boxes bank)
    (i : Fin copies) (k : InputLane N v) :
    bank (i.val*stride+capFine+(sourceOrder N edges ports v k).val) =
      bank (copies*stride+
        (sourceOrder (wide N copies) edges ports v (repeatInput N v copies i k)).val) := by
  have pair {a b : ℕ} (i : Fin a) (j : Fin b) : (finProdFinEquiv (i,j)).val = i.val*b+j.val := by
    change j.val+b*i.val = _
    ac_rfl
  have ht := (ties_valid N edges ports v copies capFine stride boxes bank).mp h
  rcases k with ⟨e,k⟩ | ⟨p,k⟩
  · simpa only [repeatInput,wireOrdinal,oneStart,wideStart,rowWidth,Sum.elim_inl,
      pair,Nat.add_assoc,Nat.mul_comm] using ht (.inl e) i k
  · simpa only [repeatInput,portOrdinal,oneStart,wideStart,rowWidth,Sum.elim_inr,
      pair,Nat.add_assoc,Nat.mul_comm] using ht (.inr p) i k

omit [Fintype A] in
/-- Specializing to the grouped physical deck gives exactly the bottom network's
actual copy layout. -/
theorem wide_grouped {P : Type} (G : Network D P (fun _ => 1))
    (owner : A → G.Site) (copies : ℕ) :
    wide (G.packExternal width owner) copies = G.groupedRepeat width owner copies := rfl

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomBankWitness.lean
section

/-! # Free original wire choices and forced auxiliary bits at the bottom

Each copy's free private assignment consists precisely of its original
within-cell wires. Once the public incidence words and compact use guesses
are supplied, every other bit of the work slab is determined. The explicit
bijection permits summing the private guesses in the physical order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open scoped Classical

/-- Public and private lengths of one bottom copy. -/
structure Slab where
  /-- Actual private fine wire bits. -/
  guessed : ℕ
  /-- Actual fine external bits (crossing edges and live argument bits). -/
  supplied : ℕ
  /-- Public capacity for both of these regions. -/
  capFine : ℕ
  /-- Full public cable and grouped-port incidence bits per copy. -/
  incoming : ℕ
  /-- Number of private weighted sources. -/
  used : ℕ
  /-- Fixed number of report staging lanes per copy. -/
  capReport : ℕ
  /-- The actual private topology fits the common fine-bit reservation. -/
  fineFits : guessed+supplied ≤ capFine
  /-- The immutable sidecar fits the common report reservation. -/
  reportFits : used ≤ capReport

/-- One-copy storage used before the report staging interval. -/
def Slab.orig (s : Slab) := s.capFine+s.incoming

/-- The physical stride for every copy of the original site's immutable private box. -/
def Slab.stride (s : Slab) := bottomStride s.orig s.capReport

/-- Old fine guesses, old supplied values, zero padding, public incidence, and
reported unary uses in the actual order of the padded private work slab. -/
def Slab.complete (s : Slab) (guess : Fin s.guessed → Bool) (supplied : Fin s.supplied → Bool)
    (input : Fin s.incoming → Bool) (use : Fin s.used → Bool) (k : Fin s.stride) : Bool :=
  if h : k.val < s.guessed then guess ⟨k,h⟩
  else if h : k.val < s.guessed+s.supplied then supplied ⟨k.val-s.guessed,by omega⟩
  else if h : k.val < s.capFine then false
  else if h : k.val < s.capFine+s.incoming then input ⟨k.val-s.capFine,by omega⟩
  else if h : k.val < s.capFine+s.incoming+s.used then use ⟨k.val-(s.capFine+s.incoming),by omega⟩
  else false

/-- Read an independent fine wire choice directly from its physical copy. -/
def Slab.extractGuess (s : Slab) (bank : Fin s.stride → Bool) (j : Fin s.guessed) : Bool :=
  bank ⟨j.val,by have := s.fineFits; have := j.isLt; simp only [stride,orig,bottomStride]; omega⟩

/-- The forced region begins exactly after the original fine wire guesses. -/
def Slab.Forced (s : Slab) (supplied : Fin s.supplied → Bool) (input : Fin s.incoming → Bool)
    (use : Fin s.used → Bool) (bank : Fin s.stride → Bool) : Prop :=
  ∀ k : Fin s.stride, s.guessed ≤ k.val →
    bank k = s.complete (fun _ => false) supplied input use k

/-- The added forced lanes cannot change any of the free original fine bits. -/
@[simp] theorem Slab.extract_complete (s : Slab) (g : Fin s.guessed → Bool) (u i r) :
    s.extractGuess (s.complete g u i r) = g := by
  funext k
  simp only [extractGuess,complete,k.isLt,dite_true]

/-- The genuine auxiliary assignments form one copy of the original fine guess space. -/
def Slab.guessEquiv (s : Slab) (u : Fin s.supplied → Bool) (i : Fin s.incoming → Bool)
    (r : Fin s.used → Bool) : (Fin s.guessed → Bool) ≃ {b : Fin s.stride → Bool // s.Forced u i r b} where
  toFun g := ⟨s.complete g u i r,fun k hk => by simp [complete,Nat.not_lt.mpr hk]⟩
  invFun b := s.extractGuess b.val
  left_inv g := s.extract_complete g u i r
  right_inv b := by
    apply Subtype.ext
    funext k
    by_cases h : k.val < s.guessed
    · simp only [complete,h,dite_true,extractGuess]
    · rw [b.property k (Nat.le_of_not_lt h)]
      simp [complete,h]

/-- The inputs appearing in the physical equalities, separately from all padding. -/
def Slab.Lanes (s : Slab) (u : Fin s.supplied → Bool) (i : Fin s.incoming → Bool)
    (r : Fin s.used → Bool) (bank : Fin s.stride → Bool) : Prop :=
  (∀ (k : Fin s.stride) (j : Fin s.supplied), k.val = s.guessed+j.val → bank k = u j) ∧
  (∀ k : Fin s.stride, s.guessed+s.supplied ≤ k.val → k.val < s.capFine → bank k = false) ∧
  (∀ (k : Fin s.stride) (j : Fin s.incoming), k.val = s.capFine+j.val → bank k = i j) ∧
  (∀ (k : Fin s.stride) (j : Fin s.used), k.val = s.orig+j.val → bank k = r j) ∧
  ∀ k : Fin s.stride, s.orig+s.used ≤ k.val → bank k = false

/-- Satisfaction of the actual five address ranges is equivalent to having the
unique extension of one's own free fine-wire guess. -/
theorem Slab.forced_iff_lanes (s : Slab) (u i r) (bank : Fin s.stride → Bool) :
    s.Forced u i r bank ↔ s.Lanes u i r bank := by
  have hfit := s.fineFits
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro k j hk
      have hj := j.isLt
      have hn : ¬ k.val < s.guessed := by omega
      have hy : k.val < s.guessed+s.supplied := by omega
      simp only [h k (by omega),complete,hn,dite_false,hy,dite_true]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k hl hr
      simp [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),Nat.not_lt.mpr hl,hr]
    · intro k j hk
      have hj := j.isLt
      simp only [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        dite_false,dite_eq_left (by omega : k.val < s.capFine+s.incoming)]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k j hk
      dsimp only [orig] at hk
      have hj := j.isLt
      simp only [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        Nat.not_lt.mpr (by omega : s.capFine+s.incoming ≤ k.val),dite_false,
        dite_eq_left (by omega : k.val < s.capFine+s.incoming+s.used)]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k hk
      dsimp only [orig] at hk
      simp [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        Nat.not_lt.mpr (by omega : s.capFine+s.incoming ≤ k.val),Nat.not_lt.mpr hk]
  · rintro ⟨hu,hz,hi,hr,ht⟩ k hk
    unfold complete
    split
    · omega
    split
    · exact hu _ _ (by dsimp only; omega)
    split
    · exact hz _ (by omega) (by assumption)
    split
    · exact hi _ _ (by dsimp only; omega)
    split
    · exact hr _ _ (by dsimp only [orig]; omega)
    · exact ht _ (by dsimp only [orig]; omega)

/-- One free fine guess per copy is equivalent to the physical work slab conditioned
on the exact supplied and reported values. -/
noncomputable def Slab.bundleGuessEquiv (s : Slab) (b : ℕ)
    (u : Fin b → Fin s.supplied → Bool) (i : Fin b → Fin s.incoming → Bool) (r : Fin b → Fin s.used → Bool) :
    (Fin b → Fin s.guessed → Bool) ≃
      {bank : Fin (b*s.stride) → Bool // ∀ c : Fin b, s.Lanes (u c) (i c) (r c)
        (fun j => bank (finProdFinEquiv (c,j)))} where
  toFun g := ⟨fun k => s.complete (g (finProdFinEquiv.symm k).1) (u (finProdFinEquiv.symm k).1)
    (i (finProdFinEquiv.symm k).1) (r (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2,by
    intro c
    simp only [Equiv.symm_apply_apply]
    exact (s.forced_iff_lanes ..).mp ((s.guessEquiv (u c) (i c) (r c)) (g c)).property⟩
  invFun bank c := s.extractGuess (fun j => bank.val (finProdFinEquiv (c,j)))
  left_inv g := by
    funext c
    simp only [Equiv.symm_apply_apply,extract_complete]
  right_inv bank := by
    apply Subtype.ext
    funext k
    obtain ⟨⟨c,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    simp only [Equiv.symm_apply_apply]
    let row : {z // s.Forced (u c) (i c) (r c) z} :=
      ⟨fun t => bank.val (finProdFinEquiv (c,t)), (s.forced_iff_lanes ..).mpr (bank.property c)⟩
    exact congrFun (congrArg Subtype.val ((s.guessEquiv (u c) (i c) (r c)).apply_symm_apply row)) j

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomBankLanes.lean
section

/-! # Physical reading criteria for the forced part of a padded private slab -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

/-- The actual equalities on a copy's five address intervals. All the bit
addresses are relative to the start of that copy. -/
def Slab.Checks (s : Slab) (read : ℕ → Bool) (u : Fin s.supplied → Bool)
    (x : Fin s.incoming → Bool) (use : Fin s.used → Bool) : Prop :=
  (∀ k : Fin s.supplied, read (s.guessed+k.val) = u k) ∧
  (∀ k < s.capFine-(s.guessed+s.supplied), read (s.guessed+s.supplied+k) = false) ∧
  (∀ k : Fin s.incoming, read (s.capFine+k.val) = x k) ∧
  (∀ k : Fin s.used, read (s.orig+k.val) = use k) ∧
  ∀ k < s.capReport-s.used, read (s.orig+s.used+k) = false

/-- Physical prefix, input and padding checks are equivalent to the typed lane
condition of the complete work-bank bijection, including empty ranges. -/
theorem Slab.checks_iff (s : Slab) (read : ℕ → Bool) (u x use) :
    s.Checks read u x use ↔ s.Lanes u x use (fun k => read k.val) := by
  have hf := s.fineFits
  have hr := s.reportFits
  have he : s.stride = s.orig+s.capReport := rfl
  have ho : s.orig = s.capFine+s.incoming := rfl
  constructor
  · rintro ⟨hu,hz,hx,hm,hp⟩
    refine ⟨fun k j hk => (congrArg read hk).trans (hu j),?_,fun k j hk => (congrArg read hk).trans (hx j),fun k j hk => (congrArg read hk).trans (hm j),?_⟩
    · intro k h1 h2
      have hz' := hz (k.val-(s.guessed+s.supplied)) (by omega)
      simpa only [Nat.add_sub_of_le h1] using hz'
    · intro k h1
      have hk := k.isLt
      have hp' := hp (k.val-(s.orig+s.used)) (by omega)
      simpa only [Nat.add_sub_of_le h1] using hp'
  · rintro ⟨hu,hz,hx,hm,hp⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro j
      exact hu ⟨s.guessed+j.val,by have := j.isLt; omega⟩ j rfl
    · intro k hk
      exact hz ⟨s.guessed+s.supplied+k,by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    · intro j
      exact hx ⟨s.capFine+j.val,by have := j.isLt; omega⟩ j rfl
    · intro j
      exact hm ⟨s.orig+j.val,by have := j.isLt; omega⟩ j rfl
    · intro k hk
      exact hp ⟨s.orig+s.used+k,by omega⟩ (by dsimp only; omega)

/-- The genuine initial wire guesses biject with work assignments passing all
physical address constraints. Each represented copy still has independent wires. -/
noncomputable def Slab.checkedGuessEquiv (s : Slab) (b : ℕ) (u : Fin b → Fin s.supplied → Bool)
    (x : Fin b → Fin s.incoming → Bool) (use : Fin b → Fin s.used → Bool) :
    (Fin b → Fin s.guessed → Bool) ≃
      {bank : Fin (b*s.stride) → Bool // ∀ c : Fin b, s.Checks
        (fun j => if h : j < s.stride then bank (finProdFinEquiv (c,⟨j,h⟩)) else false) (u c) (x c) (use c)} :=
  (s.bundleGuessEquiv b u x use).trans (Equiv.subtypeEquivRight (fun bank => by
    apply forall_congr'
    intro c
    rw [s.checks_iff]
    simp only [Fin.is_lt,dite_true,Fin.eta]))

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomGridSite.lean
section

/-! # The complete one-copy directory and public birth program of a bottom site

The original fine factors, relocation checks and both padding tests are private.
The site-local public layer consists of one repeat box and one interval tie per
incident public word. The weighted sidecar remains the filtered list of genuine
original factors even after all padding and relocation checks are inserted.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

/-- Private one-copy report padding also fixes the unused lanes before the final
absolute use-link descriptors are added to the cell. -/
def reportZeros (orig used cap : ℕ) : List Factor :=
  (List.range (cap-used)).map (fun k => GridPadding.zeroFactor (orig+used+k))

/-- Before and after assembly with the final report links, the private padding gives
one possible bit at every unused relative report address. -/
theorem reportZeros_pass (orig used cap off copy : ℕ) (bank : ℕ → Bool) :
    ((reportZeros orig used cap).all (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ k < cap-used, bank (off+(orig+used+k)) = false := by
  simp only [reportZeros,List.all_eq_true,List.forall_mem_map,List.mem_range,GridPadding.observe_zero]
  constructor
  · intro h k hk
    cases he : bank (off+(orig+used+k)) <;> simp_all
  · intro h k hk
    simp [h k hk]

/-- Every source in an arbitrary private box is listed at most once per factor. -/
theorem count_le_length (fs : List Factor) : count fs ≤ fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [count] <;> omega

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "wireChecks" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- Actual integer bounds, including the two public capacities, for the cell's
physical work slab in each copy. -/
noncomputable def slab (capFine capReport : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (hs : Fintype.card {u : N.Site // cell u = v} ≤ capReport) : Slab where
  guessed := guessedSize N cell v
  supplied := suppliedSize N cell v
  capFine := capFine
  incoming := incoming G v
  used := count fs
  capReport := capReport
  fineFits := hf
  reportFits := (count_le_length fs).trans (by simpa only [factors,List.length_map,siteList_length] using hs)

/-- One immutable private list for all copies of the box. -/
noncomputable def stored (capFine capReport : ℕ) : List Factor :=
  let orig := capFine+incoming G v
  stage orig fs ++ wireChecks capFine ++ reportZeros orig (count fs) capReport

private theorem stage_shift (off next : ℕ) (rows : List Factor) :
    ∀ f ∈ stage next rows, Factor.shift off f = f := by
  induction rows generalizing next with
  | nil => simp [stage]
  | cons r rows ih => cases r <;> exact List.forall_mem_cons.mpr ⟨rfl,ih _⟩

/-- All stored factors have only relative reads. Relocating the immutable
box to any final cell changes neither its bytes nor any source field. -/
theorem stored_shift (capFine capReport off : ℕ) :
    ∀ f ∈ stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      rules capFine capReport, Factor.shift off f = f := by
  simp only [stored,List.forall_mem_append]
  refine ⟨⟨stage_shift off _ fs,?_⟩,?_⟩
  · intro f hf
    have none := List.filterMap_eq_nil_iff.mp (wiring_tags N cell position pack width owner lane aligned
      edgeID portID channelID groupID v capFine) f hf
    cases f <;> simp_all [factorTag,Factor.shift]
  · intro f hf
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
    rfl

/-- The actual persistent bottom birth site, with one local work slab per copy.
The public layer has no information about the privately selected fine routes. -/
noncomputable def born (copies capFine capReport : ℕ) : Site :=
  let orig := capFine+incoming G v
  let stride := bottomStride orig capReport
  ⟨copies*stride, incoming (BottomRepeat.wide G copies) v,
    [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport],
    [[.box 0 0 copies stride] ++ BottomRepeat.ties G channelID groupID v copies capFine stride]⟩

/-- At birth the complete public description uses only the single box record and
one row for each true cable or grouped port. -/
theorem born_rows (copies capFine capReport : ℕ) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).rows.length = 1+Fintype.card (BottomRepeat.Row G v) := by
  simp only [born,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.singleton_append,List.length_cons,BottomRepeat.ties_length]
  exact Nat.add_comm _ _

/-- The private evaluator visits exactly the immutable stored list at each actual
copy stride, once, with no extra occurrence coming from its public word ties. -/
theorem born_occurrences (copies capFine capReport : ℕ) :
    let s := born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v rules copies capFine capReport
    let stride := bottomStride (capFine+incoming G v) capReport
    s.directory.occurrences = (List.range copies).flatMap (fun i =>
      (s.boxes[0]?.getD []).map fun f => (⟨f,i*stride,i⟩ : Occurrence)) := by
  intro s stride
  simp only [Directory.occurrences,Site.directory,s,Site.rows,born,List.reverse_singleton,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,Nat.zero_add]
  have discard {T : Type} (xs ys : List T) (h : ys = []) : xs ++ ys = xs := by simp [h]
  apply discard
  apply List.flatMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
  rfl

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomBoxInterpreter.lean
section

/-! # The complete local observation of a repeated bottom box

The original immutable factor list may consist of Boolean guards, selected
field positions or signed checks. All use the same one-copy wiring and repeat
layout. The cell reader tests every actual copy and each public incidence row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing CellSparse Inherited BottomReports
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- An original site with one arbitrary, already staged immutable private box and
one public tie per grouped incidence word. The native box record always has ID zero. -/
noncomputable def bornWith (copies capFine stride : ℕ) (box : List Factor) : Site :=
  ⟨copies*stride,incoming (wide N copies) v,[box],
    [[.box 0 0 copies stride] ++ ties N edges ports v copies capFine stride]⟩

/-- The ordered factor occurrences in the actual private evaluator. -/
theorem bornWith_occurrences (copies capFine stride : ℕ) (box : List Factor) :
    (bornWith N edges ports v copies capFine stride box).directory.occurrences =
      (List.range copies).flatMap (fun i => box.map (fun f => (⟨f,i*stride,i⟩ : Occurrence))) := by
  simp only [Directory.occurrences,Site.directory,bornWith,Site.rows,List.reverse_singleton,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,Nat.zero_add]
  have discard {T : Type} (xs ys : List T) (h : ys = []) : xs++ys = xs := by simp [h]
  apply discard
  apply List.flatMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
  rfl

/-- This site's public pass condition consists precisely of its incidence ties. -/
theorem bornWith_rows_valid (copies capFine stride : ℕ) (box : List Factor) (bank : ℕ → Bool) :
    let s := bornWith N edges ports v copies capFine stride box
    (∀ r ∈ s.rows, r.Valid s.boxes bank) ↔ ∀ r ∈ ties N edges ports v copies capFine stride,
      r.Valid [box] bank := by
  simp only [bornWith,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.singleton_append,List.forall_mem_cons,Record.Valid,List.length_cons,List.length_nil]
  simp

open private mapM_present from OAI.Computability.BorderVNP.PackedBankPacket

/-- The private program succeeds exactly when its physical public records and all
original factors at their actual copy offsets succeed. -/
theorem bornWith_accepts (copies capFine stride : ℕ) (box : List Factor) (bank : ℕ → Bool) :
    ((bornWith N edges ports v copies capFine stride box).observe bank).isSome = true ↔
      (∀ r ∈ ties N edges ports v copies capFine stride, r.Valid [box] bank) ∧
      ∀ i < copies, ∀ f ∈ box, (f.observe bank (i*stride) i).isSome = true := by
  let site := bornWith N edges ports v copies capFine stride box
  have pass := bornWith_rows_valid N edges ports v copies capFine stride box bank
  by_cases h : ∀ r ∈ site.rows, r.Valid site.boxes bank
  · rw [Site.observe,ite_eq_left h,Directory.observations,mapM_present,bornWith_occurrences,
      and_iff_right (pass.mp h)]
    simp only [List.mem_flatMap,List.mem_range,List.mem_map,forall_exists_index,and_imp]
    constructor
    · intro hh i hi f hf
      exact hh _ i hi f hf rfl
    · rintro hh _ i hi f hf rfl
      exact hh i hi f hf
  · rw [Site.observe,ite_eq_right h]
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff,not_and]
    intro ht
    exact (h (pass.mpr ht)).elim

/-- A factor's whole data dependence is on relative lanes below the copy stride. -/
def FactorWithin (n : ℕ) : Factor → Prop
  | .truth ws _ | .sign ws _ | .gadget ws _ => ∀ k ∈ ws, k < n
  | .unary _ _ => False

private theorem word_agrees (x y : ℕ → Bool) (off : ℕ) (ws : List ℕ)
    (h : ∀ k ∈ ws, x (off+k) = y (off+k)) :
    word x (ws.map (off+·)) = word y (ws.map (off+·)) := by
  induction ws with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨hk,hks⟩ := List.forall_mem_cons.mp h
    simp [word,hk,ih hks]

/-- Two banks agreeing on the copy produce exactly the same observation, including
gadget identity and sign. -/
theorem factor_agrees (n : ℕ) (f : Factor) (hf : FactorWithin n f) (x y : ℕ → Bool) (off copy : ℕ)
    (h : ∀ k < n, x (off+k) = y (off+k)) : f.observe x off copy = f.observe y off copy := by
  cases f with
  | truth ws _ | sign ws _ | gadget ws _ =>
    simp only [Factor.observe,word_agrees x y off ws (fun k hk => h k (hf k hk))]
  | unary => exact hf.elim

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomBoxLocality.lean
section

/-! # Locality of the original repeated grid boxes

The public records access the private copy slabs and the following cable words.
Inside each immutable box, the original tests, selected-bit reports, relocation
checks and padding tests read relative lanes within the very same copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

private theorem rowEnd (r : Row N v) :
    oneStart N edges ports v r + rowWidth N v r ≤ incoming N v := by
  cases r with
  | inl z => exact wireEnd_le N edges ports v z
  | inr z => exact portEnd_le N edges ports v z

private theorem wideEnd (copies : ℕ) (r : Row N v) :
    wideStart N edges ports v copies r + copies * rowWidth N v r ≤ incoming (wide N copies) v := by
  cases r with
  | inl z => exact wireEnd_le (wide N copies) edges ports v z
  | inr z => exact portEnd_le (wide N copies) edges ports v z

private theorem copyBit_lt {copies stride i k : ℕ} (hi : i < copies) (hk : k < stride) :
    i*stride+k < copies*stride := by
  have h := Nat.mul_le_mul_right stride hi
  rw [Nat.succ_mul] at h
  omega

private theorem mapM_same {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.mapM_cons,h a List.mem_cons_self,ih fun b hb => h b (.tail _ hb)]

/-- Both sides of every strided incidence equality, and the complete ordered
list of observations from the repeated box, depend only on this site's bank. -/
theorem bornWith_local (copies capFine stride : ℕ) (box : List Factor)
    (fits : capFine + incoming N v ≤ stride) (localReads : ∀ f ∈ box, FactorWithin stride f) :
    (bornWith N edges ports v copies capFine stride box).Local := by
  let s := bornWith N edges ports v copies capFine stride box
  intro x y h
  have same (k) (hk : k < copies*stride+incoming (wide N copies) v) := h k hk
  have tiesEq : (∀ r ∈ s.rows,r.Valid s.boxes x) ↔ ∀ r ∈ s.rows,r.Valid s.boxes y := by
    have pass (b : ℕ → Bool) := (bornWith_rows_valid N edges ports v copies capFine stride box b).trans
      (ties_valid N edges ports v copies capFine stride [box] b)
    apply (pass x).trans
    apply Iff.trans _ (pass y).symm
    apply forall_congr'; intro r
    apply forall_congr'; intro i
    apply forall_congr'; intro k
    have he := rowEnd N edges ports v r
    have ha := copyBit_lt i.isLt (show capFine+oneStart N edges ports v r+k.val < stride by omega)
    have hw := wideEnd N edges ports v copies r
    have hb := copyBit_lt i.isLt k.isLt
    rw [same (i.val*stride+capFine+oneStart N edges ports v r+k.val) (by omega),
      same (copies*stride+wideStart N edges ports v copies r+i.val*rowWidth N v r+k.val) (by omega)]
  have obsEq : s.directory.observations x = s.directory.observations y := by
    unfold Directory.observations
    apply mapM_same
    intro occ ho
    rw [bornWith_occurrences] at ho
    obtain ⟨i,hi,hocc⟩ := List.mem_flatMap.mp ho
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hocc
    apply factor_agrees stride f (localReads f hf)
    intro k hk
    exact same _ ((copyBit_lt (List.mem_range.mp hi) hk).trans_le (Nat.le_add_right _ _))
  change s.observe x = s.observe y
  rw [Site.observe,Site.observe]
  by_cases hx : ∀ r ∈ s.rows,r.Valid s.boxes x
  · rw [ite_eq_left hx,ite_eq_left (tiesEq.mp hx),obsEq]
  · rw [ite_eq_right hx,ite_eq_right (mt tiesEq.mpr hx)]

/-- Relative reads below a smaller stride remain inside any containing stride. -/
theorem FactorWithin.mono {n m : ℕ} {f : Factor} (h : FactorWithin n f) (le : n ≤ m) :
    FactorWithin m f := by
  cases f with
  | truth | sign | gadget => exact fun k hk => (h k hk).trans_le le
  | unary => exact h.elim

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
open scoped Classical

private theorem compare_within {n wire rel : ℕ} (hw : wire < n) (hr : rel < n) :
    FactorWithin n (compareUse wire rel) := by
  simp [FactorWithin,compareUse,hw,hr]

private theorem zero_within {n addr : ℕ} (h : addr < n) : FactorWithin n (GridPadding.zeroFactor addr) := by
  simp [FactorWithin,GridPadding.zeroFactor,h]

private theorem stage_within (n next : ℕ) (fs : List Factor) (room : next+count fs ≤ n)
    (fits : ∀ f ∈ fs, match f with | .unary wire _ => wire < n | _ => FactorWithin n f) :
    ∀ f ∈ stage next fs, FactorWithin n f := by
  induction fs generalizing next with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hhead,htail⟩ := List.forall_mem_cons.mp fits
    cases f with
    | unary wire tag =>
      simp only [count] at room
      exact List.forall_mem_cons.mpr ⟨compare_within hhead (by omega),ih _ (by omega) htail⟩
    | truth | sign | gadget =>
      exact List.forall_mem_cons.mpr ⟨hhead,ih _ room htail⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
variable (capFine capReport : ℕ)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "sz" => bottomStride (capFine+incoming G v) capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules capFine capReport

/-- The relocation and zero-padding checks alone use only the fine storage
and grouped inputs. A scalar bottom box can use this bound with no report slab. -/
theorem wiring_within (hf : GridBoxes.stride N cell v ≤ capFine) :
    ∀ f ∈ wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine,
      FactorWithin (capFine+incoming G v) f := by
  simp only [wiring,List.forall_mem_append]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro f h
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
    have hk := (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v k).isLt
    apply compare_within
    · exact (Nat.add_lt_add_left k.isLt _).trans_le (hf.trans (Nat.le_add_right _ _))
    · omega
  · intro f h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hlt := List.mem_range.mp hk
    apply zero_within
    omega
  · intro f h
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
    apply zero_within
    unfold channelAddress
    have hlt := (sourceOrder G channelID groupID v (.inl ⟨l.1,l.2⟩)).isLt
    omega

/-- Every actual immutable factor, including padding at privately unused
cable lanes, is relative and reads below the declared copy stride. -/
theorem stored_within (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count fs ≤ capReport) :
    ∀ f ∈ box, FactorWithin sz f := by
  simp only [stored,List.forall_mem_append]
  have hspan : GridBoxes.stride N cell v ≤ sz := hf.trans (by unfold bottomStride; omega)
  refine ⟨⟨stage_within _ _ _ (by unfold bottomStride; omega) ?_,?_⟩,?_⟩
  · intro f h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    cases hru : rules u with
    | truth t =>
      change ∀ k ∈ List.ofFn (fun i => (GridBoxes.lane N cell v edgeID portID u
        ((Fintype.equivFin _).symm i)).val), k < sz
      intro k hk
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
      exact Fin.isLt _ |>.trans_le hspan
    | unary k tag => exact (GridBoxes.lane N cell v edgeID portID u k).isLt.trans_le hspan
  · intro f h
    exact (wiring_within N cell position pack width owner lane aligned edgeID portID channelID groupID
      v capFine hf f h).mono (Nat.le_add_right _ _)
  · intro f h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hlt := List.mem_range.mp hk
    apply zero_within
    unfold bottomStride
    omega

/-- The full program at a real routed bottom cell is an intrinsic local site
for every copy multiplicity, including an empty bundle. -/
theorem born_local (copies : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count fs ≤ capReport) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).Local :=
  bornWith_local G channelID groupID v copies capFine sz box (Nat.le_add_right _ _) <|
    stored_within N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v rules capFine capReport hf hr

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTableBoundGrid.lean
section

/-! # Uniform table bounds for the actual initial routed grid site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse

/-- Bound every stored factor in every actual one-copy site table. -/
def Site.TableBound (s : Site) (M : ℕ) : Prop := ∀ fs ∈ s.boxes, ∀ f ∈ fs, f.TableBound M

/-- Larger table bounds cover the same factor, without changing any of its rows or keys. -/
theorem factor_mono {f : Factor} {M T : ℕ} (h : f.TableBound M) (le : M ≤ T) : f.TableBound T := by
  cases f <;> simp only [Factor.TableBound] at * <;> first | trivial | exact ⟨h.1.trans le,h.2.trans le⟩

/-- Staging a site's old inputs adds only equality records and retains its one-copy tables. -/
theorem Site.TableBound.retain {s : Site} {M : ℕ} (h : s.TableBound M) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).TableBound M := h

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

private theorem compare_bound (a b : ℕ) : (compareUse a b).TableBound 8 := by simp [compareUse,Factor.TableBound]
private theorem zero_bound (a : ℕ) : (GridPadding.zeroFactor a).TableBound 8 := by simp [GridPadding.zeroFactor,Factor.TableBound]

private theorem stage_bound (rows : List Factor) (n : ℕ) (h : ∀ f ∈ rows, f.TableBound 8) :
    ∀ f ∈ stage n rows, f.TableBound 8 := by
  induction rows generalizing n with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hf,ht⟩ := List.forall_mem_cons.mp h
    cases f <;> simp only [stage,List.forall_mem_cons]
    all_goals exact ⟨by first | exact hf | apply compare_bound,ih _ ht⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

/-- Every factor in the actual repeated bottom-site box has at most eight rows and
key entries. This includes the source gates, both staged inputs of each weighted
unary, every padded incidence word and every unused report word. -/
theorem born_tableBound (copies capFine capReport : ℕ) (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).TableBound 8 := by
  change ∀ fs ∈ [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport], ∀ f ∈ fs, Factor.TableBound f 8
  rw [List.forall_mem_singleton]
  simp only [stored,wiring,List.forall_mem_append]
  refine ⟨⟨stage_bound _ _ ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases rule : rules u with
    | truth table =>
      simp only [ruleFactor,Factor.TableBound,boolRows,List.length_ofFn]
      exact ⟨(degree u.val).trans (by decide),Nat.pow_le_pow_right (by decide) (degree u.val)⟩
    | unary => trivial
  · intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    exact compare_bound _ _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _
  · intro f hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact zero_bound _

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomBoxCharges.lean
section

/-! # The size of the complete original private grid box

Each fine site contributes one original factor. Relocation, zero padding and
report staging occupy linear space in the reserved copy slab. The one-copy
private packet is serialized only once. The visit count multiplies by the
number of actual copies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)
variable (copies capFine stride : ℕ) (box : List Factor)
local notation "s" => bornWith N edges ports v copies capFine stride box

/-- Only the public box reference creates a factor-sweep block. -/
theorem bornWith_blocks : (s).directory.blocks = [⟨0,copies,stride,box⟩] := by
  simp only [Site.directory,Site.rows,bornWith,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.singleton_append,Directory.blocks,List.filterMap_cons,List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero,Option.getD_some]
  congr 1
  apply List.filterMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
  rfl

/-- Every copy causes one visit to each factor, including all padding tests. -/
theorem bornWith_visits : (s).directory.visitCount = copies*box.length := by
  simp [Directory.visitCount,bornWith_blocks]

/-- One one-copy factor table and its header are stored for the whole bundle. -/
theorem bornWith_storedMass : Packet.storedMass (s).directory = 1+(box.map Factor.staticMass).sum := by
  simp [Packet.storedMass,Site.directory,bornWith]

/-- Exact sweep syntax mass of the sole repeat block. -/
theorem bornWith_boxMass : (s).directory.boxMass =
    5+box.length+(box.map (fun f => 10000*f.staticMass)).sum := by
  simp [Directory.boxMass,bornWith_blocks,sweepMass]
  omega

/-- The box reference and each real cable or port equality consume constant public syntax. -/
theorem bornWith_recordMass : (s).directory.recordMass = 1+1025*(1+Fintype.card (Row N v)) := by
  have hr : (ties N edges ports v copies capFine stride).map Record.guardMassBound =
      List.replicate (Fintype.card (Row N v)) 1024 := by
    simp [ties,List.map_map,Function.comp_def,tie,Record.guardMassBound]
  simp [Directory.recordMass,Site.directory,Site.rows,bornWith,Record.guardMassBound,hr,Nat.mul_add,Nat.mul_comm]
  omega

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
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
variable (capFine capReport : ℕ)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "sz" => bottomStride (capFine+incoming G v) capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules capFine capReport
local notation "sites" => Fintype.card {u : N.Site // cell u = v}
local notation "s" => born N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules

include channelID groupID in
omit [Fintype P] in
private theorem channelVolume :
    Fintype.card {q : Q // src q = v ∨ dst q = v} * H ≤ incoming G v := by
  let tag (l : GridPadding.LocalLane (N := N.cellNetwork cell position) (src := src) (dst := dst) (H := H) v) :
      InputLane G v := .inl ⟨l.1,l.2⟩
  have hinj : Function.Injective tag := by
    rintro ⟨q,i⟩ ⟨r,k⟩ e
    dsimp only [tag] at e
    cases Sum.inl.inj e
    rfl
  have h := Fintype.card_le_of_injective _ ((sourceOrder G channelID groupID v).injective.comp hinj)
  simpa only [GridPadding.LocalLane,Fintype.card_prod,Fintype.card_fin] using h

/-- Every fine site, including a selected source, occupies one factor. The
additional private rows fit within the copy capacity and its incident words. -/
theorem stored_length_le (hf : GridBoxes.stride N cell v ≤ capFine) :
    (box).length ≤ sites+sz := by
  have hp := (GridPadding.factors_length_le pack v
    (channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine)).trans
    (channelVolume N cell position width owner channelID groupID v)
  simp only [stored,wiring,List.length_append,stage_length,factors,List.length_map,siteList_length,
    fineTies,List.length_ofFn,fineZeros,List.length_range,reportZeros,bottomStride]
  change guessedSize N cell v + suppliedSize N cell v ≤ capFine at hf
  unfold GridBoxes.stride
  omega

private theorem stage_truth (next : ℕ) (rows : List Factor)
    (h : ∀ f ∈ rows, (∃ ws rs, f = .truth ws rs) ∨ ∃ i t, f = .unary i t) :
    ∀ f ∈ stage next rows, ∃ ws rs, f = .truth ws rs := by
  induction rows generalizing next with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hf,hs⟩ := List.forall_mem_cons.mp h
    rcases hf with ⟨ws,rs,rfl⟩ | ⟨i,t,rfl⟩
    · exact List.forall_mem_cons.mpr ⟨⟨ws,rs,rfl⟩,ih _ hs⟩
    · exact List.forall_mem_cons.mpr ⟨⟨_,_,rfl⟩,ih _ hs⟩

/-- Even the originally weighted source is represented here by a relative
Boolean comparison against its separately reported use bit. -/
theorem stored_truth : ∀ f ∈ box, ∃ ws rs, f = .truth ws rs := by
  simp only [stored,wiring,List.forall_mem_append]
  refine ⟨⟨stage_truth _ _ ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases h : rules u
    · exact Or.inl ⟨_,_,rfl⟩
    · exact Or.inr ⟨_,_,rfl⟩
  · intro f hf; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hf; exact ⟨_,_,rfl⟩
  all_goals intro f hf; obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf; exact ⟨_,_,rfl⟩

private theorem bound_sum {α : Type} (xs : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ B*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x List.mem_cons_self
    have ht := ih fun a ha => h a (.tail _ ha)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

/-- Actual one-copy storage mass, expanded visit count, and private sweep mass,
charged to the same trivalent fine sites and their true work stride. -/
theorem born_charges (copies : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3) :
    let site := s copies capFine capReport
    Packet.storedMass site.directory ≤ 1+81*(sites+sz) ∧
      site.directory.boxMass ≤ 5+810001*(sites+sz) ∧ site.directory.visitCount ≤ copies*(sites+sz) := by
  have htable := born_tableBound N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules copies capFine capReport degree
  have hl := stored_length_le N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules capFine capReport hf
  have hmass (f) (h : f ∈ box) : f.staticMass ≤ 81 := by
    have ht := htable box List.mem_cons_self f h
    obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID
      portID channelID groupID v rules capFine capReport f h
    exact Nat.mul_le_mul (Nat.succ_le_succ ht.1) (Nat.succ_le_succ ht.2)
  have h1 := bound_sum box Factor.staticMass 81 hmass
  have h2 := bound_sum box (fun f => 10000*f.staticMass) 810000
    (fun f h => Nat.mul_le_mul_left 10000 (hmass f h))
  dsimp only
  change Packet.storedMass (bornWith G channelID groupID v copies capFine sz box).directory ≤ _ ∧ _
  rw [bornWith_storedMass]
  refine ⟨by omega,?_,?_⟩
  · change (bornWith G channelID groupID v copies capFine sz box).directory.boxMass ≤ _
    rw [bornWith_boxMass]
    omega
  · exact (bornWith_visits G channelID groupID v copies capFine sz box).le.trans (Nat.mul_le_mul_left _ hl)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomBoxBits.lean
section

/-! # The transmitted private bit string of an original grid site

The box body uses the actual scalar encoding consumed by the packet decoder.
All truth tables have bounded arity. All lane numbers are relative to one
copy, so neither the body nor the stored sidecar repeats with the bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
open scoped Classical
open private scalar_records_le from OAI.Computability.BorderVNP.CellPacketPhysical
open private small_list factor_fields from OAI.Computability.BorderVNP.CellDirectoryLiteralLoops

/-- Public bit reservation for one box whose factor count and relative stride
are both at most the indicated capacity. -/
def bodyBudget (capacity : ℕ) : ℕ := (1+19*capacity)*(2*(max 8 capacity).size+2)

private theorem truth_words {ws : List ℕ} {rs : List Bool} (h : (Factor.truth ws rs).TableBound 8) :
    (Packet.factor (.truth ws rs)).length ≤ 19 := by
  obtain ⟨hw,hr⟩ := h
  simp [Packet.factor,Packet.vector]
  omega

private theorem body_words (fs : List Factor) (h : ∀ f ∈ fs,(Packet.factor f).length ≤ 19) :
    (Packet.fieldList Packet.factor fs).length ≤ 1+19*fs.length := by
  have hh : (fs.flatMap Packet.factor).length ≤ 19*fs.length := by
    induction fs with
    | nil => simp
    | cons f fs ih =>
      have hf := h f List.mem_cons_self
      have ht := ih fun a ha => h a (.tail _ ha)
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  simp only [Packet.fieldList,List.length_cons]
  omega

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
variable (capFine capReport : ℕ)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "rows₀" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "sz" => bottomStride (capFine+incoming G v) capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules capFine capReport
local notation "sites" => Fintype.card {u : N.Site // cell u = v}


/-- Bound every actual key, table length, and scalar of the immutable one-copy
directory. The formerly weighted source tag is serialized in the sidecar. -/
theorem stored_factorFields (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count rows₀ ≤ capReport)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    : ∀ f ∈ box, Packet.FactorFields f (max 8 sz) := by
  have within := stored_within N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules capFine capReport hf hr
  have tables := born_tableBound N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules 0 capFine capReport degree
  intro f hm
  obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID
    portID channelID groupID v rules capFine capReport f hm
  have ht : (Factor.truth ws rs).TableBound 8 := tables box List.mem_cons_self _ hm
  have reads : ∀ k ∈ ws, k < sz := within (.truth ws rs) hm
  refine ⟨⟨⟨ht.1.trans (le_max_left ..),ht.2.trans (le_max_left ..)⟩,?_⟩,trivial⟩
  exact fun k hk => (reads k hk).le.trans (le_max_right ..)

/-- The true framed private body fits any public reservation derived from the
fine-site capacity plus the private per-copy stride. -/
theorem stored_body_bits (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count rows₀ ≤ capReport)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    (capacity : ℕ) (room : sites+sz ≤ capacity) :
    (Packet.Source.boxBody box).length ≤ bodyBudget capacity := by
  have hlen := (stored_length_le N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules capFine capReport hf).trans room
  have htbl := born_tableBound N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules 0 capFine capReport degree
  have hw := body_words box (fun f h => by
    obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID
      portID channelID groupID v rules capFine capReport f h
    exact truth_words (htbl box List.mem_cons_self _ h))
  have hfactors := stored_factorFields N cell position pack width owner lane aligned siteID edgeID
    portID channelID groupID v rules capFine capReport hf hr degree
  have fields := small_list (U := max 8 capacity) Packet.factor box (hlen.trans (le_max_right ..))
    (fun f hm i hi => by
      have hh := factor_fields f (hfactors f hm) i hi
      have hsz : sz ≤ capacity := (Nat.le_add_left _ _).trans room
      omega)
  apply (scalar_records_le (Packet.fieldList Packet.factor box) (L := (max 8 capacity).size)
    (fun i hi => Nat.size_le_size (by have h := fields i hi; omega))).trans
  exact Nat.mul_le_mul_right _ (hw.trans (by omega))

/-- The actual site string with one fixed-width three-field sidecar entry per
weighted original factor has the promised width, independently of copy count. -/
theorem stored_description_bits (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count rows₀ ≤ capReport)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    (header capacity : ℕ) (room : sites+sz ≤ capacity) :
    header+(Packet.Source.boxBody box).length+
      (TallySidecar.bits header (positions (capFine+incoming G v) rows₀)).length ≤
      header+bodyBudget capacity+header*(1+3*capReport) :=
  TallySidecar.description_cap header (bodyBudget capacity) capReport _ _
    (stored_body_bits N cell position pack width owner lane aligned siteID edgeID portID channelID
      groupID v rules capFine capReport hf hr degree capacity room)
    (by simpa only [positions_length] using hr)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomSiteForced.lean
section

/-! # A passing original site has exactly its extracted fine wire assignment

The actual private truth tables supply the fine-to-public equalities and fine
padding tests. Public ties identify the copy-major staged inputs with the
true grouped cable and port slices. The supplemental rows identify the report
lanes with the compact external guesses. This derives the full work-slab
condition from the checked record interpreter.
-/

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

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "rows₀" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "s₀" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules
local notation "birth" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- Canonical single-copy public input read from the actual repeated cable or grouped
port in the current site's physical incidence suffix. -/
noncomputable def copyInput (copies stride : ℕ) (bank : ℕ → Bool) (i : Fin copies) (k : Fin (incoming G v)) : Bool :=
  bank (copies*stride+(sourceOrder (BottomRepeat.wide G copies) channelID groupID v
    (BottomRepeat.repeatInput G v copies i ((sourceOrder G channelID groupID v).symm k))).val)

local notation "slice₀" => copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v

/-- A real accepted original-box call satisfies every lane equation required by the
bijection from original fine wire guesses. The full private work-vector prefix and
current public suffix share the same site-local bank in this statement. -/
theorem accepted_checks (copies capFine capReport cursor : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (bank : ℕ → Bool) (boxes : List (List Factor)) (i : Fin copies) :
    let s := s₀ capFine capReport hf hc
    let input := slice₀ copies s.stride bank i
    ((birth copies capFine capReport).observe bank).isSome = true →
    (∀ r ∈ reportRows 0 s.orig capReport copies cursor fs, r.Valid boxes bank) →
    s.Checks (fun k => bank (i.val*s.stride+k)) (fun k => input (fineIndex k)) input
      (fun k => bank (cursor+k.val*copies+i.val)) := by
  intro s input pass supplemental
  let raw := rows₀ capFine capReport
  have h := (BottomRepeat.bornWith_accepts G channelID groupID v copies capFine s.stride raw bank).mp pass
  have rowOK := h.2 i.val i.isLt
  have hs : s.stride = bottomStride s.orig capReport := rfl
  have sc : s.capFine = capFine := rfl
  have su : s.used = count fs := rfl
  have inputRead (j : Fin (incoming G v)) : bank (i.val*s.stride+capFine+j.val) = input j := by
    have hj := BottomRepeat.tie_reads G channelID groupID v copies capFine s.stride [raw] bank h.1 i
      ((sourceOrder G channelID groupID v).symm j)
    rw [(sourceOrder G channelID groupID v).apply_symm_apply] at hj
    exact hj
  have tiesOK : (fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).all
      (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true := by
    apply List.all_eq_true.mpr
    intro f hm
    apply rowOK
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hm)))
  have zerosOK : (fineZeros (GridBoxes.stride N cell v) capFine).all
      (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true := by
    apply List.all_eq_true.mpr
    intro f hm
    apply rowOK
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hm)))
  have hu := (fineTies_pass N cell position pack width owner lane aligned edgeID portID channelID groupID v
    capFine (i.val*s.stride) i.val bank).mp tiesOK
  have hz := (fineZeros_pass (GridBoxes.stride N cell v) capFine (i.val*s.stride) i.val bank).mp zerosOK
  have reports := (reportRows_valid bank boxes 0 s.orig capReport copies cursor fs s.reportFits).mp supplemental i.val i.isLt
  refine ⟨fun j => (hu j).trans (by simpa only [Nat.add_assoc] using inputRead (fineIndex j)),
    hz,fun j => by simpa only [sc,Nat.add_assoc] using inputRead j,?_,?_⟩
  · intro j
    have hj : j.val < count fs := j.isLt
    have hh := reports j.val (lt_of_lt_of_le hj s.reportFits)
    simpa only [hs,stageValue,ite_eq_left hj,Nat.zero_add,Nat.add_assoc] using hh
  · intro k hk
    have hc' : count fs ≤ capReport := s.reportFits
    have hk' : count fs+k < capReport := by change k < capReport-count fs at hk; omega
    have hh := reports (count fs+k) hk'
    simpa only [hs,su,stageValue,Nat.not_lt.mpr (Nat.le_add_right (count fs) k),ite_false,
      Nat.zero_add,Nat.add_assoc] using hh

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomScalarWiring.lean
section

/-! # Canonical work assignments for original sites with field-valued factors

For scalar source boxes no weighted report region is needed. The same private
fine-to-public ties and padding factors still describe exactly the original
hidden wires and the true public grid padding predicate.
-/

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
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "ord" => sourceOrder G channelID groupID v
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "ft" => fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slice₀" => copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v

/-- Public original-box capacity in the scalar specialization. -/
noncomputable def scalarSlab (capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) : Slab :=
  ⟨guessedSize N cell v,suppliedSize N cell v,capFine,incoming G v,0,0,fit,le_rfl⟩

local notation "s₀" => scalarSlab (src := src) (dst := dst) (H := H) N cell position width owner v

private theorem pairValue {m n : ℕ} (i : Fin m) (k : Fin n) :
    (finProdFinEquiv (i,k)).val = i.val*n+k.val := by change k.val+n*i.val = _; ac_rfl

omit [Fintype P] in
/-- The public repeated interval records pass exactly when the staged full-grid
incidence array equals every copy slice of the current grouped input. -/
theorem public_ties_iff (copies capFine stride : ℕ) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine stride, r.Valid boxes bank) ↔
      ∀ i : Fin copies, ∀ j : Fin (incoming G v),
        bank (i.val*stride+capFine+j.val) = slice₀ copies stride bank i j := by
  constructor
  · intro hh i j
    have h := BottomRepeat.tie_reads G channelID groupID v copies capFine stride boxes bank hh i ((ord).symm j)
    rw [(ord).apply_symm_apply] at h
    exact h
  · intro h
    apply (BottomRepeat.ties_valid G channelID groupID v copies capFine stride boxes bank).mpr
    intro row i k
    rcases row with e | p
    · change Fin ((G).width e.val) at k
      have hh := h i (ord (.inl ⟨e,k⟩))
      simp only [copyInput,Equiv.symm_apply_apply,BottomRepeat.repeatInput,wireOrdinal G channelID groupID v e k,
        wireOrdinal (BottomRepeat.wide G copies) channelID groupID v e (finProdFinEquiv (i,k)),pairValue i k] at hh
      simpa only [BottomRepeat.oneStart,BottomRepeat.wideStart,BottomRepeat.rowWidth,Sum.elim_inl,Nat.add_assoc]
        using hh
    · change Fin (width p.val) at k
      have hh := h i (ord (.inr ⟨p,k⟩))
      simp only [copyInput,Equiv.symm_apply_apply,BottomRepeat.repeatInput,portOrdinal G channelID groupID v p k,
        portOrdinal (BottomRepeat.wide G copies) channelID groupID v p (finProdFinEquiv (i,k)),pairValue i k] at hh
      simpa only [BottomRepeat.oneStart,BottomRepeat.wideStart,BottomRepeat.rowWidth,Sum.elim_inr,Nat.add_assoc]
        using hh

/-- The exact public cable padding condition on a compact one-copy grouped input. -/
def publicPad (input : Fin (incoming G v) → Bool) : Prop :=
  ∀ q : {q : Q // src q = v ∨ dst q = v}, pack.ZeroPad q.val (fun k => input (ord (.inl ⟨q,k⟩)))

/-- The complete physical wiring and padding checks, with no report lanes, are
exactly the canonical hidden-wire extension and the channel padding test. -/
theorem nonreport_wiring_iff (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (bank : ℕ → Bool) (boxes : List (List Factor)) :
    let s := s₀ capFine fit
    let input := slice₀ copies s.stride bank
    ( (∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine s.stride, r.Valid boxes bank) ∧
      ∀ i : Fin copies, ∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
    ( (∀ i : Fin copies, s.Checks (fun j => bank (i.val*s.stride+j)) (fun k => input i (fineIndex k))
          (input i) Fin.elim0) ∧
      ∀ i : Fin copies, publicPad N cell position pack width owner channelID groupID v (input i)) := by
  intro s input
  let qAddr := channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine
  let Pad := GridPadding.factors pack v qAddr
  let Zero := fineZeros (GridBoxes.stride N cell v) capFine
  have pub := public_ties_iff (H := H) (src := src) (dst := dst) N cell position width owner channelID groupID
    v copies capFine s.stride boxes bank
  have sub (i : Fin copies) :
      (∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
        ((ft capFine).all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true ∧
         Zero.all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true) ∧
         Pad.all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true := by
    simp only [wiring,List.forall_mem_append,List.all_eq_true,Zero,Pad,qAddr]
  have pd (i : Fin copies)
      (hpub : ∀ j : Fin (incoming G v), bank (i.val*s.stride+capFine+j.val) = input i j) :
      (Pad.all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome)) = true ↔
        publicPad N cell position pack width owner channelID groupID v (input i) :=
    GridPadding.factors_pass pack v qAddr (fun q k => input i (ord (.inl ⟨q,k⟩))) bank (i.val*s.stride)
      i.val (fun l => by simpa only [qAddr,channelAddress,Nat.add_assoc] using hpub (ord (.inl ⟨l.1,l.2⟩)))
  rw [pub]
  constructor
  · rintro ⟨hp,hw⟩
    refine ⟨?_,fun i => (pd i (hp i)).mp ((sub i).mp (hw i)).2⟩
    intro i
    obtain ⟨⟨hu,hz⟩,_⟩ := (sub i).mp (hw i)
    have ft' := (fineTies_pass N cell position pack width owner lane aligned edgeID portID channelID groupID
      v capFine (i.val*s.stride) i.val bank).mp hu
    have hz' := (fineZeros_pass _ capFine (i.val*s.stride) i.val bank).mp hz
    refine ⟨fun k => (ft' k).trans (by simpa only [Nat.add_assoc] using hp i (fineIndex k)),hz',?_,
      fun j => Fin.elim0 j,fun k hk => (Nat.not_lt_zero k hk).elim⟩
    intro j
    change bank (i.val*s.stride+(capFine+j.val)) = input i j
    simpa only [Nat.add_assoc] using hp i j
  · rintro ⟨hc,hpad⟩
    have hp (i : Fin copies) (j : Fin (incoming G v)) : bank (i.val*s.stride+capFine+j.val) = input i j := by
      have hh := (hc i).2.2.1 j
      change bank (i.val*s.stride+(capFine+j.val)) = input i j at hh
      simpa only [Nat.add_assoc] using hh
    refine ⟨hp,?_⟩
    intro i
    apply (sub i).mpr
    refine ⟨⟨?_,(fineZeros_pass _ capFine (i.val*s.stride) i.val bank).mpr (hc i).2.1⟩,
      (pd i (hp i)).mpr (hpad i)⟩
    apply (fineTies_pass N cell position pack width owner lane aligned edgeID portID channelID groupID
      v capFine (i.val*s.stride) i.val bank).mpr
    intro j
    exact ((hc i).1 j).trans (by simpa only [Nat.add_assoc] using (hp i (fineIndex j)).symm)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end
