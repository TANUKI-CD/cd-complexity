-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.BranchChartIndependent
import OAI.Computability.BorderVNP.CubeMeanPacked
import OAI.Computability.BorderVNP.CrossingCellBox
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
import OAI.Computability.BorderVNP.PackedGridRoutedUse
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.DiagonalCommonBranch
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout

-- OAI/Computability/BorderVNP/DiagonalPhysicalAssignments.lean
section

/-!
# Actual fully assigned terms of the packed substituted row

A passing path fixes the public pack history, one private assignment per
bottom copy, and the surviving cell, singleton and cube bits. The final
subtype only checks zero-one factors and padding. A chosen scalar table
position with field value zero is retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial BorderVNP.Cube BorderVNP.Cube.Physical
open scoped BigOperators Classical

set_option synthInstance.maxSize 900

variable {D n d b h K s exp : ℕ} {Team Param Gadget E : Type}
    [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]
    {P : Type} {bits : P → ℕ}

/-- Public layout for the cube packets of one attained history. -/
structure PacketPlacement (Team : Type) (n d b h K : ℕ) (N : Network D P bits) where
  /-- Cell names on the final site cover. -/
  Cell : Type
  [finiteCell : Fintype Cell]
  [decCell : DecidableEq Cell]
  /-- Assignment of every true host vertex to its cell. -/
  cell : N.Site → Cell
  /-- Number of padded cube blocks per label pair. -/
  blocks : ℕ
  /-- The occupied crossing-bit positions. -/
  slot : LiveBit N cell ↪ Slot n d blocks (h*b)
  /-- Actual cell labels from the chosen public scan. -/
  label : Cell → Label (n+1) d
  /-- Team assigned to each symbol after the declared selector and crossing
  lengths fix the group weights. -/
  team : (Packet n d blocks → Selector n K h) → Fin d → Team

attribute [instance] PacketPlacement.finiteCell PacketPlacement.decCell

namespace PacketPlacement

/-- Select the true packed intervals using the deterministic conditional
mean label algorithm executed by the native public scan. -/
noncomputable def ofMean {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
    (N : Network D P bits) (cell : N.Site → Cell)
    (recv : A → Cell) (dataWidth : A → ℕ) {m : ℕ} (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hn : cs.Nodup) (hc : cs.toFinset = Finset.univ)
    (hd : 0 < d) (hb : 0 < h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (team : (Packet n d (blocksFor W (h*b) (d^(n+1))) → Selector n K h) → Fin d → Team) :
    PacketPlacement Team n d b h K N :=
  ⟨Cell,cell,blocksFor W (h*b) (d^(n+1)),
    meanPackedEmbedding N cell recv dataWidth ord cs hn hc n d hd hb budget,
    meanPackedLabel N cell recv dataWidth cs n d hd,team⟩

variable {N : Network D P bits} (packet : PacketPlacement Team n d b h K N)
    (t : Tracked Team Param Gadget exp N) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget)

/-- A complete assignment with its actual zero-one and padding checks. -/
abbrev Passing := {a : Physical.Path N packet.cell n d packet.blocks b h K s //
  pathTag N packet.cell packet.slot t.tags x (fun _ => pos) a ≠ 0}

/-- Enumerate the exact subset of assigned bits that pass the local tests. -/
@[instance_reducible] noncomputable def passingFintype : Fintype (packet.Passing t x pos) := by
  unfold Passing
  infer_instance

/-- Exactly the exponents and selected table multiplicities read on this path. -/
noncomputable def tally (a : packet.Passing t x pos) : Tally Team Param Gadget exp :=
  pathTally packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team a.val.2.2.2.1) a.val

/-- Conditional on the public history and private bottom choices, the final
network value is the sum of the monomials read on its passing cube paths. -/
theorem value_eq_passing (values : Gadget → E) (valid : ValidTables (values ∘ pos)) :
    (t.valued values).tensor x =
      ∑ a : packet.Passing t x pos, monomial (packet.tally t x pos a).exponents
        ((packet.tally t x pos a).coefficient values) := by
  let tag := pathTag N packet.cell packet.slot t.tags x (fun _ => pos)
  refine (value_eq_physical_paths N packet.cell packet.slot t.tags x (fun _ => pos) values
    (fun _ => valid)).trans ?_
  trans ∑ a ∈ Finset.univ.filter (fun a => tag a ≠ 0), interpret values (tag a)
  · apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro a _ ha
    have hz : tag a = 0 := by
      by_contra hn
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    change interpret values (tag a) = 0
    rw [hz, map_zero]
  rw [Finset.sum_subtype (p := fun a => tag a ≠ 0) (Finset.univ.filter (fun a => tag a ≠ 0))
    (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  exact Finset.sum_congr rfl fun a _ => interpret_path_tally packet.slot t.tags x (fun _ => pos)
    t.words packet.label (packet.team a.val.2.2.2.1) values a.val a.property

end PacketPlacement

namespace Assigned

variable {History Hidden Pin : Type} [Fintype History] [Fintype Hidden]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team Param Gadget exp (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)

/-- The index of one monomial occurrence in a complete substituted row.
Distinct paths remain distinct even when their gadget values coincide. -/
abbrev Path (i : Pin) := Σ q : History, Σ z : Hidden, (packet q).Passing (tags q z) (pin i q) pos

noncomputable instance pathFintype (i : Pin) : Fintype (Path N packet tags pin pos i) := by
  letI (q : History) (z : Hidden) : Fintype ((packet q).Passing (tags q z) (pin i q) pos) :=
    (packet q).passingFintype (tags q z) (pin i q) pos
  unfold Path
  infer_instance

/-- Read this actual row's term, still on the original parameter names. -/
noncomputable def term (i : Pin) (a : Path N packet tags pin pos i) : Tally Team Param Gadget exp :=
  (packet a.1).tally (tags a.1 a.2.1) (pin i a.1) pos a.2.2

/-- Actual terminal layouts, hidden choices and all passing bits form the
single finite path sum needed by the coefficient reader. -/
theorem sum_terms (values : Gadget → E) (valid : ValidTables (values ∘ pos)) (i : Pin) :
    (∑ q, ∑ z, ((tags q z).valued values).tensor (pin i q)) =
      ∑ a : Path N packet tags pin pos i, monomial (term N packet tags pin pos i a).exponents
        ((term N packet tags pin pos i a).coefficient values) := by
  let (q : History) (z : Hidden) : Fintype ((packet q).Passing (tags q z) (pin i q) pos) :=
    (packet q).passingFintype (tags q z) (pin i q) pos
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun z _ => (packet q).value_eq_passing (tags q z) (pin i q) pos values valid

end Assigned
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAssignedRows.lean
section

/-! # Numbered rows read from the fully assigned compression terms -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Assigned

open Crossing MvPolynomial ParseTable BorderVNP.Cube
open scoped Classical BigOperators

variable {D n d b h K s exp k size : ℕ}
    {Team Team' Gadget E History Hidden Pin PhysicalPin Wire Proc : Type}
    [Fintype Team] [Fintype Team'] [Fintype Gadget] [Field E]
    [Fintype History] [Fintype Hidden] [Fintype Wire] [Fintype Proc]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team (PairedParameters k size) Gadget exp (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (teams : Team ≃ Team')

/-- The exponent and scalar multiplicity arrays of the numbered arithmetic
branch for this particular passing physical assignment. -/
noncomputable def numbered (i : Pin) (a : Path N packet tags pin pos i) :=
  (term N packet tags pin pos i a).renumber teams (numberedLabelEquiv ord k size)

/-- Substitute the exterior-sewn compression expansion into the numbered
parse row. The summation uses the actual accepting bit assignments, with
independent private bottom choices and all packet coordinates. -/
theorem numbered_row (layout : Proc → Fin (k+1) → InputSlot PhysicalPin Wire)
    (encode : Pin → PhysicalPin → Bool) (values : Gadget → E) (valid : ValidTables (values ∘ pos))
    (i : Pin) (sewn : substituted E k size layout (encode i) =
      ∑ q, ∑ z, ((tags q z).valued values).tensor (pin i q)) :
    numberedSubstituted E k size ord layout (encode i) =
      ∑ a : Path N packet tags pin pos i, monomial
        (numbered N packet tags pin pos ord teams i a).exponents
        ((numbered N packet tags pin pos ord teams i a).coefficient values) :=
  numbered_tally_expansion k size ord teams layout (encode i) values (term N packet tags pin pos i)
    (sewn.trans (sum_terms N packet tags pin pos values valid i))

end Diagonal.CellEntries.Assigned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalInputCongr.lean
section

/-! # Changing unused inputs on an assigned physical cube path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped Classical

set_option synthInstance.maxSize 900

variable {D B n d b h K s : ℕ} {A Team Param Gadget : Type} {width : A → ℕ}
    [Fintype Team] [Fintype Param] [Fintype Gadget]
    {N : Network D A width} (t : Tracked Team Param Gadget B N)
    (packet : PacketPlacement Team n d b h K N) (pos : TableEntry n b h K s → Gadget)
    (x y : Ports width)
    (tags : ∀ v a, t.tags v a (fun p => x p.val) = t.tags v a (fun p => y p.val))
    (words : ∀ v a, t.words.selected v a (fun p => x p.val) = t.words.selected v a (fun p => y p.val))

omit [Fintype Gadget] in
include tags in
/-- Agreement at each actual local table preserves the complete path check. -/
theorem input_tag_congr (a : Path N packet.cell n d packet.blocks b h K s) :
    pathTag N packet.cell packet.slot t.tags x (fun _ => pos) a =
      pathTag N packet.cell packet.slot t.tags y (fun _ => pos) a := by
  have hh : host N packet.cell packet.slot t.tags x a.1 = host N packet.cell packet.slot t.tags y a.1 := by
    funext single ends
    simp only [host,cellTag,tags]
  simp only [pathTag,hh]

omit [Fintype Gadget] in
include tags words in
/-- Agreement on tagged local reads and their use words preserves the tally. -/
theorem input_tally_congr (a : Path N packet.cell n d packet.blocks b h K s) :
    pathTally packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team a.2.2.2.1) a =
      pathTally packet.slot t.tags y (fun _ => pos) t.words packet.label (packet.team a.2.2.2.1) a := by
  have hh : t.words.localUse (pathEdges packet.slot a) (fun _ p => x p.val) =
      t.words.localUse (pathEdges packet.slot a) (fun _ p => y p.val) := by
    funext team p j
    simp only [PowerWords.localUse,words]
  simp only [pathTally,PowerWords.localTally,tags,hh]

include tags in
/-- The equivalence on passing paths acts as the identity on their bits. -/
def inputPassingEquiv : packet.Passing t x pos ≃ packet.Passing t y pos :=
  Equiv.subtypeEquivRight fun a => by rw [input_tag_congr t packet pos x y tags a]

omit [Fintype Gadget] in
include words in
/-- Replacing the input leaves all reported counts of the passing path intact. -/
theorem inputPassingEquiv_tally (a : packet.Passing t x pos) :
    packet.tally t y pos (inputPassingEquiv t packet pos x y tags a) = packet.tally t x pos a :=
  (input_tally_congr t packet pos x y tags words a.val).symm

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFreePassing.lean
section

/-! # Passing assignments are independent of unused receiver lanes

A port group supplies only its injected fine lanes to the original box.
Thus changing the other entries of its buffer preserves the pass check,
each unary use bit, and each local scalar multiplicity on an individual
fully assigned path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries BorderVNP.Cube Physical
open scoped Classical BigOperators

variable {D B n d b h K s : ℕ} {P A Team Param Gadget : Type}
    [Fintype Team] [Fintype Param]
    {N : Network D P (fun _ => 1)}
    (width : A → ℕ) (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)
    (aligned : ∀ p, owner (lane p).1 = N.attach p)
    (t : Tracked Team Param Gadget B N)
    (x y : Ports width) (agree : ∀ p, x (lane p).1 (lane p).2 = y (lane p).1 (lane p).2)

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1500
include agree

local notation "G" => N.packExternal width owner
local notation "tg" => t.packExternal width lane owner aligned

omit [Fintype Team] [Fintype Param] in
private theorem external_read {T : Type*} (f : N.Tables T) (v : N.Site)
    (a : Ports (fun j : {e : N.Edge // N.src e = v ∨ N.dst e = v} => N.width j.val)) :
    N.externalTables width lane owner aligned f v a (fun p => x p.val) =
      N.externalTables width lane owner aligned f v a (fun p => y p.val) := by
  unfold Network.externalTables
  apply congrArg (f v a)
  funext p j
  exact agree p.val

variable (packet : PacketPlacement (D := D) (P := A) (bits := width) Team n d b h K (N.packExternal width owner)) (pos : TableEntry n b h K s → Gadget)

/-- On the packed external input words the identity on all path bits
gives a bijection of the native and canonical passing assignments. -/
noncomputable def groupedPassingEquiv : packet.Passing (tg) x pos ≃ packet.Passing (tg) y pos :=
  Physical.inputPassingEquiv (N := (G)) (tg) packet pos x y (external_read (N := N) width lane owner aligned x y agree t.tags)

/-- The original power selections and all scalar counts of the path agree
after changing its unused grouped lanes. -/
theorem grouped_passing_tally (a : packet.Passing (tg) x pos) :
    packet.tally (tg) y pos (groupedPassingEquiv (N := N) width lane owner aligned t x y agree packet pos a) =
      packet.tally (tg) x pos a :=
  Physical.inputPassingEquiv_tally (N := (G)) (tg) packet pos x y
    (external_read (N := N) width lane owner aligned x y agree t.tags)
    (external_read (N := N) width lane owner aligned x y agree t.words.selected) a

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAssignedGadgetBounds.lean
section

/-! # Multiplicities on the numbered paths of equation (11.2) -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Assigned

open Crossing Packing _root_.OAI.Computability.BorderVNP.Cube Branch
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D n d b h K s exp k size : ℕ} {Team Team' Gadget History Hidden Pin : Type}
    [Fintype Team] [Fintype Team']
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team (PairedParameters k size) Gadget exp (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (teams : Team ≃ Team')

/-- The scalar word read at any numbered, fully assigned term is bounded
by the expanded payload of that same stored history and the vertices of its
own cube packets. The fine hidden choice changes the values within these
records, while the bound accounts for every original scalar use. -/
theorem numbered_counts_le (payload : ∀ q, (N q).Site → ℕ)
    (bound : ∀ q z, PayloadBound (tags q z).tags (payload q))
    (i : Pin) (a : Path N packet tags pin pos i) (g : Gadget) :
    (∑ t, (numbered N packet tags pin pos ord teams i a).counts t g) ≤
      (∑ v, payload a.1 v) + Fintype.card (Packet n d (packet a.1).blocks × Vertex (n+1)) := by
  rw [numbered,Tally.sum_renumber_counts]
  let p := packet a.1
  let t := tags a.1 a.2.1
  let run := a.2.2.val
  exact Physical.pathTally_count_le p.slot t.tags (pin i a.1) (fun _ => pos) t.words
    p.label (p.team run.2.2.2.1) (bound a.1 a.2.1) run g

end Diagonal.CellEntries.Assigned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalNumberedPlacement.lean
section

/-! # Numbered native rows at the public placement selected by an assigned path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical BigOperators

variable {D n d b h K s B T H U : ℕ} {P Team Param Gadget : Type} {bits : P → ℕ} {N : Network D P bits}
    [Fintype Team] [Fintype Param]
    (packet : PacketPlacement Team n d b h K N) (t : Tracked Team Param Gadget B N) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget) (v : packet.Passing t x pos)
    (team : Team ≃ Fin T) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)

/-- A row indexed by the current owner, on the native columns for the
actual finite scalar and parameter arrays of this placement. -/
noncomputable def nativeRow :=
  physicalRow packet.slot (numberTables param scalar t.tags) x (fun _ => scalar ∘ pos) (t.words.number team param scalar)
    packet.label (team ∘ packet.team v.val.2.2.2.1) v.val

/-- Finite table indexing changes only the names of the original slots and
the scalar coordinates. -/
theorem numbered_pathTally :
    pathTally packet.slot (numberTables param scalar t.tags) x (fun _ => scalar ∘ pos) (t.words.number team param scalar)
      packet.label (team ∘ packet.team v.val.2.2.2.1) v.val =
    ((packet.tally t x pos v).renumber team param).numberScalars scalar :=
  pathTally_number packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team v.val.2.2.2.1)
    v.val team param scalar

/-- Sum all actual native owner rows into the batch-indexed formal tally. -/
theorem nativeRow_sum (j : Fin (H+U)) :
    (∑ i, packet.nativeRow t x pos v team param scalar i j) =
    ∑ i, DiagonalTallyRAM.tallyRow (((packet.tally t x pos v).renumber team param).numberScalars scalar) i j :=
  sum_numbered_physicalRow packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team v.val.2.2.2.1)
    v.val team param scalar j

end Diagonal.CellEntries.PacketPlacement

namespace Diagonal.CellEntries.Assigned

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical ParseTable
open scoped Classical BigOperators

variable {D n d b h K s B T k size U : ℕ}
    {Team Gadget History Hidden Pin : Type} [Fintype Team]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team (PairedParameters k size) Gadget B (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (teams : Team ≃ Fin T) (scalar : Gadget ≃ Fin U)
    (i : Pin) (v : Path N packet tags pin pos i)

/-- Current-owner subtotals on the realized public history and hidden assignment. -/
noncomputable def nativeRow :=
  (packet v.1).nativeRow (tags v.1 v.2.1) (pin i v.1) pos v.2.2 teams (numberedLabelEquiv ord k size) scalar

/-- The path tally using the complete original slot numbering and numbered scalar directory. -/
noncomputable def nativePathTally :=
  let t := tags v.1 v.2.1
  let pl := packet v.1
  let params := numberedLabelEquiv ord k size
  pathTally pl.slot (numberTables params scalar t.tags) (pin i v.1) (fun _ => scalar ∘ pos)
    (t.words.number teams params scalar) pl.label (teams ∘ pl.team v.2.2.val.2.2.2.1) v.2.2.val

theorem nativeTally_eq :
    nativePathTally N packet tags pin pos ord teams scalar i v =
    (numbered N packet tags pin pos ord teams i v).numberScalars scalar :=
  (packet v.1).numbered_pathTally (tags v.1 v.2.1) (pin i v.1) pos v.2.2 teams (numberedLabelEquiv ord k size) scalar

theorem nativeRow_sum (j : Fin (Branch.pairedTableParameters (k+1) size+U)) :
    (∑ a, nativeRow N packet tags pin pos ord teams scalar i v a j) =
    ∑ a, DiagonalTallyRAM.tallyRow ((numbered N packet tags pin pos ord teams i v).numberScalars scalar) a j :=
  (packet v.1).nativeRow_sum (tags v.1 v.2.1) (pin i v.1) pos v.2.2 teams (numberedLabelEquiv ord k size) scalar j

end Diagonal.CellEntries.Assigned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPhysicalMeanOwner.lean
section

/-! # The public cell placement and native owner used for each diagonal path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical

variable {D n d b h K : ℕ} {Team C A P : Type} {bits : P → ℕ}
variable [Fintype C] [DecidableEq C] [Fintype A]

/-- The public placement selects its actual padded wire slots and its first-minimum
team for every possible selector tuple. The equivalence numbers physical teams
in exactly the order in which the native assignment scans them. -/
noncomputable def ofNativeMean {r : ℕ} (number : Fin (r+1) ≃ Team) (s : ℕ)
    (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (w : A → ℕ)
    {m : ℕ} (ord : N.CrossingEdge cell ≃ Fin m) (cs : List C) (hn : cs.Nodup)
    (cover : cs.toFinset = Finset.univ) (hd : 0 < d) (hb : 0 < h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv w W M (d^(n+1))) : PacketPlacement Team n d b h K N :=
  ofMean N cell recv w ord cs hn cover hd hb budget
    (fun u g => number (greedyOwner r b s (meanPackedLabel N cell recv w cs n d hd) recv w u g))

omit [Fintype C] [DecidableEq C] in
/-- Reindexing the cells of a packed network to the native directory preserves the
declared symbol weights and therefore every greedy owner. -/
theorem greedyOwner_reindex {r blocks s : ℕ} {C' : Type} (cells : C ≃ C') (label : C → Label (n+1) d)
    (recv : A → C) (w : A → ℕ) (select : Packet n d blocks → Selector n K h) (g : Fin d) :
    greedyOwner r b s (label ∘ cells.symm) (cells ∘ recv) w select g = greedyOwner r b s label recv w select g := by
  let decl : LengthDeclaration n d := (chosen b s select,subtotals itemRow (crossCount b s select) (chosen b s select))
  apply congrArg (fun f : ℕ → ℕ => TeamNative.owner r f g.val) (a₁ := declarationWeight blocks b K h decl _ _ w)
  funext k
  simp [declarationWeight,incomingWidth,decl]

/-- The owner used by the diagonal path sum has exactly the team number read from the
native owner table after the unique passing length declaration is scheduled. -/
theorem ofNativeMean_owner_stored {l : GroupWeights.Layout} {teams : TeamNative.Layout}
    (number : Fin (teams.r+1) ≃ Team) (s : ℕ) (N : Network D P bits)
    (cell : N.Site → C) (recv : A → C) (w : A → ℕ) (cells : C ≃ Fin l.cells) {m : ℕ}
    (ord : N.CrossingEdge cell ≃ Fin m) (cs : List C) (hn : cs.Nodup) (cover : cs.toFinset = Finset.univ)
    (hd : 0 < l.groups) (hb : 0 < h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv w W M (l.groups^(n+1)))
    {orig mem : ℕ → ℕ} (sched : GroupWeights.ScheduleResult l teams orig mem)
    (select : Packet n l.groups (blocksFor W (h*b) (l.groups^(n+1))) → Selector n K h)
    {decl : LengthDeclaration n l.groups} (pass : passesLengths b s select decl)
    (image : GroupWeights.PhysicalImage l orig (blocksFor W (h*b) (l.groups^(n+1))) b K h decl
      (meanPackedLabel N cell recv w cs n l.groups hd ∘ cells.symm) (cells ∘ recv) w)
    (g : Fin l.groups) :
    let placement : PacketPlacement Team n l.groups b h K N := ofNativeMean number s N cell recv w ord cs hn cover hd hb budget
    mem (teams.owners+g.val) = (number.symm (placement.team select g)).val := by
  intro placement
  have eq := greedyOwner_stored sched select pass _ _ _ image g
  rw [greedyOwner_reindex cells] at eq
  simpa only [placement,ofNativeMean,ofMean,Equiv.symm_apply_apply] using eq

end Diagonal.CellEntries.PacketPlacement

end BorderVNP
end Computability
end OAI

end
