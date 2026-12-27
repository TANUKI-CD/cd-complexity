-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
import OAI.Computability.BorderVNP.PackedGridRepeat
import OAI.Computability.BorderVNP.PackedBankPacket
import OAI.Computability.BorderVNP.PackedHistogramWords

-- OAI/Computability/BorderVNP/DiagonalExternalFineView.lean
section

/-! # Reading the real public bits of a stored grouped network

Each real public bit names one lane of an attached word. The local table reads
that bit at the word's host and assigns false to every unnamed lane. All internal
cable assignments and all unary power owners remain at their original sites.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FineView

open Crossing CellEntries
open scoped Classical BigOperators

variable {D : ℕ} {A P : Type} {width : A → ℕ} (N : Network D A width)
    (lane : P ↪ Σ a, Fin (width a))

/-- Give each real lane a width-one port at the host of the containing word. -/
def layout : Network D P (fun _ => 1) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach p := N.attach (lane p).1
  position := N.position
  in_ball := N.in_ball

/-- Read a real bit with evidence of its location, clamping an unused lane to zero. -/
private noncomputable def fill (s : Σ a, Fin (width a))
    (get : ∀ p : P, lane p = s → Bool) : Bool :=
  if h : ∃ p, lane p = s then get h.choose h.choose_spec else false

/-- Extend a fine input to all grouped words using the specified zero padding. -/
noncomputable def extend (x : Ports (fun _ : P => 1)) : Ports width :=
  fun a i => fill lane ⟨a,i⟩ (fun p _ => x p 0)

/-- Every real lane reads precisely the width-one bit assigned to its named port. -/
theorem extend_lane (x : Ports (fun _ : P => 1)) (p : P) :
    extend lane x (lane p).1 (lane p).2 = x p 0 := by
  have h : ∃ q, lane q = lane p := ⟨p,rfl⟩
  unfold extend fill
  rw [dite_eq_left h]
  exact congrArg (fun q => x q 0) (lane.injective h.choose_spec)

/-- A lane outside the embedding is clamped to the fixed padding bit. -/
theorem extend_unused (x : Ports (fun _ : P => 1)) (a : A) (i : Fin (width a))
    (h : ¬ ∃ p, lane p = ⟨a,i⟩) : extend lane x a i = false := by
  simp only [extend,fill,dite_eq_right h]

/-- Each old grouped table reads only the real slots owned by its host and the
fixed false values of the unnamed lanes of its words. -/
noncomputable def tables {K : Type*} (T : N.Tables K) : (layout N lane).Tables K :=
  fun v z x => T v z fun a i => fill lane ⟨a.val,i⟩ fun p hp =>
    x ⟨p,(congrArg (fun s : Σ a, Fin (width a) => N.attach s.1) hp).trans a.property⟩ 0

/-- Pointwise agreement for any internal cable assignment and every real input. -/
theorem read {K : Type*} (T : N.Tables K) (a : N.Assignment)
    (x : Ports (fun _ : P => 1)) (v : N.Site) :
    (layout N lane).read (tables N lane T) a x v = N.read T a (extend lane x) v := rfl

/-- The resulting tensor equals the grouped tensor at the actual zero extension. -/
theorem value {K : Type*} [CommSemiring K] (T : N.Tables K) (x : Ports (fun _ : P => 1)) :
    (layout N lane).value (tables N lane T) x = N.value T (extend lane x) := rfl

variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- Every original unary power occurrence reads its local use bit through the
same port restriction as the interpreted entry at its owner. -/
noncomputable def words {tags : N.Tables (Entry Param Gadget)}
    (w : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b (layout N lane) (tables N lane tags) where
  site := w.site
  selected := tables N lane w.selected
  located v _ _ i h := w.located v _ _ i h
  exact v _ _ := w.exact v _ _

/-- The fine-slot presentation of a stored tagged network and all its power words. -/
noncomputable def tracked (t : Tracked Team Param Gadget b N) :
    Tracked Team Param Gadget b (layout N lane) :=
  ⟨tables N lane t.tags, words N lane t.words⟩

/-- The polynomial tensor agrees for all gadget interpretations and arbitrary
literal, pin and exterior settings of the fine inputs. -/
theorem tracked_tensor {K : Type*} [CommSemiring K] (t : Tracked Team Param Gadget b N)
    (values : Gadget → K) (x : Ports (fun _ : P => 1)) :
    ((tracked N lane t).valued values).tensor x =
      (t.valued values).tensor (extend lane x) := rfl

end Diagonal.ExternalSew.FineView

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridExternal.lean
section

/-! # Public external port intervals for the bottom bundle

Fine external bits are injected into named lanes of a few public bundle ports. Unused
external lanes may be supplied arbitrarily. The topology, private tensor contraction
and selected unary use bits of the original network are all preserved on the live lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P A : Type} (N : Network D P (fun _ => 1)) (width : A → ℕ)
variable (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)

/-- Public interval ports attached to their owning sites. The internal cables and boxes
of the physical network retain their actual indices. -/
abbrev packExternal : Network D A width where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach := owner
  position := N.position
  in_ball := N.in_ball

/-- Recover the original fine bit assignments from their specified group and lane. -/
def readExternal (x : Ports width) : Ports (fun _ : P => 1) := fun p _ => x (lane p).1 (lane p).2

/-- A site may read each of its old external bits at its numbered location in a
public word owned by that same site. -/
def externalTables (aligned : ∀ p, owner (lane p).1 = N.attach p) {R : Type*} (t : N.Tables R) :
    (N.packExternal width owner).Tables R := fun v a x =>
  t v a (fun p _ => x ⟨(lane p.val).1,(aligned p.val).trans p.property⟩ (lane p.val).2)

/-- Exact value on all grouped external inputs. In particular, irrelevant positions
never contribute a multiplicity to the contraction. -/
theorem value_packExternal (aligned : ∀ p, owner (lane p).1 = N.attach p)
    {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports width) :
    (N.packExternal width owner).value (N.externalTables width lane owner aligned table) x =
      N.value table (readExternal width lane x) := rfl

/-- Put copy-number slices side by side in each physical group word. -/
def externalCopyEquiv (b : ℕ) : Fin b × ((a : A) × Fin (width a)) ≃
    ((a : A) × Fin (b*width a)) where
  toFun p := ⟨p.2.1,finProdFinEquiv (p.1,p.2.2)⟩
  invFun p := ((finProdFinEquiv.symm p.2).1,⟨p.1,(finProdFinEquiv.symm p.2).2⟩)
  left_inv := by rintro ⟨i,a,k⟩; simp
  right_inv := by rintro ⟨a,k⟩; exact congrArg (Sigma.mk a) (finProdFinEquiv.apply_symm_apply k)

/-- Live fine ports in all copies are still injected, even with partially empty groups. -/
def repeatLane (b : ℕ) : Fin b × P ↪ ((a : A) × Fin (b*width a)) :=
  ((Function.Embedding.refl _).prodMap lane).trans (externalCopyEquiv width b).toEmbedding

/-- Grouping every copy into the same interval port yields one public external
descriptor of width `b*width a`, exactly like the `b` slices of each internal cable. -/
abbrev groupedRepeat (b : ℕ) : Network D A (fun a => b*width a) :=
  (N.repeatGrid b).packExternal (fun a => b*width a) owner

/-- The actual external descriptor charge at each site, with a single charge for each
interval rather than a charge per live bit. -/
theorem groupedRepeat_records [Fintype A] (b : ℕ) (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    Shortening.localRecords (N.groupedRepeat width owner b) expanded prior payload test =
      Shortening.testedWidth (fun v => Shortening.boxCost expanded (prior v) (payload v)) test +
      Shortening.testedWidth (fun e => Shortening.recordCost expanded (b*N.width e)) (fun e => test (N.src e)) +
      Shortening.testedWidth (fun e => Shortening.recordCost expanded (b*N.width e)) (fun e => test (N.dst e)) +
      Shortening.testedWidth (fun a => Shortening.recordCost expanded (b*width a)) (fun a => test (owner a)) := rfl

/-- The bottom bundle computes independent tensor copies after their external lanes
are concatenated. Unused positions in any group word can have any values. -/
theorem value_groupedRepeat (aligned : ∀ p, owner (lane p).1 = N.attach p) (b : ℕ)
    {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports (fun a => b*width a)) :
    (N.groupedRepeat width owner b).value
      ((N.repeatGrid b).externalTables _ (repeatLane width lane b) owner
        (fun p => aligned p.2) (N.repeatTables b table)) x =
      ∏ i : Fin b, N.value table (fun p _ => x (lane p).1 (finProdFinEquiv (i,(lane p).2))) :=
  N.value_repeatGrid b table (readExternal _ (repeatLane width lane b) x)

end Crossing.Network

namespace Diagonal.CellEntries

open Crossing
variable {D b : ℕ} {P A : Type} {N : Network D P (fun _ => 1)}
variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
variable (width : A → ℕ) (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)
variable (aligned : ∀ p, owner (lane p).1 = N.attach p)

/-- External interval grouping only changes the argument reader of the same local
tables. Every selected power retains its original host site and fine bit value. -/
def PowerWords.packExternal {tags : N.Tables (Entry Param Gadget)}
    (words : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b (N.packExternal width owner)
      (N.externalTables width lane owner aligned tags) where
  site := words.site
  selected := N.externalTables width lane owner aligned words.selected
  located := fun v a _ w hw => words.located v a _ w hw
  exact := fun v a _ => words.exact v a _

/-- Transport the tagged physical term with its original named uses to the interval
port layout. -/
def Tracked.packExternal (t : Tracked Team Param Gadget b N) :
    Tracked Team Param Gadget b (N.packExternal width owner) :=
  ⟨N.externalTables width lane owner aligned t.tags,t.words.packExternal width lane owner aligned⟩

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFinePack.lean
section

/-! # Returning from grouped external words to the original public bits

A grouped network reads only the lanes assigned to its original ports. Passing its
tables through the fine view therefore recovers their tensor on every setting of
the width-one ports, including layouts with unused lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FineView

open Crossing CellEntries

variable {D : ℕ} {P A : Type} (N : Network D P (fun _ => 1)) (width : A → ℕ)
  (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
  (aligned : ∀ p, owner (lane p).1 = N.attach p)

/-- Restricting the zero extension to its named lanes recovers every original bit. -/
theorem readExternal_extend (x : Ports (fun _ : P => 1)) :
    Network.readExternal width lane (extend lane x) = x := by
  funext p i
  obtain rfl := Subsingleton.elim i 0
  exact extend_lane lane x p

/-- Grouping the public ports and exposing their fine lanes again preserves the
original contraction for arbitrary local tables and public inputs. -/
theorem value_after_pack {K : Type*} [CommSemiring K] (table : N.Tables K)
    (x : Ports (fun _ : P => 1)) :
    (layout (N.packExternal width owner) lane).value
      (tables _ lane (N.externalTables width lane owner aligned table)) x = N.value table x := by
  rw [value, Network.value_packExternal, readExternal_extend]

variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- The same round trip preserves the polynomial tensor of a tracked term for every
interpretation of the gadgets and every fine input. -/
theorem tracked_tensor_after_pack {K : Type*} [CommSemiring K]
    (t : Tracked Team Param Gadget b N) (values : Gadget → K) (x : Ports (fun _ : P => 1)) :
    ((tracked (N.packExternal width owner) lane (t.packExternal width lane owner aligned)).valued
      values).tensor x = (t.valued values).tensor x := by
  rw [tracked_tensor]
  change (t.valued values).tensor (Network.readExternal width lane (extend lane x)) = _
  rw [readExternal_extend]

end Diagonal.ExternalSew.FineView

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalGroupedCopies.lean
section

/-! # Independent private choices inside each repeated input tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing
open scoped Classical BigOperators

variable {D copies exp : ℕ} {Team Param Gadget P A H : Type}
    [Fintype Team] [Fintype Param] [Fintype H]
    {bits : P → ℕ} {N M : Network D P bits}

/-- Install named tables on a public directory proved to be the same network. -/
def castLayout (eqn : N = M) (t : Tracked Team Param Gadget exp N) :
    Tracked Team Param Gadget exp M := eqn ▸ t

/-- Installation through equality of the directory preserves all local reads. -/
theorem castLayout_tensor {E : Type*} [CommSemiring E] (eqn : N = M) (t : Tracked Team Param Gadget exp N)
    (values : Gadget → E) (x : Ports bits) :
    ((t.castLayout eqn).valued values).tensor x = (t.valued values).tensor x := by cases eqn; rfl

variable {N : Network D P (fun _ => 1)} (width : A → ℕ) (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
    (aligned : ∀ p, owner (lane p).1 = N.attach p)
    (base : H → Tracked Team Param Gadget exp N)

/-- Each bottom copy has its own fine private assignment. The public directory
groups its lanes with all other copies belonging to the same physical tile. -/
noncomputable def groupedCopies (hidden : Fin copies → H) :
    Tracked (Fin copies × Team) Param Gadget exp (N.groupedRepeat width owner copies) :=
  let tags := fun i => (base (hidden i)).tags
  let pack : Tracked (Fin copies × Team) Param Gadget exp (N.repeatGrid copies) :=
    ⟨repeatedTags tags,PowerWords.repeated tags (fun i => (base (hidden i)).words)⟩
  pack.packExternal _ (Network.repeatLane width lane copies) owner (fun p => aligned p.2)

/-- Summation over the independent private bits inside one bundle gives the
product of the original single-copy contractions at the addressed lane words. -/
theorem sum_groupedCopies {E : Type*} [CommSemiring E] (values : Gadget → E)
    (x : Ports (fun a => copies*width a)) :
    (∑ z : Fin copies → H, ((groupedCopies width lane owner aligned base z).valued values).tensor x) =
      ∏ i : Fin copies, ∑ z : H, ((base z).valued values).tensor (fun p _ =>
        let a := Network.repeatLane width lane copies (i,p)
        x a.1 a.2) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact value_repeatedTags (fun i => (base (z i)).tags) values
    (Network.readExternal _ (Network.repeatLane width lane copies) x)

end Diagonal.CellEntries.Tracked

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridSelectedRead.lean
section

/-! # Actual selected bits through conditioned initial grid boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerWords

open Crossing
open scoped Classical
variable {D b : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (words : PowerWords Team Param Gadget b N tags)
variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- At a surviving physical cell, each selected bit is read from the original fine
owner, on the unpacked public subwords and this exact hidden private assignment. -/
theorem grid_selected_eq (v : Cell) (a x) (slot : PowerSlot Team Param b)
    (hp : conditionedGridTags cell position packing tags hidden v a x ≠ 0) :
    (words.gridWords cell position hidden packing).selected v a x slot =
      unpackFactor packing (words.hosted cell position hidden) v a x slot := by
  have ok : padOK packing v a x := by
    by_contra h
    exact hp (by simp [conditionedGridTags,paddedFactor,h])
  have alive : unpackFactor packing (conditionedCellTags cell position tags hidden) v a x ≠ 0 := by
    simpa only [conditionedGridTags,paddedFactor,ite_eq_left ok] using hp
  unfold gridWords paddedWords
  simp only [ite_eq_left ok]
  unfold unpackFactor at alive ⊢
  simp only [cellWords,ite_eq_left alive]

/-- At its actual fine owner, a surviving public cell reads the individual slot's
selected bit, with no summation over other unary occurrences in the cell. -/
theorem grid_owner_selected (slot : PowerSlot Team Param b)
    (a : {q : Q // src q = cell (words.site slot) ∨ dst q = cell (words.site slot)} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = cell (words.site slot)}, Fin (bits p.val) → Bool)
    (hp : conditionedGridTags cell position packing tags hidden (cell (words.site slot)) a x ≠ 0) :
    (words.gridWords cell position hidden packing).selected (cell (words.site slot)) a x slot =
      fineFactor cell words.selected (cell (words.site slot)) (hidden _) ⟨words.site slot,rfl⟩
        (fun e i => a ⟨packing.channel e.val, e.property.imp
          ((packing.src_eq e.val).trans) ((packing.dst_eq e.val).trans)⟩ (packing.address ⟨e.val,i⟩).2) x slot := by
  rw [grid_selected_eq words cell position hidden packing _ _ _ _ hp]
  simp only [unpackFactor,hosted,dite_true]

/-- The shared bottom bundle preserves the independently chosen physical word of
each copy, including false uses at a passing site. -/
theorem repeat_selected_eq {copies : ℕ} {tags' : Fin copies → N.Tables (Entry Param Gadget)}
    (parts : ∀ i, PowerWords Team Param Gadget b N (tags' i)) (v : N.Site) (a x)
    (slot : PowerSlot (Fin copies × Team) Param b) (hp : repeatedTags tags' v a x ≠ 0) :
    (repeated tags' parts).selected v a x slot =
      gridSlice slot.1.1 (parts slot.1.1).selected v a x (slot.1.2,slot.2) := by
  simp only [repeated,ite_eq_right hp]

end Diagonal.CellEntries.PowerWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridRoutedUse.lean
section

/-! # Following a successful original unary report through equality subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing Diagonal.CellEntries CellSparse
open scoped Classical

variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (routes : N.WireRoutes)

/-- At an old site the actual routed local tensor reads its original lanes at the
endpoint hops, including self-loops. -/
theorem routed_local_row {R : Type*} [Zero R] [One R] (t : N.Tables R) (v : N.Site)
    (read : CellBox.Lane (N.subdivide routes) (.inl v) → Bool) :
    CellBox.localRow (N.subdivide routes) (N.subdivideTables routes t) (.inl v) read =
      CellBox.localRow N t v (read ∘ endpointLane N routes v) := by
  dsimp only [CellBox.localRow,Network.subdivideTables,Function.comp_apply]
  congr 1
  funext e k
  by_cases h : N.src e.val = v <;> simp [endpointLane,h]

/-- An old rule's physical outcome uses precisely the old lane view of the supplied
new words. Only the selected bit is compared at an old unary source. -/
theorem routed_old_pass (r : ∀ v, Rule N v) (v : N.Site)
    (read : CellBox.Lane (N.subdivide routes) (.inl v) → Bool) (use : Port → Bool) :
    (routedRule N routes r (.inl v)).passes read use =
      (r v).passes (read ∘ endpointLane N routes v) use := by
  cases hr : r v <;> simp [routedRule,hr,Rule.passes,Function.comp_def]

variable {b : ℕ} {T Param Gadget : Type*} [Fintype T] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (sites : PowerSites T Param Gadget b N tags)

/-- Equality subdivision preserves the true or false unary bit at each named old
site, for all choices of the incident routed words. -/
theorem routed_old_selected (w : PowerSlot T Param b)
    (read : CellBox.Lane (N.subdivide routes) (.inl (sites.site w)) → Bool) :
    CellBox.localRow (N.subdivide routes) (sites.subdivision routes).toWords.selected
        (.inl (sites.site w)) read w =
      CellBox.localRow N sites.toWords.selected (sites.site w)
        (read ∘ endpointLane N routes (sites.site w)) w := by
  let v := sites.site w
  have own : (sites.subdivision routes).site w = .inl v := rfl
  have ht := routed_local_row N routes tags v read
  unfold CellBox.localRow at ht ⊢
  dsimp only [v] at own ht
  simp only [PowerSites.toWords, own, true_and]
  rw [ht]
  exact decide_eq_decide.mpr (and_iff_right rfl)

/-- An original unary report proven correct before routing is correct on the
actual local assignment of every surviving routed occurrence. -/
theorem report_at_routed_source (rules : ∀ v, Rule N v) (w : PowerSlot T Param b)
    (port : Port) (use : Port → Bool)
    (original : ∀ read, (rules (sites.site w)).passes read use = true →
      use port = CellBox.localRow N sites.toWords.selected (sites.site w) read w)
    (read : CellBox.Lane (N.subdivide routes) (.inl (sites.site w)) → Bool)
    (ok : (routedRule N routes rules (.inl (sites.site w))).passes read use = true) :
    use port = CellBox.localRow (N.subdivide routes) (sites.subdivision routes).toWords.selected
      (.inl (sites.site w)) read w :=
  (original _ ((routed_old_pass N routes rules _ read use).symm.trans ok)).trans
    (routed_old_selected N routes sites w read).symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end
