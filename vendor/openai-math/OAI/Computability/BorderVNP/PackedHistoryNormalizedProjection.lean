-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.FinitePrewireOuter
import OAI.Computability.BorderVNP.PackedGridRoutedUse
import OAI.Computability.BorderVNP.CoverFrameProducts
import OAI.Computability.BorderVNP.PackedBankPacket
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
import OAI.Computability.BorderVNP.BranchChart
import OAI.Computability.BorderVNP.PackedBankProfiles
import OAI.Computability.BorderVNP.PackedHistoryRetainedFrame

-- OAI/Computability/BorderVNP/DiagonalExternalGridHosts.lean
section

/-! # Bottom attachment hosts in the actual prewired processor grid

The public input is the processor-major prefix of the full slot envelope.
Its quotient by the grid block width selects the actual deck tile, and
its remainder selects the lane. Bottom copies share that tile but retain
separate lane slices. Different outer groups have separate copies of the tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Packing Packing.DeckGrid TeamContraction ParseBatch.Prewire

/-- Total lookup of an ordinal in the actual tile order. Out-of-range addresses
select the first tile, including for a block with no occupied input slots. -/
def baseHost {S : Type} [Fintype S] [Nonempty S] (order : Fin (Fintype.card S) ≃ S)
    (i : ℕ) : S :=
  if h : i < Fintype.card S then order ⟨i,h⟩ else order ⟨0,Fintype.card_pos⟩

/-- An actual tile number is read directly from the given physical ordering. -/
theorem baseHost_val {S : Type} [Fintype S] [Nonempty S]
    (order : Fin (Fintype.card S) ≃ S) (i : Fin (Fintype.card S)) :
    baseHost order i.val = order i := by simp [baseHost]

variable {R r t pins link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge)

/-- The live processor rows fit inside the full paper slot envelope. -/
theorem publicRoom : r * publicWidth G ≤ r*n :=
  Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth G) inner).trans G.fits)

/-- The processor ordinals fit into the actual rounded number of tile words. -/
theorem gridRoom {V : ℕ} (hV : 0 < V) :
    r * publicWidth G ≤ V * blockWidth (r*n) V :=
  (publicRoom G).trans ((ceilDiv_le_iff_le_mul hV).mp le_rfl)

/-- The exact live-slot embedding of one processor array into the actual grid
words, including all the unused lanes at the end of the full slot envelope. -/
def wiredLane (V : ℕ) (hV : 0 < V) :
    (Fin r × Fin (publicWidth G)) ↪ (Σ _ : Fin V, Fin (blockWidth (r*n) V)) :=
  ((finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (publicRoom G))).trans
    (leafSlot hV (r*n))).trans (Equiv.sigmaEquivProd _ _).symm.toEmbedding

/-- The selected tile and lane are the Euclidean quotient and remainder of
the processor's ordinal, using the full envelope width. -/
theorem wiredLane_coordinates {V : ℕ} (hV : 0 < V) (p : Fin r × Fin (publicWidth G)) :
    let a := wiredLane G V hV p
    a.1.val = (finProdFinEquiv p).val / blockWidth (r*n) V ∧
      a.2.val = (finProdFinEquiv p).val % blockWidth (r*n) V := ⟨rfl,rfl⟩

variable {D : ℕ} (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The installed input port of the actual wired deck grid is at the tile
containing its live ordinal. -/
theorem wired_attach (p : Fin r × Fin (publicWidth G)) :
    (wiredGrid G q depth order position).attach p =
      baseHost order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))) :=
  (baseHost_val order (wiredLane G _ Fintype.card_pos p).1).symm

/-- The actual owner used when packing the input into one word per deck tile. -/
theorem wired_aligned (p : Fin r × Fin (publicWidth G)) :
    order (wiredLane G _ Fintype.card_pos p).1 = (wiredGrid G q depth order position).attach p := rfl

/-- Every bottom copy uses the same original tile for a processor ordinal. -/
theorem repeat_attach (copies : ℕ) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    ((wiredGrid G q depth order position).repeatGrid copies).attach (i,p) =
      baseHost order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))) :=
  wired_attach G q depth order position p

/-- Packing repeated inputs puts each real bit in the corresponding copy slice of its
original tile, exactly as in the forward external packing operation. -/
theorem repeat_lane (copies : ℕ) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let V := Fintype.card (Fin q → Deck (depth+2))
    let g := blockWidth (r*n) V
    let a := Network.repeatLane (fun _ : Fin V => g) (wiredLane G V Fintype.card_pos) copies (i,p)
    order a.1 = ((wiredGrid G q depth order position).repeatGrid copies).attach (i,p) ∧
      a.2.val = i.val*g + (finProdFinEquiv p).val%g := by
  refine ⟨rfl,?_⟩
  let V := Fintype.card (Fin q → Deck (depth+2))
  change (finProdFinEquiv p).val % blockWidth (r*n) V + blockWidth (r*n) V * i.val =
    i.val * blockWidth (r*n) V + (finProdFinEquiv p).val % blockWidth (r*n) V
  ac_rfl

/-- Split a team into its outer pack and bottom copy in physical row-major order. -/
def teamBlocks (groups copies : ℕ) (h : groups*copies = R+1) :
    Fin (R+1) ≃ Fin groups × Fin copies :=
  (finCongr h.symm).trans finProdFinEquiv.symm

/-- The two public team coordinates are exactly the quotient and remainder. -/
theorem teamBlocks_coordinates (groups copies : ℕ) (h : groups*copies = R+1) (u : Fin (R+1)) :
    ((teamBlocks groups copies h u).1.val, (teamBlocks groups copies h u).2.val) =
      (u.val / copies,u.val % copies) := rfl

/-- In the initial parallel array the team-major index selects one outer grid.
Within that grid the bottom copy has the processor's physical block host. -/
theorem parallel_attach (groups copies : ℕ) (h : groups*copies = R+1)
    (u : Fin (R+1)) (p : Fin r × Fin (publicWidth G)) :
    let M := (wiredGrid G q depth order position).repeatGrid copies
    let z := teamBlocks groups copies h u
    (Network.parallel (fun _ : Fin groups => M)).attach (z.1,(z.2,p)) =
      ⟨z.1,baseHost (S := Fin q → Deck (depth+2)) order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2))))⟩ :=
  congrArg (Sigma.mk (teamBlocks groups copies h u).1) (repeat_attach G q depth order position copies _ p)

private def groupAddress (groups V W : ℕ) :
    Fin groups × (Σ _ : Fin V, Fin W) ≃ (Σ _ : Fin groups × Fin V, Fin W) where
  toFun a := ⟨(a.1,a.2.1),a.2.2⟩
  invFun a := (a.1.1,⟨a.1.2,a.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The real team, processor and bit input embedded in the public words of
the entire flat array of grouped bottom packs. -/
def groupedLane (V : ℕ) (hV : 0 < V) (groups copies : ℕ) (h : groups*copies = R+1) :
    PublicPort R r (G.program.length+t) link ↪
      (Σ _ : Fin groups × Fin V, Fin (copies * blockWidth (r*n) V)) :=
  let row := Fin r × Fin (publicWidth G)
  let lanes := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies
  ((((teamBlocks groups copies h).prodCongr (Equiv.refl row)).trans
    (Equiv.prodAssoc (Fin groups) (Fin copies) row)).toEmbedding.trans
    ((Function.Embedding.refl _).prodMap lanes)).trans (groupAddress groups V _).toEmbedding

/-- The physical grouped address records the outer team group, the true tile
ordinal and the bottom copy's slice followed by the original lane. -/
theorem groupedLane_coordinates {V : ℕ} (hV : 0 < V) (groups copies : ℕ)
    (h : groups*copies = R+1) (p : PublicPort R r (G.program.length+t) link) :
    let a := groupedLane G V hV groups copies h p
    let g := blockWidth (r*n) V
    a.1.1.val = p.1.val / copies ∧ a.1.2.val = (teamOrdinal p).val / g ∧
      a.2.val = p.1.val % copies * g + (teamOrdinal p).val % g := by
  refine ⟨rfl,rfl,?_⟩
  change (teamOrdinal p).val % blockWidth (r*n) V + blockWidth (r*n) V * (p.1.val % copies) =
    p.1.val % copies * blockWidth (r*n) V + (teamOrdinal p).val % blockWidth (r*n) V
  ac_rfl

/-- The actual parallel grouped networks attach the address of each real
public lane to its outer pack and its original deck tile. -/
theorem grouped_attach (groups copies : ℕ) (h : groups*copies = R+1)
    (p : PublicPort R r (G.program.length+t) link) :
    let V := Fintype.card (Fin q → Deck (depth+2))
    let N := (wiredGrid G q depth order position).groupedRepeat (fun _ : Fin V => blockWidth (r*n) V) order copies
    let a := groupedLane G V Fintype.card_pos groups copies h p
    (Network.parallel (fun _ : Fin groups => N)).attach a.1 =
      ⟨(teamBlocks groups copies h p.1).1,baseHost (S := Fin q → Deck (depth+2)) order
        ((teamOrdinal p).val / blockWidth (r*n) V)⟩ :=
  parallel_attach G q depth order position groups copies h p.1 p.2

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalGridInput.lean
section

/-! # The real input read by each packed bottom copy

A global assignment is extended once to the physical array of grouped tile words.
Selecting an outer pack and a bottom slice recovers the original team's fine input,
including its literal, shared exterior and pin fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Crossing Packing TeamContraction ParseBatch.Prewire

variable {R r t pins link inner n V : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (groups copies : ℕ) (h : groups*copies = R+1)

/-- Encoding an outer group and a bottom copy recovers the very same grouped
word and lane used by the copy's native external reader. -/
theorem groupedLane_copy (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (i,p)
    groupedLane G V hV groups copies h ((teamBlocks groups copies h).symm (u,i),p) =
      ⟨(u,a.1),a.2⟩ := by
  let e := teamBlocks groups copies h
  let f (t : Fin groups × Fin copies) :=
    let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (t.2,p)
    (⟨(t.1,a.1),a.2⟩ : (Σ _ : Fin groups × Fin V, Fin (copies*blockWidth (r*n) V)))
  exact congrArg f (e.apply_symm_apply (u,i))

/-- Reading any bottom pack after extending the whole physical input recovers
the individual bits assigned to the teams in that pack. -/
theorem grouped_read (x : Ports (fun _ : PublicPort R r (G.program.length+t) link => 1))
    (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let g := blockWidth (r*n) V
    let z := FineView.extend (groupedLane G V hV groups copies h) x
    Network.readExternal (fun _ : Fin V => copies*g)
      (Network.repeatLane (fun _ : Fin V => g) (wiredLane G V hV) copies)
      (fun a => z (u,a)) (i,p) 0 = x ((teamBlocks groups copies h).symm (u,i),p) 0 := by
  let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (i,p)
  let z := FineView.extend (groupedLane G V hV groups copies h) x
  let bit (y : Σ _ : Fin groups × Fin V, Fin (copies*blockWidth (r*n) V)) := z y.1 y.2
  change bit ⟨(u,a.1),a.2⟩ = _
  rw [← groupedLane_copy G hV groups copies h u i p]
  exact FineView.extend_lane _ x _

/-- The copy selected by an outer pack and bottom-slice number sees precisely
the true prewired processor bit on the given shared exterior assignment and pin. -/
theorem grouped_publicBits (pin : Fin pins → Bool) (ext : Exterior R r link → Bool)
    (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let g := blockWidth (r*n) V
    let z := FineView.extend (groupedLane G V hV groups copies h)
      (fun p _ => publicBits G p.1 pin ext p.2)
    Network.readExternal (fun _ : Fin V => copies*g)
      (Network.repeatLane (fun _ : Fin V => g) (wiredLane G V hV) copies)
      (fun a => z (u,a)) (i,p) 0 = publicBits G ((teamBlocks groups copies h).symm (u,i)) pin ext p :=
  grouped_read G hV groups copies h _ u i p

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBottomSubstitution.lean
section

/-! # Named, physically grouped bottom bundles of the substituted row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open Prewire Diagonal.ExternalSew.GridHosts VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r pins link n D q depth t inner g : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The true private assignments and local tables of the named fine
verifier installed in the public zero-literal directory. -/
noncomputable def seed (z : W.Hidden position) : Tracked Unit
    (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget (Nat.clog 2 (r*(2*d.val+1)+1))
    (wiredGrid G q depth order position) :=
  Tracked.castLayout (W.seedGrid_eq position) ⟨W.seedTags position z,W.seedWords position z⟩

/-- The field-polynomial value of these transported public tables. -/
theorem seed_read {E : Type*} [CommRing E] (values : Gadget → E)
    (x : Fin r × Fin (publicWidth G) → Bool) :
    (∑ z : W.Hidden position, ((W.seed position z).valued values).tensor (fun p _ => x p)) =
      MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
        ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) x int (j,l))) := by
  refine (Finset.sum_congr (Finset.ext fun _ => by simp) fun z _ => ?_).trans (W.seed_value position values x)
  exact Tracked.castLayout_tensor (W.seedGrid_eq position) ⟨W.seedTags position z,W.seedWords position z⟩ values _

/-- The actual table in a repeated, grouped public tile. The named original
seed, route and private choices are kept as data. -/
noncomputable def bundle (copies : ℕ) (z : Fin copies → W.Hidden position) :
    Tracked (Fin copies × Unit) (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget
      (Nat.clog 2 (r*(2*d.val+1)+1))
      ((wiredGrid G q depth order position).groupedRepeat
        (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2))))
        order copies) :=
  Tracked.groupedCopies _ (wiredLane G _ Fintype.card_pos) order (wired_aligned G q depth order position)
    (W.seed position) z

/-- The fields of all original processors, read back from the actual grouped
addresses. Private fine assignments vary independently across copies. -/
theorem bundle_read {E : Type*} [CommRing E] (values : Gadget → E) (copies : ℕ)
    (x : Ports (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) =>
      copies*blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))))
    (fields : Fin copies → Fin r × Fin (publicWidth G) → Bool)
    (reads : ∀ i p, let a := Network.repeatLane (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) =>
      blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))) (wiredLane G _ Fintype.card_pos) copies (i,p)
      x a.1 a.2 = fields i p) :
    (∑ z : Fin copies → W.Hidden position, ((W.bundle position copies z).valued values).tensor x) =
      ∏ i, MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
        ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) (fields i) int (j,l))) := by
  refine (Tracked.sum_groupedCopies _ (wiredLane G _ Fintype.card_pos) order
    (wired_aligned G q depth order position) (W.seed position) values x).trans ?_
  apply Finset.prod_congr rfl
  intro i _
  refine Eq.trans ?_ (W.seed_read position values (fields i))
  apply Finset.sum_congr rfl
  intro z _
  apply congrArg ((W.seed position z).valued values).tensor
  funext p _
  exact reads i p

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridWitnessUse.lean
section

/-! # Reading a named exponent bit at its actual prewired seed-grid cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}

/-- Read one named local wire or external lane from its actual site incidence. -/
def readLane (v : N.Site) (a : ∀ e : {e : N.Edge // N.src e = v ∨ N.dst e = v}, Fin (N.width e.val) → Bool)
    (x : ∀ p : {p : P // N.attach p = v}, Fin (bits p.val) → Bool) : CellBox.Lane N v → Bool
  | .inl ⟨e,k⟩ => a e k
  | .inr ⟨p,k⟩ => x p k

/-- The Boolean table tested by a sparse rule at each fine site. -/
def guard (rules : ∀ v, Rule N v) (use : Port → Bool) : N.Tables Bool :=
  fun v a x => (rules v).passes (readLane v a x) use

/-- Changing embedding dimension preserves every truth table and unary lane. -/
def Rule.inDimension (D' : ℕ) {v : N.Site} : Rule N v → Rule (N.inDimension D') v
  | .truth f => .truth f
  | .unary l p => .unary l p

/-- At the same physical assignment, the dimension change preserves successful checks. -/
theorem Rule.passes_inDimension (D' : ℕ) {v : N.Site} (r : Rule N v) (read use) :
    (r.inDimension D').passes read use = r.passes read use := by cases r <;> rfl

variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- Read an arbitrary fine table at its true owner, restricting the hidden and
public wires to those incident to that fine site. -/
noncomputable def ownerRead {A : Type*} (table : N.Tables A) (v : N.Site)
    (a : {q : Q // src q = cell v ∨ dst q = cell v} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = cell v}, Fin (bits p.val) → Bool) : A :=
  fineFactor cell table (cell v) (hidden _) ⟨v,rfl⟩
    (fun e i => a ⟨packing.channel e.val, e.property.imp
      ((packing.src_eq e.val).trans) ((packing.dst_eq e.val).trans)⟩ (packing.address ⟨e.val,i⟩).2) x

variable {b : ℕ} {Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (words : PowerWords Team Param Gadget b N tags)

/-- A passing check on the restricted fine assignment identifies the reported
bit with the public table's selected bit at the corresponding cell. -/
theorem report_at_grid_owner (slot : PowerSlot Team Param b) (check : N.Tables Bool)
    (reported : Bool) (original : ∀ a x, check (words.site slot) a x = true →
      reported = words.selected (words.site slot) a x slot) (a x)
    (hp : conditionedGridTags cell position packing tags hidden (cell (words.site slot)) a x ≠ 0)
    (ok : ownerRead cell position hidden packing check (words.site slot) a x = true) :
    reported = (words.gridWords cell position hidden packing).selected (cell (words.site slot)) a x slot := by
  rw [PowerWords.grid_owner_selected words cell position hidden packing slot a x hp]
  exact original _ _ ok

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (report : WeightSites n g r d → Port)

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance witnessUseDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- The sparse rule at an original site of the actual prewired witness. -/
noncomputable def originalRule (v : (wiredFine G d D W.trees).Site) : Rule (wiredFine G d D W.trees) v :=
  (verifierRule (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) BooleanLayout.powerWeight report v).inDimension D

/-- Every actual prewired unary report whose fine-site check passes agrees with
the precise selected bit of the chosen private seed term, for both Boolean values. -/
theorem seed_report (z : W.Hidden position) (j : WeightSites n g r d) (use : Port → Bool) (a x)
    (hp : W.seedTags (Gadget := Gadget) position z ((W.seedWords (Gadget := Gadget) position z).site ((),j)) a x ≠ 0)
    (ok : ownerRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      (guard (routedRule (wiredFine G d D W.trees) (wireRoutes position W.route) (W.originalRule report)) use)
      (.inl ((W.finePowerSites (Gadget := Gadget)).site ((),j))) a x = true) :
    use (report j) = (W.seedWords (Gadget := Gadget) position z).selected ((W.seedWords (Gadget := Gadget) position z).site ((),j)) a x ((),j) := by
  let M := wiredFine G d D W.trees
  let paths := wireRoutes position W.route
  let sites := W.finePowerSites (Gadget := Gadget)
  apply report_at_grid_owner (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
    (sites.subdivision paths).toWords ((),j) _ (use (report j)) _ a x hp ok
  intro wire port passing
  let read : CellBox.Lane (M.subdivide paths) (.inl (sites.site ((),j))) → Bool :=
    readLane _ wire port
  apply report_at_routed_source M paths sites (W.originalRule report) ((),j) (report j) use _ read passing
  intro old good
  let vr := verifierRule (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) BooleanLayout.powerWeight report
    (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j)
  have good' : vr.passes old use = true := (Rule.passes_inDimension D vr old use).symm.trans good
  have hn := reported_selected (Gadget := Gadget) (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) report j
    (fun e k => old (.inl ⟨e,k⟩)) (fun p k => old (.inr ⟨p,k⟩)) use
  apply hn
  change vr.passes _ use = true
  convert! good' using 1
  apply congrArg (fun read => vr.passes read use)
  funext l
  rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> rfl

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridWitnessIDs.lean
section

/-! # Original seed verifier terms carry no replacement gadget identifiers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing ParseBatch VPVNP.BooleanTranscript
open scoped BigOperators Classical
variable {Param Gadget : Type}

/-- A finite product of entries with empty gadget vectors still has an empty
gadget vector, also when the product rejects. -/
theorem product_no_gadgets {I : Type} [Fintype I] (f : I → Entry Param Gadget)
    (h : ∀ i, (counters (f i)).2 = 0) : (counters (∏ i, f i)).2 = 0 := by
  by_cases hp : ∏ i, f i = 0
  · rw [hp]; rfl
  · rw [counters_prod f (fun i => Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ _)),counters_passed]
    simp [h]

/-- Every old site of the Boolean verifier is an ordinary check or a parameter
unary. Both have zero replacement gadget count. -/
theorem powerTags_no_gadgets {X W : Type} [Fintype X] [Fintype W] [Fintype Param] {s b : ℕ}
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W) (v a x) :
    (counters (BooleanLayout.powerTags (Gadget := Gadget) c weighted v a x)).2 = 0 := by
  unfold BooleanLayout.powerTags
  split
  · unfold unary
    dsimp only
    split <;> rfl
  · split <;> rfl

variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {tags : N.Tables (Entry Param Gadget)}

/-- Subdivision preserves empty gadget counts at every original site and creates
only ordinary equality checks at the inserted vertices. -/
theorem subdivide_no_gadgets (routes : N.WireRoutes) (h : ∀ v a x, (counters (tags v a x)).2 = 0)
    (v a x) : (counters (N.subdivideTables routes tags v a x)).2 = 0 := by
  rcases v with old | eq
  · exact h old _ _
  · dsimp only [Network.subdivideTables]
    split <;> rfl

variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- Hidden-word conditioning, site multiplication, unpacking and zero padding
preserve the empty gadget vector for every seed cell entry. -/
theorem conditioned_no_gadgets (h : ∀ v a x, (counters (tags v a x)).2 = 0) (v a x) :
    (counters (conditionedGridTags cell position packing tags hidden v a x)).2 = 0 := by
  unfold conditionedGridTags paddedFactor
  split
  · apply product_no_gadgets
    intro fine
    exact h fine.val _ _
  · rfl

/-- Each copy of the initial checker has the same empty gadget-ID list.
Concatenating the physical lanes of the bottom bundle preserves that fact. -/
theorem repeat_no_gadgets {copies : ℕ} (terms : Fin copies → N.Tables (Entry Param Gadget))
    (h : ∀ i v a x, (counters (terms i v a x)).2 = 0) (v a x) :
    (counters (repeatedTags terms v a x)).2 = 0 :=
  product_no_gadgets _ (fun i => h i v _ _)

end Diagonal.CellEntries

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type}

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance witnessIDsDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- Concrete base case of gadget accounting for the actual fixed seed grid. -/
theorem seed_no_gadgets (z : W.Hidden position) (v a x) :
    (counters (W.seedTags (Gadget := Gadget) position z v a x)).2 = 0 :=
  conditioned_no_gadgets (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
    (subdivide_no_gadgets (wireRoutes position W.route)
      (powerTags_no_gadgets (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d))) v a x

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridOwnerBank.lean
section

/-! # Physical private bank addresses of the chosen grid term's fine assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {Cell Q : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)
    {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Public supplied cable subwords and external inputs in one actual private cell. -/
noncomputable def publicWords (c : Cell) (a : {q : Q // src q = c ∨ dst q = c} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) :
    ∀ u : Supplied N cell c, Fin (suppliedWidth N cell c u) → Bool
  | .inl e, i => a ⟨packing.channel e.val, e.property.imp
        ((packing.src_eq e.val).trans) ((packing.dst_eq e.val).trans)⟩ (packing.address ⟨e.val,i⟩).2
  | .inr p, i => x p i

/-- The actual one-copy storage of the chosen seed term: guessed internal words,
followed by the corresponding actual public boundary subwords. -/
noncomputable def physicalBits (c : Cell) (a : {q : Q // src q = c ∨ dst q = c} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) : Fin (stride N cell c) → Bool :=
  copyBits N cell c ((guessedWords N cell c edgeID).symm (hidden c))
    ((suppliedWords N cell c edgeID portID).symm (publicWords cell position packing c a x))

/-- Each address read by the actual sparse fine-site descriptor sees precisely
the wire or argument named by the fixed grid term at that vertex. -/
theorem accepts_ownerRead (rules : ∀ v, Rule N v) (v : N.Site) (a x) (bank : ℕ → Bool) (off copy : ℕ)
    (aligned : ∀ i, bank (off+i.val) = physicalBits cell position hidden packing edgeID portID (cell v) a x i) :
    accepts N cell (cell v) edgeID portID ⟨v,rfl⟩ bank off copy (rules v) =
      ownerRead cell position hidden packing (guard rules (fun p => bank (p.atBit copy 0))) v a x := by
  let c := cell v
  let values := publicWords cell position packing c a x
  let gs := (guessedWords N cell c edgeID).symm (hidden c)
  let xs := (suppliedWords N cell c edgeID portID).symm values
  have gx (e : N.InsideEdge cell c) (k : Fin (N.width e.val)) :
      guessedWords N cell c edgeID gs e k = hidden c e k :=
    congrFun (congrFun ((guessedWords N cell c edgeID).apply_symm_apply (hidden c)) e) k
  have sx (u : Supplied N cell c) (k : Fin (suppliedWidth N cell c u)) :
      xs (suppliedOrdinal N cell c edgeID portID u k) = values u k :=
    congrFun (congrFun ((suppliedWords N cell c edgeID portID).apply_symm_apply values) u) k
  rw [accepts_passes]
  unfold ownerRead fineFactor guard
  apply congrArg (fun read => (rules v).passes read (fun p => bank (p.atBit copy 0)))
  funext l
  rw [aligned]
  rcases l with ⟨e,k⟩ | ⟨p,k⟩
  · simp only [physicalBits,lane,copyBits,Equiv.symm_apply_apply,readLane]
    by_cases h : cell (N.src e.val) = cell (N.dst e.val)
    · simp only [wire,h,dite_true]
      apply gx
    · simp only [wire,h,dite_false,Sum.elim_inr]
      exact sx (.inl _) _
  · simp only [physicalBits,lane,copyBits,Equiv.symm_apply_apply,Sum.elim_inr,readLane,port]
    exact sx (.inr _) _

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type}

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance ownerBankDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- All true fine verifier sites, including the equality sites on its chosen paths. -/
noncomputable abbrev routedFine := (wiredFine G d D W.trees).subdivide (wireRoutes position W.route)

/-- The named physical weight vertex remains an original site after subdivision. -/
noncomputable abbrev routedPowerSite (j : WeightSites n g r d) : (W.routedFine position).Site :=
  .inl (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j)

/-- The exact sparse Boolean and unary rules on the retained physical fine vertices. -/
noncomputable abbrev routedRules (report : WeightSites n g r d → Port) :=
  routedRule (wiredFine G d D W.trees) (wireRoutes position W.route) (W.originalRule report)

/-- Reading the physical report lane of a passing sparse site gives exactly the
selected bit of the corresponding named seed term. The fine data slab can start
at any offset in the surrounding bank, for any copy. -/
theorem seed_report_bank (z : W.Hidden position) (report : WeightSites n g r d → Port) (j : WeightSites n g r d)
    {m p : ℕ} (edgeID : (W.routedFine position).Edge ↪ Fin m) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p)
    (bank : ℕ → Bool) (off copy : ℕ) (a x)
    (hp : W.seedTags (Gadget := Gadget) position z ((W.seedWords (Gadget := Gadget) position z).site ((),j)) a x ≠ 0)
    (aligned : ∀ i, bank (off+i.val) = physicalBits (cell position W.route) position z
      (routedPacking position W.route (fun _ => le_rfl)) edgeID portID (cell position W.route (W.routedPowerSite position j)) a x i)
    (ok : accepts (W.routedFine position) (cell position W.route) (cell position W.route (W.routedPowerSite position j))
      edgeID portID ⟨W.routedPowerSite position j,rfl⟩ bank off copy (W.routedRules position report (W.routedPowerSite position j)) = true) :
    bank ((report j).atBit copy 0) =
      (W.seedWords (Gadget := Gadget) position z).selected ((W.seedWords (Gadget := Gadget) position z).site ((),j)) a x ((),j) :=
  W.seed_report position report z j (fun p => bank (p.atBit copy 0)) a x hp
    ((accepts_ownerRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      edgeID portID (W.routedRules position report) (W.routedPowerSite position j) a x bank off copy aligned).symm.trans ok)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridAlive.lean
section

/-! # Exact survival criterion for private Boolean and unary seed-grid factors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries ParseBatch VPVNP.BooleanTranscript
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}

/-- The Boolean gate check of a sparse verifier factor. A polynomial unary
contributes a monomial on either physical bit. -/
def Rule.base {v : N.Site} : Rule N v → (CellBox.Lane N v → Bool) → Bool
  | .truth f, read => f read
  | .unary _ _, _ => true

/-- Report consistency of a sparse factor, separated from the ordinary gate test. -/
def Rule.reportOK {v : N.Site} : Rule N v → (CellBox.Lane N v → Bool) → (Port → Bool) → Bool
  | .truth _, _, _ => true
  | .unary l p, read, use => read l == use p

/-- A physical sparse check passes precisely when the gate and report tests pass. -/
theorem Rule.passes_iff {v : N.Site} (r : Rule N v) (read use) :
    r.passes read use = true ↔ r.base read = true ∧ r.reportOK read use = true := by
  cases r <;> simp [Rule.passes,Rule.base,Rule.reportOK]

/-- The verifier's tagged polynomial entry survives exactly the original Boolean
base test. A selected or unselected parameter unary always survives. -/
theorem verifier_alive {X W Param Gadget : Type} [Fintype X] [Fintype W] [Fintype Param] {s b : ℕ}
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W) (report : Param × Fin b → Port)
    (v : (BooleanLayout.layout c weighted).Site) (read : CellBox.Lane (BooleanLayout.layout c weighted).network v → Bool) :
    CellBox.localRow (BooleanLayout.layout c weighted).network (BooleanLayout.powerTags (Gadget := Gadget) c weighted) v read ≠ 0 ↔
      (verifierRule c weighted BooleanLayout.powerWeight report v).base read = true := by
  by_cases h : ∃ j, BooleanLayout.weightSite c weighted j = v
  · simp only [CellBox.localRow,BooleanLayout.powerTags,verifierRule,h,dite_true,Rule.base]
    unfold unary
    split <;> simp [passed]
  · simp only [CellBox.localRow,BooleanLayout.powerTags,verifierRule,h,dite_false,Rule.base]
    split <;> simp_all

variable {Param Gadget : Type*} (routes : N.WireRoutes)
    (tags : N.Tables (Entry Param Gadget)) (rules : ∀ v, Rule N v)

/-- Replacing each edge by equality hops preserves the base survival test and
gives the physical equality test at every newly inserted vertex. -/
theorem routed_alive (h : ∀ v read, CellBox.localRow N tags v read ≠ 0 ↔ (rules v).base read = true)
    (v : (N.subdivide routes).Site) (read : CellBox.Lane (N.subdivide routes) v → Bool) :
    CellBox.localRow (N.subdivide routes) (N.subdivideTables routes tags) v read ≠ 0 ↔
      (routedRule N routes rules v).base read = true := by
  rcases v with old | hop
  · rw [routed_local_row N routes tags old read,h]
    cases hr : rules old <;> simp [routedRule,hr,Rule.base]
  · dsimp only [CellBox.localRow,Network.subdivideTables,routedRule,Rule.base]
    rw [decide_eq_true_eq,← funext_iff]
    split <;> simp_all <;> assumption

/-- Pointwise truth tables for the gates alone and for their auxiliary report comparisons. -/
def baseTable : N.Tables Bool := fun v a x => (rules v).base (readLane v a x)

/-- Report comparison on the original physically selected bit, independent of the
Boolean part of a verifier site's check. -/
def reportTable (use : Port → Bool) : N.Tables Bool := fun v a x => (rules v).reportOK (readLane v a x) use

variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- Read a fine factor inside a specified cell of the padded grid, on the chosen
private words and the genuinely supplied external cable subwords. -/
noncomputable def cellRead {A : Type*} (table : N.Tables A) (c : Cell) (v : {v : N.Site // cell v = c})
    (a : {q : Q // src q = c ∨ dst q = c} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) : A :=
  fineFactor cell table c (hidden c) v (fun e i => publicWords cell position packing c a x (.inl e) i) x

/-- On a chosen hidden assignment, the grid tag survives exactly when padding is
zero and every Boolean base guard in the cell passes. -/
theorem cell_alive (h : ∀ v read, CellBox.localRow N tags v read ≠ 0 ↔ (rules v).base read = true) (c a x) :
    conditionedGridTags cell position packing tags hidden c a x ≠ 0 ↔
      padOK packing c a x ∧ ∀ v, cellRead cell position hidden packing (baseTable rules) c v a x = true := by
  by_cases hp : padOK packing c a x
  · simp only [conditionedGridTags,paddedFactor,hp,ite_true,true_and,unpackFactor,conditionedCellTags]
    rw [Finset.prod_ne_zero_iff]
    simp only [Finset.mem_univ,true_implies]
    apply forall_congr'
    intro v
    exact h v.val (readLane v.val _ _)
  · simp [conditionedGridTags,paddedFactor,hp]

omit [Fintype Q] in
/-- When all live report comparisons agree with their designated unary bit,
the full sparse checks coincide exactly with the gate tests. -/
theorem cell_checks (use : Port → Bool) (c a x)
    (h : ∀ v, cellRead cell position hidden packing (reportTable rules use) c v a x = true) :
    (∀ v, cellRead cell position hidden packing (guard rules use) c v a x = true) ↔
      ∀ v, cellRead cell position hidden packing (baseTable rules) c v a x = true := by
  apply forall_congr'
  intro v
  exact (Rule.passes_iff (rules v.val) _ use).trans (and_iff_left (h v))

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridWitnessAlive.lean
section

/-! # Successful seed terms are precisely the passing physically stored rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {Cell Q : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)
    {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Every site of a given cell reads the correct sparse descriptor from the same
physical assignment slab. -/
theorem accepts_cellRead (rules : ∀ v, Rule N v) (c : Cell) (v : {v : N.Site // cell v = c})
    (a x) (bank : ℕ → Bool) (off copy : ℕ)
    (aligned : ∀ i, bank (off+i.val) = physicalBits cell position hidden packing edgeID portID c a x i) :
    accepts N cell c edgeID portID v bank off copy (rules v.val) =
      cellRead cell position hidden packing (guard rules (fun p => bank (p.atBit copy 0))) c v a x := by
  rcases v with ⟨v,rfl⟩
  exact accepts_ownerRead cell position hidden packing edgeID portID rules v a x bank off copy aligned

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (report : WeightSites n g r d → Port)

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance aliveDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- Survival of the chosen term of the actual prewired seed grid is equivalent
to zero at every unused cable lane and success of every Boolean base guard. -/
theorem seed_alive (z : W.Hidden position) (c a x) :
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔
      padOK (routedPacking position W.route (fun _ => le_rfl)) c a x ∧
      ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
        (baseTable (W.routedRules position report)) c v a x = true := by
  apply cell_alive _ _ _ _ _ _
  apply routed_alive
  intro v read
  have ha := verifier_alive (Gadget := Gadget) (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) report v read
  unfold originalRule
  cases h : verifierRule (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) BooleanLayout.powerWeight report v <;>
    rw [h] at ha <;> exact ha

/-- When the report lanes are assigned to the true unary bits, the seed term
survives exactly when every actual full sparse site check and padding check passes. -/
theorem seed_alive_checked (z : W.Hidden position) (use : Port → Bool) (c a x)
    (correct : ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      (reportTable (W.routedRules position report) use) c v a x = true) :
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔
      padOK (routedPacking position W.route (fun _ => le_rfl)) c a x ∧
      ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
        (guard (W.routedRules position report) use) c v a x = true := by
  apply (W.seed_alive (Gadget := Gadget) position report z c a x).trans
  exact and_congr_right' (cell_checks (W.routedRules position report) (cell position W.route) position z
    (routedPacking position W.route (fun _ => le_rfl)) use c a x correct).symm

/-- The same exact criterion on the sparse verifier's physical bank, at arbitrary
copy and offset. It applies before any gadget coefficients are specialized. -/
theorem seed_alive_bank (z : W.Hidden position) {m p : ℕ} (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (bank : ℕ → Bool) (off copy : ℕ) (c a x)
    (aligned : ∀ i, bank (off+i.val) = physicalBits (cell position W.route) position z
      (routedPacking position W.route (fun _ => le_rfl)) edgeID portID c a x i)
    (correct : ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      (reportTable (W.routedRules position report) (fun p => bank (p.atBit copy 0))) c v a x = true) :
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔
      padOK (routedPacking position W.route (fun _ => le_rfl)) c a x ∧
      ∀ v, accepts (W.routedFine position) (cell position W.route) c edgeID portID v bank off copy
        (W.routedRules position report v.val) = true := by
  apply (W.seed_alive_checked (Gadget := Gadget) position report z _ c a x correct).trans
  exact and_congr_right' (forall_congr' fun v => (congrArg (· = true)
    (accepts_cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      edgeID portID (W.routedRules position report) c v a x bank off copy aligned)).symm.to_iff)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEpochTransport.lean
section

/-! # Tagged initial wire subdivision and the flat batch numbering between epochs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Adaptive Packing
open scoped BigOperators Classical

variable {D k b : ℕ} {P Team Team' Param Gadget : Type} [Fintype Team] [Fintype Team']
    [Fintype Param] {bits : P → ℕ} {N : Network D P bits}
    {tags : N.Tables (Entry Param Gadget)}

namespace PowerWords

/-- Renumbering the batch labels does not change a single polynomial factor. -/
noncomputable def relabel (w : PowerWords Team Param Gadget b N tags) (batch : Team' ≃ Team) :
    PowerWords Team' Param Gadget b N tags where
  site s := w.site (batch s.1, s.2)
  selected v z x s := w.selected v z x (batch s.1,s.2)
  located v z x s h := w.located v z x (batch s.1,s.2) h
  exact v z x := by
    refine (w.exact v z x).trans ?_
    exact Fintype.sum_equiv (batch.symm.prodCongr (Equiv.refl (Param × Fin b))) _ _
      (fun s => by simp [slotPower])

/-- At a subdivision vertex, only the retained original sites read a
power word. Every new site is an equality check with zero exponents. -/
noncomputable def subdivide (w : PowerWords Team Param Gadget b N tags) (routes : Network.WireRoutes N) :
    PowerWords Team Param Gadget b (N.subdivide routes) (N.subdivideTables routes tags) where
  site s := Sum.inl (w.site s)
  selected := by
    rintro (old | new) z x s
    · exact decide (N.subdivideTables routes
        (fun v a y => if w.selected v a y s then (1 : ℕ) else 0) (.inl old) z x ≠ 0)
    · exact false
  located v z x s h := by
    rcases v with old | new
    · change decide ((if w.selected old _ _ s then (1:ℕ) else 0) ≠ 0) = true at h
      have pass (bit : Bool) : decide ((if bit then (1:ℕ) else 0) ≠ 0) = true → bit = true := by
        cases bit <;> simp
      exact congrArg Sum.inl (w.located old _ _ s (pass _ h))
    · contradiction
  exact v z x := by
    rcases v with old | new
    · refine (w.exact old _ _).trans ?_
      apply Finset.sum_congr rfl
      intro s _
      change slotPower s (w.selected old _ _ s) =
        slotPower s (decide ((if w.selected old _ _ s then (1:ℕ) else 0) ≠ 0))
      cases w.selected old _ _ s <;> rfl
    · change (counters (if _ then (1 : Entry Param Gadget) else 0)).1 = ∑ s, slotPower s false
      rw [guard_noPower]
      simp

end PowerWords

namespace Tracked

/-- Install the actual initial subdivision used by the physical epoch. -/
noncomputable def subdivide (t : Tracked Team Param Gadget b N) (routes : Network.WireRoutes N) :
    Tracked Team Param Gadget b (N.subdivide routes) :=
  ⟨N.subdivideTables routes t.tags, t.words.subdivide routes⟩

/-- Subdivision commutes with interpretation, including at all added Boolean guards. -/
theorem subdivide_tensor {E : Type*} [CommSemiring E]
    (t : Tracked Team Param Gadget b N) (routes : Network.WireRoutes N)
    (values : Gadget → E) (x : Ports bits) :
    ((t.subdivide routes).valued values).tensor x = (t.valued values).tensor x := by
  refine Eq.trans ?_ (N.value_subdivide routes (t.valued values).table x)
  apply congrArg (fun T : (N.subdivide routes).Tables (MvPolynomial Param E) => (N.subdivide routes).value T x)
  funext v z y
  rcases v with old | new
  · rfl
  · change interpret values (if _ then 1 else 0) = (if _ then 1 else 0)
    split <;> simp_all

variable {steps : ℕ} {M : Network D (Port k P steps) (width bits k steps)}

/-- The flat child numbering of the public input and output fields. Sites
and internal wires are identical, so only the external slot reads change. -/
noncomputable def flat (t : Tracked Team Param Gadget b M) :
    Tracked Team Param Gadget b (flattenPack steps (⟨M,t.tags⟩ : Pack D _ _ (Entry Param Gadget))).layout := by
  let selected := (flattenPack steps (⟨M,t.words.selected⟩ : Pack D _ _ (PowerSlot Team Param b → Bool))).table
  exact ⟨(flattenPack steps (⟨M,t.tags⟩ : Pack D _ _ (Entry Param Gadget))).table,
    ⟨t.words.site, selected, fun v _ _ w h => t.words.located v _ _ w h, fun v _ _ => t.words.exact v _ _⟩⟩

/-- Every free slot still names its own original copy after flattening the pack. -/
theorem flat_tensor {E : Type*} [CommSemiring E] (t : Tracked Team Param Gadget b M)
    (values : Gadget → E) (x : Ports (fun q : Fin (k^steps) × P => bits q.2)) :
    (t.flat.valued values).tensor x = (t.valued values).tensor (nestedPorts bits k steps x) := rfl

end Tracked
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryPhysicalCodec.lean
section

/-! # Fixed public words for the measured physical shortening steps

The guess pins at a stage are addressed by deck tile, relative bin, identity
term and bit position. Given the actual child states, the matched block
counts determine which settings of these pins are valid. Every valid setting
recovers the unique physical summand and the associated successor state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Physical

open Shortening Shortening.Adaptive Packing BankCircuit Crossing Cover VPVNP.VerifierNetwork
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)

/-- Absolute addresses of the canonical seed bins at this physical round. -/
abbrev Seed (I : Type) {b : ℕ} (B : Fin b → Type) (depth : ℕ → ℕ) (i : Fin b) :=
  (I → Deck (depth (i.val+1)+1)) × B i

/-- The computed number of complete crossing blocks at a seed after the actual
children are combined and their bins are measured. -/
noncomputable def matchedBlocks (i : Fin b) (c : Fin k → A i.val) : Seed I B depth i → ℕ :=
  SeedIntervals.blocks (parallelPacks fun j => (view i.val (c j)).pack).layout
    (F.step i c).bin (F.step i c).perm m

/-- The fixed public word widths fit the matched block count at each physical node. -/
def Fits (w : ℕ → ℕ) : Prop := ∀ i c a, matchedBlocks F i c a < 2^w i.val

/-- Every count fits if the child network's combined cable widths fit. The paper
uses the descriptor and expanded-weight bounds to allocate this binary word. -/
theorem fits_of_widths {w : ℕ → ℕ} (hm : 0 < m) (hw : ∀ (i : Fin b) (c : Fin k → A i.val),
    let p := parallelPacks fun j => (view i.val (c j)).pack
    (∑ z, p.layout.width z) < 2^w i.val) : Fits F w := by
  intro i c a
  let p := parallelPacks fun j => (view i.val (c j)).pack
  have hd := CombiningStep.blocks_le_donor p (F.step i c).bin (F.step i c).perm hm a
  apply hd.trans_lt
  rw [SeedIntervals.count_eq_sum]
  apply lt_of_le_of_lt _ (hw i c)
  exact Finset.sum_le_sum fun z _ => by split <;> first | exact le_rfl | exact Nat.zero_le _

/-- Public relative bin labels, extended by an empty type beyond the prepared stages. -/
def RelativeAt {b : ℕ} (B : Fin b → Type) (j : ℕ) : Type :=
  if h : j < b then B ⟨j,h⟩ else Empty

instance relativeFintype {b : ℕ} (B : Fin b → Type) [∀ i, Fintype (B i)] (j : ℕ) :
    Fintype (RelativeAt B j) := by unfold RelativeAt; split <;> infer_instance

private def relativeEquiv (i : Fin b) : RelativeAt B i.val ≃ B i :=
  Equiv.cast (dite_eq_left i.isLt)

/-- All guess pins of one node, with the count of terms fixed by the paid identity. -/
abbrev Pin (I : Type) {b : ℕ} (B : Fin b → Type) (depth : ℕ → ℕ)
    (terms : ℕ) (w : ℕ → ℕ) (j : ℕ) :=
  ((I → Deck (depth (j+1)+1)) × RelativeAt B j) × Fin terms × Fin (w j)

/-- Static bit address of one physical seed's term-count word. -/
def guessPin (w : ℕ → ℕ) (i : Fin b) (a : Seed I B depth i) (t : Fin e.count)
    (l : Fin (w i.val)) : Pin I B depth e.count w i.val :=
  ((a.1,(relativeEquiv i).symm a.2),t,l)

/-- Physical stage pins and finite-round history pins differ only by the
extension of the relative-bin family outside the prepared depth. -/
def pinEquiv (w : ℕ → ℕ) (i : Fin b) :
    (Seed I B depth i × Fin e.count × Fin (w i.val)) ≃ Pin I B depth e.count w i.val :=
  ((Equiv.refl _).prodCongr (relativeEquiv i).symm).prodCongr (Equiv.refl _)

omit [NeZero D] [Fintype I] [∀ i, Fintype (B i)] in
/-- The history bit addressed by a physical triple is the bit at the actual guess pin. -/
theorem pinEquiv_apply (w : ℕ → ℕ) (i : Fin b) (a : Seed I B depth i)
    (t : Fin e.count) (l : Fin (w i.val)) :
    pinEquiv (e := e) w i (a,t,l) = guessPin (e := e) w i a t l := rfl

/-- Uncurrying the static public pins recovers the exact histogram words
checked by the bank circuit. -/
def fields (w : ℕ → ℕ) (i : Fin b) :
    (Pin I B depth e.count w i.val → Bool) ≃ HistogramBits e (A := Seed I B depth i) (w i.val) where
  toFun x a t l := x (guessPin (e := e) w i a t l)
  invFun x j := x (j.1.1,relativeEquiv i j.1.2) j.2.1 j.2.2
  left_inv x := by funext ⟨⟨a,s⟩,t,l⟩; simp [guessPin]
  right_inv x := by funext ⟨a,s⟩ t l; simp [guessPin]

/-- The exact bijection of the bank guard specializes to the actual dependent
choice type of the physical tree at this child tuple. -/
noncomputable def indices {w : ℕ → ℕ} (hw : Fits F w) (i : Fin b) (c : Fin k → A i.val) :
    {u : HistogramBits e (A := Seed I B depth i) (w i.val) // Accepted e (matchedBlocks F i c) u} ≃
      (F.system.choose i.val i.isLt c).Index :=
  branches e (matchedBlocks F i c) (hw i c)

/-- Encode the physical step's actual histogram choices on fixed, child-independent
pins. This codec can be used directly by the full adaptive tree. -/
noncomputable def codec {w : ℕ → ℕ} (hw : Fits F w) :
    Codec F.system (Pin I B depth e.count w) where
  word j hj c q := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,hj⟩).symm
    ((indices F hw ⟨j,hj⟩ c).symm q).val
  injective j hj c := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,hj⟩).symm.injective.comp
    (Subtype.val_injective.comp (indices F hw ⟨j,hj⟩ c).symm.injective)

/-- The local encoder image is exactly the guard on the *computed* matched
sizes. Thus even invalid guesses and empty seeds have fixed semantics. -/
theorem word_image {w : ℕ → ℕ} (hw : Fits F w) (i : Fin b) (c : Fin k → A i.val)
    (x : Pin I B depth e.count w i.val → Bool) :
    (∃ q, (codec F hw).word i.val i.isLt c q = x) ↔
      Accepted e (matchedBlocks F i c) (fields (e := e) w i x) := by
  let f := fields (I := I) (B := B) (depth := depth) (e := e) w i
  let ix := indices F hw i c
  constructor
  · rintro ⟨q,rfl⟩
    change Accepted e (matchedBlocks F i c) (f (f.symm (ix.symm q).val))
    exact (f.apply_symm_apply _).symm ▸ (ix.symm q).property
  · intro hx
    let u := (⟨f x,hx⟩ : {v // Accepted e (matchedBlocks F i c) v})
    refine ⟨ix u,?_⟩
    change f.symm (ix.symm (ix u)).val = x
    rw [ix.symm_apply_apply]
    exact f.symm_apply_apply x

/-- Feed the matched-size wires and the public guess wires to the physical bank guard.
At each child tuple, simultaneous success of its seed flags is precisely membership
in the local codec's image. The new gates include one real count checker per seed. -/
theorem exists_image_checks {w : ℕ → ℕ} (hw : Fits F w) (i : Fin b)
    {σ : Type*} [Fintype σ] (source : Frame σ (Seed I B depth i × Option (Fin e.count) × Fin (w i.val))) :
    ∃ f : Frame σ (Seed I B depth i),
      f.size ≤ source.size + 1 + Fintype.card (Seed I B depth i) * guardBudget e.count (w i.val) ∧
      ∀ (x : σ → Bool) (c : Fin k → A i.val) (g : Pin I B depth e.count w i.val → Bool),
        (∀ a, ParseBatchSort.value (fun l => source.eval x (a,none,l)) = matchedBlocks F i c a) →
        (∀ a t l, source.eval x (a,some t,l) = fields (e := e) w i g a t l) →
        ((∀ a, f.eval x a = true) ↔ ∃ q, (codec F hw).word i.val i.isLt c q = g) := by
  obtain ⟨f,hs,he⟩ := exists_checks e (w i.val) source
  refine ⟨f,hs,?_⟩
  intro x c g hm hg
  rw [he x, word_image F hw]
  rw [funext hm, funext fun a => funext fun t => funext (hg a t)]

/-- Accepted local words reconstruct the genuine successor pack, including
its tensor, charged wire length, and midpoint concentration. -/
theorem decoded_state {w : ℕ → ℕ} (hw : Fits F w) (i : Fin b) (c : Fin k → A i.val)
    (u : {v : HistogramBits e (A := Seed I B depth i) (w i.val) // Accepted e (matchedBlocks F i c) v}) :
    let q := indices F hw i c u
    let state := view (i.val+1) ((F.system.choose i.val i.isLt c).term q)
    let pack := (F.step i c).result e q
    state.pack.tensor = pack.pack.tensor ∧ state.length = pack.length ∧
      state.concentration = pack.concentration := by
  let q := indices F hw i c u
  exact ⟨funext (F.tensor i c q),F.length i c q,F.concentration i c q⟩

end PackedHistoryCircuit.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryCapacity.lean
section

/-! # Restricting adaptive histories to their physical capacity invariant

Taking a subtype of the child states lets the encoder bound its words only
on admissible packs. For any fixed tuple of admissible leaves, the restricted
and original trees contain exactly the same profile choices, with identical
output states after forgetting the proofs of the capacity invariant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Capacity

open Shortening Shortening.Adaptive Packing

variable {k b : ℕ} {A : ℕ → Type*}

/-- The next physical state satisfies its bound for every term above bounded children. -/
def Closed (S : System k b A) (good : ∀ n, A n → Prop) : Prop :=
  ∀ j (hj : j < b) (c : Fin k → A j), (∀ i, good j (c i)) →
    ∀ u, good (j+1) ((S.choose j hj c).term u)

/-- Restrict only the states. Every local profile index, including multiplicities
of equal output states, is retained. -/
def restrict (S : System k b A) (good : ∀ n, A n → Prop) (closed : Closed S good) :
    System k b (fun n => {x // good n x}) where
  choose j hj c :=
    let old := S.choose j hj (fun i => (c i).val)
    ⟨old.Index,old.finite,fun u => ⟨old.term u,closed j hj _ (fun i => (c i).property) u⟩⟩

/-- Forget the capacity proofs on the original input leaves. -/
def eraseLeaves {X : Type*} {p : X → Prop} : (n : ℕ) → Leaves k {x // p x} n → Leaves k X n
  | 0, x => x.val
  | n+1, x => fun i => eraseLeaves n (x i)

/-- Admissible original leaves can be supplied directly to the restricted system. -/
def liftLeaves {X : Type*} {p : X → Prop} :
    (n : ℕ) → (x : Leaves k X n) → allLeaves p n x → Leaves k {x // p x} n
  | 0, x, h => ⟨x,h⟩
  | n+1, x, h => fun i => liftLeaves n (x i) (h i)

/-- Forgetting the capacity proofs recovers the supplied input tuple exactly. -/
theorem erase_lift {X : Type*} {p : X → Prop} (n : ℕ) (x : Leaves k X n) (h : allLeaves p n x) :
    eraseLeaves n (liftLeaves n x h) = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun i => ih (x i) (h i)

private def transport (S : System k b A) {j : ℕ} (hj : j < b)
    {c c' : Fin k → A j} (h : c = c') :
    (S.choose j hj c).Index ≃ (S.choose j hj c').Index :=
  h ▸ Equiv.refl _

private theorem term_transport (S : System k b A) {j : ℕ} (hj : j < b)
    {c c' : Fin k → A j} (h : c = c') (u : (S.choose j hj c).Index) :
    (S.choose j hj c').term (transport S hj h u) = (S.choose j hj c).term u := by
  subst c'
  rfl

/-- The restricted histories are in bijection with the original histories on these leaves.
Corresponding profiles retain exactly the same physical state at the root. -/
theorem history_equiv (S : System k b A) (good : ∀ n, A n → Prop) (closed : Closed S good)
    (n : ℕ) (hn : n ≤ b) (x : Leaves k {a // good 0 a} n) :
    ∃ E : ((restrict S good closed).histories n hn x).Index ≃
        (S.histories n hn (eraseLeaves n x)).Index,
      ∀ q, state n hn (eraseLeaves n x) (E q) =
        (state (S := restrict S good closed) n hn x q).val := by
  induction n with
  | zero => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | succ n ih =>
    let H := restrict S good closed
    have hj : n ≤ b := by omega
    have hl : n < b := by omega
    choose f hf using fun i : Fin k => ih hj (x i)
    let children := Equiv.piCongrRight f
    let old (p : ∀ i, (H.histories n hj (x i)).Index) :=
      fun i => (state (S := H) n hj (x i) (p i)).val
    let new (p : ∀ i, (S.histories n hj (eraseLeaves n (x i))).Index) :=
      fun i => state (S := S) n hj (eraseLeaves n (x i)) (p i)
    have childEq (p : ∀ i, (H.histories n hj (x i)).Index) : old p = new (children p) :=
      funext fun i => (hf i (p i)).symm
    let fiber (p : ∀ i, (H.histories n hj (x i)).Index) :=
      transport S hl (childEq p)
    let E := Equiv.sigmaCongr (β₁ := fun p => (S.choose n hl (old p)).Index) (β₂ := fun p => (S.choose n hl (new p)).Index) children fiber
    exact ⟨E,fun ⟨p,u⟩ => term_transport S hl (childEq p) u⟩

section Physical

open Crossing PackedHistoryCircuit.Physical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (good : ∀ n, A n → Prop) (closed : Closed F.system good)

/-- Run exactly the original placed program on the subtype of physically bounded states. -/
noncomputable def boundedProgram : Program (B := B) e
    (fun n (x : {a // good n a}) => view n x.val) where
  step i c := F.step i (fun a => (c a).val)
  advance i c q := ⟨F.advance i (fun a => (c a).val) q,
    closed i.val i.isLt _ (fun a => (c a).property) q⟩
  tensor i c q := F.tensor i (fun a => (c a).val) q
  length i c q := F.length i (fun a => (c a).val) q
  concentration i c q := F.concentration i (fun a => (c a).val) q

/-- The codec of the bounded physical program requires room only on admissible child tuples. -/
theorem boundedProgram_fits {w : ℕ → ℕ}
    (room : ∀ (i : Fin b) (c : Fin k → A i.val), (∀ a, good i.val (c a)) →
      ∀ s, matchedBlocks F i c s < 2^w i.val) : Fits (boundedProgram F good closed) w :=
  fun i c s => room i _ (fun a => (c a).property) s

/-- Applying the physical state restriction preserves every branch of the genuine
tensor expansion on the original leaf tuple, including its entire root state. -/
theorem boundedProgram_history_equiv (n : ℕ) (hn : n ≤ b) (x : Leaves k {a // good 0 a} n) :
    let R := (boundedProgram F good closed).system
    ∃ E : (R.histories n hn x).Index ≃ (F.system.histories n hn (eraseLeaves n x)).Index,
      ∀ q, state (S := F.system) n hn (eraseLeaves n x) (E q) =
        (state (S := R) n hn x q).val :=
  history_equiv F.system good closed n hn x

end Physical
end PackedHistoryCircuit.Capacity

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryOuterCapacity.lean
section

/-! # All genuine outer histories above a bounded bottom pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
open scoped Classical

variable {k T : ℕ} {A : ℕ → Type*}
    (epoch : ∀ t, (Fin k → A t) → ProfileSum (A (t+1)))
    (good : ∀ t, A t → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (bottom : {a // good 0 a})

private theorem erase_repeat {X : Type*} {p : X → Prop} (x : {a // p a}) (n : ℕ) :
    Capacity.eraseLeaves n (repeatLeaf k x n) = repeatLeaf k x.val n := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun _ => ih

/-- The public bounded-state verifier retains the entire original outer pack expansion.
The equivalence preserves the computed pack including its routing records. -/
theorem outer_bounded_indices :
    let S := Capacity.restrict (outerSystem T epoch) good closed
    let a := repeatLeaf k bottom T
    ∃ idx : (S.histories T le_rfl a).Index ≃ (packHistory bottom.val epoch T).Index,
      ∀ q, (packHistory bottom.val epoch T).term (idx q) = (state (S := S) T le_rfl a q).val := by
  intro S a
  have he := Capacity.history_equiv (outerSystem T epoch) good closed T le_rfl a
  rw [show Capacity.eraseLeaves T a = _ from erase_repeat bottom T] at he
  obtain ⟨f,hf⟩ := he
  exact ⟨f.trans (outerEquiv bottom.val epoch T le_rfl),fun q =>
    (outerEquiv_state bottom.val epoch T le_rfl (f q)).trans (hf q)⟩

variable {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {σ : Type*} [Fintype σ]
    (C : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (rep : Represents A W) (step : Steps k T W G)
    (ok : LocalCorrect C (fun j z a => rep j z a.val) step)
    (f : Frame σ (W 0)) (x : σ → Bool) (base : rep 0 (f.eval x) bottom.val)

include base in
private theorem leaf_repeated (n : ℕ) : LeafState (fun j z a => rep j z (a : {s // good j s}).val) x n
    (repeatLeaf k bottom n) (repeatLeaf k f n) := by
  induction n with
  | zero => exact base
  | succ n ih => exact fun _ => ih

/-- Fixed guessed bits above admissible leaves encode every original physical branch exactly
once, even when the mathematical factory accepts arbitrarily large packs on other inputs. -/
noncomputable def acceptedOuterBounded :
    (packHistory bottom.val epoch T).Index ≃
      {g : Slot k G T → Bool // flag step T le_rfl (repeatLeaf k f T) x g = true} :=
  (outer_bounded_indices epoch good closed bottom).choose.symm.trans
    (acceptedEquiv C (fun j z a => rep j z a.val) step ok T le_rfl _ _ x (leaf_repeated good bottom rep f x base T))

/-- On the accepted word for a genuine branch the circuit yields its original routed pack. -/
theorem acceptedOuterBounded_state (q : (packHistory bottom.val epoch T).Index) :
    rep T (output step T le_rfl (repeatLeaf k f T) x
      ((acceptedOuterBounded epoch good closed bottom C rep step ok f x base q).val))
      ((packHistory bottom.val epoch T).term q) := by
  let idx := (outer_bounded_indices epoch good closed bottom).choose
  have he := (outer_bounded_indices epoch good closed bottom).choose_spec (idx.symm q)
  change (packHistory bottom.val epoch T).term (idx (idx.symm q)) = _ at he
  rw [idx.apply_symm_apply q] at he
  rw [he]
  exact (semantics C (fun j z a => rep j z a.val) step ok T le_rfl _ _ x
    (leaf_repeated good bottom rep f x base T) _).2 (idx.symm q) rfl

include ok base in
/-- The original physical history sum equals the public bit sum on the bounded-state DAG. -/
theorem sum_outer_bounded {R : Type*} [AddCommMonoid R] (readout : (W T → Bool) → R) (value : A T → R)
    (hr : ∀ z s, rep T z s → readout z = value s) :
    (∑ g : Slot k G T → Bool, if flag step T le_rfl (repeatLeaf k f T) x g then
      readout (output step T le_rfl (repeatLeaf k f T) x g) else 0) =
      ∑ q, value ((packHistory bottom.val epoch T).term q) := by
  rw [sum_transcripts C (fun j z a => rep j z a.val) step ok T le_rfl _ _ x
    (leaf_repeated good bottom rep f x base T) readout (fun a => value a.val) (fun z a h => hr z a.val h)]
  let idx := (outer_bounded_indices epoch good closed bottom).choose
  rw [← idx.sum_comp]
  exact Finset.sum_congr rfl fun q _ => congrArg value ((outer_bounded_indices epoch good closed bottom).choose_spec q).symm

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedProjection.lean
section

/-! # Forgetting auxiliary state in a physical histogram tree

A projection retains the actual local branch index at each child tuple. Its
recursive action on a history applies those branch equivalences at each node.
Thus profiles leading to the same physical pack retain their separate indices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing

variable {k b : ℕ} {X A : ℕ → Type*}

/-- A map of adaptive states with exact correspondence of the local branches
and the physical state saved at each branch. -/
structure Projection (R : System k b X) (S : System k b A) where
  /-- Physical state carried by the decorated state. -/
  physical : ∀ n, X n → A n
  /-- Local branch correspondence before saving. -/
  branch : ∀ n (hn : n < b) (c : Fin k → X n),
    (R.choose n hn c).Index ≃ (S.choose n hn (physical n ∘ c)).Index
  /-- Forgetting the decoration commutes with this actual successor. -/
  successor : ∀ n hn c q, physical (n+1) ((R.choose n hn c).term q) =
    (S.choose n hn (physical n ∘ c)).term (branch n hn c q)

namespace Projection

variable {R : System k b X} {S : System k b A} (p : Projection R S)

/-- Forget auxiliary data on the bottom inputs of the same tree. -/
def leaves : (n : ℕ) → Leaves k (X 0) n → Leaves k (A 0) n
  | 0, a => p.physical 0 a
  | n+1, a => fun i => leaves n (a i)

/-- Correspondence of two history enumerations and the resulting physical states. -/
structure History (n : ℕ) (hn : n ≤ b) (x : Leaves k (X 0) n) (a : Leaves k (A 0) n) where
  /-- Map of branch histories. -/
  index : (R.histories n hn x).Index ≃ (S.histories n hn a).Index
  /-- Projected stored state on each particular history. -/
  root : ∀ q, p.physical n (state n hn x q) = state n hn a (index q)

private def castBranch (S : System k b A) {n : ℕ} (hn : n < b) {a a' : Fin k → A n}
    (h : a = a') : (S.choose n hn a).Index ≃ (S.choose n hn a').Index := h ▸ Equiv.refl _

private theorem castBranch_term (S : System k b A) {n : ℕ} (hn : n < b) {a a' : Fin k → A n}
    (h : a = a') (q : (S.choose n hn a).Index) :
    (S.choose n hn a).term q = (S.choose n hn a').term (castBranch S hn h q) := by
  subst a'; rfl

/-- Canonical recursive map. Every child history is mapped separately, then
the specified local correspondence acts on its chosen root histogram. -/
def histories : (n : ℕ) → (hn : n ≤ b) → (x : Leaves k (X 0) n) → p.History n hn x (p.leaves n x)
  | 0, _, _ => ⟨Equiv.refl _, fun _ => rfl⟩
  | n+1, hn, x => by
    have lower : n ≤ b := by omega
    have stage : n < b := by omega
    let child (i : Fin k) := histories n lower (x i)
    let children := Equiv.piCongrRight fun i => (child i).index
    let input (c : ∀ i, (R.histories n lower (x i)).Index) :=
      fun i => state (S := R) n lower (x i) (c i)
    let target (c : ∀ i, (S.histories n lower (p.leaves n (x i))).Index) :=
      fun i => state (S := S) n lower (p.leaves n (x i)) (c i)
    have agree (c) : p.physical n ∘ input c = target (children c) := funext fun i => (child i).root (c i)
    let fiber (c) := (p.branch n stage (input c)).trans (castBranch S stage (agree c))
    refine ⟨Equiv.sigmaCongr (β₁ := fun c => (R.choose n stage (input c)).Index)
      (β₂ := fun c => (S.choose n stage (target c)).Index) children fiber,?_⟩
    rintro ⟨c,q⟩
    exact (p.successor n stage (input c) q).trans (castBranch_term S stage (agree c) _)

/-- Projection acts on the genuine row-major flat leaves without reordering. -/
theorem leaves_flat (n : ℕ) (x : Fin (k^n) → X 0) :
    p.leaves n (leavesEquiv k _ n x) = leavesEquiv k _ n (p.physical 0 ∘ x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun i => ih (fun j => x (copyIndex k n (i,j)))

/-- Map all branch choices at the given decorated flat inputs to the actual
physical histories on their specified projections. -/
def flat (x : Fin (k^b) → X 0) (a : Fin (k^b) → A 0) (start : ∀ i, p.physical 0 (x i) = a i) :
    p.History b le_rfl (leavesEquiv k _ b x) (leavesEquiv k _ b a) := by
  have he := (p.leaves_flat b x).trans (congrArg (leavesEquiv k _ b) (funext start))
  exact he ▸ p.histories b le_rfl (leavesEquiv k _ b x)

/-- The bounded machine forgets only its capacity proof. Its local profile
correspondence is literally the identity at every child tuple. -/
def capacity (S : System k b A) (good : ∀ n, A n → Prop) (closed : Capacity.Closed S good) :
    Projection (Capacity.restrict S good closed) S where
  physical _ := Subtype.val
  branch _ _ _ := Equiv.refl _
  successor _ _ _ _ := rfl

end Projection
end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
