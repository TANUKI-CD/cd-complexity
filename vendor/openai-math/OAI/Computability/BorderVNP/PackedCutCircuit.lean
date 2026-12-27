-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedHistogramWords
import OAI.Computability.BorderVNP.ParseBatchStretchScale
import OAI.Computability.BorderVNP.CoverFrameQuotientTopology
import OAI.Computability.BorderVNP.PackedBankProfiles
import OAI.Computability.BorderVNP.ShortenEpochProfileRecords

-- OAI/Computability/BorderVNP/PackedGridBatch.lean
section

/-! # Placement of the polynomial query batch on the public congruence-cover grid

The ports are numbered in query-major order. The public cell list, neighbor cables,
widths, and port attachments depend on the integers in the batch and the host, while
the realized coefficient-query computation is retained in the private cell tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

/-- The same fine tensor in the ambient dimension of the host. Physical cell
coordinates are supplied by the routing construction. -/
abbrev inDimension (D' : ℕ) : Network D' P bits where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach := N.attach
  position _ := 0
  in_ball _ := by simp

end Crossing.Network

namespace Packing.DeckGrid

open BorderVNP.Cover BorderVNP.ParseBatch BorderVNP.ParseBatchVerifier
open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork MvPolynomial
open scoped Classical

/-- The degree-three network budget from Lemma 2.3. -/
def batchVolume (m r : ℕ) := 180000000*(m*r)*(Nat.clog 2 (2*m*r)+3)^3

private theorem filterCardEq {α : Type*} (f g : Fintype α) {p q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (eq : ∀ a, p a ↔ q a) :
    (@Finset.filter α p dp (@Finset.univ α f)).card = (@Finset.filter α q dq (@Finset.univ α g)).card := by
  congr 1
  ext a
  simp [eq]

/-- Actual public layout for the polynomial batch on the product of congruence covers.
The `r*m` leaf ordinals are consecutive within each query. -/
noncomputable def batchGrid {D : ℕ} (q depth m r : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    Crossing.Network D (Fin r × Fin m) (fun _ => 1) :=
  GridPlacement.publicGrid position (step q (depth+2)) finProdFinEquiv order (fun _ => 1)
    (batchVolume m r) (q*(1+3*depth^3))

/-- The public grid of Proposition 7.2 computes the actual product of coefficient
queries of Lemma 2.3 over the integer parameter polynomial ring. All public wires use
the uniform width, including channels that carry no private bits. -/
theorem batch_tables {D m g s r : ℕ} (q depth : ℕ) (d : Fin m) (state : Fin g)
    (hm : m = d.val+1) (hg : g ≤ 2*m+s+1) (hr : (m+s+2)^24 ≤ r)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    ∃ table : (batchGrid q depth m r order position).Tables
      (MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) m) ℤ),
      ∀ x : Fin r → Fin m → Bool, (batchGrid q depth m r order position).value table
        (fun ij _ => x ij.1 ij.2) = ∏ i, labelQuery d state (x i) := by
  obtain ⟨trees,ht,hv,hd⟩ := batched_queries d state hm hg hr
  let L := queryLayout d trees
  let N := L.network.inDimension D
  have size : Fintype.card N.Site ≤ batchVolume m r :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hv)
  obtain ⟨t,hh⟩ := GridPlacement.public_tables position (step q (depth+2)) finProdFinEquiv
    order N L.distinct_input_leaves (inverse_letter q (depth+2)) size (fun _ => le_rfl)
    (fun v => by
      apply le_trans _ (hd v)
      have hu := L.internal_degree v
      exact le_trans (le_of_eq (congrArg₂ (· + ·)
        (filterCardEq _ _ _ _ fun _ => Iff.rfl) (filterCardEq _ _ _ _ fun _ => Iff.rfl)))
        (hu.trans (le_of_eq (filterCardEq _ _ _ _ fun _ => Iff.rfl))))
    (short_words q depth) (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
  exact ⟨t,fun x => (hh (fun ij _ => x ij.1 ij.2)).trans (ht x)⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBooleanGrid.lean
section

/-! # Conditioned public placement of a physical weighted Boolean verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Diagonal.CellEntries Shortening ParseBatch VPVNP.BooleanTranscript
open scoped BigOperators Classical

private theorem filters_equal {α : Type*} (f g : Fintype α) {p q : α → Prop}
    (i : DecidablePred p) (j : DecidablePred q) (he : ∀ a, p a ↔ q a) :
    (@Finset.filter α p i (@Finset.univ α f)).card = (@Finset.filter α q j (@Finset.univ α g)).card := by
  congr 1
  ext a
  simp [he]

/-- Place the *already rewired* verifier, routing its private edges inside
the grid and keeping exactly its public leaf numbering at the boundary. -/
theorem tagged_verifier_bundle {D n s b : ℕ} {X W Param Gadget G J : Type}
    [Fintype X] [Fintype W] [Fintype Param] [Group G] [Fintype G] [Fintype J]
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W)
    (volume h copies : ℕ) (size : (BooleanLayout.layout c weighted).network.bitVolume ≤ volume)
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
    (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u)
    (input : X ≃ Fin n) (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots) :
    let M := (publicGridSlots position step input order (fun _ => 1) slots fit volume h).repeatGrid copies
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin copies × Unit) Param Gadget b M (term z))) ∧
      ∀ (E : Type*) [CommRing E] (values : Gadget → E) (x : Fin copies → X → Bool),
        (∑ z, M.value (fun v a y => interpret values (term z v a y)) (fun p _ => x p.1 p.2)) =
        ∏ i, MvPolynomial.map (Int.castRingHom E) ((BooleanLayout.layout c weighted).network.value
          ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c BooleanLayout.powerWeight)) (fun p _ => x i p)) := by
  let L := BooleanLayout.layout c weighted
  let N := L.network.inDimension D
  let tags : N.Tables (Entry Param Gadget) := BooleanLayout.powerTags c weighted
  let sites : PowerSites Unit Param Gadget b N tags :=
    ⟨(BooleanLayout.powerSites c weighted).site, (BooleanLayout.powerSites c weighted).named,
      (BooleanLayout.powerSites c weighted).other⟩
  have size' : Fintype.card N.Site ≤ volume :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans size)
  obtain ⟨route⟩ := routed_public_slots step input order N L.distinct_input_leaves slots fit invStep size'
    (fun v => by
      apply le_trans _ (BooleanLayout.degree_bound c weighted v)
      have hu := L.internal_degree v
      exact le_trans (le_of_eq (congrArg₂ (· + ·)
        (filters_equal _ _ _ _ fun _ => Iff.rfl) (filters_equal _ _ _ _ fun _ => Iff.rfl)))
        (hu.trans (le_of_eq (filters_equal _ _ _ _ fun _ => Iff.rfl)))) short
  dsimp only
  rw [← grid_eq_public_slots position step input order N L.distinct_input_leaves slots fit]
  obtain ⟨H,inst,term,words,eqv⟩ :=
    exists_privateBundle_terms position route (fun _ => le_rfl) sites copies
  refine ⟨H,inst,term,words,?_⟩
  intro E _ values x
  refine (eqv E values (fun p _ => x p.1 p.2)).trans ?_
  exact Finset.prod_congr rfl fun i _ => BooleanLayout.powerTags_value c weighted values (x i)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCutCircuit.lean
section

/-! # Boolean execution of the public interval split

Each sorted cable row and each constant-numbered pool determines a cut descriptor. The Boolean
circuit here produces the actual old bit offset, selected width and new terminal offset of the
network in `ShortenSeedDescriptor`. All rows share the previous sorting and prefix-scan gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open VPVNP.VerifierNetwork Word ParseBatchSort Shortening.SeedIntervals

/-- Four word operands after the sorting and bin-prefix scans. -/
inductive Input where | start | width | lo | hi
  deriving DecidableEq

instance : Fintype Input :=
  ⟨{.start, .width, .lo, .hi}, by intro i; cases i <;> simp⟩

/-- Three quantities needed at each endpoint when writing the sparse terminal plan. -/
inductive Result where | start | span | ordinal
  deriving DecidableEq

instance : Fintype Result :=
  ⟨{.start, .span, .ordinal}, by intro i; cases i <;> simp⟩

/-- Public input words of the actual split-network descriptor. -/
def Input.read (d : CutDescriptor) : Input → ℕ
  | .start => d.start | .width => d.width | .lo => d.lo | .hi => d.hi

/-- The actual start, width and terminal ordinal used by the chosen band. -/
def Result.read (d : CutDescriptor) : Result → ℕ
  | .start => d.localStart | .span => d.span | .ordinal => d.ordinal

private def offset (side : Input) : WidthExpr Input :=
  .binary .minimum (.field .width) (.binary .sub (.field side) (.field .start))

private def expression : Result → WidthExpr Input
  | .start => offset .lo
  | .span => .binary .sub (offset .hi) (offset .lo)
  | .ordinal => .binary .sub (.binary .add (.field .start) (offset .lo)) (.field .lo)

private theorem exact_eval (d : CutDescriptor) (r : Result) :
    (expression r).eval (Input.read d) = r.read d := by cases r <;> rfl

private theorem safe {d : CutDescriptor} {w : ℕ} (hroom : d.start + d.width < 2^w)
    (hlo : d.lo < 2^w) (hhi : d.hi < 2^w) (r : Result) :
    (expression r).Fits w (Input.read d) := by
  cases r <;> simp only [expression, offset, WidthExpr.Fits, WidthExpr.eval, Op.apply, Input.read] <;> omega

private theorem nodes (r : Result) : (expression r).nodes ≤ 11 := by cases r <;> decide

/-- Actual batched descriptor circuit. Sorting and group prefix computation can be spliced
once as `source`, independently of the number of bands read. -/
theorem exists_local_cutFrame {σ Row : Type*} [Fintype σ] [Fintype Row] (w : ℕ)
    (source : Frame σ (Row × Input × Fin w)) :
    ∃ out : Frame σ (Row × Result × Fin w),
      out.size ≤ source.size + 1 + Fintype.card Row * (3300 * (w+1)^2) ∧
      ∀ (x : σ → Bool) (i : Row) (d : CutDescriptor),
        (∀ f, value (fun j => source.eval x (i,f,j)) = f.read d) →
        d.start + d.width < 2^w → d.lo < 2^w → d.hi < 2^w →
        ∀ r, value (fun j => out.eval x (i,r,j)) = r.read d := by
  classical
  let leaf (i : Row × Result) : Frame (Row × Input × Fin w) (Fin w) :=
    ((expression i.2).frame w).subst (Frame.initial (fun f => (i.1,f)))
  obtain ⟨joint, hj, he⟩ := Crossing.exists_parallelFrames leaf
  let names (z : Row × Result × Fin w) : Σ _ : Row × Result, Fin w := ⟨(z.1,z.2.1),z.2.2⟩
  refine ⟨(joint.select names).subst source, ?_, ?_⟩
  · have hl (i : Row × Result) : (leaf i).size ≤ 1100 * (w+1)^2 := by
      simp only [leaf, Frame.subst_size, Frame.initial_size, zero_add]
      exact ((expression i.2).frame_size w).trans (by
        have hn := Nat.mul_le_mul_right (100 * (w+1)^2) (nodes i.2)
        simpa only [← Nat.mul_assoc] using hn)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
    have hcard : Fintype.card Result = 3 := by decide
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcard, nsmul_eq_mul] at hsum
    rw [Frame.subst_size, Frame.select_size]
    calc
      _ ≤ source.size + (1 + (Fintype.card Row * 3) * (1100 * (w+1)^2)) :=
        Nat.add_le_add_left (hj.trans (Nat.add_le_add_left hsum 1)) _
      _ = _ := by ring
  · intro x i d hinput hroom hlo hhi r
    let z := fun p : Input × Fin w => source.eval x (i,p)
    have hzin : (fun f => value (fun j => z (f,j))) = Input.read d := funext hinput
    have hfit : (expression r).Fits w (fun f => value (fun j => z (f,j))) := by
      rw [hzin]
      exact safe hroom hlo hhi r
    calc
      _ = value (fun j => ((expression r).frame w).eval z j) := by
        apply congrArg value
        funext j
        simp only [Frame.subst_eval, Frame.select_eval, names, he, leaf]
        congr 1
        funext p
        simp [z]
      _ = (expression r).eval (fun f => value (fun j => z (f,j))) :=
        (expression r).frame_value w z hfit
      _ = r.read d := by rw [hzin, exact_eval]

/-- Actual batched descriptor circuit. Sorting and group prefix computation can be spliced
once as `source`, independently of the number of bands read. -/
theorem exists_cutFrame {σ Row : Type*} [Fintype σ] [Fintype Row] (w : ℕ)
    (source : Frame σ (Row × Input × Fin w)) :
    ∃ out : Frame σ (Row × Result × Fin w),
      out.size ≤ source.size + 1 + Fintype.card Row * (3300 * (w+1)^2) ∧
      ∀ (x : σ → Bool) (d : Row → CutDescriptor),
        (∀ i f, value (fun j => source.eval x (i,f,j)) = f.read (d i)) →
        (∀ i, (d i).start + (d i).width < 2^w ∧ (d i).lo < 2^w ∧ (d i).hi < 2^w) →
        ∀ i r, value (fun j => out.eval x (i,r,j)) = r.read (d i) := by
  obtain ⟨f,hf,he⟩ := exists_local_cutFrame w source
  exact ⟨f,hf,fun x d h fit i => he x i (d i) (h i) (fit i).1 (fit i).2.1 (fit i).2.2⟩

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end
