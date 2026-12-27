-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.FinitePrewireOuter
import OAI.Computability.BorderVNP.CrossingCellBox
import OAI.Computability.BorderVNP.BranchChart
import OAI.Computability.BorderVNP.PackedChoiceMux
import OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
import OAI.Computability.BorderVNP.GeometryFrameEncoding

-- OAI/Computability/BorderVNP/ParseBatchWiredSubstitution.lean
section

/-! # The initial physical team contraction in the residue diagonal

The exterior assignment is shared across both endpoints of each physical link.
Every team's interior handoff and sorter variables are already private to its
placed parse verifier. Reassembling these two classes of indices gives the exact
formal substituted polynomial of Section 11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r t pins link inner k : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner (k+1) Edge)

/-- Reindex the full substituted table contraction as the exterior sum
of the products of independent, interior-summed team query batches. -/
theorem substituted_wired_queries (s : ℕ) (E : Type*) [CommRing E] (pin : Fin pins → Bool) :
    Diagonal.substituted E k s G.slot pin =
      ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1), MvPolynomial.map (Int.castRingHom E)
        (∑ int : Edge → Bool, ∏ j : Fin r, labelQuery (Fin.last k)
          (0 : ParseTable.State (Fin (k+1) × Bool) s) (G.word pin ext int team j)) := by
  let eqv := assignmentEquiv (R := R) (r := r) (link := link) (Edge := Edge)
  let value := fun links : Diagonal.Layout.Wire R r link Edge → Bool =>
    ∏ proc : Fin (R+1) × Fin r, MvPolynomial.map (Int.castRingHom E)
      (ParseTable.table _ k s (Diagonal.pairedQuery G.slot pin links proc))
  trans ∑ links, value links
  · unfold Diagonal.substituted
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro l _
    exact Finset.prod_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  rw [← eqv.sum_comp value, Fintype.sum_prod_type]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  simp only [map_sum,map_prod]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ints _
  dsimp only [value]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro u _
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro j _
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  exact (universal_table_query k s (fun i => (G.slot (u,j) i).read pin (assignments ext ints))).trans
    (congrArg (labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s))
      (G.read_eq pin ext ints u j))

/-- Choose the term family on the fixed physical template before selecting
the private literal tails. The routing, hidden assignment type, local tables
and unary locations serve every such tail, simultaneously for all live pins. -/
theorem tagged_before_literals {Gadget : Type} {D a K w e W : ℕ}
    (p : UniversalMachine.Program) (s q depth : ℕ)
    (fit : 2*((UniversalMachine.programPrefix p).length+(cutWidth (k+1)+a))+R*link+Wires.innerWidth r K w e W ≤ k+1)
    (hr : ((k+1)+s+2)^24 ≤ r)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    let wire := Wires.ownerSlots (r := r) (k := K) (w := w) (e := e) (W := W)
    let G₀ := tapeWiring p (fun _ _ (_ : Fin a) => false) wire pins link (k+1) fit
    let M := (wiredGrid G₀ q depth order position).repeatGrid (R+1)
    let Param := Diagonal.PairedParameters k s
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Diagonal.CellEntries.Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin (R+1) × Unit) Param Gadget
        (Nat.clog 2 (r*(2*k+1)+1)) M (term z))) ∧
      ∀ (free : Fin (R+1) → Fin r → Fin a → Bool) (E : Type*) [CommRing E] (values : Gadget → E)
        (pin : Fin pins → Bool),
        let G := tapeWiring p free wire pins link (k+1) fit
        (∑ ext : Exterior R r link → Bool, ∑ z, M.value (fun v b y => interpret values (term z v b y))
          (fun u _ => publicBits G u.1 pin ext u.2)) = Diagonal.substituted E k s G.slot pin := by
  intro wire G₀ M Param
  have hr0 : 0 < r := (Nat.pow_pos (by omega : 0 < (k+1)+s+2)).trans_le hr
  let d := Fin.last k
  let state : ParseTable.State (Fin (k+1) × Bool) s := 0
  obtain ⟨H,inst,term,words,eqv⟩ := tagged_wired_batch_bundle (Gadget := Gadget) G₀ q depth (R+1) d state rfl
    (by simp [Nat.mul_comm]) hr (tape_edges_le r K w e W hr0) order position
  refine ⟨H,inst,term,words,?_⟩
  intro free E _ values pin G
  rw [substituted_wired_queries]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  refine (eqv E values (fun u => publicBits G u pin ext)).trans ?_
  exact Finset.prod_congr rfl fun u _ =>
    congrArg (MvPolynomial.map (Int.castRingHom E)) (wired_queries_actual G d state u pin ext)

/-- On the physical tape wiring and actual sorter/handoff edge type, the sum
over the public exterior links of the repeated grid's hidden contraction equals
the entire substituted row polynomial, for every live pin and coefficient ring. -/
theorem tagged_tapeWiring_contraction {Gadget : Type} {D a K w e W : ℕ}
    (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool) (s q depth : ℕ)
    (fit : 2*((UniversalMachine.programPrefix p).length+(cutWidth (k+1)+a))+R*link+Wires.innerWidth r K w e W ≤ k+1)
    (hr : ((k+1)+s+2)^24 ≤ r)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    let G := tapeWiring p free (Wires.ownerSlots (k := K) (w := w) (e := e) (W := W)) pins link (k+1) fit
    let M := (wiredGrid G q depth order position).repeatGrid (R+1)
    let Param := Diagonal.PairedParameters k s
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Diagonal.CellEntries.Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin (R+1) × Unit) Param Gadget
        (Nat.clog 2 (r*(2*k+1)+1)) M (term z))) ∧
      ∀ (E : Type*) [CommRing E] (values : Gadget → E) (pin : Fin pins → Bool),
        (∑ ext : Exterior R r link → Bool, ∑ z, M.value (fun v b y => interpret values (term z v b y))
          (fun u _ => publicBits G u.1 pin ext u.2)) = Diagonal.substituted E k s G.slot pin := by
  obtain ⟨H,inst,term,words,eqv⟩ :=
    tagged_before_literals (pins := pins) (Gadget := Gadget) p s q depth fit hr order position
  exact ⟨H,inst,term,words,eqv free⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNode.lean
section

/-! # One shared bottom-up circuit node of an adaptive public history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork ParseBatchVerifier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {k : ℕ} {σ : Type*} [Fintype σ] {U V G : Type} [Fintype U] [Fintype V] [Fintype G]

/-- Every compiled state carries its subtree validity wire. -/
abbrev Result (U : Type) := U ⊕ Unit

/-- Actual child state pins and static local profile guesses. -/
abbrev LocalPins (k : ℕ) (U G : Type) := (Fin k × U) ⊕ G

private abbrev NodePins (k : ℕ) (U G : Type) := (Fin k × Result U) ⊕ G

private def statePin : LocalPins k U G → NodePins k U G :=
  Sum.elim (fun j => .inl (j.1,.inl j.2)) Sum.inr

private def validExpr : Expr (NodePins k U G ⊕ Result V) :=
  .and (.input (.inr (.inr ()))) (every (fun i : Fin k => .input (.inl (.inl (i,.inr ())))))

private noncomputable def post : Frame (NodePins k U G ⊕ Result V) (Result V) :=
  (((Frame.initial id).step (fun _ : Unit => validExpr)).withInput).select
    (Sum.elim (fun u => .inl (.inr (.inl u))) Sum.inr)

private noncomputable def node (f : Frame (LocalPins k U G) (Result V)) :
    Frame (NodePins k U G) (Result V) :=
  post.subst (f.subst (Frame.initial statePin)).withInput

private theorem node_state (f : Frame (LocalPins k U G) (Result V)) (z : NodePins k U G → Bool) (v : V) :
    (node f).eval z (.inl v) = f.eval (z ∘ statePin) (.inl v) := by
  have he : (Frame.initial statePin).eval z = z ∘ statePin := funext (Frame.initial_eval statePin z)
  simp [node,post,he]

private theorem node_flag (f : Frame (LocalPins k U G) (Result V)) (z : NodePins k U G → Bool) :
    (node f).eval z (.inr ()) = true ↔
      (∀ i, z (.inl (i,.inr ())) = true) ∧ f.eval (z ∘ statePin) (.inr ()) = true := by
  let u := (f.subst (Frame.initial statePin)).withInput.eval z
  have hi : (Frame.initial (id : NodePins k U G ⊕ Result V → _)).eval u = u := funext (Frame.initial_eval id u)
  have hf : (Frame.initial statePin).eval z = z ∘ statePin := funext (Frame.initial_eval statePin z)
  simp only [node, Frame.subst_eval]
  change post.eval u (.inr ()) = true ↔ _
  simp [post,hi,validExpr,StatementCircuit.Expr.eval,every_eval,u,hf,and_comm]

private theorem node_size (f : Frame (LocalPins k U G) (Result V)) : (node f).size ≤ f.size + 2*k+3 := by
  have hh := every_size (fun i : Fin k => (StatementCircuit.Expr.input (.inl (.inl (i,.inr ()))) : Expr (NodePins k U G ⊕ Result V)))
    1 (fun _ => le_rfl)
  have hv : (validExpr (k := k) (U := U) (V := V) (G := G)).size ≤ 2*k+3 := by
    simp only [validExpr, StatementCircuit.Expr.size]
    omega
  have h := Frame.step_size_le (Frame.initial (id : NodePins k U G ⊕ Result V → _)) (fun _ : Unit => validExpr)
    _ (fun _ => hv)
  simp only [Frame.initial_size,zero_add,Fintype.card_unit,one_mul] at h
  simpa only [node, post, Frame.subst_size, Frame.withInput_size, Frame.select_size, Frame.initial_size,
    Nat.zero_add, Nat.add_assoc] using Nat.add_le_add_left h f.size

/-- Concatenate child fragments once, exposing all of their gate references. -/
noncomputable def gather (children : Fin k → Frame σ (Result U)) : Frame σ (Fin k × Result U) :=
  ((Crossing.exists_parallelFrames (out := fun _ : Fin k => Result U) children).choose).select
    fun p => ⟨p.1,p.2⟩

theorem gather_eval (children : Fin k → Frame σ (Result U)) (x : σ → Bool) (p : Fin k × Result U) :
    (gather children).eval x p = (children p.1).eval x p.2 := by
  rw [gather,Frame.select_eval]
  exact (Crossing.exists_parallelFrames children).choose_spec.2 x p.1 p.2

theorem gather_size (children : Fin k → Frame σ (Result U)) :
    (gather children).size ≤ 1 + ∑ i, (children i).size := by
  rw [gather,Frame.select_size]
  exact (Crossing.exists_parallelFrames children).choose_spec.1

private noncomputable def sources (children : Fin k → Frame σ (Result U)) (guess : G → σ) :
    Frame σ (NodePins k U G) :=
  (gather children).withInput.select (Sum.elim Sum.inr (fun g => .inl (guess g)))

/-- Apply the actual local transform and profile check to the already computed child states.
Retaining child references makes the gate count additive over the children. -/
noncomputable def combine (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) : Frame σ (Result V) := (node f).subst (sources children guess)

private theorem sources_state (children : Fin k → Frame σ (Result U)) (guess : G → σ) (x : σ → Bool) :
    (sources children guess).eval x ∘ statePin =
      Sum.elim (fun p : Fin k × U => (children p.1).eval x (.inl p.2)) (x ∘ guess) := by
  funext j
  cases j <;> simp [sources,statePin,Function.comp_def,gather_eval]

theorem combine_state (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) (x : σ → Bool) (u : V) :
    (combine f children guess).eval x (.inl u) =
      f.eval (Sum.elim (fun p => (children p.1).eval x (.inl p.2)) (x ∘ guess)) (.inl u) := by
  rw [combine, Frame.subst_eval, node_state, sources_state]

theorem combine_flag (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) (x : σ → Bool) :
    (combine f children guess).eval x (.inr ()) = true ↔
      (∀ i, (children i).eval x (.inr ()) = true) ∧
      f.eval (Sum.elim (fun p => (children p.1).eval x (.inl p.2)) (x ∘ guess)) (.inr ()) = true := by
  rw [combine, Frame.subst_eval, node_flag, sources_state]
  simp [sources,gather_eval]

theorem combine_size (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) : (combine f children guess).size ≤ (∑ i, (children i).size) + f.size + (2*k+4) := by
  rw [combine, Frame.subst_size, sources, Frame.select_size, Frame.withInput_size]
  have h₁ := gather_size children
  have h₂ := node_size f
  omega

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryCircuit.lean
section

/-! # An actual bottom-up Boolean circuit over all public shortening rounds

The input consists of the original free wires and a static array of guessed
profile slots. Each subtree is evaluated exactly once. Its output state and
acceptance bit are fed into the existing local frame for the next round.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n : ℕ} {σ : Type*} [Fintype σ] {k b : ℕ} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

/-- The per-round physical state transform and local validity bit. -/
abbrev Steps (k b : ℕ) (W G : ℕ → Type) [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] :=
  ∀ n, n < b → Frame (LocalPins k (W n) (G n)) (Result (W (n+1)))

/-- A leaf frame attached to its original inputs with a true validity wire. -/
private noncomputable def leaf (f : Frame σ (W 0)) : Frame (σ ⊕ Slot k G 0) (Result (W 0)) :=
  Crossing.parallelFrame (f.subst (Frame.initial Sum.inl))
    ((Frame.initial (id : σ ⊕ Slot k G 0 → _)).step (fun _ : Unit => .const true))

private def restrict (n : ℕ) (i : Fin k) : σ ⊕ Slot k G n → σ ⊕ Slot k G (n+1) :=
  Sum.elim Sum.inl (fun g => .inr (.inl (i,g)))

/-- A child node reads its own disjoint profile slots. -/
def childGuess (g : Slot k G (n+1) → Bool) (i : Fin k) (j : Slot k G n) : Bool := g (.inl (i,j))

/-- Guesses at the current node are shared inputs to its physical layout transform. -/
def nodeGuess (g : Slot k G (n+1) → Bool) (j : G n) : Bool := g (.inr j)

variable (step : Steps k b W G)

/-- Compile the ordered finite history tree. Only physical nodes contribute gate lists.
Alternative profiles are runtime inputs to the same fragment. -/
noncomputable def compile : (n : ℕ) → n ≤ b → Leaves k (Frame σ (W 0)) n →
    Frame (σ ⊕ Slot k G n) (Result (W n))
  | 0, _, f => leaf f
  | n+1, hn, fs => combine (step n (by omega))
      (fun i => (compile n (by omega) (fs i)).subst (Frame.initial (restrict n i))) (fun g => .inr (.inr g))

/-- Read a compiled subtree's physical output state. -/
noncomputable def output (n : ℕ) (hn : n ≤ b) (fs : Leaves k (Frame σ (W 0)) n)
    (x : σ → Bool) (g : Slot k G n → Bool) (w : W n) :=
  (compile step n hn fs).eval (Sum.elim x g) (.inl w)

/-- Read a compiled subtree's single validity flag. -/
noncomputable def flag (n : ℕ) (hn : n ≤ b) (fs : Leaves k (Frame σ (W 0)) n)
    (x : σ → Bool) (g : Slot k G n → Bool) :=
  (compile step n hn fs).eval (Sum.elim x g) (.inr ())

theorem output_zero (f : Frame σ (W 0)) (x : σ → Bool) (g : Slot k G 0 → Bool) :
    output step 0 (Nat.zero_le b) f x g = f.eval x := by
  have h : (Frame.initial (Sum.inl : σ → σ ⊕ Slot k G 0)).eval (Sum.elim x g) = x := funext fun j => Frame.initial_eval _ _ j
  funext j
  simp [output,compile,leaf,h]

theorem flag_zero (f : Frame σ (W 0)) (x : σ → Bool) (g : Slot k G 0 → Bool) :
    flag step 0 (Nat.zero_le b) f x g = true := by
  simp [flag,compile,leaf,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

private theorem restrict_eval (n : ℕ) (i : Fin k) (x : σ → Bool) (g : Slot k G (n+1) → Bool) :
    (Frame.initial (restrict n i)).eval (Sum.elim x g) = Sum.elim x (childGuess g i) := by
  funext p
  cases p <;> simp [restrict, childGuess]
  rfl

/-- Live local inputs at a nonleaf, expressed in terms of its already computed child outputs. -/
noncomputable def localInput (n : ℕ) (hn : n+1 ≤ b) (fs : Leaves k (Frame σ (W 0)) (n+1))
    (x : σ → Bool) (g : Slot k G (n+1) → Bool) : LocalPins k (W n) (G n) → Bool :=
  Sum.elim (fun p => output step n (by omega) (fs p.1) x (childGuess g p.1) p.2) (nodeGuess g)

theorem output_succ (n : ℕ) (hn : n+1 ≤ b) (fs : Leaves k (Frame σ (W 0)) (n+1))
    (x : σ → Bool) (g : Slot k G (n+1) → Bool) (w : W (n+1)) :
    output step (n+1) hn fs x g w = (step n hn).eval (localInput step n hn fs x g) (.inl w) := by
  simp only [output,compile,combine_state,Frame.subst_eval,restrict_eval,localInput]
  rfl

theorem flag_succ (n : ℕ) (hn : n+1 ≤ b) (fs : Leaves k (Frame σ (W 0)) (n+1))
    (x : σ → Bool) (g : Slot k G (n+1) → Bool) :
    flag step (n+1) hn fs x g = true ↔
      (∀ i, flag step n (by omega) (fs i) x (childGuess g i) = true) ∧
      (step n hn).eval (localInput step n hn fs x g) (.inr ()) = true := by
  simp only [flag,compile,combine_flag,Frame.subst_eval,restrict_eval,localInput,output]
  rfl

/-- A property holds at every bottom bundle in an ordered tree. -/
def everyLeaf {T : Type*} (test : T → Prop) : (n : ℕ) → Leaves k T n → Prop
  | 0, a => test a
  | n+1, a => ∀ i, everyLeaf test n (a i)

/-- The per-node physical frames and initial bundles give the cost of the full DAG, with
no factor depending on the number of profile assignments. -/
theorem compile_size (n : ℕ) (hn : n ≤ b) (fs : Leaves k (Frame σ (W 0)) n) (L M : ℕ)
    (hl : everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) n fs)
    (hm : ∀ j (hj : j<n), (step j (lt_of_lt_of_le hj hn)).size + (2*k+4) ≤ M) :
    (compile step n hn fs).size ≤ historyTreeCost k (L+1) M n := by
  induction n with
  | zero =>
    change fs.size ≤ L at hl
    have hc := Frame.step_size_le (Frame.initial (id : σ ⊕ Slot k G 0 → _)) (fun _ : Unit => .const true) 1 (fun _ => le_rfl)
    simp only [Frame.initial_size, Fintype.card_unit, one_mul, zero_add] at hc
    let f : Frame σ (W 0) := fs
    change (leaf (k := k) (G := G) f).size ≤ L+1
    simp only [leaf,Crossing.parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add hl hc
  | succ n ih =>
    let hs (i : Fin k) := (compile step n (by omega) (fs i)).subst (Frame.initial (restrict n i))
    have hchild (i : Fin k) : (hs i).size ≤ historyTreeCost k (L+1) M n := by
      simpa [hs] using ih (by omega) (fs i) (hl i) (fun j hj => hm j (by omega))
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hchild i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    apply (combine_size (step n hn) hs (fun g => .inr (.inr g))).trans
    simp only [historyTreeCost, Nat.add_assoc]
    exact Nat.add_le_add hsum (hm n (by omega))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryCorrect.lean
section

/-! # Every accepted circuit transcript is one and only one adaptive tensor history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive VPVNP.VerifierNetwork

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}

/-- Physical state representation at a given round. A relation permits irrelevant padding
registers, whereas profile guess pins themselves have a unique canonical encoding. -/
abbrev Represents (A : ℕ → Type*) (W : ℕ → Type) := ∀ n, (W n → Bool) → A n → Prop

/-- The local per-round compiler checks exactly the actual term words and writes the successor
layout represented by that term. Both fields are stated on all valid child representations. -/
structure LocalCorrect (C : Codec S G) (rep : Represents A W) (step : Steps k b W G) : Prop where
  /-- The local guard accepts precisely the images of the profile indices. -/
  valid : ∀ n (hn : n<b) (c : Fin k → A n) (y : Fin k → W n → Bool) (g : G n → Bool),
    (∀ i, rep n (y i) (c i)) →
    ((step n hn).eval (Sum.elim (fun p => y p.1 p.2) g) (.inr ()) = true ↔
      ∃ q, g = C.word n hn c q)
  /-- The implemented state on every accepted local term is the successor specified by the system. -/
  next : ∀ n (hn : n<b) (c : Fin k → A n) (y : Fin k → W n → Bool) (g : G n → Bool)
    (q : (S.choose n hn c).Index), (∀ i, rep n (y i) (c i)) → g = C.word n hn c q →
    rep (n+1) (fun j => (step n hn).eval (Sum.elim (fun p => y p.1 p.2) g) (.inl j)) ((S.choose n hn c).term q)

variable {σ : Type*} [Fintype σ] (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)

/-- The actual circuits preparing the bottom bundles compute their respective leaf states. -/
def LeafState (x : σ → Bool) : (n : ℕ) → Leaves k (A 0) n → Leaves k (Frame σ (W 0)) n → Prop
  | 0, a, f => rep 0 (f.eval x) a
  | n+1, a, fs => ∀ i, LeafState x n (a i) (fs i)

/-- Soundness and completeness together with the state at every node. In particular an invalid
ancestor cannot certify a transcript containing a malformed profile further down the tree. -/
theorem semantics (correct : LocalCorrect C rep step) (n : ℕ) (hn : n ≤ b)
    (a : Leaves k (A 0) n) (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool)
    (hl : LeafState rep x n a fs) (g : Slot k G n → Bool) :
    (flag step n hn fs x g = true ↔ ∃ q, g = encode C n hn a q) ∧
      ∀ q, g = encode C n hn a q → rep n (output step n hn fs x g) (state n hn a q) := by
  induction n with
  | zero =>
    constructor
    · exact ⟨fun _ => ⟨PUnit.unit, funext fun z => z.elim⟩, fun _ => flag_zero step fs x g⟩
    · intro q _
      rw [show output step 0 hn fs x g = fs.eval x from output_zero step fs x g]
      exact hl
  | succ n ih =>
    have hs (i : Fin k) := ih (by omega) (a i) (fs i) (hl i) (childGuess g i)
    let H (i : Fin k) := S.histories n (by omega) (a i)
    let y (i : Fin k) := output step n (by omega) (fs i) x (childGuess g i)
    let vals (c : ∀ i, (H i).Index) (i : Fin k) := state n (by omega) (a i) (c i)
    have splitC (q : (S.histories (n+1) hn a).Index) (he : g = encode C (n+1) hn a q) (i : Fin k) :
        childGuess g i = encode C n (by omega) (a i) (q.1 i) := funext (fun j => congrFun he (.inl (i,j)))
    have splitG (q : (S.histories (n+1) hn a).Index) (he : g = encode C (n+1) hn a q) :
        nodeGuess g = C.word n hn (vals q.1) q.2 := funext (fun j => congrFun he (.inr j))
    constructor
    · rw [flag_succ]
      constructor
      · rintro ⟨children,root⟩
        choose c hc using fun i => (hs i).1.mp (children i)
        have reps (i) : rep n (y i) (vals c i) := (hs i).2 (c i) (hc i)
        obtain ⟨q,hq⟩ := (correct.valid n hn (vals c) y (nodeGuess g) reps).mp root
        refine ⟨⟨c,q⟩,?_⟩
        funext j
        rcases j with ⟨i,l⟩ | l
        · exact congrFun (hc i) l
        · exact congrFun hq l
      · rintro ⟨q,he⟩
        have hchild (i) := splitC q he i
        have reps (i) : rep n (y i) (vals q.1 i) := (hs i).2 (q.1 i) (hchild i)
        exact ⟨fun i => (hs i).1.mpr ⟨q.1 i, hchild i⟩,
          (correct.valid n hn (vals q.1) y (nodeGuess g) reps).mpr ⟨q.2,splitG q he⟩⟩
    · intro q he
      have reps (i) : rep n (y i) (vals q.1 i) := (hs i).2 (q.1 i) (splitC q he i)
      have hout : output step (n+1) hn fs x g = fun j =>
          (step n hn).eval (Sum.elim (fun p => y p.1 p.2) (nodeGuess g)) (.inl j) := funext (output_succ step n hn fs x g)
      rw [hout]
      exact correct.next n hn (vals q.1) y (nodeGuess g) q.2 reps (splitG q he)

/-- Bijection from the genuine dependent histories to exactly the accepted static guesses. -/
noncomputable def acceptedEquiv (correct : LocalCorrect C rep step) (n : ℕ) (hn : n ≤ b)
    (a : Leaves k (A 0) n) (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool)
    (hl : LeafState rep x n a fs) :
    (S.histories n hn a).Index ≃ {g : Slot k G n → Bool // flag step n hn fs x g = true} :=
  let f := fun q : (S.histories n hn a).Index => (⟨encode C n hn a q,
    (semantics C rep step correct n hn a fs x hl _).1.mpr ⟨q,rfl⟩⟩ :
      {g : Slot k G n → Bool // flag step n hn fs x g = true})
  Equiv.ofBijective f ⟨fun _ _ he => encode_injective C n hn a (congrArg Subtype.val he),
    fun g => by
      obtain ⟨q,hq⟩ := (semantics C rep step correct n hn a fs x hl g.val).1.mp g.property
      exact ⟨q,Subtype.ext hq.symm⟩⟩

/-- The public assignment attached to a history is its recursively encoded word. -/
theorem acceptedEquiv_word (correct : LocalCorrect C rep step) (n : ℕ) (hn : n ≤ b)
    (a : Leaves k (A 0) n) (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool)
    (hl : LeafState rep x n a fs) (q : (S.histories n hn a).Index) :
    ((acceptedEquiv C rep step correct n hn a fs x hl) q).val = encode C n hn a q := rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryTensor.lean
section

/-! # Replacing the dependent tensor-history sum by the checked Boolean profile bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive VPVNP.VerifierNetwork
open scoped Classical

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}
variable {σ R : Type*} [Fintype σ]

/-- Summing over all static profile bit strings with invalid strings contributing zero reproduces
the exact dependent sum, preserving multiplicity of equal output states. -/
theorem sum_transcripts [AddCommMonoid R] (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)
    (correct : LocalCorrect C rep step) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool) (hl : LeafState rep x n a fs)
    (readout : (W n → Bool) → R) (value : A n → R) (hr : ∀ z s, rep n z s → readout z = value s) :
    (∑ g : Slot k G n → Bool, if flag step n hn fs x g then readout (output step n hn fs x g) else 0) =
      ∑ q : (S.histories n hn a).Index, value (state n hn a q) := by
  classical
  let acc := fun g : Slot k G n → Bool => flag step n hn fs x g = true
  let y := fun g : Slot k G n → Bool => readout (output step n hn fs x g)
  change (∑ g : Slot k G n → Bool, if acc g then y g else 0) = _
  have sumA : (∑ g : Slot k G n → Bool, if acc g then y g else 0) = ∑ z : {g // acc g}, y z.val := by
    rw [← Finset.sum_filter, Finset.sum_subtype (p := acc) _ (fun _ => by simp) y]
  rw [sumA, ← (acceptedEquiv C rep step correct n hn a fs x hl).sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  change readout (output step n hn fs x (encode C n hn a q)) = _
  exact hr _ _ ((semantics C rep step correct n hn a fs x hl _).2 q rfl)

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Exact physical contraction after replacing every dependent profile choice by the public
static bits accepted by the compiled Boolean history verifier. -/
theorem tensor_transcripts [CommSemiring R] (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)
    (correct : LocalCorrect C rep step) (pack : ∀ j, A j → Shortening.Pack D (Port k P j) (width bits k j) R)
    (exact : S.Exact pack) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool) (hl : LeafState rep x n a fs)
    (ports : Crossing.Ports (width bits k n)) (readout : (W n → Bool) → R)
    (hr : ∀ z s, rep n z s → readout z = (pack n s).tensor ports) :
    (parallelLeaves (pack 0) n a).tensor ports =
      ∑ g : Slot k G n → Bool, if flag step n hn fs x g then readout (output step n hn fs x g) else 0 := by
  rw [sum_transcripts C rep step correct n hn a fs x hl readout _ hr]
  exact S.tensor_histories pack exact n hn a ports

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryEpoch.lean
section

/-! # An inner shortening tree as the next outer epoch's local profile circuit

The epoch reads the flat, ordered K^b child states and the disjoint local slots
of its b internal shortening rounds. Its output frame can be used directly
as a local transform in the outer history traversal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}

/-- Relabel the genuine inner dependent sum by its final physical state. -/
def flatChoice (S : System k b A) (c : Fin (k^b) → A 0) : ProfileSum (A b) :=
  let a := leavesEquiv k (A 0) b c
  ⟨(S.histories b le_rfl a).Index, inferInstance, state b le_rfl a⟩

/-- The local word of an outer epoch is exactly its full inner profile bit tree. -/
def flatWord (C : Codec S G) (c : Fin (k^b) → A 0) (q : (flatChoice S c).Index) : Slot k G b → Bool :=
  encode C b le_rfl (leavesEquiv k (A 0) b c) q

omit [∀ j, Fintype (G j)] in
theorem flatWord_injective (C : Codec S G) (c : Fin (k^b) → A 0) : Function.Injective (flatWord C c) :=
  encode_injective C b le_rfl _

private noncomputable def leafFrames (k b : ℕ) (T : Type) [Fintype T] :=
  leavesEquiv k (Frame (Fin (k^b) × T) T) b (fun i => Frame.initial fun j => (i,j))

/-- A full inner traversal as a single physical epoch frame on its row-major child state wires. -/
noncomputable def flatEpoch (step : Steps k b W G) :
    Frame (LocalPins (k^b) (W 0) (Slot k G b)) (Result (W b)) :=
  compile step b le_rfl (leafFrames k b (W 0))

private theorem every_flat {T : Type*} (test : T → Prop) (n : ℕ) (t : Fin (k^n) → T) (ht : ∀ i, test (t i)) :
    everyLeaf test n (leavesEquiv k T n t) := by
  induction n with
  | zero => exact ht 0
  | succ n ih => exact fun i => ih (fun j => t (copyIndex k n (i,j))) (fun j => ht _)

theorem flatEpoch_size (step : Steps k b W G) (M : ℕ) (hm : ∀ j (hj : j<b), (step j hj).size + (2*k+4) ≤ M) :
    (flatEpoch step).size ≤ historyTreeCost k 1 M b :=
  compile_size step b le_rfl (leafFrames k b (W 0)) 0 M
    (every_flat (fun f : Frame (Fin (k^b) × W 0) (W 0) => f.size ≤ 0) b _ (fun _ => le_rfl)) hm

private theorem flat_leaf_state {σ : Type*} [Fintype σ] (rep : Represents A W) (n : ℕ)
    (x : σ → Bool) (c : Fin (k^n) → A 0) (f : Fin (k^n) → Frame σ (W 0))
    (hr : ∀ i, rep 0 ((f i).eval x) (c i)) :
    LeafState rep x n (leavesEquiv k (A 0) n c) (leavesEquiv k (Frame σ (W 0)) n f) := by
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    exact fun i => ih (fun j => c (copyIndex k n (i,j))) (fun j => f (copyIndex k n (i,j))) (fun j => hr _)

/-- Guard and successor specification for the outer traversal, derived from its actual inner
node frames. The guess bits encode precisely one summand of the complete adaptive epoch. -/
theorem flatEpoch_correct (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)
    (correct : LocalCorrect C rep step) (c : Fin (k^b) → A 0) (y : Fin (k^b) → W 0 → Bool)
    (hy : ∀ i, rep 0 (y i) (c i)) (g : Slot k G b → Bool) :
    let raw := Sum.elim (fun p : Fin (k^b) × W 0 => y p.1 p.2) g
    ((flatEpoch step).eval raw (.inr ()) = true ↔ ∃ q, g = flatWord C c q) ∧
    ∀ q, g = flatWord C c q → rep b (fun j => (flatEpoch step).eval raw (.inl j)) ((flatChoice S c).term q) := by
  intro raw
  let x := fun p : Fin (k^b) × W 0 => y p.1 p.2
  let f := fun i : Fin (k^b) => Frame.initial (fun j : W 0 => (i,j))
  have hs (i) : (f i).eval x = y i := funext (Frame.initial_eval _ _)
  have hl := flat_leaf_state rep b x c f (fun i => (hs i).symm ▸ hy i)
  exact semantics C rep step correct b le_rfl _ _ x hl g

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryOuter.lean
section

/-! # Repeated public epochs with the exact Proposition 7.2 history index -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

/-- A finite prefix of the outer profile expansion in Proposition 7.2. -/
def outerSystem (T : ℕ) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1))) : System K T A :=
  ⟨fun t _ => epoch t⟩

/-- Identical bottom bundles at every leaf. -/
def repeatLeaf {U : Type*} (K : ℕ) (u : U) : (n : ℕ) → Leaves K U n
  | 0 => u
  | n+1 => fun _ => repeatLeaf K u n

private def project {X Y : Type*} (p : ProfileSum X) (f : X → Y) : ProfileSum Y :=
  ⟨p.Index,p.finite,fun q => f (p.term q)⟩

/-- Forgetting only the bookkeeping name gives literally the same dependent profile sum,
including its term map, as the manuscript's recursive packHistory. -/
theorem outer_profiles (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (d : ℕ) (hd : d ≤ T) :
    let S := outerSystem T epoch
    project (S.histories d hd (repeatLeaf K bottom d)) (S.layer d).state = packHistory bottom epoch d := by
  intro S
  induction d with
  | zero => rfl
  | succ d ih =>
    change combineProfiles (fun _ : Fin K => project (S.histories d (by omega) (repeatLeaf K bottom d))
      (S.layer d).state) (epoch d) = combineProfiles (fun _ => packHistory bottom epoch d) (epoch d)
    rw [ih (by omega)]

/-- Index equivalence for the true outer pack history after all finite shortening epochs. -/
def outerEquiv (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1))) (d : ℕ) (hd : d ≤ T) :
    ((outerSystem T epoch).histories d hd (repeatLeaf K bottom d)).Index ≃ (packHistory bottom epoch d).Index :=
  Equiv.cast (congrArg ProfileSum.Index (outer_profiles bottom epoch d hd))

private theorem term_cast {U : Type*} {p q : ProfileSum U} (h : p=q) (i : p.Index) :
    q.term ((Equiv.cast (congrArg ProfileSum.Index h)) i) = p.term i := by subst q; rfl

/-- The index equivalence preserves the actual physical pack, even when many profile choices
lead to the same pack. -/
theorem outerEquiv_state (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (d : ℕ) (hd : d ≤ T) (q : ((outerSystem T epoch).histories d hd (repeatLeaf K bottom d)).Index) :
    (packHistory bottom epoch d).term (outerEquiv bottom epoch d hd q) = state d hd (repeatLeaf K bottom d) q :=
  term_cast (outer_profiles bottom epoch d hd) q

variable {σ : Type*} [Fintype σ]

/-- Combining the true outer history equivalence with the physical bit verifier gives exactly
one public assignment per Proposition 7.2 summand. The local frame may itself be flatEpoch,
including all subrounds inside each epoch. -/
noncomputable def acceptedOuter (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
    (correct : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (h : rep 0 (f.eval x) bottom) :
    (packHistory bottom epoch T).Index ≃
      {g : Slot K G T → Bool // flag step T le_rfl (repeatLeaf K f T) x g = true} := by
  have hl (n : ℕ) : LeafState rep x n (repeatLeaf K bottom n) (repeatLeaf K f n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact fun _ => ih
  exact (outerEquiv bottom epoch T le_rfl).symm.trans
    (acceptedEquiv C rep step correct T le_rfl (repeatLeaf K bottom T) (repeatLeaf K f T) x (hl T))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryBudget.lean
section

/-! # Gate and guess budget for the compiled full Boolean history

Both the frame and its actual static input type are charged. The bound remains
uniform in the team count, in the computed leaf frames, and in the state
and profile bank formats at each height.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Filter Packing Shortening.Adaptive TeamScales VPVNP.VerifierNetwork

/-- Eventual strict cost bound on the actual compiled frame and its static profile pins. -/
def CompiledBudget (k b D Q : ℕ) (α τ growth γ : ℝ) : Prop :=
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * width n α) * (logWidth r n : ℝ)^D
      ∀ (σ : Type) [Fintype σ] (W G : ℕ → Type) [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
        (step : Steps k (b*T) W G) (fs : Leaves k (Frame σ (W 0)) (b*T)) (L M U : ℕ),
        ((L+1 : ℕ) : ℝ) ≤ cap → (M : ℝ) ≤ cap → (U : ℝ) ≤ cap →
        everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) (b*T) fs →
        (∀ j (hj : j<b*T), (step j hj).size + (2*k+4) ≤ M) →
        (∀ j < b*T, Fintype.card (G j) ≤ U) →
        ((Q*(compile step (b*T) le_rfl fs).size + Fintype.card (Slot k G (b*T)) : ℕ) : ℝ) <
          r * (n : ℝ)^γ

/-- Any strictly larger exponent than the sparse resource exponent absorbs a fixed gate
serialization factor and the entire profile-word bank. -/
theorem eventually_compiled_history_below {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) (γ : ℝ)
    (hγ : 2*α+9/10+1/100+τ/2000 < γ) : CompiledBudget k b D Q α τ growth γ := by
  let β := (2*α+9/10+1/100+τ/2000+γ)/2
  have hβ : 2*α+9/10+1/100+τ/2000 < β := by dsimp [β]; linarith
  have hβγ : β < γ := by dsimp [β]; linarith
  obtain ⟨ω,hω,work⟩ := eventually_historyTreeCost_below b D hα hτ hτ' hk hteams hg hgrowth β hβ
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [work A hA, eventually_rpow_gap hβγ (Q+1)] with n htree hgap
  intro r hr hmax T cap σ _ W G _ _ step fs L M U hL hM hU hf hm hu
  have hs := compile_size step (b*T) le_rfl fs L M hf hm
  have hc := slot_card_le k G (b*T) U hu
  have hx : ((compile step (b*T) le_rfl fs).size : ℝ) < r*(n:ℝ)^β :=
    (by exact_mod_cast hs : ((compile step (b*T) le_rfl fs).size : ℝ) ≤ historyTreeCost k (L+1) M (b*T)).trans_lt
      (htree r hr hmax (L+1) M hL hM)
  have hy : (Fintype.card (Slot k G (b*T)) : ℝ) < r*(n:ℝ)^β :=
    (by exact_mod_cast hc : (Fintype.card (Slot k G (b*T)) : ℝ) ≤ historyTreeCost k 0 U (b*T)).trans_lt
      (htree r hr hmax 0 U (by simpa using (Nat.cast_nonneg (L+1)).trans hL) hU)
  push_cast
  calc
    _ < (Q:ℝ)*(r*(n:ℝ)^β) + r*(n:ℝ)^β :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg _)) hy
    _ = r*((Q+1)*(n:ℝ)^β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)

/-- The public frame and all guessed count bits fit below exponent 0.92, leaving room for the native traversal in Proposition 7.2(ii). -/
theorem eventually_compiled_history_92 {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) : CompiledBudget k b D Q α τ growth (92/100) :=
  eventually_compiled_history_below b D Q hα hτ hτ' hk hteams hg hgrowth _ (by linarith)

/-- The compiled history also fits the block scheduler allowance at exponent 0.95. -/
theorem eventually_compiled_history {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) : CompiledBudget k b D Q α τ growth (95/100) :=
  eventually_compiled_history_below b D Q hα hτ hτ' hk hteams hg hgrowth _ (by linarith)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryBroadcast.lean
section

/-! # Actual reserved broadcast positions for the adaptive profile history

Child transcripts are consecutive, in child order, followed by the local
profile pins in the supplied directory order. The unused tail of the reserved
bank is forced to zero. The exact outer history index is therefore equivalent
to a passing physical word in the auxiliary field of the evaluation header.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Packing VPVNP.VerifierNetwork

/-- Length of the concatenation of the child transcripts and local pin words. -/
def broadcastWidth (k : ℕ) (width : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => k*broadcastWidth k width n + width n

/-- Child-major recursive numbering of physical profile slots. The ordering of
each node's own fixed pins is supplied by its actual site descriptor. -/
def broadcastOrder {G : ℕ → Type} (k : ℕ) (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) :
    (n : ℕ) → Slot k G n ≃ Fin (broadcastWidth k width n)
  | 0 => ⟨Empty.elim,Fin.elim0,(fun j => nomatch j),(fun j => Fin.elim0 j)⟩
  | n+1 =>
    let children := ((Equiv.refl (Fin k)).prodCongr (broadcastOrder k width order n)).trans finProdFinEquiv
    (children.sumCongr (order n)).trans finSumFinEquiv

/-- Exact active width used by the packed-history circuit's accounting theorem. -/
theorem broadcastWidth_eq_card {G : ℕ → Type} [∀ j, Fintype (G j)] (k : ℕ) (width : ℕ → ℕ)
    (order : ∀ j, G j ≃ Fin (width j)) (n : ℕ) :
    broadcastWidth k width n = Fintype.card (Slot k G n) := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr (broadcastOrder k width order n)).symm

variable {α : Type*} {active reserve : ℕ}

/-- Place the actual bit at its directory position and force every unused slot to zero. -/
def paddedProfile (order : α ≃ Fin active) (bits : α → Bool) (i : Fin reserve) : Bool :=
  if h : i.val < active then bits (order.symm ⟨i.val,h⟩) else false

/-- Recover active bits from their assigned physical positions. -/
def readProfile (order : α ≃ Fin active) (fit : active ≤ reserve) (word : Fin reserve → Bool) : α → Bool :=
  fun i => word ((order i).castLE fit)

/-- Accept exactly the flag-tested active profile with a canonically zero padding tail. -/
def validProfile (order : α ≃ Fin active) (fit : active ≤ reserve) (ok : (α → Bool) → Prop)
    (word : Fin reserve → Bool) : Prop :=
  ok (readProfile order fit word) ∧ ∀ i, active ≤ i.val → word i = false

/-- Padded physical bank words satisfying the flag and padding test have exactly
the same valid choices as the original active slot bank. -/
def acceptedPadded (order : α ≃ Fin active) (fit : active ≤ reserve) (ok : (α → Bool) → Prop) :
    {bits : α → Bool // ok bits} ≃ {word : Fin reserve → Bool // validProfile order fit ok word} := by
  have rd (bits : α → Bool) : readProfile order fit (paddedProfile order bits) = bits := by
    funext i
    simp only [readProfile,paddedProfile,Fin.val_castLE,dite_eq_left (order i).isLt,Fin.eta,Equiv.symm_apply_apply]
  refine ⟨fun b => ⟨paddedProfile order b.val,(rd b.val).symm ▸ b.property,fun i hi => dite_eq_right (not_lt.mpr hi)⟩,
    fun w => ⟨readProfile order fit w.val,w.property.1⟩,fun b => Subtype.ext (rd b.val),fun w => ?_⟩
  apply Subtype.ext
  funext i
  by_cases h : i.val < active
  · simp [paddedProfile,readProfile,h]
  · exact (dite_eq_right h).trans (w.property.2 i (Nat.le_of_not_gt h)).symm

/-- Convert any checked history equivalence, including one obtained by restricting
the physical states to their width capacities, to the same reserved broadcast bank. -/
def acceptedBroadcastOfEquiv {I : Type*} (order : α ≃ Fin active) (fit : active ≤ reserve)
    (ok : (α → Bool) → Prop) (checked : I ≃ {bits : α → Bool // ok bits}) :
    I ≃ {word : Fin reserve → Bool // validProfile order fit ok word} :=
  checked.trans (acceptedPadded order fit ok)

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
  {σ : Type*} [Fintype σ]

/-- Each genuine dependent outer pack history corresponds to exactly one accepted
fixed-width physical broadcast word. The flag is the actual compiled outer circuit's
test on the child-major ordering, including all the local epoch checks. -/
noncomputable def acceptedOuterBroadcast (bottom : A 0) (epoch : ∀ j, (Fin K → A j) → ProfileSum (A (j+1)))
    (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
    (correct : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (hx : rep 0 (f.eval x) bottom)
    (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) (fit : broadcastWidth K width T ≤ reserve) :
    (packHistory bottom epoch T).Index ≃
      {word : Fin reserve → Bool // validProfile (broadcastOrder K width order T) fit
        (fun g => flag step T le_rfl (repeatLeaf K f T) x g = true) word} :=
  acceptedBroadcastOfEquiv _ fit _ (acceptedOuter bottom epoch C rep step correct f x hx)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryOuterReadout.lean
section

/-! # Public transcript sum of an iterated physical pack expansion -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing Crossing VPVNP.VerifierNetwork
open scoped Classical

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable {σ R : Type*} [Fintype σ] [AddCommMonoid R]

/-- A public bit assignment contributes the value of its actual outer physical pack.
Invalid assignments contribute zero, and the whole sum reproduces precisely the
manuscript's dependent packHistory with its original multiplicities. -/
theorem sum_outer (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
    (ok : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (h : rep 0 (f.eval x) bottom)
    (readout : (W T → Bool) → R) (value : A T → R) (hr : ∀ z s, rep T z s → readout z = value s) :
    (∑ g : Slot K G T → Bool, if flag step T le_rfl (repeatLeaf K f T) x g then
      readout (output step T le_rfl (repeatLeaf K f T) x g) else 0) =
      ∑ q, value ((packHistory bottom epoch T).term q) := by
  have hl (n : ℕ) : LeafState rep x n (repeatLeaf K bottom n) (repeatLeaf K f n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact fun _ => ih
  rw [sum_transcripts C rep step ok T le_rfl _ _ x (hl T) readout value hr]
  rw [← (outerEquiv bottom epoch T le_rfl).sum_comp]
  exact Finset.sum_congr rfl fun q _ => congrArg value (outerEquiv_state bottom epoch T le_rfl q).symm

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryGuardedFrame.lean
section

/-! # Wiring the physical profile reservation into the public history frame

The active profile fields use their child-major ordinals. The trailing reservation is checked
for zero in the same shared gate program as the original validity flag. Every selected output
bit refers directly to its original gate result.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork ParseBatchVerifier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve : ℕ}

private def inputPin (order : S ≃ Fin active) (fit : active ≤ reserve) : σ ⊕ S → σ ⊕ Fin reserve :=
  Sum.elim Sum.inl (fun j => .inr ((order j).castLE fit))

private def padPos (fit : active ≤ reserve) (j : Fin (reserve-active)) : Fin reserve := ⟨active+j.val,by omega⟩

private def padCheck (fit : active ≤ reserve) : Expr ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) :=
  .and (.input (.inr (.inr ()))) (every fun j : Fin (reserve-active) => .not (.input (.inl (.inr (padPos fit j)))))

private noncomputable def padPost (fit : active ≤ reserve) : Frame ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) (V ⊕ Unit) :=
  (((Frame.initial id).step (fun _ : Unit => padCheck fit)).withInput).select
    (Sum.elim (fun i => .inl (.inr (.inl i))) Sum.inr)

/-- A gate list taking the copied physical bits, retaining all live outputs and testing the
unused tail of the public profile array exactly once. -/
noncomputable def paddedFrame (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) : Frame (σ ⊕ Fin reserve) (V ⊕ Unit) :=
  (padPost fit).subst (f.subst (Frame.initial (inputPin order fit))).withInput

private theorem wired (order : S ≃ Fin active) (fit : active ≤ reserve)
    (x : σ → Bool) (word : Fin reserve → Bool) :
    (Frame.initial (inputPin order fit)).eval (Sum.elim x word) = Sum.elim x (readProfile order fit word) := by
  funext j; cases j <;> simp [inputPin,readProfile]

/-- Original output bits are read at the exact physical profile assignment. -/
theorem paddedFrame_state (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (x : σ → Bool) (word : Fin reserve → Bool) (i : V) :
    (paddedFrame f order fit).eval (Sum.elim x word) (.inl i) =
      f.eval (Sum.elim x (readProfile order fit word)) (.inl i) := by
  simp [paddedFrame,padPost,wired]

/-- The gate guard rejects each malformed active assignment and every nonzero tail bit. -/
theorem paddedFrame_valid (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (x : σ → Bool) (word : Fin reserve → Bool) :
    (paddedFrame f order fit).eval (Sum.elim x word) (.inr ()) = true ↔
      validProfile order fit (fun g => f.eval (Sum.elim x g) (.inr ()) = true) word := by
  let u := (f.subst (Frame.initial (inputPin order fit))).withInput.eval (Sum.elim x word)
  have hi : (Frame.initial (id : ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) → _)).eval u = u := funext (Frame.initial_eval id u)
  rw [paddedFrame,Frame.subst_eval]
  change (padPost fit).eval u (.inr ()) = true ↔ _
  simp only [padPost,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.step_eval,hi,padCheck,
    StatementCircuit.Expr.eval,Bool.and_eq_true,every_eval,Bool.not_eq_true',validProfile]
  have original : u (.inr (.inr ())) = f.eval (Sum.elim x (readProfile order fit word)) (.inr ()) := by simp [u,wired]
  rw [original]
  apply and_congr_right; intro _
  have bit (j : Fin (reserve-active)) : u (.inl (.inr (padPos fit j))) = word (padPos fit j) := by simp [u]
  simp only [bit]
  refine ⟨fun h i hi => ?_,fun h j => h _ (by dsimp [padPos]; omega)⟩
  have eq : padPos fit (⟨i.val-active,by have := i.isLt; omega⟩ : Fin (reserve-active)) = i := Fin.ext (by dsimp [padPos]; omega)
  simpa only [eq] using h (⟨i.val-active,by have := i.isLt; omega⟩ : Fin (reserve-active))

/-- Only the padding checks and one final conjunction are added to the shared frame. -/
theorem paddedFrame_size (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve) :
    (paddedFrame f order fit).size ≤ f.size + 3*(reserve-active)+3 := by
  have hv := every_size (fun j : Fin (reserve-active) =>
    (StatementCircuit.Expr.not (.input (.inl (.inr (padPos fit j)))) : Expr ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)))) 2 (fun _ => le_rfl)
  have check : (padCheck (σ := σ) (V := V) fit).size ≤ 3*(reserve-active)+3 := by
    simp only [padCheck,StatementCircuit.Expr.size]; omega
  have h := Frame.step_size_le (Frame.initial (id : ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) → _))
    (fun _ : Unit => padCheck fit) _ (fun _ => check)
  simp only [Frame.initial_size,zero_add,Fintype.card_unit,one_mul] at h
  simpa only [paddedFrame,padPost,Frame.subst_size,Frame.withInput_size,Frame.select_size,Frame.initial_size,
    Nat.zero_add,Nat.add_assoc] using Nat.add_le_add_left h f.size

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryGeometryTable.lean
section

/-! # Shared geometry output words for a physically addressed profile reservation

The public row emitter can read all original pins, the physical profile bank, and the final
history state. Its reference to the history's validity flag is kept separate from the words.
Only profile bits are runtime queries to the installed gate table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork GeometryFrameEncoding Crossing

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b : ℕ}

/-- All fixed public inputs are encoded in the advised gate descriptions. The varying
queries are exactly the bits copied from the physical profile reservation. -/
def profilePins (x : σ → Bool) : σ ⊕ Fin reserve → (Fin reserve ⊕ Fin 0) ⊕ Bool :=
  Sum.elim (Sum.inr ∘ x) (Sum.inl ∘ Sum.inl)

omit [Fintype σ] in
/-- Semantic interpretation of this literal pin table. -/
theorem profilePins_eval (x : σ → Bool) (word : Fin reserve → Bool) :
    (fun i => (profilePins x i).elim (Sum.elim word Fin.elim0) id) = Sum.elim x word := by
  funext i; cases i <;> rfl

/-- Retain the exact profile validity wire while sharing its entire history evaluation among
all public sparse output rows. The emitter may refer back to an earlier raw profile field. -/
noncomputable def exportRows (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) : Frame (σ ⊕ Fin reserve) (Outputs o b) :=
  let take : (σ ⊕ Fin reserve) ⊕ V → (σ ⊕ Fin reserve) ⊕ (V ⊕ Unit) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let h := paddedFrame history order fit
  (parallelFrame (emit.subst (Frame.initial take)) (Frame.initial (Sum.inr ∘ Sum.inr))).subst h.withInput

/-- Reading an emitted bit uses the true public pins and represented terminal state. -/
theorem exportRows_bit (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) (word : Fin reserve → Bool) (p : Fin o × Fin b) :
    (exportRows history order fit emit).eval (Sum.elim x word) (.inl p) =
      emit.eval (Sum.elim (Sum.elim x word) (fun v => history.eval (Sum.elim x (readProfile order fit word)) (.inl v))) p := by
  simp only [exportRows,Frame.subst_eval,parallelFrame_eval_inl]
  congr 1
  funext i
  cases i <;> simp [paddedFrame_state]

/-- The complete row emitter preserves the canonical profile test. -/
theorem exportRows_valid (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) (word : Fin reserve → Bool) :
    (exportRows history order fit emit).eval (Sum.elim x word) (.inr ()) = true ↔
      validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word := by
  simp [exportRows,paddedFrame_valid]

/-- The final compiled geometry advice uses the history and emitter gates exactly once, plus
three gates per padding bit and a constant guard cost. -/
theorem exportRows_size (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) :
    (GeometryFrameEncoding.compile (exportRows history order fit emit) (profilePins x)).size ≤
      4*(history.size+emit.size+3*(reserve-active)+3) := by
  apply (GeometryFrameEncoding.size_le ..).trans
  have h := paddedFrame_size history order fit
  simp only [exportRows,Frame.subst_size,parallelFrame_size,Frame.initial_size,Frame.withInput_size]
  omega

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryAdapters.lean
section

/-! # Wiring subdivision and final placement around the checked inner history

The input preparation, the full shortening tree, and the returned site layout
are each computed once. The final layout frame can also use the original
child descriptors. The history guard is passed through on its own output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Crossing VPVNP.VerifierNetwork

variable {k b : ℕ} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable {X V : Type} [Fintype X] [Fintype V]
variable (pre : Frame X (Fin (k^b) × W 0)) (step : Steps k b W G) (post : Frame (X ⊕ W b) V)

private noncomputable def inputStage : Frame (X ⊕ Slot k G b) (LocalPins (k^b) (W 0) (Slot k G b)) :=
  (pre.subst (Frame.initial Sum.inl)).withInput.select (Sum.elim Sum.inr (fun j => .inl (.inr j)))

private theorem inputStage_eval (x : X → Bool) (g : Slot k G b → Bool) :
    (inputStage (G := G) pre).eval (Sum.elim x g) = Sum.elim (pre.eval x) g := by
  have hx : (Frame.initial (Sum.inl : X → X ⊕ Slot k G b)).eval (Sum.elim x g) = x :=
    funext fun i => Frame.initial_eval _ _ _
  funext j
  cases j <;> simp [inputStage,hx]

private noncomputable def outputStage :
    Frame ((X ⊕ Slot k G b) ⊕ Result (W b)) (Result V) :=
  parallelFrame
    (post.subst (Frame.initial (Sum.elim (fun i => .inl (.inl i)) (fun j => .inr (.inl j)))))
    (Frame.initial (fun _ : Unit => .inr (.inr ())))

/-- Actual public Boolean epoch with input subdivisions and output site placement. -/
noncomputable def wrappedEpoch : Frame (X ⊕ Slot k G b) (Result V) :=
  (outputStage (G := G) post).subst (((flatEpoch step).subst (inputStage pre)).withInput)

/-- The surrounding frames add exactly their individual gate counts. -/
theorem wrappedEpoch_size :
    (wrappedEpoch pre step post).size = pre.size + (flatEpoch step).size + post.size := by
  simp [wrappedEpoch,outputStage,inputStage,parallelFrame_size]

/-- The returned validity bit is exactly the inner tree's validity bit. -/
theorem wrappedEpoch_flag (x : X → Bool) (g : Slot k G b → Bool) :
    (wrappedEpoch pre step post).eval (Sum.elim x g) (.inr ()) =
      (flatEpoch step).eval (Sum.elim (pre.eval x) g) (.inr ()) := by
  simp [wrappedEpoch,outputStage,inputStage_eval]

/-- The public placement procedure sees the computed root state and the original child pins. -/
theorem wrappedEpoch_state (x : X → Bool) (g : Slot k G b → Bool) :
    (fun j => (wrappedEpoch pre step post).eval (Sum.elim x g) (.inl j)) =
      post.eval (Sum.elim x (fun j => (flatEpoch step).eval (Sum.elim (pre.eval x) g) (.inl j))) := by
  funext j
  simp only [wrappedEpoch,outputStage,Frame.subst_eval,parallelFrame_eval_inl]
  congr 1
  funext i
  cases i <;> simp [inputStage_eval]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNestedCost.lean
section

/-! # Uniform cost of the actual nested epoch DAG, including both boundary frames -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Filter Packing Shortening.Adaptive TeamScales VPVNP.VerifierNetwork

variable {k b T : ℕ} {O : ℕ → Type} {W G : ℕ → ℕ → Type}
    [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
    (inner : ∀ t, t<T → Steps k b (W t) (G t))
    (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
    (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1)))

/-- The same outer tree consumes genuine subdivisions, all inner count fields,
and the returned rounded site bank at each successive epoch. -/
noncomputable def nestedSteps : Steps (k^b) T O (fun t => Slot k (G t) b) :=
  fun t ht => wrappedEpoch (pre t ht) (inner t ht) (post t ht)

/-- The fixed inner depth and fixed fan-in multiply the per-node cap by this
constant; the surrounding subdivision and rounding are each charged once. -/
def epochFactor (k b : ℕ) : ℕ := 2 + (k^b)*(1+b) + 2*(k^b)+4

theorem nestedSteps_size (hk : 0<k) (M : ℕ) (hM : 1≤M) (t : ℕ) (ht : t<T)
    (start : (pre t ht).size ≤ M) (finish : (post t ht).size ≤ M)
    (nodes : ∀ j (hj : j<b), (inner t ht j hj).size + (2*k+4) ≤ M) :
    (nestedSteps inner pre post t ht).size + (2*(k^b)+4) ≤ epochFactor k b*M := by
  have htree := (flatEpoch_size (inner t ht) M nodes).trans (historyTreeCost_le hk 1 M b)
  have hinner : (flatEpoch (inner t ht)).size ≤ (k^b)*((1+b)*M) :=
    htree.trans (Nat.mul_le_mul_left _ (by rw [Nat.add_mul,one_mul]; omega))
  have overhead : 2*(k^b)+4 ≤ (2*(k^b)+4)*M := Nat.le_mul_of_pos_right _ hM
  change (wrappedEpoch (pre t ht) (inner t ht) (post t ht)).size + _ ≤ _
  rw [wrappedEpoch_size]
  calc
    _ ≤ M + (k^b)*((1+b)*M) + M + (2*(k^b)+4)*M :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add start hinner) finish) overhead
    _ = _ := by unfold epochFactor; ring

/-- The outer node's true guess type is the disjoint union of its inner guesses,
with no rank, motion ordinal, padding or duplicate witnesses added by nesting. -/
theorem nestedSlots_size (k b M : ℕ) (hk : 0<k) (G : ℕ → Type) [∀ j, Fintype (G j)]
    (fields : ∀ j<b, Fintype.card (G j) ≤ M) : Fintype.card (Slot k G b) ≤ epochFactor k b*M := by
  have h := (slot_card_le k G b M fields).trans (historyTreeCost_le hk 0 M b)
  refine h.trans ?_
  unfold epochFactor
  ring_nf
  omega

private theorem repeated_size {σ U : Type} [Fintype σ] [Fintype U] (k : ℕ) (f : Frame σ U) (n : ℕ) :
    everyLeaf (fun g : Frame σ U => g.size ≤ f.size) n (repeatLeaf k f n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact fun _ => ih

set_option maxHeartbeats 1200000 in
/-- Both kinds of public work on the actual epoch circuit fit the strict 0.92
exponent. The bound is uniform over the physical circuits for every absolute
level and over the number of processors in the specified range. -/
theorem eventually_nested_history_92 {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0<τ) (hτ' : τ < α/100) (hk : 0<k)
    (hteams : τ*Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1≤growth) (hgrowth : τ*Real.logb 2 growth ≤ α/10) :
    ∃ ω : ℝ, 0<ω ∧ ∀ A : ℝ, 0≤A → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r*(n:ℝ)^(9/10:ℝ)) * (growth^T*width n α) * (logWidth r n:ℝ)^D
      ∀ (M : ℕ), (M:ℝ)≤cap →
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps k b (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))),
        f.size+1 ≤ M → (∀ t (ht : t<T), (pre t ht).size ≤ M ∧ (post t ht).size ≤ M) →
        (∀ t (ht : t<T) j (hj : j<b), (inner t ht j hj).size + (2*k+4) ≤ M) →
        (∀ t<T, ∀ j<b, Fintype.card (G t j) ≤ M) →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (k^b) f T)).size +
          Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  have hteam : τ*Real.logb 2 ((k^b)^1 : ℕ) ≤ α := by simpa using hteams
  have hβ : 2*α+9/10+1/100+τ/2000 < (183:ℝ)/200 := by linarith
  obtain ⟨ω,hω,hwork⟩ := eventually_historyTreeCost_below 1 D hα hτ hτ' (pow_pos hk b) hteam hg hgrowth _ hβ
  refine ⟨ω,hω,fun A hA => ?_⟩
  let factor := epochFactor k b
  filter_upwards [hwork (factor*A) (by positivity),
    eventually_rpow_gap (show (183:ℝ)/200 < 92/100 by norm_num) (Q+1)] with n hb gap
  intro r hr hr' T cap M hM σ _ O W G _ _ _ f inner pre post hf hio hn hw
  have bound := hb r hr hr'
  dsimp only at bound
  simp only [Nat.one_mul] at bound
  have hcap : ((factor*M:ℕ):ℝ) ≤ (factor*A)*(r*(n:ℝ)^(9/10:ℝ))*(growth^T*width n α)*(logWidth r n:ℝ)^D := by
    push_cast
    calc
      _ ≤ factor*cap := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
      _ = _ := by dsimp [cap]; ring
  have hfac : 0<factor := by dsimp [factor,epochFactor]; omega
  have hleaf : ((f.size+1:ℕ):ℝ) ≤ (factor*M:ℕ) := by exact_mod_cast hf.trans (Nat.le_mul_of_pos_left M hfac)
  let steps := nestedSteps inner pre post
  let fs := repeatLeaf (k^b) f T
  have hg := compile_size steps T le_rfl fs f.size (factor*M) (repeated_size _ _ _)
    (fun t ht => nestedSteps_size inner pre post hk M (by omega) t ht (hio t ht).1 (hio t ht).2 (hn t ht))
  have hs := slot_card_le (k^b) (fun t => Slot k (G t) b) T (factor*M)
    (fun t ht => nestedSlots_size k b M hk (G t) (hw t ht))
  have gate : ((compile steps T le_rfl fs).size : ℝ) < r*(n:ℝ)^(183/200:ℝ) :=
    (by exact_mod_cast hg : ((compile steps T le_rfl fs).size : ℝ) ≤ historyTreeCost (k^b) (f.size+1) (factor*M) T).trans_lt
      (bound (f.size+1) (factor*M) (hleaf.trans hcap) hcap)
  have slots : (Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T):ℝ) < r*(n:ℝ)^(183/200:ℝ) :=
    (by exact_mod_cast hs : (Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T):ℝ) ≤
        historyTreeCost (k^b) 0 (factor*M) T).trans_lt
      (bound 0 (factor*M) (by simpa using (Nat.cast_nonneg (factor*M)).trans hcap) hcap)
  push_cast
  calc
    _ < (Q:ℝ)*(r*(n:ℝ)^(183/200:ℝ)) + r*(n:ℝ)^(183/200:ℝ) :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left gate.le (Nat.cast_nonneg _)) slots
    _ = r*((Q+1)*(n:ℝ)^(183/200:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg _)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNativeTransport.lean
section

/-! # Numeric port-arity transport of a finite history circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open VPVNP.VerifierNetwork

/-- Transport a public state family to an equal numeric port arity. The original
circuit still reads its native guess pins and produces the same acceptance flag. -/
def resizeSteps {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) (G : ℕ → Type)
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (G i)] (f : Steps k b (W a) G) : Steps k b (W c) G :=
  h ▸ f

/-- A change of arity along numerical equality adds no Boolean gates. -/
theorem resizeSteps_size {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) (G : ℕ → Type)
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (G i)] (f : Steps k b (W a) G) (i : Fin b) :
    (resizeSteps h W G f i.val i.isLt).size = (f i.val i.isLt).size := by subst c; rfl

/-- Read a transported flat history on the original native port and guess pins.
The two casts only rename the physical state wires at the leaves and root. -/
theorem resizeSteps_flat_read {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) (G : ℕ → Type)
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (G i)] (f : Steps k b (W a) G)
    (x : Fin (k^b) → W c 0 → Bool) (g : Slot k G b → Bool) (o : Result (W a b)) :
    (flatEpoch (resizeSteps h W G f)).eval (Sum.elim (fun z => x z.1 z.2) g)
        (Sum.map (cast (congrArg (fun p => W p b) h)) id o) =
      (flatEpoch f).eval (Sum.elim (fun z => x z.1 (cast (congrArg (fun p => W p 0) h) z.2)) g) o := by
  subst c
  cases o <;> rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryRetainedFrame.lean
section

/-! # Sharing the physical pass between the successor directory and retained records

Both consumers read the very same selected motions, measured widths, and
count words. The retained-record emitter may also query any successor row.
The source and the checked geometry are evaluated once. All old immutable
record references can be exposed alongside the newly appended words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP.VerifierNetwork

variable {σ Pre Geo Word : Type*} [Fintype σ] [Fintype Pre] [Fintype Geo] [Fintype Word]
    (source : Frame σ Pre) (geometry : Frame Pre (Geo ⊕ Unit))
    (emit : Frame (Pre ⊕ (Geo ⊕ Unit)) Word)

/-- One shared state update. The geometric validity bit remains at the outer
flag position, and the immutable output words occupy the second state bank. -/
noncomputable def joint : Frame σ ((Geo ⊕ Word) ⊕ Unit) :=
  (emit.withInput.select (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inl) Sum.inr)
    (Sum.inl ∘ Sum.inr ∘ Sum.inr))).subst (geometry.withInput.subst source)

/-- The complete common front-end and selected geometry are each charged only once. -/
theorem joint_size : (joint source geometry emit).size = source.size + geometry.size + emit.size := by
  simp only [joint,Frame.subst_size,Frame.withInput_size,Frame.select_size]

/-- Geometry and guard have exactly the values obtained before appending local records. -/
theorem joint_geometry (x : σ → Bool) (z : Geo) :
    (joint source geometry emit).eval x (.inl (.inl z)) = geometry.eval (source.eval x) (.inl z) := by
  simp [joint,Frame.subst_eval]

/-- The physical bank guard survives the addition of local payload words unchanged. -/
theorem joint_flag (x : σ → Bool) :
    (joint source geometry emit).eval x (.inr ()) = geometry.eval (source.eval x) (.inr ()) := by
  simp [joint,Frame.subst_eval]

/-- Each appended record sees exactly the evaluated pre-cut inputs and post-cut directory,
including the flag if the emitter uses it for invalid profiles. -/
theorem joint_words (x : σ → Bool) (z : Word) :
    (joint source geometry emit).eval x (.inl (.inr z)) =
      emit.eval (Sum.elim (source.eval x) (geometry.eval (source.eval x))) z := by
  simp only [joint,Frame.subst_eval,Frame.select_eval,Sum.elim_inl,Sum.elim_inr,Frame.withInput_eval_inr]
  congr 1
  funext j
  cases j <;> simp

variable {Old New : Type*} [Fintype Old] [Fintype New]

/-- Output all old immutable references and the new words. Selecting old references
from the common state incurs no extra gate and preserves exact readback. -/
noncomputable def append (old : Old → Pre) (fresh : Frame (Pre ⊕ (Geo ⊕ Unit)) New) :
    Frame (Pre ⊕ (Geo ⊕ Unit)) (Old ⊕ New) :=
  fresh.withInput.select (Sum.elim (Sum.inl ∘ Sum.inl ∘ old) Sum.inr)

/-- All additional work in this immutable append is the work of the new-record writer. -/
theorem append_size (old : Old → Pre) (fresh : Frame (Pre ⊕ (Geo ⊕ Unit)) New) :
    (append old fresh).size = fresh.size := by simp [append]

/-- The complete append returns the prior record unchanged on each of its old slots. -/
theorem append_old (old : Old → Pre) (fresh : Frame (Pre ⊕ (Geo ⊕ Unit)) New)
    (x : Pre ⊕ (Geo ⊕ Unit) → Bool) (z : Old) : (append old fresh).eval x (.inl z) = x (.inl (old z)) := by
  simp [append]

/-- Each new slot reads the actual newly generated record word. -/
theorem append_new (old : Old → Pre) (fresh : Frame (Pre ⊕ (Geo ⊕ Unit)) New)
    (x : Pre ⊕ (Geo ⊕ Unit) → Bool) (z : New) : (append old fresh).eval x (.inr z) = fresh.eval x z := by
  simp [append]

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end
