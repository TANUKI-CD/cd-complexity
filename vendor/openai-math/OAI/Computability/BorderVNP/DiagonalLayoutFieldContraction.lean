-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ModelExtension
import OAI.Computability.BorderVNP.FiniteProductReplay
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import OAI.Computability.BorderVNP.DiagonalPostInputMap
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.TeamContractionNative
import OAI.Computability.BorderVNP.ResidueJetChange

-- OAI/Computability/BorderVNP/FiniteContraction.lean
section

/-! # Exact finite-field contractions in §§7–8

The live contraction uses the actual field-valued universal program. A proposed
batch network is substituted at the same exterior slots but summed with an
independent internal assignment. Through adaptive packing the substituted
value becomes the sum of products of the contracted cell tables. Each routed
assignment of a fixed expansion term is counted once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Packing Diagonal
open VPVNP.RAMTape VPVNP.UniversalMachine Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The batched finite-field tensor of Theorem 3.4, as a bit tensor with one
external port per processor input bit. -/
noncomputable def tensorPower (F : Type*) [Field F] [Fintype F] (n r : ℕ)
    (x : Ports (fun _ : Fin r × Fin n => 1)) : F :=
  ∏ j : Fin r, FPath.U F (fun i => x (j,i) 0)

/-- Restrict the exterior bits of a recursively packed network to a particular
original copy. The remaining indices are its original terminal types and widths. -/
def copyPorts {P : Type} {bits : P → ℕ} (b K : ℕ) : (t : ℕ) →
    Ports (packWidth bits b K t) → PackPorts Unit b K t → Ports bits
  | 0, x, i => fun p => x (i.1,p)
  | t+1, x, i => copyPorts b K t (fun p => x (i.1,p)) i.2

omit [Fintype F] in
/-- Original copies inside a pack have independent internal indices. -/
theorem unshortened_copies {P : Type} {bits : P → ℕ} {D : ℕ}
    (B : ValuedPack F D bits) (b K t : ℕ) (x : Ports (packWidth bits b K t)) :
    (unshortened B b K t).tensor x =
      ∏ i : PackPorts Unit b K t, B.tensor (copyPorts b K t x i) := by
  induction t with
  | zero =>
    calc
      _ = ∏ i : Fin b, B.tensor (fun p => x (i,p)) :=
        Network.parallel_value (fun _ : Fin b => B.1) (fun _ => B.2) x
      _ = _ := by
        change _ = ∏ i : Fin b × Unit, B.tensor (fun p => x (i.1,p))
        rw [Fintype.prod_prod_type]
        simp
  | succ t ih =>
    calc
      _ = ∏ i : Fin K, (unshortened B b K t).tensor (fun p => x (i,p)) :=
        Network.parallel_value (fun _ : Fin K => (unshortened B b K t).1)
          (fun _ => (unshortened B b K t).2) x
      _ = _ := by
        change _ = ∏ i : Fin K × PackPorts Unit b K t, B.tensor (copyPorts b K t (fun p => x (i.1,p)) i.2)
        rw [Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun i _ => ih (fun p => x (i,p))

variable {n r D b K : ℕ}
private abbrev unitBits (n r : ℕ) := fun _ : Fin r × Fin n => 1

/-- With one bit assignment for the shared live links, the exterior values of each
original network copy can be read by the same physical pin layout. -/
noncomputable def live {Wire : Type*} [Fintype Wire] (t : ℕ)
    (inputs : (Wire → Bool) → Ports (packWidth (unitBits n r) b K t)) : F :=
  ∑ links, ∏ team : PackPorts Unit b K t, tensorPower F n r (copyPorts b K t (inputs links) team)

/-- Substituting a network for each team preserves the live scalar contraction
if and only insofar as the network is used on inputs where the batched identity holds. -/
theorem live_eq_substituted {Wire : Type*} [Fintype Wire] (t : ℕ)
    (B : ValuedPack F D (unitBits n r))
    (computes : ∀ x, B.tensor x = tensorPower F n r x)
    (inputs : (Wire → Bool) → Ports (packWidth (unitBits n r) b K t)) :
    live t inputs = ∑ substitutedLinks, (unshortened B b K t).tensor (inputs substitutedLinks) := by
  apply Finset.sum_congr rfl
  intro links _
  rw [unshortened_copies]
  exact Finset.prod_congr rfl fun _ _ => (computes _).symm

/-- The exact adaptive history and its independently assigned cell interiors give
the substituted value in the finite-field model. No invertibility of any local
entry, including zero weights, is required. -/
theorem live_eq_cell_expansion {Wire Cell : Type} [Fintype Wire] [Fintype Cell] [DecidableEq Cell]
    (B : ValuedPack F D (unitBits n r)) (computes : ∀ x, B.tensor x = tensorPower F n r x)
    (t : ℕ) (select : ∀ l (child : Fin K → ValuedPack F D (packWidth (unitBits n r) b K l)),
      Shortening.History (parallelPacks child))
    (inputs : (Wire → Bool) → Ports (packWidth (unitBits n r) b K t)) :
    let epoch := fun l child => replacementProfiles (select l child)
    let H := packHistory (unshortened B b K 0) epoch t
    ∀ (cells : (h : H.Index) → (H.term h).1.Site → Cell)
      (pos : Cell → {x : EuclideanSpace ℝ (Fin D) // ‖x‖ ≤ 1}),
    live t inputs = ∑ links, ∑ h : H.Index,
      let pack := H.term h
      (pack.1.cellNetwork (cells h) pos).value (pack.1.cellTables (cells h) pos pack.2) (inputs links) := by
  intro epoch H cells pos
  rw [live_eq_substituted t B computes]
  apply Finset.sum_congr rfl
  intro links _
  rw [show (unshortened B b K t).tensor (inputs links) =
      ∑ h : H.Index, (H.term h).tensor (inputs links) from
    value_packHistory B epoch (exactEpoch_of_replacements select) t (inputs links)]
  exact Finset.sum_congr rfl fun h _ => (Network.value_cellNetwork _ _ _ _ _).symm

omit [Fintype F] in
/-- The routed header, two checked hops, and padding have exactly one compatible
physical assignment for each fixed contraction term. This also counts the unit term
with its single all-zero padding assignment. -/
theorem sum_routed {R : ℕ} (hR : 2 < R) (width : Fin R → Fin R → ℕ)
    {Header Pad : Type*}
    [Fintype (Routing.Messages hR width Header Pad)] (fixed : Routing.Block R)
    (header : Header) (high payload : Fin R → Fin R → ℕ → Bool) (v : F) :
    (∑ m : Routing.Messages hR width Header Pad,
      if Routing.Checks hR width fixed header high payload m then v else 0) = v := by
  obtain ⟨chosen,ok,unique⟩ := Routing.existsUnique_messages (Pad := Pad) hR width fixed header high payload
  have he m : Routing.Checks hR width fixed header high payload m ↔ m = chosen :=
    ⟨unique m, fun h => h ▸ ok⟩
  simp [he]

/-- Compile one weighted validator for every processor, with its own literal prefix
in the physical input, then evaluate the product over all team and link choices. -/
theorem native_contraction {Port State : Type} [DecidableEq Port] [Fintype Port] [Fintype State]
    (input : Port) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (code : StackCode Port State) (factor terminal : State → F) (start : State) :
    ∃ program : Program, ∀ᶠ n : ℕ in atTop, ∀ (Wire Proc : Type) [Fintype Wire] [Fintype Proc]
      (layout : Proc → Fin n → InputSlot Empty Wire) (tails : Proc → List (InputSlot Empty Wire)),
      (∀ s, List.ofFn (layout s) = (programPrefix program).map InputSlot.literal ++ tails s) →
      (∑ links, ∏ proc, FPath.U F (fun j => (layout proc j).read Empty.elim links)) =
      ∑ links, ∏ proc, FieldStack.productPaths code factor terminal (n^u) start
        (StackCompiler.labeledInput input
          (programPrefix program ++ (tails proc).map (InputSlot.read Empty.elim links))) := by
  obtain ⟨program,hprog⟩ := FieldStack.eventually_product_program input u hu hexp code factor terminal start
  refine ⟨program,?_⟩
  filter_upwards [hprog] with n hn
  intro Wire Proc _ _ layout tails hprefix
  refine Finset.sum_congr rfl fun links _ => Finset.prod_congr rfl fun s _ => ?_
  let word := fun j => (layout s j).read Empty.elim links
  have hr : List.ofFn word = programPrefix program ++ (tails s).map (InputSlot.read Empty.elim links) := by
    change List.ofFn (InputSlot.read Empty.elim links ∘ layout s) = _
    rw [← List.map_ofFn, hprefix s, List.map_append, List.map_map]
    simp [InputSlot.read, Function.comp_def]
  have hlen := congrArg List.length hr.symm
  rw [List.length_ofFn] at hlen
  have h := hn ((tails s).map (InputSlot.read Empty.elim links)) hlen
  rw [← hr] at h ⊢
  change FPath.U F (List.ofFn word).get = _ at h
  simpa only [FPath.U_eq_paths, List.ofFn_get, List.length_ofFn, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self] using h

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteTeamContraction.lean
section

/-! # Field-valued processor teams with the physical diagonal wiring

The live contraction uses the manuscript's literal prefix, private and shared
link positions, and its zero-clamped slots. The same physical assignment can
be read as the ports of the repeated batch network. On each accepting native
trace, field weights also survive the unique extension to the checked team
history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTeam

open TeamContraction VPVNP.RAMTape VPVNP.UniversalMachine Diagonal Crossing Packing Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]
variable {R r t d link inner n : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge)

/-- The value of the physical field processors in one team at fixed exterior data. -/
noncomputable def fieldValue [Fintype Edge] (F : Type*) [Field F] [Fintype F]
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (team : Fin (R+1)) : F :=
  ∑ int : Edge → Bool, ∏ j : Fin r, FPath.U F (G.word pin ext int team j)

/-- The actual physical contraction over all shared and interior bits. -/
noncomputable def fieldContraction [Fintype Edge] (F : Type*) [Field F] [Fintype F] (pin : Fin d → Bool) : F :=
  ∑ links : Layout.Wire R r link Edge → Bool, ∏ proc : Fin (R+1) × Fin r,
    FPath.U F (fun i => (G.slot proc i).read pin links)

/-- Reindex the physical assignments by shared bits and independent teams. -/
theorem fieldContraction_eq [Fintype Edge] (pin : Fin d → Bool) :
    fieldContraction G F pin = ∑ ext, ∏ team, fieldValue G F pin ext team := by
  let E := assignmentEquiv (R := R) (r := r) (link := link) (Edge := Edge)
  let total := fun links : Layout.Wire R r link Edge → Bool =>
    ∏ proc, FPath.U F (fun j => (G.slot proc j).read pin links)
  rw [show fieldContraction G F pin = ∑ p, total (E p) from (E.sum_comp total).symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ext _
  rw [show (∏ u, fieldValue G F pin ext u) = ∑ ints : Fin (R+1) → Edge → Bool,
      ∏ u, ∏ j, FPath.U F (G.word pin ext (ints u) u j) from Fintype.prod_sum _]
  apply Finset.sum_congr rfl
  intro ints _
  dsimp only [total]
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun j _ => congrArg (FPath.U F) (G.read_eq pin ext ints u j)

/-- Insert each physical processor word into the corresponding nested pack ports. -/
def packInputs {P : Type} {bits : P → ℕ} (b K : ℕ) : (h : ℕ) →
    (PackPorts Unit b K h → Ports bits) → Ports (packWidth bits b K h)
  | 0, word, p => word (p.1,()) p.2
  | h+1, word, p => packInputs b K h (fun i => word (p.1,i)) p.2

/-- Each original processor reads its own word after the nesting of parallel copies. -/
theorem copyPorts_packInputs {P : Type} {bits : P → ℕ} (b K h : ℕ)
    (words : PackPorts Unit b K h → Ports bits) (i : PackPorts Unit b K h) :
    FiniteDiagonal.copyPorts b K h (packInputs b K h words) i = words i := by
  induction h with
  | zero => rfl
  | succ h ih => exact ih (fun j => words (i.1,j)) i.2

/-- Reindex the actual live wiring into precisely the team copies of the packed
network. Subsequent substitution can now use its original terminal order. -/
theorem fieldContraction_eq_live [Fintype Edge] (b K h : ℕ) (e : PackPorts Unit b K h ≃ Fin (R+1))
    (pin : Fin d → Bool) :
    fieldContraction G F pin = FiniteDiagonal.live (F := F) (n := n) (r := r) (b := b) (K := K) h
      (fun links => packInputs b K h (fun team proc _ => (G.slot (e team,proc.1) proc.2).read pin links)) := by
  unfold fieldContraction FiniteDiagonal.live
  apply Finset.sum_congr (by ext z; simp)
  intro links _
  rw [Fintype.prod_prod_type]
  simp only [copyPorts_packInputs,FiniteDiagonal.tensorPower]
  exact (e.prod_comp (fun team => ∏ j, FPath.U F (fun i => (G.slot (team,j) i).read pin links))).symm

variable {K Q : Type} [Fintype K] [DecidableEq K] [Fintype Q]

/-- A fixed finite-field validator evaluated on each literal processor word. The
common threshold is independent of the team count, shared wires, and all bit values. -/
theorem eventually_site_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (weight : Q → F) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type)
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (FieldStack.clockedMachine input u C weight start) →
      ∀ pin ext int team j, FPath.U F (G.word pin ext int team j) =
        FieldStack.paths C weight (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j)) := by
  filter_upwards [FieldStack.eventually_prefix_value input u hu clock C weight start] with n compiled
  intro R r t d link inner Edge G hg pin ext int team j
  let word := G.word pin ext int team j
  let raw := G.input pin ext int team j
  let payload := raw.drop G.program.length
  have hl : List.ofFn word = raw := G.read_bits pin ext (fun _ => int) team j
  have heq : raw = G.program ++ payload := by simp [payload,raw,Wiring.input,List.append_assoc]
  have hraw := hl.trans heq
  have hlen : (G.program ++ payload).length = n := by rw [← hraw,List.length_ofFn]
  have hc := compiled payload (by simpa only [← hg] using hlen)
  rw [← hg,← hraw] at hc
  change FPath.U F word = FieldStack.paths C weight (n^u) start (StackCompiler.labeledInput input raw)
  rw [← hl]
  simpa only [FPath.U_eq_paths,List.ofFn_get,List.length_ofFn,List.get_ofFn,Fin.cast_cast,Fin.cast_eq_self] using hc

variable {w : ℕ} {S : Type*}

/-- The native field sum records a factor for each chronological processor event. -/
noncomputable def nativeValue (M : MachineInput w S) (b : Bounds r M.inputSize) (weight : TeamRAM.Event w → F) : F :=
  letI := Fintype.ofFinite (NativePath M b.ticks b.burst b.privateClock)
  ∑ p : NativePath M b.ticks b.burst b.privateClock, (p.val.map weight).prod

/-- Field sum over the independently checked histories, with the actual block boundaries. -/
noncomputable def historyValue (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w)
    (weight : TeamRAM.Event w → F) : F :=
  letI := Fintype.ofFinite (CheckedHistory M b place)
  ∑ t : CheckedHistory M b place, t.val.weight weight

omit [Fintype F] in
/-- Each path has exactly one checked history and preserves its field product. -/
theorem historyValue_eq_native (M : MachineInput w S) (b : Bounds r M.inputSize)
    (place : Placement b w) (weight : TeamRAM.Event w → F) :
    historyValue M b place weight = nativeValue M b weight := by
  unfold historyValue nativeValue
  apply Finset.sum_equiv (pathEquivHistory M b place).symm (by simp)
  intro t _
  exact t.property.1.weight_eq weight

end FieldTeam

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteTeamReplayValue.lean
section

/-! # Exact field sums over physical team replay leaves

Each team assignment supplies a different input word to every copy of the fixed
validator. Its value is the sum over actual binary executions of those copies.
The common exterior assignment is chosen once for the entire contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTeam

open TeamContraction VPVNP.RAMTape VPVNP.UniversalMachine Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {K Q : Type} [DecidableEq K] [Fintype K] [Fintype Q]
variable {R r t d link inner n : ℕ} {Edge : Type}

/-- Accepting executions at one literal site. Their keys are the exact consumed
choices and their values come from the actual terminal labels. -/
def physicalLeaves (G : Wiring R r t d link inner n Edge) (input : K) (C : StackCode K Q)
    (w : Q → F) (start : Q) (u : ℕ) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (team : Fin (R+1)) (j : Fin r) : Finset (List Bool × F) :=
  FieldReplay.leaves C w (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j))

/-- Expanding each processor by its exact accepting executions introduces one
independent choice tape per processor and one interior assignment per team. -/
theorem eventually_replay_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (w : Q → F) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (FieldStack.clockedMachine input u C w start) →
      ∀ pin ext team, fieldValue G F pin ext team =
        ∑ int : Edge → Bool,
          ∑ leaves : (j : Fin r) → ↥(physicalLeaves G input C w start u pin ext int team j),
            ∏ j, (leaves j).val.2 := by
  filter_upwards [eventually_site_value input u hu clock C w start] with n hsite
  intro R r t d link inner Edge _ G hG pin ext team
  unfold fieldValue
  apply Finset.sum_congr rfl
  intro int _
  refine Eq.trans ?_ (Fintype.prod_sum (fun j (z : ↥(physicalLeaves G input C w start u pin ext int team j)) =>
    z.val.2))
  apply Finset.prod_congr rfl
  intro j _
  rw [hsite _ _ _ _ _ _ _ G hG, FieldReplay.paths_eq_sum]
  exact (Finset.sum_coe_sort (physicalLeaves ..) Prod.snd).symm

/-- The whole wired network sums once over common exterior bits and, at each team,
sums all interior settings and their genuine accepting replay tuples. -/
theorem eventually_replay_contraction (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (w : Q → F) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (FieldStack.clockedMachine input u C w start) →
      ∀ pin, fieldContraction G F pin =
        ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1),
          ∑ int : Edge → Bool,
            ∑ leaves : (j : Fin r) → ↥(physicalLeaves G input C w start u pin ext int team j),
              ∏ j, (leaves j).val.2 := by
  filter_upwards [eventually_replay_value input u hu clock C w start] with n teamValue
  intro R r t d link inner Edge _ G hG pin
  rw [fieldContraction_eq]
  exact Finset.sum_congr rfl fun ext _ => Finset.prod_congr rfl fun team _ =>
    teamValue _ _ _ _ _ _ _ G hG pin ext team

end FieldTeam

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalLayoutFieldContraction.lean
section

/-! # Finite-field evaluation of the full physical layout

A finite field accumulator on a fixed processor table multiplies the actual
local factors of each path. At every sufficiently large processor length the
sum over shared links can therefore be computed from the product-weighted
paths on the complete physical words. Substitution into a packed network uses
those same words at the original batch ports and expands into its actual cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP RAMTape UniversalMachine Filter Crossing Packing TeamContraction FieldTeam
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The one compiled literal realizes the finite-field product-weighted validator on
the complete wiring. Its threshold is independent of the assignments, geometry and
number of teams, and the factors may be arbitrary elements of the finite field. -/
theorem eventually_field_product_contraction {K Q : Type} [DecidableEq K] [Fintype K] [Fintype Q]
    (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (factor terminal : Q → F) (start : Q) :
    let P := FieldStack.clockedMachine input u (FieldStack.productCode C factor)
      (FieldStack.productOutput factor terminal) (start,Fintype.equivFin F 1)
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix P → ∀ pin,
      fieldContraction G F pin = ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1),
        ∑ int : Edge → Bool, ∏ j : Fin r,
          FieldStack.productPaths C factor terminal (n^u) start
            (StackCompiler.labeledInput input (G.input pin ext int team j)) := by
  intro P
  filter_upwards [FieldTeam.eventually_site_value input u hu clock (FieldStack.productCode C factor)
    (FieldStack.productOutput factor terminal) (start,Fintype.equivFin F 1)] with n atLength
  intro R r t d link inner Edge _ G hG pin
  rw [fieldContraction_eq]
  apply Finset.sum_congr rfl
  intro ext _
  apply Finset.prod_congr rfl
  intro team _
  unfold fieldValue
  apply Finset.sum_congr rfl
  intro int _
  apply Finset.prod_congr rfl
  intro j _
  simpa only [FieldStack.productCode_value,one_mul] using
    atLength _ _ _ _ _ _ _ G hG pin ext int team j

/-- The field value of a real layout, with the original team order, equals the
sum over the independently assigned cell interiors of the adaptively packed network. -/
theorem field_contraction_eq_cells {R r t d link inner n D b K : ℕ}
    {Edge Cell : Type} [Fintype Edge] [Fintype Cell] [DecidableEq Cell]
    (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (B : ValuedPack F D (fun _ : Fin r × Fin n => 1))
    (computes : ∀ x, B.tensor x = FiniteDiagonal.tensorPower F n r x)
    (h : ℕ) (e : PackPorts Unit b K h ≃ Fin (R+1))
    (select : ∀ l (child : Fin K → ValuedPack F D (packWidth (fun _ : Fin r × Fin n => 1) b K l)),
      Shortening.History (parallelPacks child)) :
    let H := packHistory (unshortened B b K 0) (fun l child => replacementProfiles (select l child)) h
    ∀ (cells : (i : H.Index) → (H.term i).1.Site → Cell)
      (pos : Cell → {x : EuclideanSpace ℝ (Fin D) // ‖x‖ ≤ 1}),
      fieldContraction G F pin = ∑ links : Layout.Wire R r link Edge → Bool, ∑ i : H.Index,
        let p := H.term i
        (p.1.cellNetwork (cells i) pos).value (p.1.cellTables (cells i) pos p.2)
          (packInputs b K h (fun team proc _ => (G.slot (e team,proc.1) proc.2).read pin links)) := by
  intro H cells pos
  rw [fieldContraction_eq_live G b K h e pin]
  have expansion := FiniteDiagonal.live_eq_cell_expansion (Wire := Layout.Wire R r link Edge)
    B computes h select
    (fun links => packInputs b K h (fun team proc _ => (G.slot (e team,proc.1) proc.2).read pin links))
    cells pos
  exact expansion.trans (Finset.sum_congr (by ext; simp) (fun _ _ => rfl))

/-- Replacing checked histories by actual native RAM traces preserves the full
field-valued contraction, including factors outside the prime subfield. -/
theorem field_contraction_eq_native_values {R r t d link inner n w : ℕ}
    {Edge : Type} [Fintype Edge] {S : Type*} (G : Wiring R r t d link inner n Edge)
    (pin : Fin d → Bool)
    (M : (Exterior R r link → Bool) → Fin (R+1) → MachineInput w S)
    (b : ∀ ext team, Bounds r (M ext team).inputSize)
    (place : ∀ ext team, Placement (b ext team) w)
    (weight : (Exterior R r link → Bool) → Fin (R+1) → TeamRAM.Event w → F)
    (localHistories : ∀ ext team, fieldValue G F pin ext team =
      FieldTeam.historyValue (M ext team) (b ext team) (place ext team) (weight ext team)) :
    fieldContraction G F pin = ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1),
      FieldTeam.nativeValue (M ext team) (b ext team) (weight ext team) := by
  rw [fieldContraction_eq]
  exact Finset.sum_congr rfl fun ext _ => Finset.prod_congr rfl fun team _ =>
    (localHistories ext team).trans (FieldTeam.historyValue_eq_native ..)

end Diagonal

end BorderVNP
end Computability
end OAI

end
