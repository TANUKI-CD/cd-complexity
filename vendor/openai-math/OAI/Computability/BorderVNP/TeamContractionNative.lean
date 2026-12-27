-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ModelExtension
import OAI.Computability.BorderVNP.FiniteProductReplay
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.PackedScanSpec

-- OAI/Computability/BorderVNP/DiagonalNative.lean
section

/-!
# The physical program in the signed contraction

Fix one validator before choosing the processor length. Its prefix occupies
actual literal slots. The remaining slots may encode site descriptions,
residue advice, pin indices, links, or unused zero fields. The same eventual
length threshold covers every choice of these bits and every processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP.RAMTape VPVNP.UniversalMachine Filter
open scoped BigOperators Classical

variable {Port State : Type} [DecidableEq Port] [Fintype Port] [Fintype State]

/-- Every site in the physical contraction uses the same literal code.
The processor threshold is chosen before the number of sites, link layout,
program data and live pin. The decoded runs include their own prefixes. -/
theorem eventually_native_contraction (input : Port) (u : ℕ) (hu : 1 ≤ u)
    (hclock : 2 * (u + 2) + 1 ≤ 100) (code : StackCode Port State)
    (negative : State → Bool) (start : State) :
    let program := TeamClocked.machine input u code negative start
    ∀ᶠ n : ℕ in atTop, ∀ (Pin Wire Proc : Type) [Fintype Wire] [Fintype Proc]
      (layout : Proc → Fin n → InputSlot Pin Wire)
      (tails : Proc → List (InputSlot Pin Wire)),
      (∀ s, List.ofFn (layout s) =
        (programPrefix program).map InputSlot.literal ++ tails s) →
      ∀ pins, signedContraction layout pins =
        ∑ links, ∏ s, TeamStack.paths code negative (n ^ u) start
          (StackCompiler.labeledInput input
            (programPrefix program ++ (tails s).map (InputSlot.read pins links))) := by
  intro program
  filter_upwards [TeamClocked.eventually_prefix_value input u hu hclock code negative start]
    with n compiled
  intro Pin Wire Proc _ _ layout tails hprefix pins
  refine Finset.sum_congr rfl fun links _ => Finset.prod_congr rfl fun s _ => ?_
  let word := fun j => (layout s j).read pins links
  have hraw : List.ofFn word = programPrefix program ++ (tails s).map (InputSlot.read pins links) := by
    change List.ofFn (InputSlot.read pins links ∘ layout s) = _
    rw [← List.map_ofFn, hprefix s, List.map_append, List.map_map]
    simp [InputSlot.read, Function.comp_def]
  have len := congrArg List.length hraw.symm
  rw [List.length_ofFn] at len
  have h := compiled ((tails s).map (InputSlot.read pins links)) len
  change signedCount word = _
  rw [← hraw] at h ⊢
  change signedCount (List.ofFn word).get = _ at h
  simpa only [signedCount, List.ofFn_get, List.length_ofFn, List.get_ofFn, Fin.cast_cast,
    Fin.cast_eq_self] using h

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalLayout.lean
section

/-!
# Literal, pin and link positions of the border diagonal

The first field of each physical processor is the literal, beginning with the
same program. The extra field of team zero carries the matrix pin consecutively
across its processors. Exterior blocks join equal processor numbers in the
two teams. The interior communication layout can be supplied independently.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP.UniversalMachine

variable {R r t d link inner n : ℕ} {Edge : Type}

/-- An internal edge name belongs to one team. An exterior bit belongs to an
unordered team pair, one processor number, and one slot of its direct link. -/
abbrev Wire (R r link : ℕ) (Edge : Type) :=
  (Fin (R + 1) × Edge) ⊕ (Routing.Block (R + 1) × Fin r × Fin link)

/-- Both ends of a direct physical link name the same unordered block. -/
def blockOf (u v : Fin (R + 1)) (hne : u ≠ v) : Routing.Block (R + 1) :=
  if huv : u < v then ⟨(u, v), huv⟩ else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt huv) hne.symm⟩

/-- Reading a paired exterior slot at the opposite endpoint uses the same
summation variable. -/
theorem blockOf_swap (u v : Fin (R + 1)) (hne : u ≠ v) :
    blockOf u v hne = blockOf v u hne.symm := by
  rcases lt_or_gt_of_ne hne with h | h <;> simp [blockOf, h, not_lt_of_gt h]

/-- The designated team reads the first `d` available pin bits in processor
order. All later slots and all other teams' pin fields are fixed zeros. -/
def pinSlot (d : ℕ) (u : Fin (R + 1)) (j : Fin r) (a : Fin t) : InputSlot (Fin d) (Wire R r link Edge) :=
  if u = 0 then
    let position := finProdFinEquiv (j, a)
    if h : position.val < d then .pin ⟨position.val, h⟩ else .literal false
  else .literal false

/-- Each supplied pin bit occurs at exactly its processor-field position in team zero. -/
theorem pinSlot_at (hfit : d ≤ r * t) (i : Fin d) :
    let p := finProdFinEquiv.symm (i.castLE hfit)
    pinSlot (Edge := Edge) (link := link) d (0 : Fin (R + 1)) p.1 p.2 = .pin i := by
  dsimp only
  simp [pinSlot, Nat.mod_add_div, i.isLt]

/-- The exterior slot is ordered by the rank of the other team among those
different from the current one, then by its direct-link bit. -/
def exteriorSlot (u : Fin (R + 1)) (j : Fin r) (offset : Fin (R * link)) :
    InputSlot (Fin d) (Wire R r link Edge) :=
  let ij := finProdFinEquiv.symm offset
  .link (.inr (blockOf u (u.succAbove ij.1) (u.ne_succAbove ij.1), j, ij.2))

/-- The tail following the program literal. It includes the remaining
literal values, live pin field, exterior blocks, interior links and padding. -/
def tail (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link pad : ℕ)
    (u : Fin (R + 1)) (j : Fin r) : List (InputSlot (Fin d) (Wire R r link Edge)) :=
  (List.ofFn fun a => InputSlot.literal (tailBits u j a)) ++
    (List.ofFn fun a : Fin (R * link) => exteriorSlot u j a) ++
    (List.ofFn fun a : Fin (programBits.length + t) => pinSlot d u j a) ++
    (List.ofFn fun a => (interior j a).elim (.literal false) fun e => .link (.inl (u, e))) ++
    List.replicate pad (.literal false)

/-- The two literal-width fields use precisely their declared lengths. -/
theorem length_raw (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link pad : ℕ)
    (u : Fin (R + 1)) (j : Fin r) :
    (programBits.map InputSlot.literal ++ tail programBits tailBits interior d link pad u j).length =
      2 * (programBits.length + t) + R * link + inner + pad := by
  simp [tail]
  omega

/-- Each of the `n` inputs is an actual slot, even if it is only fixed padding. -/
def slots (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link : ℕ)
    (fit : 2 * (programBits.length + t) + R * link + inner ≤ n)
    (site : Fin (R + 1) × Fin r) : Fin n → InputSlot (Fin d) (Wire R r link Edge) :=
  let pad := n - (2 * (programBits.length + t) + R * link + inner)
  let raw : List (InputSlot (Fin d) (Wire R r link Edge)) := programBits.map InputSlot.literal ++ tail programBits tailBits interior d link pad site.1 site.2
  have hr : raw.length = n := (length_raw ..).trans (Nat.add_sub_of_le fit)
  fun j => raw.get (j.cast hr.symm)

/-- The actual `n`-bit layout starts with the common program and delivers
exactly the displayed literal tail to the stack interpreter. -/
theorem ofFn_slots (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link : ℕ)
    (fit : 2 * (programBits.length + t) + R * link + inner ≤ n)
    (site : Fin (R + 1) × Fin r) :
    List.ofFn (slots programBits tailBits interior d link fit site) =
      programBits.map InputSlot.literal ++ tail programBits tailBits interior d link
        (n - (2 * (programBits.length + t) + R * link + inner)) site.1 site.2 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, length_raw]
    omega
  · intros
    rw [List.getElem_ofFn]
    rfl

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamContractionLayout.lean
section

/-! # Independent team sums in the signed diagonal contraction

Every exterior variable is shared by the two endpoint teams. Interior variables have a
team coordinate, so at fixed exterior data the interior assignments can be summed
independently. The bit read at every site is the actual `Diagonal.Layout.slots` bit,
including the whole program, the literal tail, the live pin, clamped interior positions
and the final zero padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Diagonal Diagonal.Layout
open scoped BigOperators Classical

variable {R r t d link inner n : ℕ} {Edge : Type}

/-- All exterior wire indices, one variable per physical direct-link bit. -/
abbrev Exterior (R r link : ℕ) := Routing.Block (R+1) × Fin r × Fin link

/-- A concrete input layout for all teams and processors of a diagonal contraction. -/
structure Wiring (R r t d link inner n : ℕ) (Edge : Type) where
  /-- Literal prefix of the common validator. -/
  program : List Bool
  /-- Pinned or otherwise fixed remainder of each processor's literal. -/
  literal : Fin (R+1) → Fin r → Fin t → Bool
  /-- Actual interior wire read at a processor position, or the constant-zero clamp. -/
  interior : Fin r → Fin inner → Option Edge
  /-- The physical fields all fit before zero padding to the common processor length. -/
  fits : 2*(program.length+t) + R*link + inner ≤ n

variable (G : Wiring R r t d link inner n Edge)

/-- The manuscript's physical slot at each input bit of a processor. -/
def Wiring.slot (site : Fin (R+1) × Fin r) : Fin n → InputSlot (Fin d) (Wire R r link Edge) :=
  Layout.slots G.program G.literal G.interior d link G.fits site

/-- Exterior and independently indexed team-local assignments combine to one assignment
on exactly the wires of the diagonal. -/
def assignments (ext : Exterior R r link → Bool) (int : Fin (R+1) → Edge → Bool) :
    Wire R r link Edge → Bool := Sum.elim (fun p => int p.1 p.2) ext

/-- Reindexing the full assignment as exterior bits followed by all independent team
interior bits is a bijection, including when a wire family is empty. -/
def assignmentEquiv : ((Exterior R r link → Bool) × (Fin (R+1) → Edge → Bool)) ≃
    (Wire R r link Edge → Bool) where
  toFun p := assignments p.1 p.2
  invFun f := (fun j => f (.inr j), fun u e => f (.inl (u,e)))
  left_inv _ := rfl
  right_inv f := by funext i; cases i <;> rfl

/-- Local input word, with the interior bits named solely in this team. -/
def Wiring.word (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (u : Fin (R+1)) (j : Fin r) : Fin n → Bool :=
  fun i => (G.slot (u,j) i).read pin (assignments ext (fun _ => int))

private def exteriorBit (ext : Exterior R r link → Bool) (u : Fin (R+1)) (j : Fin r)
    (i : Fin (R*link)) : Bool :=
  let p := finProdFinEquiv.symm i
  ext (blockOf u (u.succAbove p.1) (u.ne_succAbove p.1),j,p.2)

private def pinBit (pin : Fin d → Bool) (u : Fin (R+1)) (j : Fin r) {m : ℕ} (a : Fin m) : Bool :=
  if u = 0 then
    let p := finProdFinEquiv (j,a)
    if h : p.val < d then pin ⟨p.val,h⟩ else false
  else false

/-- Unmodified sequence of bits inspected by the finite processor table. -/
def Wiring.input (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (u : Fin (R+1)) (j : Fin r) : List Bool :=
  G.program ++ List.ofFn (G.literal u j) ++ List.ofFn (exteriorBit ext u j) ++
    List.ofFn (fun a : Fin (G.program.length+t) => pinBit pin u j a) ++
    List.ofFn (fun i => (G.interior j i).elim false int) ++
    List.replicate (n-(2*(G.program.length+t)+R*link+inner)) false

/-- Reading the actual physical slots only uses the selected team's interior assignment.
Both endpoints of an exterior bit read the same global exterior variable. -/
theorem Wiring.read_bits (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Fin (R+1) → Edge → Bool) (u : Fin (R+1)) (j : Fin r) :
    List.ofFn (fun i => (G.slot (u,j) i).read pin (assignments ext int)) =
      G.input pin ext (int u) u j := by
  have hp (i : Fin (G.program.length+t)) : (pinSlot (Edge := Edge) (link := link) d u j i).read pin
      (assignments ext int) = pinBit pin u j i := by
    by_cases hu : u = 0
    · simp only [pinSlot,pinBit,hu,ite_true]; split <;> rfl
    · simp only [pinSlot,pinBit,hu,ite_false]; rfl
  have hi (i : Fin inner) : ((G.interior j i).elim (.literal false) (fun e => .link (.inl (u,e))) :
      InputSlot (Fin d) (Wire R r link Edge)).read pin (assignments ext int) =
      (G.interior j i).elim false (int u) := by cases G.interior j i <;> rfl
  have he (i : Fin (R*link)) : (exteriorSlot (Edge := Edge) (d := d) u j i).read pin (assignments ext int) =
      exteriorBit ext u j i := rfl
  have hl (b : Bool) : (InputSlot.literal b).read pin (assignments ext int) = b := rfl
  change List.ofFn (InputSlot.read pin (assignments ext int) ∘ G.slot (u,j)) = _
  rw [← List.map_ofFn, Wiring.slot, ofFn_slots, Layout.tail]
  simp only [List.map_append, List.map_ofFn, List.map_replicate, List.map_map,
    Function.comp_def, he, hp, hi, hl, Wiring.input, List.append_assoc]
  rw [show (fun b : Bool => b) = id from rfl, List.map_id]

/-- The local word agrees position by position with the globally wired query. -/
theorem Wiring.read_eq (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Fin (R+1) → Edge → Bool) (u : Fin (R+1)) (j : Fin r) :
    (fun i => (G.slot (u,j) i).read pin (assignments ext int)) = G.word pin ext (int u) u j := by
  apply List.ofFn_injective
  exact (G.read_bits pin ext int u j).trans (G.read_bits pin ext (fun _ => int u) u j).symm

variable [Fintype Edge]

/-- Integer value of one team of signed universal processors, after fixing the exterior
inputs and pin. Each physical interior link is summed once. -/
noncomputable def Wiring.value (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) : ℤ :=
  ∑ int : Edge → Bool, ∏ j : Fin r, signedCount (G.word pin ext int u j)

/-- Expand the local signed coefficients using their actual canonical `n^100`-tick
witnesses. Distinct processor choices contribute separately even at equal terminal states. -/
theorem Wiring.value_eq_witnesses (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) :
    G.value pin ext u = ∑ int : Edge → Bool, ∑ witnesses : Fin r → Fin (n^100) → Bool,
      ∏ j : Fin r, signedWitness (G.word pin ext int u j) (witnesses j) := by
  simp only [Wiring.value,signedCount_eq_sum_witnesses,Fintype.prod_sum]

/-- Exact decomposition of the signed contraction over the paper's actual slot layout:
sum over shared exterior assignments of the product of the independently summed teams. -/
theorem Wiring.contraction_eq (pin : Fin d → Bool) :
    signedContraction G.slot pin = ∑ ext, ∏ u, G.value pin ext u := by
  classical
  let E := assignmentEquiv (R := R) (r := r) (link := link) (Edge := Edge)
  let total := fun links : Wire R r link Edge → Bool =>
    ∏ proc, signedCount (fun j => (G.slot proc j).read pin links)
  have reindex : signedContraction G.slot pin = ∑ p, total (E p) := by
    unfold signedContraction
    apply Finset.sum_equiv E.symm (by simp)
    intro p _
    rw [E.apply_symm_apply]
  rw [reindex, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ext _
  rw [show (∏ u, G.value pin ext u) = ∑ ints : Fin (R+1) → Edge → Bool,
      ∏ u, ∏ j, signedCount (G.word pin ext (ints u) u j) from Fintype.prod_sum _]
  apply Finset.sum_congr rfl
  intro ints _
  dsimp only [total]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro u _
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg signedCount (G.read_eq pin ext ints u j)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamContractionNative.lean
section

/-! # Signed team values as finite sums over actual replay leaves

One fixed table is compiled once, before the input length is chosen. Each copy of the
universal processor observes its own actual program prefix and data. At any sufficiently
large common length the signed team value is the finite sum of products of terminal
weights over one interior assignment and one exact physical replay leaf per processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape UniversalMachine Filter
open scoped BigOperators Classical

variable {R r t d link inner n : ℕ} {Edge : Type} {K Q : Type}
variable [DecidableEq K] [Fintype K] [Fintype Q]

private theorem list_input (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Edge → Bool) (u : Fin (R+1)) (j : Fin r) :
    List.ofFn (G.word pin ext int u j) = G.input pin ext int u j :=
  G.read_bits pin ext (fun _ => int) u j

/-- The literal code in all sufficiently long physical slots has precisely the signed
stack value of its own input, including that code and its complete public literal. -/
theorem eventually_site_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (negative : Q → Bool) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type)
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (TeamClocked.machine input u C negative start) →
      ∀ pin ext int team j, signedCount (G.word pin ext int team j) =
        TeamStack.paths C negative (n^u) start
          (StackCompiler.labeledInput input (G.input pin ext int team j)) := by
  filter_upwards [TeamClocked.eventually_prefix_value input u hu clock C negative start] with n compiled
  intro R r t d link inner Edge G hg pin ext int team j
  let word := G.word pin ext int team j
  let raw := G.input pin ext int team j
  let payload := raw.drop G.program.length
  have heq : raw = G.program ++ payload := by simp [payload,raw,Wiring.input,List.append_assoc]
  have hraw : List.ofFn word = G.program ++ payload := (list_input ..).trans heq
  have hlen : (G.program ++ payload).length = n := by rw [← hraw,List.length_ofFn]
  have hc := compiled payload (by simpa only [← hg] using hlen)
  rw [← hg, ← hraw] at hc
  have hout : raw = List.ofFn word := (list_input ..).symm
  change signedCount word = TeamStack.paths C negative (n^u) start (StackCompiler.labeledInput input raw)
  rw [hout]
  simpa only [signedCount, List.ofFn_get, List.length_ofFn, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self]
    using hc

/-- Finite family of local replay leaves, indexed by each processor's own consumed
choices and terminal sign for the specified interior links. -/
def physicalLeaves (G : Wiring R r t d link inner n Edge) (input : K) (C : StackCode K Q)
    (negative : Q → Bool) (start : Q) (u : ℕ) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (team : Fin (R+1)) (j : Fin r) :=
  Replay.leaves C negative (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j))

/-- Reindex the team's actual universal coefficients by independent local accepting
replays. The one common length threshold works for all numbers of processors, shared
wire types, assigned links, and live pins. -/
theorem eventually_replay_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (negative : Q → Bool) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (TeamClocked.machine input u C negative start) →
      ∀ pin ext team, G.value pin ext team =
        ∑ int : Edge → Bool,
          ∑ leaves : (j : Fin r) → ↥(physicalLeaves G input C negative start u pin ext int team j),
            ∏ j, TeamTape.haltWeight true (leaves j).val.2 := by
  filter_upwards [eventually_site_value input u hu clock C negative start] with n atLength
  intro R r t d link inner Edge _ G hG pin ext team
  unfold Wiring.value
  apply Finset.sum_congr rfl
  intro int _
  refine Eq.trans ?_ (Fintype.prod_sum (fun j (z : ↥(physicalLeaves G input C negative start u pin ext int team j)) =>
    TeamTape.haltWeight true z.val.2))
  apply Finset.prod_congr rfl
  intro j _
  rw [atLength _ _ _ _ _ _ _ G hG,Replay.paths_eq_sum]
  exact (Finset.sum_coe_sort (physicalLeaves ..) (fun x => TeamTape.haltWeight true x.2)).symm

end TeamContraction

end BorderVNP
end Computability
end OAI

end
