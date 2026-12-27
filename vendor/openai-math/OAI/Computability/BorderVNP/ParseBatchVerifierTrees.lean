-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.ParseBatchPrewireBudget
import OAI.Computability.BorderVNP.ResidueEntryReaderExtension
import OAI.Computability.BorderVNP.ShortenEpochLocality
import OAI.Computability.BorderVNP.ResidueEntryBudgetFamily
import OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
import OAI.Computability.BorderVNP.ParseBatchBitSum
import OAI.Computability.BorderVNP.ResidueJetChange
import OAI.Computability.BorderVNP.GeometryFrameEncoding
import OAI.Computability.BorderVNP.ParseBatchRecordsValid

-- OAI/Computability/BorderVNP/FiniteProcessorScale.lean
section

/-! # Finite-field team simulation uniformly over all admissible team sizes

The admissible team exponent precedes the program and field. Each fixed
field processor has a common length threshold for all team counts, exterior
wiring, advice, private input pins and physical interior assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM UniversalMachine TeamContraction TeamContraction.ProcessorSlots TeamSite
open TeamSiteConsistency TeamSiteEvents TeamTapeHandoff TeamScales Filter
open scoped BigOperators Classical
open private log_dominates from OAI.Computability.BorderVNP.CoverLorentzFrames

/-- Number of freely supplied literal bits after the actual field program and its
physical register and handoff metadata. -/
noncomputable def freeWidth (physical : Program) (α : ℝ) (args regs teams w n : ℕ) :=
  literal α n - freeStartWith physical teams args regs w n

private theorem start_le (physical : Program) (args regs teams w n : ℕ) (hr : 0 < teams)
    (hn : 0 < n) (wide : logWidth teams n ≤ w) :
    freeStartWith physical teams args regs w n ≤ ((programPrefix physical).length+args+regs+48)*w := by
  obtain ⟨hL,hnlog,htlog⟩ := log_dominates hr hn
  have h₁ : Nat.clog 2 (n+1) ≤ w := hnlog.trans wide
  have h₂ : Nat.clog 2 teams ≤ w := htlog.trans wide
  have hw : 1 ≤ w := hL.trans wide
  let len := (programPrefix physical).length
  have hp : len ≤ len*w := Nat.le_mul_of_pos_right _ hw
  unfold freeStartWith FiniteBoot.offset entryLiteral cutWidth setupWidth prefixCapacity
  change len + (4*Nat.clog 2 (n+1)+2 + ((2*(w+1)+1+(2*Nat.clog 2 (n+1)+1))+
    ((args+8)*w+2+(1+(regs+2)*w)+(2*Nat.clog 2 (n+1)+1)+2*(2*Nat.clog 2 teams+1)+1+1))) ≤ (len+args+regs+48)*w
  nlinarith

/-- The charged word geometry, exact length and free suffix of the true field literal. -/
structure Scale (physical : Program) (pc regs args : ℕ) (α ξ : ℝ) (teams n other w e : ℕ) : Prop where
  /-- Real RAM, sorter and chronological cutoff. -/
  baseline : Geometry teams n pc w (block ξ n) (width n (1/2)) (ticks ξ teams n) e
  /-- Decodability of virtual owners and layers. -/
  dimensions : 2+e+Nat.clog 2 teams ≤ n
  /-- Space for the widened memory records. -/
  widened : w+1 ≤ n
  /-- Size of the actual sorter-message slice. -/
  comparators : TeamTapeInputRoute.comparisonSize (Nat.clog 2 teams) e (w+1) ≤ n
  /-- At least half the literal remains available after the true field prefix. -/
  reserved : 2*freeStartWith physical teams args regs w n ≤ literal α n
  /-- Length of the true field literal. -/
  literalSize : entryLiteral physical (w+1) n (prefixCapacity teams args regs w n+1+freeWidth physical α args regs teams w n) = literal α n
  /-- Per-site input capacity. -/
  localInput : 2*literal α n+other*link ξ (other+1) n ≤ 3*block ξ n
  /-- The true word strides and the prescribed shared interior edges fit. -/
  fits : fitsWith physical regs args teams w (freeWidth physical α args regs teams w n) other (link ξ (other+1) n) n e

variable {pc reg k a m g teams n other w e : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F] {α ξ : ℝ}
variable (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)

/-- Replace the fixed finite processor description while retaining the same RAM and
sorter geometry. The new description and its complete startup header fit the literal. -/
theorem Scale.of_reserved (physical : Program) (geo : SiteGeometry P lib α ξ teams n other w e)
    (reserved : 2*freeStartWith physical teams k reg w n ≤ literal α n) :
    Scale physical pc reg k α ξ teams n other w e := by
  let free := freeWidth physical α k reg teams w n
  have litEq : entryLiteral physical (w+1) n (prefixCapacity teams k reg w n+1+free) = literal α n := by
    unfold freeWidth freeStartWith FiniteBoot.offset entryLiteral at *
    dsimp only [free,freeWidth,freeStartWith,FiniteBoot.offset,entryLiteral]
    omega
  have fit := geo.fits
  unfold Fits at fit
  rw [geo.stride] at fit
  refine ⟨geo.baseline,geo.dimensions,geo.widened,geo.comparators,reserved,litEq,geo.localInput,?_⟩
  unfold fitsWith entryStride
  rw [litEq]
  exact fit

variable (geo : Scale (machine P lib weights) pc reg k α ξ teams n other w e)

/-- Install arbitrary data after the true field processor's fixed prefix. -/
noncomputable def Scale.data (publicWords : Fin (other+1) → Fin k → Word w)
    (registers : Fin (other+1) → Fin reg → Word w) (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib weights) α k reg teams w n) → Bool) :
    SiteData other teams reg k w (freeWidth (machine P lib weights) α k reg teams w n) :=
  ⟨publicWords,⟨block ξ n,geo.baseline.blockWord⟩,⟨ticks ξ teams n,geo.baseline.tickWord⟩,
    ⟨width n (1/2),geo.baseline.capWord⟩,registers,advice,free⟩

/-- All legal fields of the exact fixed-width site geometry admit the field-valued
native execution and its physical path correspondence, with arbitrary constants. -/
def AtScale (hr : 0 < teams) : Prop :=
  ∀ (pub : Fin (other+1) → Fin k → Word w) (regs : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib weights) α k reg teams w n) → Bool),
    (∀ j vs, vs.length ≤ width n (1/2) → (lib j).bounded (n^25+1) (vs : List (Word w))) →
    ∀ {d : ℕ} (u : Fin (other+1)) (pin : Fin d → Bool) (ext : Exterior other teams (link ξ (other+1) n) → Bool)
      (ib hb sb : ℕ),
      let S := Scale.data P lib weights geo pub regs advice free
      let G := wiringWith (machine P lib weights) P S d (link ξ (other+1) n) n e geo.fits
      let rows := (G.processorFields u pin ext ib hb sb).row
      ∃ own : ∀ j, (rows j).length ≤ 3*S.block.val,
        let M := geo.baseline.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) rows own
        FieldTeam.fieldValue G F pin ext u = nativeSum M lib weights (n^25+1) ∧
          SpellingBijection M G lib pin ext u ∧ CheckedDictionary M G lib pin u ext ∧ RowValues M lib weights G pin ext u (n^25+1)

set_option maxHeartbeats 1000000 in
/-- Finite-field form of the team simulation of Lemma 7.1. The team-size exponent
is chosen before the finite field, RAM, private routines and all field return values.
The interior-bit budget is sublinear uniformly over these positive team sizes. -/
theorem lemma7_1 (D logDegree : ℕ) {α ξ γ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧
      (∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        (logWidth teams n:ℝ)^logDegree ≤ (n:ℝ)^γ) ∧
      (∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        let w := logWidth teams n^(D+1)
        c*Wires.innerWidth teams reg w (Wires.sortExponent (block ξ n)) (w+1) ≤ n) ∧
      (∀ {pc reg k a m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]
        (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a),
        ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, ∀ hr : 0 < teams, (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        ∀ other : ℕ, ∃ geo : Scale (machine P lib weights) pc reg k α ξ teams n other (logWidth teams n^(D+1))
          (Wires.sortExponent (block ξ n)), AtScale P lib weights geo hr) := by
  obtain ⟨v,hv,logs,ports,sites⟩ := uniform_installation D logDegree hα hξ hsmall horder hγ
  obtain ⟨u,hu,cap⟩ := exists_common_exponent (D+1) hα hξ
  refine ⟨min u v,lt_min hu hv,?_,?_,?_⟩
  · filter_upwards [logs,eventually_ge_atTop 1] with n h hn
    exact fun r hr hh => h r hr (admissible_smaller hn (min_le_right ..) hh)
  · intro reg c
    filter_upwards [ports reg c,eventually_ge_atTop 1] with n h hn
    exact fun r hr hh => h r hr (admissible_smaller hn (min_le_right ..) hh)
  · intro pc reg k a m g Q Γ _ F _ _ P lib weights
    let physical := machine P lib weights
    let C := 2*((programPrefix physical).length+k+reg+48)
    filter_upwards [sites P lib,cap C,eventually_installed P lib weights,eventually_ge_atTop 1] with n atSite room installed hn
    intro teams hr batch other
    let W := logWidth teams n^(D+1)
    let E := Wires.sortExponent (block ξ n)
    obtain ⟨orig,_⟩ := atSite teams hr (admissible_smaller hn (min_le_right ..) batch) other
    have budget := (room teams hr (admissible_smaller hn (min_le_left ..) batch)).1
    have hL := (log_dominates hr hn).1
    have hwide : logWidth teams n ≤ W := by simpa only [pow_one] using Nat.pow_le_pow_right hL (show 1 ≤ D+1 by omega)
    have hpre := Nat.mul_le_mul_left 2 (start_le physical k reg teams W n hr hn hwide)
    have hreserved : 2*freeStartWith physical teams k reg W n ≤ literal α n := hpre.trans (by rwa [← Nat.mul_assoc])
    let geo := Scale.of_reserved P lib physical orig hreserved
    refine ⟨geo,?_⟩
    intro pub regs advice free bounded d team pin ext ib hb sb S G rows
    have own (j : Fin teams) : (rows j).length ≤ 3*S.block.val := by
      have size := (G.processorFields team pin ext ib hb sb).row_length j
      let lit := entryLiteral physical (W+1) n (prefixCapacity teams k reg W n+1+freeWidth physical α k reg teams W n)
      change (rows j).length = lit+((other+1)-1)*link ξ (other+1) n+lit at size
      have he : lit = literal α n := geo.literalSize
      rw [size,he,Nat.add_sub_cancel]
      exact (show literal α n+other*link ξ (other+1) n+literal α n = 2*literal α n+other*link ξ (other+1) n by ring) ▸ geo.localInput
    refine ⟨own,?_⟩
    have hH : block ξ n ≤ n := by have h1 := geo.baseline.rowCapacity; have h2 := geo.baseline.localSort; omega
    exact installed other teams W _ d _ E S geo.fits hr geo.baseline geo.widened geo.dimensions geo.comparators hH
      bounded team pin ext ib hb sb own

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierTreesAssembly.lean
section

/-!
# Composing the structure and leaf verifiers

The root, interval and child-read checks have only raw records as inputs.
The leaf check also reads the external query. The conjunction rejects malformed
records before using any implication about the leaf labels on decoded records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords
open BorderVNP.ParseBatchLeaves (Inputs)
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m g n r : ℕ}

/-- Free bits of the structure verifier for one block. -/
abbrev RowPins (m g n : ℕ) (d : Fin n) := Fin (2*d.val+1) × BitSlot (recordWidth m g n)

/-- A single query and its raw preorder guesses. -/
abbrev TreePins (m g n : ℕ) (d : Fin n) := Inputs m g n (2*d.val+1)

/-- Apply the record-only verifier and the leaf multiset circuit to the same raw
bits, and conjoin their Boolean results. -/
noncomputable def checkTree (d : Fin n) (shape : Frame (RowPins m g n d) Unit) :
    Frame (TreePins m g n d) Unit :=
  (Crossing.parallelFrame (shape.subst (Frame.initial Sum.inr))
    (ParseBatchLeaves.frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1)))).step
      fun _ => .and (.input (.inl ())) (.input (.inr ()))

/-- A raw assignment is structure-valid when its fields decode to a valid preorder block. -/
def Structure (d : Fin n) (h : Fin g) (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    Prop := ∃ rs, readBlock m g n (List.ofFn bs) = some rs ∧ Valid d h rs

/-- The entire one-tree test on arbitrary raw guesses. -/
theorem checkTree_eval (d : Fin n) (h : Fin g) (hm : m = d.val+1)
    (shape : Frame (RowPins m g n d) Unit)
    (hs : ∀ bs, shape.eval (fun ij => bs ij.1 ij.2) () = true ↔ Structure d h bs)
    (x : Fin m → Bool) (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    (checkTree d shape).eval (Sum.elim x (fun ij => bs ij.1 ij.2)) () = true ↔ CheckedBits d h x bs := by
  let z : TreePins m g n d → Bool := Sum.elim x (fun ij => bs ij.1 ij.2)
  have hz : (Frame.initial (Sum.inr : RowPins m g n d → TreePins m g n d)).eval z =
      fun ij => bs ij.1 ij.2 := by funext ij; simp [z]
  change (checkTree d shape).eval z () = true ↔ _
  simp only [checkTree, Frame.step_eval, StatementCircuit.Expr.eval, Bool.and_eq_true,
    Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, Frame.subst_eval, hz, hs]
  constructor
  · rintro ⟨⟨rs, hd, hv⟩, hleaf⟩
    exact ⟨rs, hd, hv, (ParseBatchLeaves.frame_eval_of_readBlock d x bs hd hm
      (Nat.le_pow_clog (by decide) _)).mp hleaf⟩
  · rintro ⟨rs, hd, hv, hl⟩
    exact ⟨⟨rs, hd, hv⟩, (ParseBatchLeaves.frame_eval_of_readBlock d x bs hd hm
      (Nat.le_pow_clog (by decide) _)).mpr hl⟩

/-- The shared gates of the structure and leaf circuits are each charged once. -/
theorem checkTree_size (d : Fin n) (shape : Frame (RowPins m g n d) Unit) :
    (checkTree d shape).size ≤ shape.size +
      (ParseBatchLeaves.frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1))).size + 3 := by
  unfold checkTree
  apply (Frame.step_size_le _ _ 3 (by intro i; exact le_rfl)).trans
  simp

/-- External query ports and private raw record ports of the whole batch. -/
abbrev BatchPins (m g n r : ℕ) (d : Fin n) :=
  (Fin r × Fin m) ⊕ (Fin r × RowPins m g n d)

/-- Boolean assignment to all external and private ports. -/
def batchInput (d : Fin n) (x : Fin r → Fin m → Bool) (bs : ParseBatch.Guess m g n r d) :
    BatchPins m g n r d → Bool :=
  Sum.elim (fun ij => x ij.1 ij.2) (fun ij => bs ij.1 ij.2.1 ij.2.2)

private def treeWire (d : Fin n) (i : Fin r) : TreePins m g n d → BatchPins m g n r d :=
  Sum.elim (fun j => .inl (i,j)) (fun j => .inr (i,j))

/-- Assemble one copy of the verifier per tree and conjoin all result bits. No new
private guesses are introduced. -/
theorem exists_batch_of_tree (d : Fin n) (h : Fin g)
    (tree : Frame (TreePins m g n d) Unit)
    (he : ∀ x bs, tree.eval (Sum.elim x (fun ij => bs ij.1 ij.2)) () = true ↔ CheckedBits d h x bs) :
    ∃ f : Frame (BatchPins m g n r d) Unit,
      f.size ≤ 2 + r*(tree.size+2) ∧
      ∀ x bs, f.eval (batchInput d x bs) () = true ↔ ParseBatch.Accepted d h x bs := by
  let one (i : Fin r) := tree.subst (Frame.initial (treeWire d i))
  obtain ⟨p, hp, hv⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin r => Unit) one
  let all (_ : Unit) := ParseBatchVerifier.every fun i : Fin r =>
    (.input ⟨i,()⟩ : Expr (Σ _ : Fin r, Unit))
  refine ⟨p.step all, ?_, ?_⟩
  · have ha : ∀ i, (all i).size ≤ 2*r+1 := fun _ =>
      ParseBatchVerifier.every_size _ 1 (fun _ => le_rfl)
    have ht := Frame.step_size_le p all (2*r+1) ha
    simp only [one, Frame.subst_size, Frame.initial_size, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hp
    simp only [Fintype.card_unit, one_mul] at ht
    rw [Nat.mul_add, Nat.mul_comm r 2]
    omega
  · intro x bs
    simp only [Frame.step_eval, all, ParseBatchVerifier.every_eval]
    change (∀ i, p.eval (batchInput d x bs) ⟨i,()⟩ = true) ↔ _
    simp_rw [hv]
    have hraw (i : Fin r) : (Frame.initial (treeWire (m := m) (g := g) d i)).eval (batchInput d x bs) =
        Sum.elim (x i) (fun ij => bs i ij.1 ij.2) := by
      funext j; cases j <;> simp [treeWire, batchInput]
    simp only [one, Frame.subst_eval, hraw, he, ParseBatch.Accepted]

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierTreesStructure.lean
section

/-! # Structure validity on raw bit arrays, field arrays and decoded record lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP BorderVNP.ParseRecords

variable {m g n rows : ℕ}

/-- The typed array produced by successful per-row decoding agrees with the decoded
record list in the same physical order. -/
theorem readBlock_of_rows (bs : Fin rows → BitSlot (recordWidth m g n) → Bool)
    (a : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (ha : ∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i)) :
    readBlock m g n (List.ofFn bs) = some (List.ofFn a) := by
  rw [readBlock_eq_some_iff, List.map_ofFn]
  exact congrArg List.ofFn (funext (fun i => unpack_bits_iff.mp (ha i)))

/-- Reading the raw bit block gives exactly the decoded typed array and its
per-slot canonical format checks. -/
theorem readBlock_iff_rows (bs : Fin rows → BitSlot (recordWidth m g n) → Bool)
    (rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)) :
    readBlock m g n (List.ofFn bs) = some rs ↔
      ∃ a : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n,
        rs = List.ofFn a ∧ ∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i) := by
  constructor
  · intro h
    have hc := readBlock_eq_some_iff.mp h
    have hl : rows = rs.length := by simpa using congrArg List.length hc
    let a (i : Fin rows) := rs[i.val]'(hl ▸ i.isLt)
    have he : rs = List.ofFn a := by
      symm
      apply List.ext_getElem
      · simpa using hl
      · intro j hj hk; simp only [List.getElem_ofFn, a]
    rw [he, List.map_ofFn] at hc
    exact ⟨a, he, fun i => unpack_bits_iff.mpr (congrFun (List.ofFn_injective hc) i)⟩
  · rintro ⟨a, rfl, ha⟩
    exact readBlock_of_rows bs a ha

/-- The same structure predicate using an array of labels and explicit local
decoding instead of the list decoder. -/
theorem structure_iff_rows (d : Fin n) (h : Fin g)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    Structure d h bs ↔
      ∃ a : Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n,
        (∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i)) ∧ Valid d h (List.ofFn a) := by
  constructor
  · rintro ⟨rs, hd, hv⟩
    obtain ⟨a, rfl, ha⟩ := (readBlock_iff_rows bs rs).mp hd
    exact ⟨a, ha, hv⟩
  · rintro ⟨a, ha, hv⟩
    exact ⟨List.ofFn a, readBlock_of_rows bs a ha, hv⟩

private theorem read_fields (bits : List (BitSlot (recordWidth m g n) → Bool)) :
    unpackRows m g n (bits.map fieldsOfBits) = readBlock m g n bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, unpackRows, readBlock, List.mapM_cons] at ih ⊢
    rw [ih]
    cases unpack m g n (fieldsOfBits b) <;>
      cases bs.mapM (fun b => unpack m g n (fieldsOfBits b)) <;> rfl

/-- The executable packed structure checker has the precise raw-bit acceptance
predicate needed for composing with the leaf circuit. -/
theorem structure_iff_checkPacked (d : Fin n) (h : Fin g)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    Structure d h bs ↔ checkPacked m d h (List.ofFn (fieldsOfBits ∘ bs)) = true := by
  rw [checkPacked, ← List.map_ofFn, read_fields, Option.any_eq_true]
  simp only [check_iff_valid, Structure]

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierTreesCost.lean
section

/-! # Absolute gate bounds for the assembled batch verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP VPVNP.VerifierNetwork

variable {m g n r : ℕ}

/-- A structure test of cost A m L^E, where L is the batch word width,
gives a complete circuit of cost (A+607) m r L^max(E,3).
The constant covers the two leaf sorts and the final conjunction. -/
theorem exists_acceptFrame_of_shape (d : Fin n) (h : Fin g) (hm : m = d.val+1)
    (hr : 0 < r) (hw : max m (max g n) + 1 ≤ 2*m*r)
    (shape : Frame (RowPins m g n d) Unit)
    (hs : ∀ bs, shape.eval (fun ij => bs ij.1 ij.2) () = true ↔ Structure d h bs)
    (A E : ℕ) (hc : shape.size ≤ A*m*(Nat.clog 2 (2*m*r)+3)^E) :
    ∃ f : Frame (BatchPins m g n r d) Unit,
      f.size ≤ (A+607)*(m*r)*(Nat.clog 2 (2*m*r)+3)^(max E 3) ∧
      ∀ x bs, f.eval (batchInput d x bs) () = true ↔ ParseBatch.Accepted d h x bs := by
  let L := Nat.clog 2 (2*m*r)+3
  let M := max E 3
  let P := m * L^M
  have hp : 1 ≤ P := Nat.mul_pos (by omega : 0 < m) (Nat.pow_pos (by dsimp [L]; omega : 0 < L))
  have hl : 0 < L := by dsimp [L]; omega
  have hshape : shape.size ≤ A*P := hc.trans <| by
    dsimp only [P, M]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (le_max_left ..))
  have hleaf : (ParseBatchLeaves.frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1))).size ≤
      600*P := (ParseBatchLeaves.frame_size_per_query d hm hr hw).trans <| by
    dsimp only [P, M]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (le_max_right ..))
  have ht : (checkTree d shape).size+2 ≤ (A+605)*P := by
    have h₁ := checkTree_size d shape
    rw [Nat.add_mul]
    omega
  obtain ⟨f, hf, he⟩ := exists_batch_of_tree (r := r) d h (checkTree d shape) (checkTree_eval d h hm shape hs)
  refine ⟨f, hf.trans ?_, he⟩
  calc
    2 + r*((checkTree d shape).size+2) ≤ 2 + r*((A+605)*P) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left r ht) 2
    _ ≤ (A+607)*(r*P) := by
      have hpos : 1 ≤ r*P := Nat.mul_pos hr hp
      calc
        _ ≤ 2*(r*P) + (A+605)*(r*P) :=
          Nat.add_le_add (by omega) (le_of_eq (by ring))
        _ = _ := by ring
    _ = _ := by dsimp [P,M,L]; ring

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierTreesPadding.lean
section

/-!
# Word and lane bounds for the two child reads per production

Each tree uses one table row and two request lanes per record. Rounding this
array to a power of two leaves its capacity linear in the degree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open BorderVNP.ParseRecords

/-- Arithmetic work per raw row, the batch sort of requests, and final flag tests. -/
def childWork (J a b : ℕ) : ℕ :=
  J*(a+1)^3 + 2^b*(b+1)^2*(a+1) + (J+1)

/-- The power-of-two padding and widened address words give a linear-in-degree,
cubic-logarithmic bound for the structure verifier. -/
theorem childWork_le {m g n r : ℕ} (d : Fin n) (hm : m = d.val+1)
    (hr : 0 < r) (hw : max m (max g n)+1 ≤ 2*m*r) :
    let J := 2*d.val+1
    childWork J (recordWidth m g n+3) (Nat.clog 2 (3*J)) ≤
      100*m*(Nat.clog 2 (2*m*r)+3)^3 := by
  let J := 2*d.val+1
  let L := Nat.clog 2 (2*m*r)
  let b := Nat.clog 2 (3*J)
  let a := recordWidth m g n+3
  have hJ : J ≤ 2*m := by dsimp [J]; omega
  have hJpos : 0 < J := Nat.succ_pos _
  have hcap : 2^b ≤ 12*m :=
    (TeamSorting.padding_lt_twice (Nat.mul_pos (by decide : 0 < 3) hJpos)).le.trans (by omega)
  have hmr : 2*m ≤ 2*m*r := Nat.le_mul_of_pos_right _ hr
  have hblog : b ≤ L+2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    have hL : 2*m*r ≤ 2^L := Nat.le_pow_clog (by decide) _
    omega
  have halog : a+1 ≤ 2*(L+3) := by
    have hh : recordWidth m g n ≤ L := Nat.clog_mono_right 2 hw
    dsimp only [a]; omega
  change J*(a+1)^3 + 2^b*(b+1)^2*(a+1) + (J+1) ≤ 100*m*(L+3)^3
  calc
    _ ≤ (2*m)*(2*(L+3))^3 + (12*m)*(L+3)^2*(2*(L+3)) + (2*m+1) := by
      have hb₁ : b+1 ≤ L+3 := by omega
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul hJ (Nat.pow_le_pow_left halog 3))
        (Nat.mul_le_mul (Nat.mul_le_mul hcap (Nat.pow_le_pow_left hb₁ 2)) halog))
        (Nat.add_le_add_right hJ 1)
    _ ≤ 100*m*(L+3)^3 := by ring_nf; omega

/-- The two row frames, input preparation, sorting phases and adjacency scan fit
a common constant times the three terms of the child-verifier work bound. -/
theorem child_layout_le (J a b : ℕ) :
    let p := a+a
    2*(J*(2+6*a)*(300*(a+1)^2)) + (2*J+1) + 2^b*((p+1)+a)*8 +
      b^2*(2^b*(24*((p+1)+a)+1)) + 2^b*(10*(a+p)+11) + 5 ≤ 10000 * childWork J a b := by
  dsimp [childWork]
  ring_nf
  omega

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchChildren.lean
section

/-! # The physical child-address verifier for an ordered parse block

Each production requests two rows at its preorder child positions. The payload
is the declared layer and state. Canonical formatting, the root and interval
tests, and both sorted reads together certify the entire raw block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchChildren

open VPVNP VPVNP.VerifierNetwork ParseRecords ParseBatchSort ParseBatchLookup ParseBatchTrees
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m g n : ℕ}

/-- Physical input and output fields available after running the local row verifier. -/
abbrev Live (m g n : ℕ) (d : Fin n) := RowPins m g n d ⊕ (Fin (2*d.val+1) × BitSlot (workingWidth m g n))

private def tabWord (m g : ℕ) (d : Fin n) (u : Fin (2*d.val+1)) (k : Fin 6) :
    Fin (workingWidth m g n) → Expr (Live m g n d) := fun j =>
  (rawWord (workingWidth m g n) k j).rename (fun t => .inl (u,t))

private def reqWord (m g : ℕ) (d : Fin n) (u : Fin (2*d.val+1)) (k : Fin 6) :
    Fin (workingWidth m g n) → Expr (Live m g n d) := fun j => .input (.inr (u,.inr (k,j)))

/-- Each table payload and requested payload consists of a layer word and a state word. -/
def columns (m g : ℕ) (d : Fin n) : TwoReads.Columns (Live m g n d) (2*d.val+1)
    (workingWidth m g n) (workingWidth m g n + workingWidth m g n) where
  table u := prepend (tabWord m g d u 1) (tabWord m g d u 0)
  active u := .input (.inr (u,.inl true))
  address u s := reqWord m g d u (if s then 3 else 0)
  payload u s := prepend (reqWord m g d u (if s then 4 else 1))
    (reqWord m g d u (if s then 5 else 2))

private theorem columns_size (m g : ℕ) (d : Fin n) : TwoReads.UnitFields (columns m g d) := by
  have ht (u : Fin (2*d.val+1)) (k : Fin 6) (j) : (tabWord m g d u k j).size ≤ 1 := by
    simp [tabWord, rawWord_size]
  refine ⟨fun u => forall_prepend (fun e : Expr (Live m g n d) => e.size ≤ 1)
    (tabWord m g d u 1) (tabWord m g d u 0) (ht u 1) (ht u 0), fun _ => le_rfl,
    fun _ _ _ => le_rfl, ?_⟩
  intro u s
  apply forall_prepend (fun e : Expr (Live m g n d) => e.size ≤ 1)
  · exact fun _ => le_rfl
  · exact fun _ => le_rfl

private theorem prepend_eq_iff {w a : ℕ} {u v : Fin a → Bool} {x y : Fin w → Bool} :
    prepend u x = prepend v y ↔ value u = value v ∧ value x = value y := by
  constructor
  · intro h
    have hi := congrArg (· ∘ highPin w) h
    have lo := congrArg (· ∘ lowPin a) h
    rw [high_prepend, high_prepend] at hi
    rw [low_prepend, low_prepend] at lo
    exact ⟨congrArg value hi, congrArg value lo⟩
  · rintro ⟨hi,lo⟩
    rw [value_injective _ hi, value_injective _ lo]

private theorem child_checks_iff (d : Fin n) (h : Fin g)
    (z : RowPins m g n d → Bool)
    (rs : Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hz : ∀ u, unpack m g n (fieldsOfBits fun j => z (u,j)) = some (rs u)) :
    TwoReads.Checks (columns m g d) ((rowFrame m d h).withInput.eval z) ↔
      ∀ u, ∀ q ∈ childRequests u.val (rs u), ∃ t : Fin (2*d.val+1),
        t.val = q.address ∧ depth (rs t) = q.layer ∧ state (rs t) = q.parent := by
  let E := fun e : Expr (Live m g n d) => e.eval ((rowFrame m d h).withInput.eval z)
  have tab (u : Fin (2*d.val+1)) (k : Fin 6) :
      value (E ∘ tabWord m g d u k) = (pack (rs u)).word k := by
    have he : E ∘ tabWord m g d u k = fun j =>
        (rawWord (workingWidth m g n) k j).eval (fun t => z (u,t)) := by
      funext j
      simp [E, tabWord]
    rw [he, ← unpack_eq_some_iff.mp (hz u)]
    exact rawWord_value (by dsimp [workingWidth]; omega) k (fun t => z (u,t))
  have td (u : Fin (2*d.val+1)) : value (E ∘ tabWord m g d u 1) = depth (rs u) := by
    rw [tab]
    cases rs u <;> rfl
  have ts (u : Fin (2*d.val+1)) : value (E ∘ tabWord m g d u 0) = (state (rs u)).val := by
    rw [tab]
    cases rs u <;> rfl
  have tag (u : Fin (2*d.val+1)) : E ((columns m g d).active u) = (pack (rs u)).binary := by
    change (rowFrame m d h).withInput.eval z (.inr (u,.inl true)) = _
    rw [Frame.withInput_eval_inr, rowFrame_tag, ← unpack_eq_some_iff.mp (hz u)]
    rfl
  unfold TwoReads.Checks
  apply forall_congr'
  intro u
  rcases hr : rs u with t | ⟨a,v,b,i,j⟩
  · have ha := tag u
    rw [hr] at ha
    change (∀ s, E ((columns m g d).active u) = true → _) ↔ _
    simp [ha, pack, childRequests]
  · have hp := hz u
    rw [hr] at hp
    have ha := tag u
    rw [hr] at ha
    have hc (k : Fin 6) :
        value (E ∘ reqWord m g d u k) = requestValues u.val a b i j k := by
      have he : E ∘ reqWord m g d u k = fun t => (rowFrame m d h).eval z (u,.inr (k,t)) := by
        funext t
        exact Frame.withInput_eval_inr ..
      rw [he]
      exact rowFrame_requestWords m d h u z a v i j b hp k
    change (∀ s, E ((columns m g d).active u) = true → ∃ t : Fin (2*d.val+1),
      t.val = value (E ∘ (columns m g d).address u s) ∧
      E ∘ (columns m g d).table t = E ∘ (columns m g d).payload u s) ↔ _
    change E ((columns m g d).active u) = true at ha
    rw [ha]
    simp only [true_implies, Bool.forall_bool, columns, Bool.false_eq_true, ite_false, ite_true,
      map_prepend, prepend_eq_iff, td, ts, hc, childRequests, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    change ((∃ t : Fin (2*d.val+1), t.val = u.val+1 ∧ depth (rs t) = b.val ∧ (state (rs t)).val = i.val) ∧
      ∃ t : Fin (2*d.val+1), t.val = u.val+2*(b.val+1) ∧ depth (rs t) = a.val-1-b.val ∧
        (state (rs t)).val = j.val) ↔ _
    simp only [Fin.val_eq_val]


private noncomputable def localChecks (m : ℕ) (d : Fin n) (h : Fin g) :
    Frame (RowPins m g n d) Unit :=
  (rowFrame m d h).step fun _ => ParseBatchVerifier.every
    (fun u : Fin (2*d.val+1) => .input (u,.inl false))

private noncomputable def reads (m : ℕ) (d : Fin n) (h : Fin g) : Frame (RowPins m g n d) Unit :=
  TwoReads.frame (rowFrame m d h).withInput (by omega) (columns m g d)

/-- The one-tree shared-gate child verifier. Its inputs are precisely the physical
raw rows, with no additional guessed answers. -/
noncomputable def childFrame (m : ℕ) (d : Fin n) (h : Fin g) : Frame (RowPins m g n d) Unit :=
  (Crossing.parallelFrame (localChecks m d h) (reads m d h)).step fun _ =>
    .and (.input (.inl ())) (.input (.inr ()))

/-- Acceptance on arbitrary raw bits is equivalent to canonical decoding and all
typed preorder structure tests. -/
theorem childFrame_eval (d : Fin n) (h : Fin g)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    (childFrame m d h).eval (fun ij => bs ij.1 ij.2) () = true ↔ Structure d h bs := by
  let z : RowPins m g n d → Bool := fun ij => bs ij.1 ij.2
  have hwidth : 2*d.val+1 ≤ 2^workingWidth m g n := by
    have hw := workingWidth_bound m g n
    have hn : n ≤ max m (max g n) := (le_max_right g n).trans (le_max_right m _)
    have hd := d.isLt
    omega
  change (childFrame m d h).eval z () = true ↔ _
  rw [structure_iff_rows]
  simp only [childFrame, Frame.step_eval, StatementCircuit.Expr.eval, Bool.and_eq_true,
    Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, localChecks,
    ParseBatchVerifier.every_eval, reads, TwoReads.frame_eval _ _ hwidth, rowFrame_valid]
  constructor
  · rintro ⟨hl,hc⟩
    choose rs hu hk hr using hl
    refine ⟨rs, hu, (valid_ofFn_iff d h rs).mpr ⟨fun u => ⟨hk u, hr u⟩, ?_⟩⟩
    exact (child_checks_iff d h z rs hu).mp hc
  · rintro ⟨rs, hu, hv⟩
    obtain ⟨hrow, hc⟩ := (valid_ofFn_iff d h rs).mp hv
    exact ⟨fun u => ⟨rs u, hu u, hrow u⟩, (child_checks_iff d h z rs hu).mpr hc⟩

/-- Explicit one-tree gate bound before replacing all widths by a common logarithm. -/
theorem childFrame_size (m : ℕ) (d : Fin n) (h : Fin g) :
    let J := 2*d.val+1
    let a := workingWidth m g n
    let b := TwoReads.sortBits J
    let p := a+a
    (childFrame m d h).size ≤
      2*(J*(2+6*a)*(300*(a+1)^2)) + (2*J+1) + 2^b*((p+1)+a)*8 +
        b^2*(2^b*(24*((p+1)+a)+1)) + 2^b*(10*(a+p)+11) + 5 := by
  let J := 2*d.val+1
  let a := workingWidth m g n
  have hrow := rowFrame_size m d h
  have hl : (localChecks m d h).size ≤ (rowFrame m d h).size + (2*J+1) := by
    apply (Frame.step_size_le _ _ _ (fun _ => ParseBatchVerifier.every_size _ 1 (fun _ => le_rfl))).trans
    simp [J]
  have hr := TwoReads.frame_size (rowFrame m d h).withInput (by omega) (columns m g d) (columns_size m g d)
  change (reads m d h).size ≤ _ at hr
  have hall : (childFrame m d h).size ≤ (localChecks m d h).size + (reads m d h).size + 3 := by
    apply (Frame.step_size_le _ _ 3 (by intro _; exact le_rfl)).trans
    simp
  simp only [Frame.withInput_size] at hr
  dsimp only [J,a] at *
  omega

end ParseBatchChildren

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierTrees.lean
section

/-!
# The Boolean verifier for all guessed preorder trees in Lemma 2.3

For arbitrary assignments to the raw ports, the circuit accepts precisely the
tuple of parses of the queried monomials. The preparation and sorting circuits
use no auxiliary private guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords BorderVNP.ParseBatchChildren

variable {m g n r : ℕ}

/-- Concrete one-tree verifier, including all format, interval, root, child and leaf
checks. -/
noncomputable def treeFrame (m : ℕ) (d : Fin n) (h : Fin g) : Frame (TreePins m g n d) Unit :=
  checkTree d (childFrame m d h)

/-- Acceptance of a guessed tree block has exactly the manuscript's intended
parse and leaf multiplicities. -/
theorem treeFrame_eval (d : Fin n) (h : Fin g) (hm : m = d.val+1) (x : Fin m → Bool)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    (treeFrame m d h).eval (Sum.elim x (fun ij => bs ij.1 ij.2)) () = true ↔ CheckedBits d h x bs :=
  checkTree_eval d h hm _ (childFrame_eval d h) x bs

/-- The complete, unconditional batched tree-verification circuit. The external query
ports and raw record guesses are its only inputs. The gate bound is linear in the
number of query bits times a cubic logarithm. -/
theorem exists_acceptFrame (d : Fin n) (h : Fin g) (hm : m = d.val+1) (hr : 0 < r)
    (hw : max m (max g n)+1 ≤ 2*m*r) :
    ∃ f : Frame (BatchPins m g n r d) Unit,
      f.size ≤ 1000607*(m*r)*(Nat.clog 2 (2*m*r)+3)^3 ∧
      ∀ x bs, f.eval (batchInput d x bs) () = true ↔ ParseBatch.Accepted d h x bs := by
  let J := 2*d.val+1
  let a := workingWidth m g n
  let b := TwoReads.sortBits J
  have hc : (childFrame m d h).size ≤ 10000 * childWork J a b :=
    (childFrame_size m d h).trans (child_layout_le J a b)
  have hcap : (childFrame m d h).size ≤ 1000000*m*(Nat.clog 2 (2*m*r)+3)^3 :=
    hc.trans ((Nat.mul_le_mul_left 10000 (childWork_le d hm hr hw)).trans_eq (by ring))
  exact exists_acceptFrame_of_shape d h hm hr hw _ (childFrame_eval d h) 1000000 3 hcap

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end
