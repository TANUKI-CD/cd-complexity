-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellPacketPhysical
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.ParseBatchVerifierTrees
import OAI.Computability.BorderVNP.CellDirectoryLiteralLoops
import OAI.Computability.BorderVNP.PackedBankBoxOrdinal
import OAI.Computability.BorderVNP.FiniteEvaluatorHistories
import OAI.Computability.BorderVNP.TeamSiteSupplyGuard
import OAI.Computability.BorderVNP.CellLiteralLoops
import OAI.Computability.BorderVNP.BranchIncidenceCount
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import OAI.Computability.BorderVNP.PackedBankProfiles
import OAI.Computability.BorderVNP.CellProfileWeaken
import OAI.Computability.BorderVNP.CoverDeckPackRunData
import OAI.Computability.BorderVNP.PackedBankPacket
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros

-- OAI/Computability/BorderVNP/CellPacketGlobalClock.lean
section

/-! # Transporting global binary identifiers in the physical private-cell call

A global row identifier or pointer may have magnitude polynomial in the batch size.
Only its binary width enters this estimate. Locally expanded wire addresses and repetition
counts retain the separate per-cell numeric bounds used by the validator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- A scalar transported in a machine word has at most the word's width in digits.
The fixed packet tags require two digits even at a smaller machine width. -/
theorem words_width (D : Directory) (p w : ℕ) (h : RawFields D p (2^w-1)) :
    ∀ v ∈ words D p, v.size ≤ max w 2 := by
  intro v hv
  rw [Nat.size_le]
  apply (words_bounded D p h _ hv).trans_lt
  apply max_lt_iff.mpr
  have hw := Nat.pow_le_pow_right (show 0 < 2 by decide) (le_max_left w 2)
  have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) (le_max_right w 2)
  have hp := pow_pos (show 0 < (2:ℕ) by decide) w
  norm_num at h2
  omega

end CellSparse.Packet

namespace RoutingISA.CompactPacket

open Filter TeamScales CellSparse CellMacro CellMacro.Generator RationalHitting.StackLanguage

private theorem regroup (a x l : ℕ) : a*(3*x*l) = 3*a*(x*l) := by ring

/-- The word and step allowances with arbitrary global scalars in the packed input.
Their binary widths, and the measured original-packet translation time, may grow with
the batch word width. -/
theorem eventually_global_clock (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p t : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ (D : Directory) (ext : List Bool), ext.length ≤ E →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass D ≤ A*(M+1)^2 → (∀ v ∈ Packet.words D p, v.size ≤ B*(logWidth r n+1)^j) →
      t ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
      (CompactFrame.pack w (Packet.input D p ext)).length ≤ width n (1/2) ∧
      let s := D.program p
      let ops := (CompactMachine.withExternal ext s).expand []
      2*(3*((CompactFrame.pack w (Packet.input D p ext)).length*w)+
        generationCost 8 (Packet.bits D p) ext s t + (2*(stream ops).length+1) + budget ops) ≤ n^25 := by
  let P := (8*A+4)*(4*B+4)+1
  let C := B+42*P+34
  obtain ⟨ω,hω,room⟩ := eventually_compiled_load_log A C j
  refine ⟨ω,hω,?_⟩
  filter_upwards [room] with n hn
  intro r M E w p t hr hrω hM hE hw hwn D ext he st hf hc hg hstore hwidth ht
  let X := M+E+1
  let Y := (M+1)^2+E+1
  let L := (logWidth r n+1)^j
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  have hY : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have hExt : 1+ext.length ≤ Y*L := (show 1+ext.length ≤ Y by dsimp [Y]; omega).trans
    (Nat.le_mul_of_pos_right _ hL)
  have hbits := Packet.input_length_from_static D p ext st hstore hwidth
  have hwide : 4*(B*L)+4 ≤ (4*B+4)*L := by rw [Nat.add_mul,Nat.mul_assoc]; omega
  have hproduct : (8*A+4)*(M+1)^2*(4*(B*L)+4) ≤ ((8*A+4)*(4*B+4))*(Y*L) := by
    calc _ ≤ (8*A+4)*Y*((4*B+4)*L) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hY) hwide
         _ = _ := by rw [Nat.mul_mul_mul_comm]
  have hpay : (Packet.input D p ext).length ≤ P*(Y*L) := by
    rw [show P*(Y*L) = ((8*A+4)*(4*B+4))*(Y*L)+Y*L from Nat.succ_mul ..]
    change _ ≤ (8*A+4)*(M+1)^2*(4*(B*L)+4)+1+ext.length at hbits
    omega
  have metaLen : (Packet.bits D p).length ≤ (Packet.input D p ext).length := by
    simp [Packet.input,codeWord_length]; omega
  let T := X^96*L
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hx96 : X ≤ X^96 := by simpa only [pow_one] using Nat.pow_le_pow_right hx (show 1 ≤ 96 by decide)
  have hs96 := (Nat.pow_le_pow_left (show M+1 ≤ X by dsimp [X]; omega) 2).trans
    (Nat.pow_le_pow_right hx (show 2 ≤ 96 by decide))
  have hY96 : Y ≤ 3*X^96 := by
    dsimp only [Y]
    have : E ≤ X := by dsimp [X]; omega
    omega
  have hmeta : (Packet.bits D p).length ≤ 3*P*T :=
    (metaLen.trans hpay).trans ((Nat.mul_le_mul_left P (Nat.mul_le_mul_right L hY96)).trans_eq (regroup P (X^96) L))
  have hxT := hx96.trans (Nat.le_mul_of_pos_right _ hL)
  have heT : ext.length ≤ T := he.trans ((show E ≤ X by dsimp [X]; omega).trans hxT)
  have hT : 1 ≤ T := hx.trans hxT
  have htime : t ≤ B*T := by simpa only [T,Nat.mul_assoc] using ht
  have extra : t+14*(Packet.bits D p).length+12*ext.length+22 ≤ C*X^96*L := by
    rw [show C*X^96*L = C*T from Nat.mul_assoc ..]
    dsimp only [C]; simp only [Nat.add_mul,Nat.mul_assoc] at hmeta ⊢; omega
  have hlen := hpay.trans (Nat.mul_le_mul_right (Y*L) (show P ≤ C by dsimp [C]; omega))
  rw [← Nat.mul_assoc] at hlen
  obtain ⟨hq,hclock⟩ := hn r M E w p hr hrω hM hE hw hwn D st hf hc hg _ _ hlen extra
  refine ⟨hq,?_⟩
  have h := packet_work D p t ext
  dsimp only at h ⊢
  omega

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalScheduleMachineBudget.lean
section

/-! # A common admissible batch exponent for the private packet and finite field processor

The packet word and transition allowances refer to the physical packed burst
and the generated sparse validator. The team installation uses the exact
register, argument and routine counts of the fixed diagonal machine. The
batch exponent is chosen before the field, processor code and private returns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamSite VPVNP BurstRAM
open RoutingISA CellSparse CellMacro CellMacro.Generator
universe u

/-- The manuscript's packed-word and native step allowances for each actual compact
packet at this length and batch count, with the separate physical translation clock. -/
def PacketBudgetAt (A B j n r : ℕ) : Prop :=
  ∀ M E w p t : ℕ, M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
    ∀ (D : Directory) (ext : List Bool), ext.length ≤ E →
    D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
    D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass D ≤ A*(M+1)^2 → (∀ v ∈ Packet.words D p, v.size ≤ B*(logWidth r n+1)^j) →
    t ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
    (CompactFrame.pack w (Packet.input D p ext)).length ≤ width n (1/2) ∧
    let s := D.program p
    let ops := (CompactMachine.withExternal ext s).expand []
    2*(3*((CompactFrame.pack w (Packet.input D p ext)).length*w)+
      CompactPacket.generationCost 8 (Packet.bits D p) ext s t+(2*(stream ops).length+1)+budget ops) ≤ n^25

/-- The actual finite-field installation and path/weight correspondence, at every exterior
team count, on the physical word and Batcher-sort geometry for this diagonal schedule. -/
def FieldBudgetAt (α τ : ℝ) (E : ℕ) {pc m g : ℕ} {Q Γ : Type} [Fintype Q]
    {F : Type u} [Field F] [Fintype F] (P : TeamOpcode.Program pc 64 32 8)
    (lib : Fin 8 → Macro Q Γ m g) (weights : FieldProcessor.Returns Q Γ F m 8) (n r : ℕ) : Prop :=
  ∀ hr : 0 < r, ∀ other : ℕ,
    ∃ geo : FieldProcessor.Scale (FieldProcessor.machine P lib weights) pc 64 32 α (τ/5) r n other
      ((logWidth r n)^(E+1)) (Wires.sortExponent (block (τ/5) n)),
      FieldProcessor.AtScale P lib weights geo hr

/-- A single admissible batch exponent simultaneously bounds the validator, word-width
logarithms, interior port count, and the actual installations over all finite fields. -/
structure MachineBudget (α τ : ℝ) (E d A B j : ℕ) (ω : ℝ) : Prop where
  packet : AdmissibleRange ω (PacketBudgetAt A B j)
  log : AdmissibleRange ω (fun n r => (logWidth r n : ℝ)^d ≤ (n : ℝ)^(τ/2000))
  ports : ∀ c : ℕ, AdmissibleRange ω (fun n r =>
    let w := (logWidth r n)^(E+1)
    c*Wires.innerWidth r 64 w (Wires.sortExponent (block (τ/5) n)) (w+1) ≤ n)
  field : ∀ {pc m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type u} [Field F] [Fintype F]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → Macro Q Γ m g)
    (weights : FieldProcessor.Returns Q Γ F m 8), AdmissibleRange ω (FieldBudgetAt α τ E P lib weights)

/-- Any smaller batch exponent preserves the same four uniform machine guarantees. -/
theorem MachineBudget.shrink {α τ u' v : ℝ} {E d A B j : ℕ} (h : MachineBudget.{u} α τ E d A B j v)
    (huv : u' ≤ v) : MachineBudget.{u} α τ E d A B j u' where
  packet := h.packet.shrink huv
  log := h.log.shrink huv
  ports c := (h.ports c).shrink huv
  field P lib weights := (h.field P lib weights).shrink huv

/-- Choose a common strictly positive exponent before fixing a field, processor,
private library, or return weights. Thresholds for their installations may depend on
these subsequently fixed data. -/
theorem exists_machineBudget {α τ : ℝ} (hα : 0 < α) (ha : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (E d A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ MachineBudget.{u} α τ E d A B j ω := by
  obtain ⟨v,hv,packet⟩ := CompactPacket.eventually_global_clock A B j
  obtain ⟨w,hw,log,ports,field⟩ := FieldProcessor.lemma7_1.{u} E d (α := α) (ξ := τ/5) (γ := τ/2000)
    (by linarith only [ha]) (by positivity) (by linarith only [ha,ht])
    (by linarith only [hα,ht]) (by positivity)
  have packet' : AdmissibleRange v (PacketBudgetAt A B j) := by
    filter_upwards [packet] with n atPacket
    intro r hr room M E' w' p t hm he hpos hlen
    exact atPacket r M E' w' p t hr room hm he hpos hlen
  refine ⟨min v w,lt_min hv hw,packet'.shrink (min_le_left ..),?_,?_,?_⟩
  · exact (show AdmissibleRange w (fun n r => (logWidth r n : ℝ)^d ≤ (n : ℝ)^(τ/2000)) from log).shrink
      (min_le_right ..)
  · intro c
    exact (show AdmissibleRange w _ from ports 64 c).shrink (min_le_right ..)
  · intro pc m g Q Γ instQ F instF fintypeF P lib weights
    apply AdmissibleRange.shrink (v := w) _ (min_le_right ..)
    filter_upwards [field P lib weights] with n atField
    intro r hr room positive other
    exact atField r positive room other

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellDirectoryMerge.lean
section

/-! # Quantitative assembly of the site descriptions in a cell packet

The sorted site order fixes the order of the box tables. Public box references are
cell-local ordinals in this merged order. Reported count words are supplied once for
the whole cell. Static factor costs use the table selected by each actual reference.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

variable {ι : Type*}

/-- Combine the ordered site table fragments and wiring fragments into the input of one
cell. The public rows contain the final ordinals of their private box tables. -/
def Directory.mergeSites (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) : Directory :=
  ⟨sites.flatMap tables,sites.flatMap rows,reports⟩

namespace Directory

/-- Nodes in the public wiring fragments before adding the final terminator. -/
def recordNodes (rs : List Record) := rs.length + (rs.map Record.guardMassBound).sum

/-- Nodes in the one-copy factor sweeps before adding their final terminator. -/
def blockNodes (bs : List BoxBlock) :=
  (bs.map fun b => 4+b.factors.length+(b.factors.map fun f => 10000*f.staticMass).sum).sum

/-- Private table mass includes every stored box, even a table with no references. -/
def tableNodes (bs : List (List Factor)) :=
  bs.length + (bs.map fun fs => (fs.map Factor.staticMass).sum).sum

/-- Resolve the site rows against the actual final table ordering. -/
def resolvedRows (tables : List (List Factor)) (rs : List Record) : List BoxBlock :=
  (⟨tables,rs,[]⟩ : Directory).blocks

/-- Exact public row order of all references to the merged box table. -/
theorem mergeSites_blocks (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (mergeSites sites tables rows reports).blocks =
      sites.flatMap (fun i => resolvedRows (sites.flatMap tables) (rows i)) := List.filterMap_flatMap

private theorem sum_flat {α β : Type*} (is : List α) (a : α → List β) (f : β → ℕ) :
    ((is.flatMap a).map f).sum = (is.map fun i => ((a i).map f).sum).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [ih]

private theorem nodes_flat {α β : Type*} (is : List α) (a : α → List β) (f : β → ℕ) :
    (is.flatMap a).length+((is.flatMap a).map f).sum =
      (is.map fun i => (a i).length+((a i).map f).sum).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega

/-- Public syntax sums the actual row charges of the retained and new sites. -/
theorem mergeSites_recordMass (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (mergeSites sites tables rows reports).recordMass =
      (sites.map fun i => recordNodes (rows i)).sum+1 := by
  unfold mergeSites recordMass recordNodes
  rw [nodes_flat]

/-- Static sweep charge for the cell, with each referenced one-copy table resolved in place. -/
theorem mergeSites_boxMass (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (mergeSites sites tables rows reports).boxMass =
      (sites.map fun i => blockNodes (resolvedRows (sites.flatMap tables) (rows i))).sum+1 := by
  rw [boxMass,sweepMass,mergeSites_blocks,sum_flat]
  rfl

/-- Total expanded number of visited factors in all actually referenced boxes. -/
theorem mergeSites_visitCount (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (mergeSites sites tables rows reports).visitCount =
      (sites.map fun i => ((resolvedRows (sites.flatMap tables) (rows i)).map
        fun b => b.copies*b.factors.length).sum).sum := by
  rw [visitCount,mergeSites_blocks,sum_flat]

/-- Original private input storage is additive across the site fragments. -/
theorem mergeSites_storedMass (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    Packet.storedMass (mergeSites sites tables rows reports) =
      (sites.map fun i => tableNodes (tables i)).sum := nodes_flat sites tables _

/-- Sufficient per-site sums for the static description bound. Gadget reports remain one
cell-wide list and introduce no multiplicity depending on the number of sites. -/
theorem mergeSites_static (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) {A M : ℕ}
    (hr : (sites.map fun i => recordNodes (rows i)).sum+1 ≤ A*(M+1)^2)
    (hb : (sites.map fun i => blockNodes (resolvedRows (sites.flatMap tables) (rows i))).sum+1 ≤ A*(M+1))
    (hd : (reports.map List.length).sum ≤ A*(M+1)^2) (hc : reports.length ≤ A*(M+1)) :
    (mergeSites sites tables rows reports).StaticBounds A M := by
  refine ⟨?_,?_,hd,hc⟩
  · rw [mergeSites_recordMass]; exact hr
  · rw [mergeSites_boxMass]; exact hb

/-- Every original scalar field belongs to one of the specified site slices or to a
single cell-wide report word. This includes the length prefixes of the three lists. -/
theorem mergeSites_raw (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) {U p : ℕ} (hp : p ≤ U)
    (ht : (sites.map fun i => (tables i).length).sum ≤ U)
    (hr : (sites.map fun i => (rows i).length).sum ≤ U) (hc : reports.length ≤ U)
    (hboxes : ∀ i ∈ sites, ∀ fs ∈ tables i, fs.length ≤ U ∧ ∀ f ∈ fs, Packet.FactorFields f U)
    (hrows : ∀ i ∈ sites, ∀ r ∈ rows i, Packet.RecordFields r U)
    (hreports : ∀ bs ∈ reports, bs.length ≤ U ∧ ∀ a ∈ bs, a ≤ U) :
    Packet.RawFields (mergeSites sites tables rows reports) p U := by
  refine ⟨hp,⟨?_,?_,hc⟩,?_,?_,hreports⟩
  · exact (List.length_flatMap ..).le.trans ht
  · exact (List.length_flatMap ..).le.trans hr
  · intro fs hfs
    obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hfs
    exact hboxes _ hi _ hb
  · intro r hrr
    obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hrr
    exact hrows _ hi _ hb

/-- Generator fields can use the smaller local numeric limit even when the original
packet contains global identifiers with larger magnitude. Only the chosen box table
and its local addressing fields enter each generated block. -/
theorem mergeSites_compact (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) {U p : ℕ} (hp : p ≤ U)
    (hv : (sites.map fun i => ((resolvedRows (sites.flatMap tables) (rows i)).map
      fun b => b.copies*b.factors.length).sum).sum ≤ U)
    (hw : ∀ i ∈ sites, ∀ r ∈ rows i, r.GuardBound U)
    (hb : ∀ i ∈ sites, ∀ b ∈ resolvedRows (sites.flatMap tables) (rows i),
      b.HeaderBound U ∧ ∀ f ∈ b.factors, f.FieldBound U)
    (hr : ∀ bs ∈ reports, bs.length ≤ U ∧ ∀ v ∈ bs, v ≤ U) :
    (mergeSites sites tables rows reports).CompactFields p U := by
  refine ⟨hp,(mergeSites_visitCount ..).le.trans hv,?_,?_,hr⟩
  · intro r hrs
    obtain ⟨i,hi,hri⟩ := List.mem_flatMap.mp hrs
    exact hw _ hi _ hri
  · intro b hbs
    rw [mergeSites_blocks] at hbs
    obtain ⟨i,hi,hbi⟩ := List.mem_flatMap.mp hbs
    exact hb _ hi _ hbi

end Directory

/-- A local field bound suffices for the generator even when its factors use
much larger global gadget IDs. -/
theorem Directory.compact_of_local {D : Directory} {p V : ℕ} (hp : p ≤ V) (hv : D.visitCount ≤ V)
    (hrows : ∀ r ∈ D.records, Packet.RecordFields r V)
    (hboxes : ∀ fs ∈ D.boxes, fs.length ≤ V ∧ ∀ f ∈ fs, f.FieldBound V)
    (hrep : ∀ bs ∈ D.reportedCounts, bs.length ≤ V ∧ ∀ x ∈ bs, x ≤ V) :
    D.CompactFields p V := by
  refine ⟨hp,hv,fun r hr => (hrows r hr).1,?_,hrep⟩
  intro b hb
  obtain ⟨r,hr,e⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => cases e
  | box id base copies stride =>
    change some ⟨base,copies,stride,D.boxes.getD id []⟩ = some b at e
    cases e
    obtain ⟨_,_,hbase,hc,hs⟩ := hrows (.box id base copies stride) hr
    by_cases hi : id < D.boxes.length
    · rw [List.getD_eq_getElem _ _ hi]
      have hb := hboxes _ (List.getElem_mem hi)
      exact ⟨⟨hbase,hs,hc,hb.1⟩,hb.2⟩
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
      exact ⟨⟨hbase,hs,hc,Nat.zero_le _⟩,by simp⟩

/-- Reading a directory whose source fields are bounded also bounds every generated
header. Missing box identifiers resolve to the empty list by the original directory
semantics. The expanded visit count is charged separately. -/
theorem Packet.RawFields.compact {D : Directory} {p U : ℕ} (h : Packet.RawFields D p U)
    (visits : D.visitCount ≤ U) : D.CompactFields p U :=
  D.compact_of_local h.privateWires visits h.records
    (fun fs hfs => ⟨(h.boxes fs hfs).1, fun f hf => ((h.boxes fs hfs).2 f hf).1⟩) h.reports

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellDirectoryRetained.lean
section

/-! # Retaining a site's private records through box-table relocation

New hook records follow the retained records at an old site. Rebasing an old box
ordinal preserves the lookup of its one-copy factors in the new cell. The proof
keeps the sparse syntax and the expanded multiplicities as separate counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Directory

theorem recordNodes_append (a b : List Record) :
    recordNodes (a++b) = recordNodes a+recordNodes b := by simp [recordNodes]; omega

theorem tableNodes_append (a b : List (List Factor)) :
    tableNodes (a++b) = tableNodes a+tableNodes b := by simp [tableNodes]; omega

theorem blockNodes_append (a b : List BoxBlock) :
    blockNodes (a++b) = blockNodes a+blockNodes b := by simp [blockNodes]

theorem resolvedRows_append (table : List (List Factor)) (a b : List Record) :
    resolvedRows table (a++b) = resolvedRows table a++resolvedRows table b := List.filterMap_append

private theorem recordNodes_rebase (rs : List Record) (base : ℕ) :
    recordNodes (rs.map (Record.rebaseBox base)) = recordNodes rs := by
  simp only [recordNodes,List.length_map,List.map_map,Function.comp_def,Record.rebaseBox_guardMassBound]

/-- Complete accounting of the old site's retained rows followed by its new public rows.
The first factor-lookup hypothesis is a valid local box reference. The second is the
actual ordinal guarantee of the stable owner sort. -/
theorem retained_charges (old : Directory) (table : List (List Factor)) (offset : ℕ)
    (extra : List Record) (h : ∀ r ∈ old.records, r.BoxRefFits old.boxes.length)
    (get : ∀ i < old.boxes.length, table.getD (offset+i) [] = old.boxes.getD i []) :
    let rs := old.records.map (Record.rebaseBox offset) ++ extra
    let fresh := resolvedRows table extra
    recordNodes rs = recordNodes old.records + recordNodes extra ∧
      blockNodes (resolvedRows table rs) = blockNodes old.blocks + blockNodes fresh ∧
      ((resolvedRows table rs).map fun b => b.copies*b.factors.length).sum =
        old.visitCount + (fresh.map fun b => b.copies*b.factors.length).sum := by
  dsimp only
  have eqn : resolvedRows table (old.records.map (Record.rebaseBox offset)) = old.blocks :=
    old.blocks_rebaseBoxes_of_getD table offset h get
  rw [recordNodes_append,recordNodes_rebase,resolvedRows_append,eqn,blockNodes_append,List.map_append,List.sum_append]
  exact ⟨rfl,rfl,rfl⟩

/-- A stable sort by physical owner supplies the exact prefix base and factor lookup
needed by each retained old site. -/
theorem retained_sorted {s : ℕ} (owner : Fin s → ℕ) (old : Fin s → Directory)
    (v : Fin s) (extra : List Record) (valid : ∀ r ∈ (old v).records, r.BoxRefFits (old v).boxes.length) :
    let boxes := fun i => (old i).boxes
    let table := Packing.BankBoxOrdinal.table owner boxes (owner v)
    let offset := Packing.BankBoxOrdinal.base owner (fun i => (boxes i).length) v
    let rs := (old v).records.map (Record.rebaseBox offset) ++ extra
    let fresh := resolvedRows table extra
    recordNodes rs = recordNodes (old v).records + recordNodes extra ∧
      blockNodes (resolvedRows table rs) = blockNodes (old v).blocks + blockNodes fresh ∧
      ((resolvedRows table rs).map fun b => b.copies*b.factors.length).sum =
        (old v).visitCount + (fresh.map fun b => b.copies*b.factors.length).sum := by
  intro boxes table offset
  apply retained_charges _ _ _ _ valid
  intro i hi
  have h := Packing.BankBoxOrdinal.table_get owner boxes v ⟨i,hi⟩
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem _ _ hi]
  rw [show table[offset+i]? = some ((old v).boxes[i]) from h]
  rfl

/-- A pure wire hook adds no factor visits, regardless of its copy and lane counts.
Its descriptor still contributes to public syntax in every occupied site. -/
theorem resolvedRows_wires (table : List (List Factor)) (rows : List Record)
    (hw : ∀ r ∈ rows, ∀ id base copies stride, r ≠ .box id base copies stride) :
    resolvedRows table rows = [] := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hh := ih fun s hs => hw _ (.tail _ hs)
    cases r with
    | box id base c stride => exact (hw _ List.mem_cons_self _ _ _ _ rfl).elim
    | zero | equal | profile => exact hh

end CellSparse.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketFieldMonotone.lean
section

/-! # Separate scalar bounds for local wire addresses and global gadget identifiers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The original factor's gadget IDs are compared as binary words. -/
def Factor.IDBound (f : Factor) (U : ℕ) : Prop :=
  match f with
  | .gadget _ ids => ∀ i ∈ ids, i ≤ U
  | _ => True

theorem Packet.factorFields_iff (f : Factor) (U : ℕ) :
    Packet.FactorFields f U ↔ f.FieldBound U ∧ f.IDBound U := Iff.rfl

theorem Factor.FieldBound.mono {f : Factor} {V U : ℕ} (hf : f.FieldBound V) (h : V ≤ U) :
    f.FieldBound U := by
  cases f with
  | truth ws rs | sign ws rs | gadget ws rs =>
    obtain ⟨⟨a,b⟩,c⟩ := hf
    exact ⟨⟨a.trans h,b.trans h⟩,fun i hi => (c i hi).trans h⟩
  | unary w p => obtain ⟨_,a,b,c,d⟩ := hf; exact ⟨trivial,a.trans h,b.trans h,c.trans h,d.trans h⟩

theorem Factor.IDBound.mono {f : Factor} {V U : ℕ} (hf : f.IDBound V) (h : V ≤ U) : f.IDBound U := by
  cases f with
  | gadget ws ids => exact fun i hi => (hf i hi).trans h
  | _ => trivial

private theorem port_mono {p : Port} {V U : ℕ} (a : Profile.PortBound V p) (h : V ≤ U) :
    Profile.PortBound U p := ⟨a.1.trans h,a.2.1.trans h,a.2.2.trans h⟩

theorem Record.GuardBound.mono {r : Record} {V U : ℕ} (hr : r.GuardBound V) (h : V ≤ U) : r.GuardBound U := by
  cases r with
  | box => trivial
  | zero => exact ⟨hr.1.trans h,hr.2.1.trans h,port_mono hr.2.2 h⟩
  | equal => exact ⟨hr.1.trans h,hr.2.1.trans h,port_mono hr.2.2.1 h,port_mono hr.2.2.2 h⟩
  | profile =>
    obtain ⟨c,w,hist,rs,s,hroute⟩ := hr
    refine ⟨c.trans h,w.trans h,hist.trans h,rs.trans h,port_mono s h,fun r hmem => ?_⟩
    obtain ⟨t,l,a,b⟩ := hroute r hmem
    exact ⟨t.trans h,l.trans h,port_mono a h,port_mono b h⟩

theorem Packet.RecordFields.mono {r : Record} {V U : ℕ} (hr : Packet.RecordFields r V) (h : V ≤ U) :
    Packet.RecordFields r U := by
  refine ⟨hr.1.mono h,?_⟩
  cases r with
  | box => obtain ⟨a,b,c,d⟩ := hr.2; exact ⟨a.trans h,b.trans h,c.trans h,d.trans h⟩
  | profile => exact fun i hi => (hr.2 i hi).trans h
  | _ => trivial

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeCellValue.lean
section

/-! # Native weighted cell calls with a state-dependent continuation

The signed finite enumeration of private cell outcomes factors from the remaining
tally and residue computation. Every accepting private outcome in one directory
leaves the external continuation in the same registers and memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open scoped BigOperators Classical

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)

/-- The final bank after scanning the call directory. Choosing the initial bank in
the empty case has no effect on any weighted sum because the directory rejects. -/
noncomputable def cellBank : Bank w :=
  if h : Nonempty (Returns callOwnedCells pub mac s m) then h.some.val.2.1 else s

/-- Enumerated real directory events correspond to full returns with their post-state.
This also proves finiteness on every bounded input for which the private outcomes are finite. -/
noncomputable def cellHistoriesEquiv {choices : List (Word w) → Finset Outcome}
    (spec : ∀ v o, o ∈ choices v ↔ mac 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w) :
    Returns callOwnedCells pub mac s m ≃ ↑((Frame.ofMemory pub m).histories pub m choices) := by
  let f (z : Returns callOwnedCells pub mac s m) : ↑((Frame.ofMemory pub m).histories pub m choices) :=
    ⟨z.val.1,(Frame.mem_histories spec frameFit room _).2 z.property.execute⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    have e : a.val.1 = b.val.1 := congrArg Subtype.val h
    obtain ⟨r1,r2⟩ := CellDispatch.same_post a.property b.property
    exact Subtype.ext (Prod.ext e (Prod.ext r1 r2))
  · rintro ⟨es,he⟩
    obtain ⟨⟨t,mt,r⟩,_⟩ := (Code.execute_iff_runs (c := callOwnedCells) (by decide)).mp
      ((Frame.mem_histories (s := s) spec frameFit room _).1 he)
    exact ⟨⟨(es,t,mt),r⟩,rfl⟩

/-- All private weights multiply the same continuation value. An empty private
history set contributes zero, irrespective of the continuation. -/
theorem cell_sum_with {choices : List (Word w) → Finset Outcome}
    (spec : ∀ v o, o ∈ choices v ↔ mac 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (next : Bank w → Memory w → ℤ) [Fintype (Returns callOwnedCells pub mac s m)] :
    (∑ z : Returns callOwnedCells pub mac s m, pathWeight z.val.1 * next z.val.2.1 z.val.2.2) =
      (∑ es ∈ (Frame.ofMemory pub m).histories pub m choices, pathWeight es) * next (cellBank pub mac s m) m := by
  let e := cellHistoriesEquiv pub mac s m spec frameFit room
  rw [Finset.sum_mul,← Finset.sum_coe_sort ((Frame.ofMemory pub m).histories pub m choices)
    (fun es => pathWeight es * next (cellBank pub mac s m) m),← e.sum_comp (fun z => pathWeight z.val * next (cellBank pub mac s m) m)]
  apply Finset.sum_congr rfl
  intro z _
  have nonempty : Nonempty (Returns callOwnedCells pub mac s m) := ⟨z⟩
  have reg := (CellDispatch.same_post z.property nonempty.some.property).1
  obtain ⟨_,_,_,_,_,mem⟩ := CellDispatch.directory_decode frameFit room z.property
  change pathWeight z.val.1 * next z.val.2.1 z.val.2.2 = pathWeight z.val.1 * next (cellBank pub mac s m) m
  rw [mem,cellBank,dite_eq_left nonempty,reg]

/-- For the installed fixed private generator the coefficient of a native continuation
is the product of all owned sparse cell weights. The actual argument words, clock and
burst constraints are the same as those of the native private machine. -/
theorem sparseCell_sum_with (d h n : ℕ) (cells : ℕ → CellInput) (hw : 0 < w)
    (frameFit : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (span : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      (m ((Frame.ofMemory pub m).address i+1)).val + (m ((Frame.ofMemory pub m).address i+2)).val ≤ 2^w)
    (cap : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      (m ((Frame.ofMemory pub m).address i+2)).val ≤ TeamScales.width n (1/2))
    (words : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      TeamRAM.previous m ((Frame.ofMemory pub m).burst m i) = CompactFrame.pack w (serialized d (cells i).stmt))
    (depth : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (clock : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
      2*(cells i).allowance w d ≤ n^25) (next : Bank w → Memory w → ℤ)
    [Fintype (Returns callOwnedCells pub (install (generate d h) n mac) s m)] :
    let f := Frame.ofMemory pub m
    let compiled := install (generate d h) n mac
    (∑ z : Returns callOwnedCells pub compiled s m, pathWeight z.val.1 * next z.val.2.1 z.val.2.2) =
      ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod * next (cellBank pub compiled s m) m := by
  let compiled := install (generate d h) n mac
  have matchRows := sparse_directory_sum (d := d) (h := h) (n := n) pub cells hw span cap words depth clock
  exact (cell_sum_with pub compiled s m (mem_choices (generate d h) n mac) frameFit room next).trans
    (congrArg (· * next (cellBank pub compiled s m) m) matchRows)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSiteMacro.lean
section

/-! # Installing the actual finite cell translator in the signed processor library

The same fixed control, alphabet, input tape, transition table and entry determine
both the site's literal macro and the compact word-RAM call. The clock remains a
runtime parameter. On every certified packed row the physical symbol machine halts
on all branches within that clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open VPVNP.BurstRAM CellMacro.Generator CellDispatch TeamPrivateTape

/-- Finite control of the private machine running the fixed compact cell generator. -/
abbrev SiteControl (gen : Fragment IO) := CellMacro.StackTape.Control (Label (frontend gen)) (tapeCount gen)

/-- The literal finite-alphabet, multitape private routine in the format consumed
by the signed universal processor. Its architecture does not depend on input length. -/
noncomputable def siteMacro (gen : Fragment IO) :
    TeamSite.Macro (SiteControl gen) (Option Bool) (tapeCount gen) PrivateCell.symbolWidth where
  alphabet := PrivateCell.alphabet
  digit := some
  inputTape := tapePorts gen (.inl .env)
  table := tapeTable gen
  start := entry gen

/-- In the signed evaluator only routine zero is fetched. All eight physical routine
slots may therefore contain the same fixed finite machine. -/
noncomputable def siteLibrary (gen : Fragment IO) :
    Fin 8 → TeamSite.Macro (SiteControl gen) (Option Bool) (tapeCount gen) PrivateCell.symbolWidth := fun _ => siteMacro gen

/-- The complete true burst input to the physical routine, for all word strings. -/
theorem siteMacro_initial {w : ℕ} (gen : Fragment IO) (words : List (Word w)) :
    (siteMacro gen).initial words = inputTracks gen words := rfl

/-- The native signed cell routine is exactly the literal site's evaluator at the
same fuel, including errors, rejected packets and unused choices. -/
theorem siteMacro_eval {w : ℕ} (gen : Fragment IO) (n : ℕ) (words : List (Word w)) (bits : List Bool) :
    (siteMacro gen).eval (nativeClock n) words bits = execute gen n words bits := rfl

/-- The genuine library read by the signed processor coincides at every instruction
slot with the installed compact macro evaluator. -/
theorem siteLibrary_installed {w : ℕ} (gen : Fragment IO) (n : ℕ) :
    TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n) =
      install gen n (TeamSiteEvents.macros (siteLibrary gen) (nativeClock n)) := by
  funext i
  by_cases h : i = 0
  · subst i
    rw [install,Function.update_self]
    rfl
  · rw [install,Function.update_of_ne h]

/-- Genuine packed private rows satisfy the physical site's all-branch stopping
predicate on the words fetched from that row, using its actual charged clock. -/
theorem siteMacro_bounded_row {w n : ℕ} (gen : Fragment IO) {f : Frame} {m : Memory w}
    {payload : ℕ → List Bool} {ops : ℕ → List CellMacro.Op} (rows : PackedRows f m gen n payload ops)
    {i : ℕ} (hi : i < f.count) (own : (m (f.address i)).val = f.team) :
    (siteMacro gen).bounded (nativeClock n) (TeamRAM.previous m (f.burst m i)) := by
  obtain ⟨t,r,time⟩ := rows.generate i hi own
  have stopped := (packed_value gen n rows.width (payload i) (ops i) r time).1
  rw [rows.words i hi own]
  exact (TeamPrivateValue.track_stops_iff _ _ _ _ _).mp stopped

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCellTraceCompact.lean
section

/-! # Private choice tapes of the compact sparse cell evaluator

The genuine burst parser, generator and bytecode reversal are deterministic.
The tape compiler preserves every accepted binary choice tape of the emitted
interpreter, with its terminal sign. The inclusive native clock may be odd.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Compact

open VPVNP RAMTape BurstRAM TeamPrivateTape TeamPrivateValue TeamPrivateFragment
open RoutingISA RoutingISA.CompactMachine CellMacro.Generator CellMacro.StackTape
open private installed bytePort_injective from OAI.Computability.BorderVNP.CellPrivateProcedure

private theorem leaves_lift {K L Q S : Type} {V : Type*} [DecidableEq K] [DecidableEq L]
    {c : StackCode K Q} {d : StackCode L S} (port : K → L) (hp : Function.Injective port) (label : Q → S)
    (base : Stacks L) (out : S → V) (w : Q → V)
    (hc : ∀ q, d (label q) = (c q).rename port label) (hw : ∀ q, out (label q) = w q)
    (fuel : ℕ) (q : Q) (s : Stacks K) :
    FieldReplay.leaves d out fuel (label q) (installStacks port base s) = FieldReplay.leaves c w fuel q s := by
  induction fuel generalizing q s with
  | zero => rfl
  | succ f ih =>
    rw [FieldReplay.leaves,hc,FieldReplay.leaves]
    cases c q <;> simp only [StackOp.rename,Function.comp_apply,installStacks_at hp,installStacks_update hp,ih,hw]

/-- Extending a stopping clock preserves every consumed tape and terminal output. -/
theorem stableLeaves {K Q : Type} {V : Type*} [DecidableEq K] (C : StackCode K Q)
    (w : Q → V) {small big : ℕ} {q : Q} {s : Stacks K} (halt : StopsWithin C small q s) (le : small ≤ big) :
    FieldReplay.leaves C w big q s = FieldReplay.leaves C w small q s := by
  induction small generalizing big q s with
  | zero => exact halt.elim
  | succ f ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : big ≠ 0)
    have fb : f ≤ b := by omega
    cases h : C q <;> simp only [StopsWithin,h] at halt <;> simp only [FieldReplay.leaves,h]
    case choose => simp only [ih halt.1 fb,ih halt.2 fb]
    all_goals exact ih halt fb

private theorem stableReturn {Q Γ : Type} {V : Type*} {m : ℕ} (P : TapeTable Q Γ m) (blank : Γ)
    (w : FieldSelect.Return Q Γ V m) {small big : ℕ} {q : Q} {s : Fin m → SymbolTape Γ}
    (halt : TapeStops P blank small q s) (le : small ≤ big) (bs : List Bool) :
    FieldSelect.nativeReturn P blank w big q s bs = FieldSelect.nativeReturn P blank w small q s bs := by
  induction small generalizing big q s bs with
  | zero => exact halt.elim
  | succ f ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : big ≠ 0)
    have fb : f ≤ b := by omega
    cases h : P q (fun i => (s i).head) <;> simp only [TapeStops,h] at halt <;> simp only [FieldSelect.nativeReturn,h]
    case one => exact ih halt fb bs
    case two =>
      cases bs with
      | nil => rfl
      | cons bit bs => cases bit <;> first | exact ih halt.1 fb bs | exact ih halt.2 fb bs

private theorem observedSign {Q : Type} {d : ℕ} (T : Table Q d) (f : ℕ) (q : Q) (t : Fin d → Track) (bs : List Bool) :
    (TeamPrivateCall.evaluate T f q t bs).bind Prod.fst =
      FieldProcessor.trackReturn T (fun _ _ neg => neg) f q t bs := by
  induction f generalizing q t bs with
  | zero => rfl
  | succ f ih =>
    cases h : T q (heads t) with
    | halt a sg => cases a <;> cases bs <;> simp [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h]
    | one => simpa only [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h] using ih _ _ _
    | two =>
      cases bs with
      | nil => simp only [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h]; rfl
      | cons b bs => simp only [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h]; exact ih _ _ _

private theorem returnSigns {K Q : Type} {m : ℕ} (e : K ≃ Fin m) (c : StackCode K Q)
    (neg : Q → Bool) (f : ℕ) (q : Control Q m) (t : Fin m → SymbolTape (Option Bool)) (bs : List Bool) :
    FieldSelect.nativeReturn (table e c neg) none (fun _ _ b => b) f q t bs =
      FieldSelect.nativeReturn (table e c neg) none (terminalOutput neg) f q t bs := by
  induction f generalizing q t bs with
  | zero => rfl
  | succ f ih =>
    cases h : table e c neg q (fun i => (t i).head) with
    | halt a b =>
      have eq : b = terminalOutput neg q (fun i => (t i).head) b := by
        cases q with
        | ready q => cases hc : c q <;> simp [table,hc,terminalOutput] at h ⊢; tauto
        | idle | write => simp [table] at h
      simp only [FieldSelect.nativeReturn,h,← eq]
    | one => simpa only [FieldSelect.nativeReturn,h] using ih _ _ _
    | two =>
      cases bs with
      | nil => simp [FieldSelect.nativeReturn,h]
      | cons => simp only [FieldSelect.nativeReturn,h]; exact ih _ _ _

private noncomputable def signedMacro (gen : Fragment IO) :
    TeamSite.Macro (Control (Label (frontend gen)) (tapeCount gen)) (Option Bool)
      (tapeCount gen) CellDispatch.PrivateCell.symbolWidth where
  alphabet := CellDispatch.PrivateCell.alphabet
  digit := some
  inputTape := tapePorts gen (.inl IO.env)
  table := tapeTable gen
  start := entry gen

private theorem choiceSign {w : ℕ} (gen : Fragment IO) (n : ℕ) (words : List (Word w))
    (bs : List Bool) (sg : Bool) :
    (bs,TeamPrivateCall.sign (some sg)) ∈ choices gen n words ↔
      FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative (frontend gen)))
        (nativeClock n) (entry gen) (input none some (tapePorts gen (.inl IO.env)) (TeamPrivateCall.inputBits words)) bs =
        some sg := by
  let M := signedMacro gen
  let t := input none some (tapePorts gen (.inl IO.env)) (TeamPrivateCall.inputBits words)
  rw [choices,TeamPrivateCall.mem_outcomes_iff]
  have he := FieldProcessor.trackReturn_eq M (fun _ _ b => b) (nativeClock n) (entry gen) t bs
  change FieldProcessor.trackReturn (trackTable CellDispatch.PrivateCell.alphabet (tapeTable gen))
    (fun _ _ b => b) _ _ (inputTracks gen words) bs = FieldSelect.nativeReturn (tapeTable gen) none
    (fun _ _ b => b) _ _ t bs at he
  have hs := returnSigns (tapePorts gen) (program (frontend gen)) (negative (frontend gen)) (nativeClock n) (entry gen) t bs
  change _ ↔ FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative (frontend gen))) _ _ t bs = _
  change FieldSelect.nativeReturn (tapeTable gen) none (fun _ _ b => b) _ _ t bs =
    FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative (frontend gen))) _ _ t bs at hs
  rw [← hs,← he,← observedSign]
  cases hx : TeamPrivateCall.evaluate _ _ _ _ _ with
  | none => simp
  | some p => rcases p with ⟨out,u⟩; cases out with
    | none => cases sg <;> simp [TeamPrivateCall.sign]
    | some b => cases b <;> cases sg <;> simp [TeamPrivateCall.sign]

/-- Membership in the real native outcome enumeration, on the compact argument
words, equals membership in the emitted interpreter's dictionary of individual
accepting tapes. No preparatory phase consumes a branch bit. -/
theorem packed_choices_iff {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (ops : List CellMacro.Op) {genCost : ℕ}
    (compiled : gen.Runs genCost (io payload [] []) (io [] [] (CellMacro.stream ops).reverse))
    (time : 2 * (3*((CompactFrame.pack w payload).length*w) + genCost +
      (2*(CellMacro.stream ops).length+1)+CellMacro.budget ops) ≤ n^25) (bs : List Bool) (sg : Bool) :
    (bs,TeamPrivateCall.sign (some sg)) ∈ choices gen n (CompactFrame.pack w payload) ↔
      (bs,sg) ∈ FieldReplay.leaves CellMacro.code CellMacro.negative (CellMacro.budget ops)
        byteStart (CellMacro.bank (CellMacro.stream ops) [] []) := by
  let words := CompactFrame.pack w payload
  let wire := TeamPrivateCall.inputBits words
  let prep := frontend gen
  obtain ⟨a,ha,parsed⟩ := CompactFrame.decode_packed (src := IO.env) (dst := IO.row) (by decide) hw payload
    (io [] wire []) rfl rfl
  have image : Function.update (Function.update (io [] wire []) IO.env []) IO.row payload = io payload [] [] := by
    funext i; cases i <;> simp [io]
  rw [image] at parsed
  have pre := prefix_run (CompactFrame.decode IO.env IO.row) gen parsed compiled
  have lim : a+(genCost+(2*(CellMacro.stream ops).length+1))+CellMacro.budget ops ≤ stackClock n := by
    unfold stackClock; omega
  let t := input none some (tapePorts gen (.inl IO.env)) wire
  have bank : values (tapePorts gen) t = prep.bank (io [] wire []) := by
    rw [show t = _ from rfl,values_input]
    funext p
    cases p with
    | inl i => cases i <;> simp [Fragment.bank,io]
    | inr j => simp [Fragment.bank]
  have halt := (stack_value prep wire ops pre lim).1
  have stops := (simulation (tapePorts gen) (program prep) (negative prep) (stackClock n)
    (.inl prep.body.body.entry) t).1.2 (bank ▸ halt)
  rw [choiceSign]
  change FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative prep)) (nativeClock n)
    (entry gen) t bs = _ ↔ _
  have clock : 2*stackClock n ≤ nativeClock n := (Nat.mul_div_le ..).trans (Nat.le_succ _)
  change FieldSelect.nativeReturn (table (tapePorts gen) (program prep) (negative prep)) none
    (terminalOutput (negative prep)) (nativeClock n) (.ready (.inl prep.body.body.entry)) t bs = _ ↔ _
  rw [stableReturn _ _ _ stops clock,nativeReturn_iff,bank]
  let cost := a+(genCost+(2*(CellMacro.stream ops).length+1))
  let available := stackClock n - cost
  have remain : CellMacro.budget ops ≤ available := by dsimp [available,cost]; omega
  have run := TeamLink.routine_id pre (program prep) Sum.inl (.inr byteStart) (fun _ => rfl)
  change (bs,sg) ∈ FieldReplay.leaves (program prep) (negative prep) (stackClock n)
    (.inl prep.body.body.entry) (prep.bank (io [] wire [])) ↔ _
  have front := FieldSelect.leaves_segment run (negative prep) available
  change FieldReplay.leaves (program prep) (negative prep) (available+cost) (.inl prep.body.body.entry)
    (prep.bank (io [] wire [])) = FieldReplay.leaves (program prep) (negative prep) available
    (.inr byteStart) (prep.bank (io (CellMacro.stream ops) [] [])) at front
  rw [show stackClock n = available + cost by dsimp [available,cost]; omega,front]
  let store := prep.bank (io (CellMacro.stream ops) [] [])
  have hl := leaves_lift (c := CellMacro.code) (d := program prep) (bytePort prep) (bytePort_injective prep)
    Sum.inr store (negative prep) CellMacro.negative (fun _ => rfl) (fun _ => rfl)
    available byteStart (CellMacro.bank (CellMacro.stream ops) [] [])
  rw [show installStacks (bytePort prep) store (CellMacro.bank (CellMacro.stream ops) [] []) = store
    from installed prep _] at hl
  rw [hl,byteStart,stableLeaves _ _ (CellMacro.execute ops ⟨true,false⟩ [] _ le_rfl).1 remain]

end FiniteDiagonal.CellTrace.Compact

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSuppliedOffsets.lean
section

/-! # Actual supplied offsets and sizes for the routing directory

A second batched lookup resolves each endpoint's private-region end from its
current cell label. Subtraction computes a relative supplied-slot address for
every cable end and every grouped external port. The per-cell count is the
difference of the supplied and private end markers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SuppliedOffsets

open Crossing PackedHistogram ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressViews
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private formula eval_formula formula_size from OAI.Computability.BorderVNP.PackedBankProfiles
open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private abbrev Joint (s m n C k w : ℕ) := (View s m n C × Fin w) ⊕ (End m n × Fin k)
private abbrev Pins (s m n C k w : ℕ) := Joint s m n C k w ⊕ (End m n × Fin w)

private noncomputable def joint : Frame σ (Joint s m n C k w) := parallelFrame (CellAddressViews.frame F) (labels F)

private def marker (r : Fin 3) (c : Fin C) (j : Fin w) : Expr (Joint s m n C k w) :=
  .input (.inl (.inr (.inr (r,c)),j))

private def query (e : End m n) (j : Fin k) : Expr (Joint s m n C k w) := .input (.inr (e,j))

private noncomputable def fetch (codes : Fin C ↪ Fin (2^k)) :
    Frame (Joint s m n C k w) (End m n × Fin w) :=
  PackedLookup.lookup (layout (Fin C) (End m n)) codes (marker 1) query

private noncomputable def prepared : Frame σ (Pins s m n C k w) :=
  ((fetch F.cells).withInput).subst (joint F)

/-- Output numbers are endpoint-relative slots followed by per-cell supplied sizes. -/
abbrev Result (m n C : ℕ) := End m n ⊕ Fin C

private def operand (i : Result m n C) : Fin w ⊕ Fin w → Expr (Pins s m n C k w)
  | .inl j => .input (.inl (.inl (i.elim Sum.inl (fun c => .inr (.inr (2,c))),j)))
  | .inr j => .input (i.elim (fun e => .inr (e,j)) (fun c => .inl (.inl (.inr (.inr (1,c)),j))))

private def relative (i : Result m n C × Fin w) : Expr (Pins s m n C k w) :=
  plugExpr (operand i.1) (formula w Word.Op.sub i.2)

/-- Fixed shared Boolean program for every requested supplied slot and cell size. -/
noncomputable def frame : Frame σ (Result m n C × Fin w) := (prepared F).step relative

private theorem difference (x : σ → Bool) (i : Result m n C) :
    let y := (prepared F).eval x
    let z (a : Fin w ⊕ Fin w) := (operand i a).eval y
    value (fun j => (frame F).eval x (i,j)) = value (z ∘ Sum.inl) - value (z ∘ Sum.inr) := by
  intro y z
  simp only [frame,Frame.step_eval,relative,plugExpr_eval]
  exact eval_formula w Word.Op.sub z ((Nat.sub_le ..).trans_lt (value_lt _))

/-- The public relative offset uses precisely the private-end marker of the
owner resolved by the physical site-pointer lookup. -/
theorem endpoint_value (x : σ → Bool) (e : End m n) (c : Fin C)
    (owner : (data F x).loc e = (F.cells c).val) :
    value (fun j => (frame F).eval x (.inl e,j)) = suppliedSlot F x c (.inl e) 0 := by
  have addr : wordValue ((joint F).eval x) (query e) = (F.cells c).val := by
    simpa [joint,query,wordValue,StatementCircuit.Expr.eval,data] using owner
  have selected := PackedLookup.lookup_value (layout (Fin C) (End m n)) F.cells
    (marker (s:=s) (w:=w) 1) query ((joint F).eval x) e c addr
  rw [difference]
  simp only [Function.comp_def,operand,Sum.elim_inl,StatementCircuit.Expr.eval,
    prepared,Frame.subst_eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr,
    joint,parallelFrame_eval_inl,suppliedSlot,Nat.add_zero]
  apply congrArg (_ - ·)
  simpa only [fetch,wordValue,marker,StatementCircuit.Expr.eval,joint,parallelFrame_eval_inl] using selected

/-- The size of a cell's supplied bank uses its exact two exported markers. -/
theorem size_value (x : σ → Bool) (c : Fin C) :
    value (fun j => (frame F).eval x (.inr c,j)) =
      value (fun j => (CellAddressViews.frame F).eval x (.inr (.inr (2,c)),j)) -
      value (fun j => (CellAddressViews.frame F).eval x (.inr (.inr (1,c)),j)) := by
  rw [difference]
  simp [operand,StatementCircuit.Expr.eval,Function.comp_def,prepared,joint]

/-- Sparse lookup and fixed-width subtraction are linear in padded row count
times a polynomial in the encoded address and offset widths. -/
theorem frame_size :
    let z := Nat.clog 2 (C+((m+m)+n))
    (frame F).size ≤ (CellAddressViews.frame F).size+(labels F).size+
      2^z*((k+1+w)+((w+z)+1+k)+z^2*(24*((w+z)+1+k)+1)+w*(60*k+16*w+33)+z^2*(24*(w+z)+1))+
      (((m+m)+n)+C)*w*(100*(w+1)) := by
  intro z
  have sub (i : Result m n C × Fin w) : (relative (s:=s) (k:=k) i).size ≤ 100*(w+1) := by
    have tiny (j : Fin w ⊕ Fin w) : (operand (s:=s) (k:=k) i.1 j).size ≤ 1 := by cases j <;> exact le_rfl
    exact (plugExpr_size _ _ (by decide : 1 ≤ 1) tiny).trans (by simpa using formula_size w Word.Op.sub i.2)
  have q := queries_size (layout (Fin C) (End m n)) (fun u => fixed (F.cells u))
    (marker (s:=s) (w:=w) 1) (query (m:=m) (n:=n)) 1 (by decide)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have h := Frame.step_size_le (prepared F) relative _ sub
  simp only [Result,End,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,prepared,Frame.subst_size,
    Frame.withInput_size,joint,parallelFrame_size,fetch,PackedLookup.lookup] at h
  simp only [End,Fintype.card_fin,Fintype.card_sum,Nat.mul_one] at q
  change (frame F).size ≤ _ at h
  dsimp only [z]
  omega

end Packing.SuppliedOffsets

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSuppliedOffsetPhysical.lean
section

/-! # The supplied offsets at true crossing ends and grouped ports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SuppliedOffsets

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews ParseBatchSort
open private srcKey dstKey portKey from OAI.Computability.BorderVNP.PackedCellAddressScatter
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

/-- Source-relative address plus lane is the true supplied wire index in the source's cell. -/
theorem source_lane (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.src e.val)
    value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e.val))),j))+i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inl rfl⟩) i).val := by
  intro c
  rw [endpoint_value F x _ c (srcKey N cell aux siteID edgeID portID F h _)]
  let zero : Fin (N.width e.val) := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have eq := source_slot N cell aux siteID edgeID portID F h fit e zero
  change suppliedSlot F x c _ 0 = _ at eq
  rw [eq]
  rfl

/-- Destination-relative address plus lane is the true supplied wire index in its own cell. -/
theorem dest_lane (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.dst e.val)
    value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e.val))),j))+i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inr rfl⟩) i).val := by
  intro c
  rw [endpoint_value F x _ c (dstKey N cell aux siteID edgeID portID F h _)]
  let zero : Fin (N.width e.val) := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have eq := dest_slot N cell aux siteID edgeID portID F h fit e zero
  change suppliedSlot F x c _ 0 = _ at eq
  rw [eq]
  rfl

/-- The slot at an external port is its typed bank prefix even when its width is zero. -/
theorem port_base (p : P) :
    let c := cell (N.attach p)
    value (fun j => (frame F).eval x (.inl (.inr (portID p)),j)) =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p,rfl⟩) := by
  intro c
  rw [endpoint_value F x _ c (portKey N cell aux siteID edgeID portID F h _),suppliedSlot,
    port_value N cell aux siteID edgeID portID F h fit,marker_value N cell aux siteID edgeID portID F h fit]
  simp [portBase,externalBase,c]
  unfold CellSlabs.start
  congr 2; exact Subsingleton.elim _ _

/-- The output consumed by the private-description prefix pass is the real complete
size of the supplied bank in the chosen cell. -/
theorem cell_size (c : Fin C) :
    value (fun j => (frame F).eval x (.inr c,j)) = suppliedSize N cell c := by
  rw [size_value F x c,marker_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp

end Packing.SuppliedOffsets

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankShift.lean
section

/-! # Relocation and ties to the owning cell's physical assignment bank

A public site prefix locates the complete auxiliary subbank inside its cell.
All descriptor tests are invariant under that change of origin. Additional
strided equalities tie the occupied auxiliary rows to their physical data.
Together with the zero suffixes these equalities determine every guessed bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Relocate both ports of one occurrence-routing rule. -/
def Route.shift (r : Route) (off : ℕ) : Route :=
  { r with original := r.original.shift off, compact := r.compact.shift off }

/-- Move every absolute bit address in the record by the owning site's prefix. -/
def Record.shift (r : Record) (off : ℕ) : Record :=
  match r with
  | .zero n w p => .zero n w (p.shift off)
  | .equal n w s t => .equal n w (s.shift off) (t.shift off)
  | .box id base n d => .box id (off+base) n d
  | .profile n s w p rs => .profile n (s.shift off) w p (rs.map (fun r => r.shift off))

private theorem word_shift (bank : ℕ → Bool) (off : ℕ) (xs : List ℕ) :
    word bank (xs.map (off+·)) = word (fun t => bank (off+t)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,word,ih]

private theorem label_shift (bank : ℕ → Bool) (off : ℕ) (p : Port) (w i : ℕ) :
    label bank (p.shift off) w i = label (fun t => bank (off+t)) p w i := by
  unfold label
  rw [← word_shift]
  congr 1
  simp [Port.lanes,Function.comp_def]

private theorem earlier_shift (bank : ℕ → Bool) (off : ℕ) (p : Port) (w t i : ℕ) :
    earlier bank (p.shift off) w t i = earlier (fun n => bank (off+n)) p w t i := by
  simp only [earlier,funext (label_shift bank off p w)]

/-- A record at the relocated address reads exactly its original site-local assignment. -/
theorem Record.valid_shift (r : Record) (boxes : List (List Factor)) (bank : ℕ → Bool) (off : ℕ) :
    (r.shift off).Valid boxes bank ↔ r.Valid boxes (fun t => bank (off+t)) := by
  cases r with
  | zero n w p => simp [Record.shift,Record.Valid,zeroValid]
  | equal n w s t => simp [Record.shift,Record.Valid,equalValid]
  | box id base n d => rfl
  | profile n s w p rs =>
    simp only [Record.shift,Record.Valid,profileValid,label_shift,earlier_shift,List.forall_mem_map,
      Route.shift,Port.atBit_shift]

end CellSparse

namespace Packing.BankCircuit

open Crossing.Profile.Cell CellSparse
open scoped Classical

variable {R : Type*} [Fintype R] (L : BankLayout R)

/-- One whole-bundle tie from a canonical physical port to its occupied auxiliary row. -/
noncomputable def tie (off : ℕ) (canonical : R → Port) (r : R) : Record :=
  .equal (L.copies r) (L.lanes r) (canonical r) ((L.port r).shift off)

/-- The endpoint comparisons generated by a strided tie are exactly the physical data
equalities for all occupied bits, including zero-width rows. -/
theorem tie_valid (off : ℕ) (canonical : R → Port) (r : R) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (tie L off canonical r).Valid boxes bank ↔
      ∀ (i : Fin (L.copies r)) (k : Fin (L.lanes r)),
        bank (off + (L.port r).atBit i k) = bank ((canonical r).atBit i k) := by
  constructor
  · intro h i k
    exact ((Port.atBit_shift _ _ _ _).symm ▸ (h i i.isLt k k.isLt).symm)
  · intro h i hi k hk
    simpa only [Port.atBit_shift] using (h ⟨i,hi⟩ ⟨k,hk⟩).symm

/-- The cell's canonical wires, each stored once, determine every auxiliary slot
after applying the sparse ties and relocated suffix pins. -/
theorem tiedBank_unique (off : ℕ) (canonical : R → Port) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (htie : ∀ r, (tie L off canonical r).Valid boxes bank)
    (hpad : ∀ r, ((padding L r).shift off).Valid boxes bank)
    {i : ℕ} (hi : i < Fintype.card R * L.stride) :
    bank (off+i) = paddedBank L (fun r n k => bank ((canonical r).atBit n k)) i := by
  apply padded_unique L _ boxes (fun t => bank (off+t)) _ _ hi
  · exact fun r => (Record.valid_shift _ _ _ _).mp (hpad r)
  · exact fun r => (tie_valid L off canonical r boxes bank).mp (htie r)

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPacketProfiles.lean
section

/-! # Physical origin and terminal packet emitters

The static word tapes cover the relocated profile, padding, and whole-bundle
ties at each fixed site. The terminal's gathered original bundle has an
interval tie for each incoming hook, emitted by the cut-descriptor pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word BankCircuit CellSparse Crossing.Profile.Cell

/-- The site offset, header operands, and bases of canonical physical bundles. -/
abbrev SiteInput (D A : ℕ) := Option (Header D A ⊕ Slice D A)

variable {D A : ℕ} (b : ℕ)

private def header (h : Header D A) : WidthExpr (SiteInput D A) := .field (some (.inl h))

private def count (i : Option (Fin A)) : WidthExpr (SiteInput D A) := header (.inl i)

private def moved (r : Slice D A) (c : SliceColumn) : WidthExpr (SiteInput D A) :=
  .binary .add (.field none) (header (.inr (r,c)))

private def aux (r : Slice D A) : PortCode (SiteInput D A) := ⟨moved r .base,.const (lanes b r),.const 1⟩

private def phys (r : Slice D A) : PortCode (SiteInput D A) :=
  ⟨.field (some (.inr r)),.const (lanes b r),.const 1⟩

private def zero (r : Slice D A) : RecordCode (SiteInput D A) :=
  .zero (.const 1) (header (.inr (r,.padWidth))) ⟨moved r .padBase,.const 0,.const 1⟩

private def ties (i : Option (Fin A)) (r : Slice D A) : RecordCode (SiteInput D A) :=
  .equal (count i) (.const (lanes b r)) (phys b r) (aux b r)

private noncomputable def ordered {R T : Type*} [Fintype R] (f : R → T) : List T :=
  List.ofFn fun i : Fin (Fintype.card R) => f ((Fintype.equivFin R).symm i)

/-- Executable record templates at the origin, including the ties from the canonical spokes. -/
noncomputable def origin (first : Fin D × Bool) : List (RecordCode (SiteInput D A)) :=
  (.profile (count none) (aux b (.inl first)) (.const (Nat.clog 2 A)) (List.ofFn (fun a => count (some a))) [] ::
      ordered (fun u => .equal (count none) (.const (Nat.clog 2 A)) (aux b (.inl u)) (aux b (.inl first)))) ++
    ordered (fun u => zero (.inl u)) ++ ordered (fun u => ties b none (.inl u))

/-- Executable record templates at the terminal. Only the gathered original is filled
by the variable list of incoming cut-hook intervals. -/
noncomputable def terminal : List (RecordCode (SiteInput D A)) :=
  let original := aux b (.inr (.inr (.inl ())))
  let routes := List.ofFn fun a : Fin A =>
    (⟨.const a.val,.const b,original,aux b (.inr (.inr (.inr a)))⟩ : RouteCode (SiteInput D A))
  let head := RecordCode.profile (count none) (aux b (.inr (.inl ()))) (.const (Nat.clog 2 A))
    (List.ofFn (fun a => count (some a))) routes
  (head :: ordered (fun r => zero (.inr r))) ++
    (ties b none (.inr (.inl ())) :: List.ofFn (fun a => ties b (some a) (.inr (.inr (.inr a)))))

variable (x : SiteInput D A → ℕ)

/-- Header values at the assigned physical site. -/
def localHeader (h : Header D A) := x (some (.inl h))

/-- Canonical cell-bank port for one physical selector or feeder cable. -/
def physicalPort (r : Slice D A) : Port := ⟨x (some (.inr r)),lanes b r,1⟩

/-- A whole-cable tie produced by the site emitter. -/
def bind (i : Option (Fin A)) (r : Slice D A) : Record :=
  .equal (localHeader x (.inl i)) (lanes b r) (physicalPort b x r) ((readPort b (localHeader x) r).shift (x none))

private theorem aux_read (r : Slice D A) :
    (aux b r).read x = (readPort b (localHeader x) r).shift (x none) := rfl

/-- Exact flattened origin record sequence, with all cell-local address shifts already applied. -/
theorem origin_read (first : Fin D × Bool) :
    (origin (A := A) b first).map (RecordCode.read x) =
      (originList b (localHeader x) first).map (fun r => r.shift (x none)) ++
        allRows (fun u => bind b x none (.inl u)) := by
  simp only [origin,originList,originRecords,allRows,ordered,List.map_append,List.map_cons,
    List.map_ofFn,Function.comp_def,RecordCode.read,aux_read,
    count,header,WidthExpr.eval,List.map_nil,Record.shift,localHeader]
  rfl

/-- Exact flattened terminal record sequence, including the canonical selector and feeder ties. -/
theorem terminal_read :
    (terminal (D := D) (A := A) b).map (RecordCode.read x) =
      (terminalList b (localHeader x)).map (fun r => r.shift (x none)) ++
        (bind b x none (.inr (.inl ())) :: List.ofFn fun a => bind b x (some a) (.inr (.inr (.inr a)))) := by
  simp only [terminal,terminalList,terminalRecord,Crossing.Profile.Cell.routes,allRows,ordered,
    List.map_append,List.map_cons,List.map_ofFn,Function.comp_def,RecordCode.read,aux_read,
    count,header,WidthExpr.eval,Record.shift,localHeader,RouteCode.read,Route.shift]
  rfl

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankProfileWidths.lean
section

/-! # Width admissibility of the physical crossing profile templates

Origin and terminal sites encode an alphabet of size `A` using its ceiling
binary logarithm and supply exactly one histogram field for each alphabet
element. Relocating these ports and adding wiring ties preserves that fact.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Moving physical wire ports leaves the selector width and histogram lengths unchanged. -/
@[simp] theorem Record.profileWidthOK_shift (r : Record) (off : ℕ) :
    (r.shift off).ProfileWidthOK ↔ r.ProfileWidthOK := by cases r <;> rfl

end CellSparse

namespace Crossing.Profile.Cell

open CellSparse

variable {A : ℕ}

/-- A terminal uses the actual histogram alphabet as its selector bound. -/
theorem terminalRecord_widthOK (j b : ℕ) (p : Fin A → ℕ) (s orig : Port) (compact : Fin A → Port) :
    (terminalRecord j b p s orig compact).ProfileWidthOK := by
  simp only [terminalRecord,Record.ProfileWidthOK,List.length_ofFn]
  exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- The reference profile and all selector equality records at an origin have admissible widths. -/
theorem originRecords_widthOK {P : Type} [Fintype P] (j : ℕ) (p : Fin A → ℕ) (first : P) (spokes : P → Port) :
    ∀ r ∈ originRecords j p first spokes, r.ProfileWidthOK := by
  simp only [originRecords,List.forall_mem_cons,List.forall_mem_ofFn_iff,Record.ProfileWidthOK,List.length_ofFn]
  exact ⟨Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le,fun _ => trivial⟩

end Crossing.Profile.Cell

namespace Packing.BankCircuit

open CellSparse Crossing.Profile.Cell

/-- Padding rows in an origin's physical header do not introduce a new profile. -/
theorem originList_widthOK {D A : ℕ} (b : ℕ) (w : Header D A → ℕ) (first : Fin D × Bool) :
    ∀ r ∈ originList b w first, r.ProfileWidthOK := by
  rw [originList,List.forall_mem_append]
  refine ⟨originRecords_widthOK _ _ _ _,?_⟩
  simp [allRows,readPadding,Record.ProfileWidthOK]

/-- The physical terminal header adds zero pins to its admissible profile record. -/
theorem terminalList_widthOK {D A : ℕ} (b : ℕ) (w : Header D A → ℕ) :
    ∀ r ∈ terminalList b w, r.ProfileWidthOK := by
  rw [terminalList,List.forall_mem_cons]
  refine ⟨terminalRecord_widthOK ..,?_⟩
  simp [allRows,readPadding,Record.ProfileWidthOK]

end Packing.BankCircuit

namespace Packing.BankPacket

open CellSparse BankCircuit

/-- The origin packet decoded from the native site operand fields meets the compiler width condition. -/
theorem origin_read_widthOK {D A : ℕ} (b : ℕ) (x : SiteInput D A → ℕ) (first : Fin D × Bool) :
    ∀ r ∈ (origin (A := A) b first).map (RecordCode.read x), r.ProfileWidthOK := by
  rw [origin_read,List.forall_mem_append,List.forall_mem_map]
  refine ⟨fun r hr => (r.profileWidthOK_shift _).mpr (originList_widthOK b _ first r hr),?_⟩
  simp [allRows,bind,Record.ProfileWidthOK]

/-- A decoded terminal packet meets the same condition after all address shifts and feeder ties. -/
theorem terminal_read_widthOK {D A : ℕ} (b : ℕ) (x : SiteInput D A → ℕ) :
    ∀ r ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x), r.ProfileWidthOK := by
  rw [terminal_read,List.forall_mem_append,List.forall_mem_map]
  refine ⟨fun r hr => (r.profileWidthOK_shift _).mpr (terminalList_widthOK b _ r hr),?_⟩
  simp [bind,Record.ProfileWidthOK]

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end
