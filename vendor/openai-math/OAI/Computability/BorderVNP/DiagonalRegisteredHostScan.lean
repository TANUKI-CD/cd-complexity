-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBottomRetainedBudget
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
import OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteInvalid
import OAI.Computability.BorderVNP.DiagonalTallyControlWordRoom
import OAI.Computability.BorderVNP.PackedBottomGridBank
import OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnique
import Mathlib.Data.List.Forall2
import OAI.Computability.BorderVNP.PackedGridSelectedNames
import OAI.Computability.BorderVNP.PackedCompiledEpochBoxRoster
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.PackedFrozenTapePreTransport
import OAI.Computability.BorderVNP.DiagonalFrozenReportSiteRoom
import OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation
import OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader
import Mathlib.Data.List.NodupEquivFin
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation

-- OAI/Computability/BorderVNP/PackedBottomFixedUseTape.lean
section

/-! # The unique passing compact-use suffix of a single fixed physical cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports
open private slice_append from OAI.Computability.BorderVNP.PackedGridPaddingBudget

private theorem copy_slot_lt (b : Bundle) {pre : List Bool} (hp : b.CorePass pre)
    (i : Fin b.header.copies) {r : ℕ} (hr : r < b.header.cap) :
    b.header.boxBase+i.val*b.header.stride+b.header.orig+r < pre.length := by
  have hi := Nat.mul_le_mul_right b.header.stride (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hi
  have hs := hp.stride
  have hb := hp.extent
  unfold bottomStride at hs
  omega

private theorem pair_index (start : ℕ) {r c : ℕ} (j : Fin r) (i : Fin c) :
    start+(finProdFinEquiv (j,i)).val = start+j.val*c+i.val := by
  change start+(i.val+c*j.val) = _
  rw [Nat.mul_comm c j.val]
  omega

/-- A checked original box and its true zero padding make the supplemental
row list equivalent to the one compact block of original unary choices. -/
theorem Bundle.reportRows_iff_useChoice (b : Bundle) (pre : List Bool) (hp : b.CorePass pre)
    (bank : ℕ → Bool) (front : ∀ k < pre.length, bank k = lookup pre k)
    (boxes : List (List Factor)) (cursor : ℕ) :
    (∀ row ∈ reportRows b.header.boxBase b.header.orig b.header.cap b.header.copies cursor b.factors,
        row.Valid boxes bank) ↔
      reportSlice bank cursor b.useBits = List.ofFn (b.useChoice pre) := by
  have rows := reportRows_valid bank boxes b.header.boxBase b.header.orig b.header.cap b.header.copies cursor b.factors hp.capacity
  have selected (j : Fin (count b.factors)) (i : Fin b.header.copies) :
      bank (b.header.boxBase+i.val*b.header.stride+b.header.orig+j.val) = b.useChoice pre (finProdFinEquiv (j,i)) := by
    rw [front _ (copy_slot_lt b hp i (j.isLt.trans_le hp.capacity)),b.useChoice_pair]
    exact ((stage_pass (lookup pre) _ i.val b.header.orig b.factors).mp (hp.staged i)).2 j
  constructor
  · intro pass
    apply congrArg List.ofFn
    funext k
    obtain ⟨⟨j,i⟩,rfl⟩ := (finProdFinEquiv (m := count b.factors) (n := b.header.copies)).surjective k
    have h := rows.mp pass i.val i.isLt j.val (j.isLt.trans_le hp.capacity)
    rw [stageValue,ite_eq_left j.isLt,← hp.stride] at h
    exact (congrArg bank (pair_index cursor j i)).trans (h.symm.trans (selected j i))
  · intro same
    have reads := List.ofFn_injective same
    apply rows.mpr
    intro i hi t ht
    rw [← hp.stride]
    by_cases used : t < count b.factors
    · rw [stageValue,ite_eq_left used]
      let r : Fin (count b.factors) := ⟨t,used⟩
      let j : Fin b.header.copies := ⟨i,hi⟩
      have hr := congrFun reads (finProdFinEquiv (r,j))
      change bank (cursor+(finProdFinEquiv (r,j)).val) = _ at hr
      rw [pair_index] at hr
      exact (selected r j).trans hr.symm
    · rw [stageValue,ite_eq_right used,front _ (copy_slot_lt b hp ⟨i,hi⟩ ht)]
      have hz := hp.zero ⟨i,hi⟩ (t-count b.factors) (by omega)
      convert hz using 2
      omega

/-- The true stable list of owned bundles has one passing compact use slice.
The preceding count payload may be arbitrary when applying this equivalence. -/
theorem supplements_iff_useSlice (pre : List Bool) (bs : List Bundle)
    (core : ∀ b ∈ bs, b.CorePass pre) (bank : ℕ → Bool) (front : ∀ k < pre.length, bank k = lookup pre k)
    (boxes : List (List Factor)) (cursor : ℕ) :
    (∀ row ∈ supplements cursor bs, row.Valid boxes bank) ↔
      reportSlice bank cursor (bs.map Bundle.useBits).sum = useTape pre bs := by
  induction bs generalizing cursor with
  | nil => simp [supplements,useTape,reportSlice]
  | cons b bs ih =>
    rw [supplements,List.forall_mem_append,b.reportRows_iff_useChoice pre (core b List.mem_cons_self) bank front boxes cursor,
      ih (fun x hx => core x (.tail _ hx)) (cursor+b.useBits)]
    simp only [List.map_cons,List.sum_cons,← slice_append,useTape,List.flatMap_cons]
    exact ⟨fun h => congrArg₂ List.append h.1 h.2,fun h => List.append_inj h (by simp [reportSlice])⟩

private theorem slice_suffix (front suffix : List Bool) :
    reportSlice (lookup (front++suffix)) front.length suffix.length = suffix := by
  apply List.ext_getElem
  · simp [reportSlice]
  · intro i _ hi
    simp only [reportSlice,List.getElem_ofFn,lookup,List.head?_drop,
      List.getElem?_append_right (Nat.le_add_right front.length i),Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hi,Option.getD_some]

/-- For a fixed original physical assignment and a tail of the declared width,
supplemental validation is equivalent to equality with its canonical use list.
Count digits occupy the preceding block. -/
theorem supplements_iff_useTape (pre counts uses : List Bool) (bs : List Bundle) (boxes : List (List Factor))
    (core : ∀ b ∈ bs, b.CorePass pre) (width : uses.length = (bs.map Bundle.useBits).sum) :
    (∀ row ∈ supplements (pre.length+counts.length) bs, row.Valid boxes (lookup (pre++counts++uses))) ↔
      uses = useTape pre bs := by
  let bank := lookup (pre++counts++uses)
  have agree (k : ℕ) (hk : k < pre.length) : bank k = lookup pre k := by
    simp only [bank,List.append_assoc,lookup,List.head?_drop,List.getElem?_append_left hk]
  have h := supplements_iff_useSlice pre bs core bank agree boxes (pre.length+counts.length)
  rw [←width,←List.length_append] at h
  rw [show reportSlice bank (pre++counts).length uses.length = uses from slice_suffix _ _] at h
  simpa only [List.length_append,bank] using h

/-- Exactly one fixed-length local use guess passes every physical supplemental
equality and zero check. Its bits are read from the original selected wires. -/
theorem existsUnique_useTape (pre counts : List Bool) (bs : List Bundle) (boxes : List (List Factor))
    (core : ∀ b ∈ bs, b.CorePass pre) :
    ∃! uses : List Bool, uses.length=(bs.map Bundle.useBits).sum ∧
      ∀ row ∈ supplements (pre.length+counts.length) bs, row.Valid boxes (lookup (pre++counts++uses)) := by
  refine ⟨useTape pre bs,⟨useTape_length ..,(supplements_iff_useTape _ _ _ _ _ core (useTape_length ..)).mpr rfl⟩,?_⟩
  intro uses h
  exact (supplements_iff_useTape pre counts uses bs boxes core h.1).mp h.2

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomFixedReportCell.lean
section

/-! # The native report cell's count block and canonical physical use suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse DiagonalTallyCellReports

/-- Reading the actual native bundles in stable site order gives the use tape
of their original selected wires, with the full private bodies in place. -/
theorem nativeBundles_useTape {J : Type*} (pre : List Bool) (sites : List J)
    (source : J → Bundle) (body : J → List Factor) :
    ((sites.map fun j => physicalBundle (source j).header (body j) (source j).factors (lookup pre)).flatMap
      (fun b => List.ofFn b.uses)) = useTape pre (sites.map source) := by
  induction sites with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,List.flatMap_cons,useTape] at ih ⊢
    exact congrArg₂ List.append ((source j).useChoice_native pre (body j)).symm ih

private theorem count_length {l : ReportLayout} (c : ReportCell l) :
    (List.ofFn fun g => List.ofFn (c.counts g)).flatten.length=l.gadgets*l.countWidth := by
  simp [List.length_flatten,List.map_ofFn,List.ofFn_const,Function.comp_def]

private theorem use_length (bs : List ReportBundle) :
    (bs.flatMap fun b => List.ofFn b.uses).length = (bs.map ReportBundle.useCount).sum := by
  simp only [List.length_flatMap,List.length_ofFn]
  rfl

/-- A candidate native report cell passes the physical supplemental rows
precisely when its guessed use suffix is the canonical list of the fixed
original assignment. Its checked count digits come before that suffix. -/
theorem reportCell_supplements_iff {l : ReportLayout} (c : ReportCell l)
    (pre : List Bool) (bs : List Bundle) (boxes : List (List Factor))
    (core : ∀ b ∈ bs, b.CorePass pre) (shape : (c.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum) :
    (∀ row ∈ supplements (pre.length+l.gadgets*l.countWidth) bs, row.Valid boxes (lookup (pre++c.bits))) ↔
      c.bundles.flatMap (fun b => List.ofFn b.uses) = useTape pre bs := by
  have h := supplements_iff_useTape pre (List.ofFn fun g => List.ofFn (c.counts g)).flatten
    (c.bundles.flatMap fun b => List.ofFn b.uses) bs boxes core ((use_length _).trans shape)
  simpa only [count_length,ReportCell.bits,List.append_assoc] using h

/-- The checked native cell reads every little-endian count digit and every
physically forced use at its own absolute RAM address. The formal checker
indexes the same bits relative to the cell's original physical prefix. -/
theorem reportCell_read_fixed {l : ReportLayout} (c : ReportCell l) (pre : List Bool) (bs : List Bundle)
    (boxes : List (List Factor)) (core : ∀ b ∈ bs, b.CorePass pre)
    (shape : (c.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum)
    (m : ℕ → ℕ) (words : literalBitsAt m (c.external+c.supplied) c.bits)
    (pass : ∀ row ∈ supplements (pre.length+l.gadgets*l.countWidth) bs, row.Valid boxes (lookup (pre++c.bits))) :
    (∀ g j, m (c.external+c.supplied+g.val*l.countWidth+j.val)=(c.counts g j).toNat) ∧
      literalBitsAt m (c.external+c.supplied+l.gadgets*l.countWidth) (useTape pre bs) := by
  refine ⟨(c.readBits m words).1,?_⟩
  rw [← (reportCell_supplements_iff c pre bs boxes core shape).mp pass]
  rw [literalBitsAt,ReportCell.bits,List.map_append] at words
  simpa only [literalBitsAt,List.length_map,count_length] using words.right

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalCellFixedUse.lean
section

/-! # Unique compact use payload of an actual merged physical cell

The owner list can be in any prescribed stable order. Each listed original
has its actual birth and retention proof, and therefore resolves to a checked
box in the pre-supplement directory. The resulting unique payload reads the
same original unary bits in the order consumed by the native reporter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing CellSparse CellAddresses BottomReports
open private mem_padded from OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteInvalid
open scoped Classical

variable {D n m p : ℕ} {P J : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin n) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin p)
    (owner : Fin n → ℕ) (aligned : ∀ v, owner (siteID v) = cell v) (state : N.Site → Site)
    (c : ℕ) (reports : List (List ℕ)) (pre : List Bool) (sources : List J) (host : J → N.Site)
    (bundle : J → BottomReports.Bundle) (birth : J → Site)
    (belongs : ∀ j ∈ sources, cell (host j) = c)
    (original : ∀ j ∈ sources, (bundle j).Birth (birth j))
    (retained : ∀ j ∈ sources, Nonempty ((birth j).Retention (state (host j))))
    (start : ∀ j ∈ sources, (bundle j).header.boxBase =
      siteBase N cell (cell (host j)) siteID (fun v => (state v).size) ⟨host j,rfl⟩)
    (room : guessedSize N cell c + siteSize N cell c (fun v => (state v).size) ≤ pre.length)
    {os : List (Bool × Option ℕ)} (pass : (directory owner N cell siteID edgeID portID state c reports).guardedObservations
      (lookup pre) = some os)

include aligned belongs original retained start room pass in
/-- Each real source bundle inherits the passed original stages and private
zero padding from its own stable relocated box in the final directory. -/
theorem retained_use_cores : ∀ b ∈ sources.map bundle, b.CorePass pre := by
  intro b hb
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  obtain ⟨ret⟩ := retained j hj
  have hc := belongs j hj
  exact (bundle j).corePass_of_retained N cell siteID edgeID portID owner state (host j) reports
    (birth j) (original j hj) ret ((mem_padded N cell (cell (host j)) siteID owner aligned (host j)).mpr rfl)
    (start j hj) pre (by simpa only [hc] using room) (by simpa only [hc] using pass)

include aligned belongs original retained start room pass in
/-- On the genuine checked prefix, the real supplemental rows select exactly
one use list for any fixed preceding count digits. -/
theorem retained_supplements_iff (counts uses : List Bool)
    (width : uses.length = ((sources.map bundle).map BottomReports.Bundle.useBits).sum) :
    (∀ row ∈ supplements (pre.length+counts.length) (sources.map bundle), row.Valid
      (directory owner N cell siteID edgeID portID state c reports).boxes (lookup (pre++counts++uses))) ↔
      uses=useTape pre (sources.map bundle) :=
  supplements_iff_useTape pre counts uses _ _ (retained_use_cores N cell siteID edgeID portID owner aligned
    state c reports pre sources host bundle birth belongs original retained start room pass) width

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCheckedCellReport.lean
section

/-! # Exact positive signed weight on the unique checked cell report bit string -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports VPVNP.TapeWord
open scoped Classical
open private append_blocks from OAI.Computability.BorderVNP.PackedBottomGridBank
open private bank_words from OAI.Computability.BorderVNP.PackedGridPaddingBudget
open private count_bits from OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources

/-- Count words as delivered by the physical count-first report bank. -/
def countPart {g d : ℕ} (v : Fin g → Fin d → Bool) : List Bool := (List.ofFn fun i => List.ofFn (v i)).flatten

@[simp] theorem countPart_length {g d : ℕ} (v : Fin g → Fin d → Bool) : (countPart v).length = g*d := by
  simp [countPart,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const]

private theorem countPart_injective {g d : ℕ} : Function.Injective (@countPart g d) := by
  intro a b eqn
  let m := fun i => (lookup (countPart a) i).toNat
  have ha : literalBitsAt m 0 (countPart a) := by simpa [m] using bank_words [] (countPart a)
  have hb : literalBitsAt m 0 (countPart b) := eqn ▸ ha
  funext i j
  have e := (count_bits m 0 a ha i j).symm.trans (count_bits m 0 b hb i j)
  cases ha : a i j <;> cases hb : b i j <;> simp_all

/-- Actual checked report chosen by a fixed core: exact row counts followed
by the copied original weighted-source choices. -/
noncomputable def canonicalTail (obs : List (Bool × Option ℕ)) (g d : ℕ) (pre : List Bool) (bs : List Bundle) : List Bool :=
  countPart (observationCounts obs g d) ++ useTape pre bs

private theorem append_checked {D : Directory} (extra : List Record) (wire : ∀ r ∈ extra, Wiring r)
    (bank : ℕ → Bool) (os : List (Bool × Option ℕ)) :
    (appendRows D extra).guardedObservations bank = some os ↔
      D.guardedObservations bank = some os ∧ ∀ r ∈ extra, r.Valid D.boxes bank := by
  have eq : (appendRows D extra).occurrences=D.occurrences := by
    rw [← Directory.blocks_visits,← Directory.blocks_visits,append_blocks _ _ wire]
  simp only [Directory.guarded_some,appendRows,List.forall_mem_append]
  change ((_ ∧ _) ∧ (appendRows D extra).observations bank=some os) ↔ ((_ ∧ _) ∧ _)
  have ho : (appendRows D extra).observations bank=D.observations bank := by unfold Directory.observations; rw [eq]
  rw [ho]
  tauto

/-- Conditional on a fixed passing core, the actual typed packet has integer
weight one on its unique report spelling and zero on every other spelling. -/
theorem checked_report_weight {l : ReportLayout} (c : ReportCell l) (D : Directory) (pre : List Bool)
    (bs : List Bundle) (obs : List (Bool × Option ℕ)) (unsigned : D.SignFree)
    (layout : D.reportedCounts = countFields pre.length l.gadgets l.countWidth)
    (seen : D.guardedObservations (lookup (pre++c.bits)) = some obs)
    (core : ∀ b ∈ bs, b.CorePass pre)
    (width : (c.bundles.map ReportBundle.useCount).sum = (bs.map Bundle.useBits).sum)
    (range : ∀ i ∈ obs.filterMap Prod.snd, i < l.gadgets)
    (fit : ∀ i : Fin l.gadgets, (obs.filterMap Prod.snd).count i.val < 2^l.countWidth) :
    let extra := supplements (pre.length+l.gadgets*l.countWidth) bs
    (appendRows D extra).weight (lookup (pre++c.bits)) =
      if c.bits=canonicalTail obs l.gadgets l.countWidth pre bs then 1 else 0 := by
  let extra := supplements (pre.length+l.gadgets*l.countWidth) bs
  let bank := lookup (pre++c.bits)
  let uses := c.bundles.flatMap fun b => List.ofFn b.uses
  have unsigned' : (appendRows D extra).SignFree := unsigned
  have huse : uses.length=(bs.map Bundle.useBits).sum := by
    simp only [uses,List.length_flatMap,List.length_ofFn]
    exact width
  have useIff : (∀ r ∈ extra, r.Valid D.boxes bank) ↔ uses=useTape pre bs := by
    have result := supplements_iff_useTape pre (countPart c.counts) uses bs D.boxes core huse
    rw [countPart_length] at result
    simpa only [List.append_assoc,ReportCell.bits,bank,extra,countPart,uses] using result
  have check : (∃ os, (appendRows D extra).guardedObservations bank = some os ∧
      countsValid bank (appendRows D extra).reportedCounts os) ↔ c.bits=canonicalTail obs l.gadgets l.countWidth pre bs := by
    constructor
    · rintro ⟨os,pass,counts⟩
      obtain ⟨orig,extraPass⟩ := (append_checked extra (supplements_wiring _ _) bank os).mp pass
      have eq := Option.some.inj (seen.symm.trans orig)
      subst os
      change countsValid bank D.reportedCounts obs at counts
      rw [layout] at counts
      have digit := (c.checkedCounts pre obs range fit).mp counts
      exact congrArg₂ List.append (congrArg countPart digit) (useIff.mp extraPass)
    · intro spell
      have parts := List.append_inj (show countPart c.counts ++ uses =
        countPart (observationCounts obs l.gadgets l.countWidth) ++ useTape pre bs from spell)
        (by rw [countPart_length,countPart_length])
      refine ⟨obs,(append_checked extra (supplements_wiring _ _) bank obs).mpr ⟨seen,useIff.mpr parts.2⟩,?_⟩
      change countsValid bank D.reportedCounts obs
      rw [layout]
      exact (c.checkedCounts pre obs range fit).mpr (countPart_injective parts.1)
  change (appendRows D extra).weight bank = if c.bits=canonicalTail obs l.gadgets l.countWidth pre bs then 1 else 0
  rw [unsigned'.weight_guarded]
  exact if_congr check rfl rfl

/-- On a failing original core every count and use spelling is rejected by
the same positive native checker. -/
theorem checked_report_absent {l : ReportLayout} (c : ReportCell l) (D : Directory) (pre : List Bool)
    (bs : List Bundle) (unsigned : D.SignFree)
    (none_ : D.guardedObservations (lookup (pre++c.bits)) = none) :
    let extra := supplements (pre.length+l.gadgets*l.countWidth) bs
    (appendRows D extra).weight (lookup (pre++c.bits)) = 0 := by
  let extra := supplements (pre.length+l.gadgets*l.countWidth) bs
  let bank := lookup (pre++c.bits)
  have h : (appendRows D extra).SignFree := unsigned
  change (appendRows D extra).weight bank = 0
  rw [h.weight_guarded]
  apply ite_eq_right
  rintro ⟨os,pass,_⟩
  have orig := ((append_checked extra (supplements_wiring _ _) bank os).mp pass).1
  have absurd : none = some os := none_.symm.trans orig
  cases absurd

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCheckedCellNative.lean
section

/-! # Unique real report and auxiliary return tape for one fixed passing cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports FiniteDiagonal.CellTrace
open scoped Classical

variable {l : ReportLayout}

/-- Feeding a finite native choice vector to the true decoder reconstructs
exactly that vector in the cell's count-and-use report section. -/
theorem ReportCell.finiteTape_bits (c : ReportCell l) (x : Fin c.tailWidth → Bool) :
    (c.withTape (lookup (List.ofFn x)) 0).bits = List.ofFn x := by
  rw [ReportCell.withTape_bits,reportSlice]
  apply congrArg List.ofFn
  funext i
  simpa only [List.append_nil,Nat.zero_add] using CellSparse.lookup_prefix x [] i

private theorem exists_spelling {xs : List Bool} {n : ℕ} (h : xs.length=n) :
    ∃ x : Fin n → Bool, List.ofFn x=xs := by
  subst n
  exact ⟨xs.get,by simp⟩

/-- The original report vector and the genuine residual bytecode choices
are both forced. Every surviving native choice has positive sign. This
statement classifies every candidate tape, including all malformed reports. -/
theorem fixed_native_cell {w order privateWires : ℕ} (c : ReportCell l) (D : Directory)
    (g : Fin privateWires → Bool) (boundary : List Bool) (bs : List Bundle)
    (obs : List (Bool × Option ℕ)) (unsigned : D.SignFree)
    (layout : D.reportedCounts=countFields (privateWires+boundary.length) l.gadgets l.countWidth)
    (seen : ∀ t, D.guardedObservations (lookup (List.ofFn g ++ boundary ++ t))=some obs)
    (core : ∀ b ∈ bs, b.CorePass (List.ofFn g ++ boundary))
    (width : (c.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum)
    (range : ∀ i ∈ obs.filterMap Prod.snd, i < l.gadgets)
    (fit : ∀ i : Fin l.gadgets, (obs.filterMap Prod.snd).count i.val < 2^l.countWidth)
    (positiveWord : 0<w) (profile : D.ProfileWidths)
    (clock : ∀ x : Fin c.tailWidth → Bool,
      Copied.FitsClock (appendRows D (supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs))
        w order privateWires (boundary++List.ofFn x)) :
    let pre := List.ofFn g ++ boundary
    let result := appendRows D (supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs)
    ∃ u : List Bool, ∀ (x : Fin c.tailWidth → Bool) (tail : List Bool) (sg : Bool),
      Copied.Accepted result w order g (boundary++List.ofFn x) tail sg ↔
        List.ofFn x=canonicalTail obs l.gadgets l.countWidth pre bs ∧ tail=u ∧ sg=false := by
  let pre := List.ofFn g ++ boundary
  let start := privateWires+boundary.length+l.gadgets*l.countWidth
  let extra := supplements start bs
  let result := appendRows D extra
  let correct := canonicalTail obs l.gadgets l.countWidth pre bs
  let tails := fun x : Fin c.tailWidth → Bool => Compact.assignmentTails result [] (List.ofFn g) (boundary++List.ofFn x)
  have plen : pre.length=privateWires+boundary.length := by simp [pre]
  have clen : correct.length=c.tailWidth := by
    simp only [correct,canonicalTail,List.length_append,countPart_length,useTape_length,ReportCell.tailWidth,width]
  have actualUnsigned : result.SignFree := unsigned
  have fits := append_profile profile extra (supplements_wiring start bs)
  have accept (x : Fin c.tailWidth → Bool) (t : List Bool) (sg : Bool) :
      Copied.Accepted result w order g (boundary++List.ofFn x) t sg ↔ (t,sg) ∈ tails x :=
    Compact.typed_native_assignment result _ _ positiveWord fits (clock x) g t sg
  have weight (x : Fin c.tailWidth → Bool) : ((tails x).card : ℤ) = if List.ofFn x=correct then 1 else 0 := by
    let row := c.withTape (lookup (List.ofFn x)) 0
    have bits : row.bits=List.ofFn x := c.finiteTape_bits x
    have widths : (row.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum := by
      simpa only [row,ReportCell.withTape,tapeBundles_useCount] using width
    have obs0 : D.guardedObservations (lookup (pre++row.bits)) = some obs := seen row.bits
    have h := checked_report_weight row D pre bs obs unsigned (plen ▸ layout) obs0 core widths range fit
    dsimp only at h
    rw [plen,bits] at h
    rw [unsigned_card result actualUnsigned]
    simpa only [pre,List.append_assoc,correct,result,extra,start] using h
  obtain ⟨x₀,hx₀⟩ := exists_spelling clen
  have size : (tails x₀).card=1 := by
    have he := weight x₀
    rw [ite_eq_left_iff.mpr (by intro no; exact False.elim (no hx₀))] at he
    exact_mod_cast he
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp size
  have huMem : u ∈ tails x₀ := by simp [hu]
  have plus : u.2=false := unsigned_positive result actualUnsigned [] (List.ofFn g) (boundary++List.ofFn x₀) u.1 u.2 huMem
  refine ⟨u.1,fun x t sg => ?_⟩
  change Copied.Accepted result w order g (boundary++List.ofFn x) t sg ↔ List.ofFn x=correct ∧ t=u.1 ∧ sg=false
  rw [accept]
  by_cases hx : List.ofFn x=correct
  · have ex : x=x₀ := List.ofFn_injective (hx.trans hx₀.symm)
    subst x
    rw [hu,Finset.mem_singleton]
    simp only [hx₀,true_and]
    constructor
    · rintro rfl
      exact ⟨rfl,plus⟩
    · rintro ⟨rfl,hsg⟩
      exact Prod.ext rfl (hsg.trans plus.symm)
  · have eq := weight x
    simp only [hx,ite_false] at eq
    have empty : tails x=∅ := Finset.card_eq_zero.mp (show (tails x).card=0 by exact_mod_cast eq)
    simp [empty,hx]

/-- A failing fixed core has no accepted native report or residual choice tape.
This excludes every positive and negative return without a cancellation argument. -/
theorem fixed_native_absent {w order privateWires : ℕ} (c : ReportCell l) (D : Directory)
    (g : Fin privateWires → Bool) (boundary : List Bool) (bs : List Bundle) (unsigned : D.SignFree)
    (absent : ∀ t, D.guardedObservations (lookup (List.ofFn g++boundary++t))=none)
    (positiveWord : 0<w) (profile : D.ProfileWidths)
    (clock : ∀ x : Fin c.tailWidth → Bool,
      Copied.FitsClock (appendRows D (supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs))
        w order privateWires (boundary++List.ofFn x)) :
    let result := appendRows D (supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs)
    ∀ (x : Fin c.tailWidth → Bool) (t : List Bool) (sg : Bool),
      ¬ Copied.Accepted result w order g (boundary++List.ofFn x) t sg := by
  let pre := List.ofFn g++boundary
  let extra := supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs
  let result := appendRows D extra
  dsimp only
  intro x t sg accepted
  let row := c.withTape (lookup (List.ofFn x)) 0
  have bits : row.bits=List.ofFn x := c.finiteTape_bits x
  have plen : pre.length=privateWires+boundary.length := by simp [pre]
  have weight := checked_report_absent row D pre bs unsigned (absent row.bits)
  dsimp only at weight
  rw [plen,bits,List.append_assoc] at weight
  have sign : result.SignFree := unsigned
  let T := Compact.assignmentTails result [] (List.ofFn g) (boundary++List.ofFn x)
  have size : (T.card : ℤ)=0 := (unsigned_card result sign [] (List.ofFn g) (boundary++List.ofFn x)).trans weight
  have empty := Finset.card_eq_zero.mp (show T.card=0 by exact_mod_cast size)
  have mem : (t,sg) ∈ T := (Compact.typed_native_assignment result _ _ positiveWord
    (append_profile profile extra (supplements_wiring _ _)) (clock x) g t sg).mp accepted
  rw [empty] at mem
  exact Finset.notMem_empty _ mem

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReportBatchFiber.lean
section

/-! # The ordered batch of checked reports and genuine private auxiliary tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports FiniteDiagonal.CellTrace
open scoped Classical

/-- Data fixed before an owned cell guesses its counts and source uses. -/
structure AssignedCell (l : ReportLayout) where
  /-- The per-cell report whose tape is filled with the guessed bits. -/
  report : ReportCell l
  /-- The directory before the bundle-use records are appended. -/
  initial : Directory
  /-- Number of private Boolean wires assigned by this cell. -/
  privateWires : ℕ
  /-- The values on those private wires. -/
  assignment : Fin privateWires → Bool
  /-- Boundary bits following the private assignment. -/
  boundary : List Bool
  /-- The ordered bundles whose uses are recorded in the report. -/
  bundles : List Bundle
  /-- Observed guard outcomes and their optional indices, in order. -/
  observations : List (Bool × Option ℕ)

variable {l : ReportLayout}

/-- Concatenate the private assignment and the boundary bits. -/
def AssignedCell.pre (s : AssignedCell l) := List.ofFn s.assignment ++ s.boundary

/-- Append bundle-use records after the private, boundary and count fields. -/
def AssignedCell.augmented (s : AssignedCell l) := appendRows s.initial
  (supplements (s.privateWires+s.boundary.length+l.gadgets*l.countWidth) s.bundles)

/-- The canonical report tail determined by the observations and bundle uses. -/
noncomputable def AssignedCell.spelling (s : AssignedCell l) :=
  canonicalTail s.observations l.gadgets l.countWidth s.pre s.bundles

/-- Local data of a genuine passing assignment, stated entirely in terms
of the stored source, true count range, and the actual typed clock. -/
structure AssignedCell.Passing (s : AssignedCell l) (w order : ℕ) : Prop where
  positiveWord : 0 < w
  unsigned : s.initial.SignFree
  layout : s.initial.reportedCounts=countFields (s.privateWires+s.boundary.length) l.gadgets l.countWidth
  seen : ∀ t, s.initial.guardedObservations (lookup (s.pre++t))=some s.observations
  core : ∀ b ∈ s.bundles, b.CorePass s.pre
  uses : (s.report.bundles.map ReportBundle.useCount).sum=(s.bundles.map Bundle.useBits).sum
  range : ∀ i ∈ s.observations.filterMap Prod.snd, i < l.gadgets
  fit : ∀ i : Fin l.gadgets, (s.observations.filterMap Prod.snd).count i.val < 2^l.countWidth
  widths : s.initial.ProfileWidths
  clock : ∀ x : Fin s.report.tailWidth → Bool,
    Copied.FitsClock s.augmented w order s.privateWires (s.boundary++List.ofFn x)

theorem AssignedCell.spelling_length {s : AssignedCell l} {w order : ℕ} (h : s.Passing w order) :
    s.spelling.length=s.report.tailWidth := by
  simp only [spelling,canonicalTail,List.length_append,countPart_length,useTape_length,ReportCell.tailWidth,h.uses]

/-- The copied evaluator accepts this report on the augmented directory with the specified return. -/
def AssignedCell.Returns (s : AssignedCell l) (w order : ℕ) (r : ReportCell l) (ret : List Bool × Bool) : Prop :=
  Copied.Accepted s.augmented w order s.assignment (s.boundary++r.bits) ret.1 ret.2

/-- Classification at the arbitrary physical cursor of this cell in its
team's raw report choice stream. -/
theorem AssignedCell.native (s : AssignedCell l) (w order : ℕ) (h : s.Passing w order) :
    ∃ u : List Bool, ∀ (a : ℕ → Bool) (p : ℕ) (ret : List Bool × Bool),
      s.Returns w order (s.report.withTape a p) ret ↔
      (s.report.withTape a p).bits=s.spelling ∧ ret=(u,false) := by
  obtain ⟨u,hu⟩ := fixed_native_cell s.report s.initial s.assignment s.boundary s.bundles s.observations
    h.unsigned h.layout h.seen h.core h.uses h.range h.fit h.positiveWord h.widths h.clock
  refine ⟨u,fun a p ret => ?_⟩
  rw [Returns,ReportCell.withTape_bits]
  rcases ret with ⟨t,sg⟩
  exact (hu (fun i => a (p+i.val)) t sg).trans (by simp only [Prod.mk.injEq]; rfl)

/-- Per-cell native tape and sign in exactly the order of the report batch. -/
def BatchReturns (w order : ℕ) : List (AssignedCell l) → List (ReportCell l) → List (List Bool × Bool) → Prop
  | [],[],[] => True
  | s::ss,r::rs,t::ts => s.Returns w order r t ∧ BatchReturns w order ss rs ts
  | _,_,_ => False

/-- All successful native cells in a team force exactly one raw report byte
string and exactly one residual tape per cell. Conversely these prescribed
choices return, with positive sign at every cell. -/
theorem batch_native (w order : ℕ) (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss, s.Passing w order) :
    ∃ aux : List (List Bool), ∀ (a : ℕ → Bool) (p : ℕ) (returns : List (List Bool × Bool)),
      let rows := tapeCells a p (ss.map AssignedCell.report)
      BatchReturns w order ss rows returns ↔
        reportBits rows = ss.flatMap AssignedCell.spelling ∧ returns=aux.map (fun u => (u,false)) := by
  induction ss with
  | nil =>
    refine ⟨[],fun a p returns => ?_⟩
    cases returns <;> simp [tapeCells,BatchReturns,reportBits]
  | cons s ss ih =>
    obtain ⟨u,hu⟩ := s.native w order (ok s List.mem_cons_self)
    obtain ⟨us,hus⟩ := ih (fun s h => ok s (.tail _ h))
    refine ⟨u::us,fun a p returns => ?_⟩
    cases returns with
    | nil => simp [tapeCells,BatchReturns]
    | cons t ts =>
      simp only [List.map_cons,tapeCells,BatchReturns,hu,hus,reportBits,List.flatMap_cons,List.cons.injEq]
      have len : (s.report.withTape a p).bits.length = s.spelling.length := by
        rw [ReportCell.bits_length,ReportCell.withTape_tailWidth,s.spelling_length (ok s List.mem_cons_self)]
      constructor
      · rintro ⟨⟨hr,ht⟩,hs,hts⟩
        exact ⟨congrArg₂ List.append hr hs,ht,hts⟩
      · rintro ⟨eqn,ht,hts⟩
        obtain ⟨hr,hs⟩ := List.append_inj eqn len
        exact ⟨⟨hr,ht⟩,hs,hts⟩

/-- The canonical batch word always has the exact length of the report
arena. This lets a real native choice tape realize it, including an empty
batch, empty gadget fields and zero-use sites. -/
theorem batch_spelling_length (w order : ℕ) (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss, s.Passing w order) :
    (ss.flatMap AssignedCell.spelling).length=(reportBits (ss.map AssignedCell.report)).length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.flatMap_cons,List.map_cons,reportBits,List.length_append,ReportCell.bits_length]
    exact congrArg₂ Nat.add (s.spelling_length (ok s List.mem_cons_self)) (ih (fun v hv => ok v (.tail _ hv)))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeReportFiber.lean
section

/-! # The genuine all-team report preparation fiber for fixed passing cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM CellSparse
open scoped Classical

/-- The actual returning report prefix and the residual native cell choices.
The full native memory and registers are included in the uniqueness claim. -/
structure PreparedReturn (w : ℕ) where
  /-- Chronological events of the native report-preparation run. -/
  events : List (TeamRAM.Event w)
  /-- Register bank when report preparation returns. -/
  registers : Bank w
  /-- Memory when report preparation returns. -/
  memory : Memory w
  /-- Residual choice tape and sign bit of each private cell call, in report order. -/
  cells : List (List Bool × Bool)

/-- Inputs and source arena bounds at the report-guessing instruction. -/
structure ReportSetup {l : ReportLayout} {w : ℕ} (pub : Arg → Word w) (m : Memory w) (q : ReportCursor)
    (description : ℕ) (ss : List (AssignedCell l)) : Prop where
  framePointer : (pub 0).val=l.frame
  priorZero : q.prior=0
  seeded : l.seed q ss.length (readings m)
  frameRoom : l.frame+95<2^w
  controlRoom : l.control+27<2^w
  headersRoom : l.headers+6*ss.length<2^w
  rawRoom : l.fieldWidth+l.bodyCap<2^w
  arena : ∀ a : ℕ → Bool, cellInputs w description (tapeCells a 0 (ss.map AssignedCell.report)) q l.headers (readings m)

/-- Successful native report producer and successful fixed-payload cell
returns, using the original event choice stream at the actual site cursor. -/
def PreparedReturn.Passing {l : ReportLayout} {w : ℕ} (p : PreparedReturn w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (order : ℕ) (ss : List (AssignedCell l)) : Prop :=
  Runs pub mac prepareCellReports s m p.events p.registers p.memory ∧
    BatchReturns w order ss (tapeCells (lookup (p.events.flatMap TeamRAM.Event.choices)) 0
      (ss.map AssignedCell.report)) p.cells

private theorem slice_read (xs : List Bool) {n : ℕ} (hn : xs.length=n) : reportSlice (lookup xs) 0 n=xs := by
  subst n
  apply List.ext_getElem
  · simp [reportSlice]
  · intro i hi hi'
    simp [reportSlice,lookup,List.head?_drop]

/-- A fixed passing set of private/core assignments has one report preparation
history, one resulting memory, and one positive native auxiliary tape at each
cell. Every native return is covered by the actual decoder before applying
the private acceptance conditions. -/
theorem prepare_checked_image {l : ReportLayout} {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (q : ReportCursor) (description order : ℕ) (ss : List (AssignedCell l))
    (setup : ReportSetup pub m q description ss) (ok : ∀ v ∈ ss, v.Passing w order) :
    ∃ p : PreparedReturn w, p.Passing pub mac s m order ss ∧
      TraceOK p.events (ss.flatMap AssignedCell.spelling) p.events.length ∧
      (∀ ret ∈ p.cells, ret.2=false) ∧
      (let rows := tapeCells (lookup (ss.flatMap AssignedCell.spelling)) 0 (ss.map AssignedCell.report)
       traceCost p.events ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
       readings p.memory = Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length) ∧
      (∀ p' : PreparedReturn w, p'.Passing pub mac s m order ss → p'=p) := by
  let cs := ss.map AssignedCell.report
  let expected := ss.flatMap AssignedCell.spelling
  let a := lookup expected
  let rows := tapeCells a 0 cs
  have n := batch_spelling_length w order ss ok
  have eb : reportBits rows=expected := (tapeCells_bits a 0 cs).trans (slice_read expected n)
  obtain ⟨aux,haux⟩ := batch_native w order ss ok
  let choices := aux.map fun u => (u,false)
  obtain ⟨ev,t,mt,run,trace,cost,img⟩ := prepareCellReports_runs pub mac s m l rows q description setup.framePointer setup.priorZero
    (by simpa only [rows,cs,tapeCells_length,List.length_map] using setup.seeded) setup.frameRoom setup.controlRoom
    (by simpa only [rows,cs,tapeCells_length,List.length_map] using setup.headersRoom) setup.rawRoom (setup.arena a)
  have stream := trace.2.1.trans eb
  let p : PreparedReturn w := ⟨ev,t,mt,choices⟩
  have checkedTrace := trace
  rw [eb] at checkedTrace
  refine ⟨p,⟨run,?_⟩,checkedTrace,?_,⟨cost,img⟩,?_⟩
  · change BatchReturns w order ss (tapeCells (lookup (ev.flatMap TeamRAM.Event.choices)) 0 cs) choices
    rw [stream]
    exact (haux a 0 choices).mpr ⟨eb,rfl⟩
  · intro ret hr
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    rfl
  · rintro ⟨ev',t',mt',choices'⟩ ⟨run',pass'⟩
    obtain ⟨b,covered,_,_⟩ := prepareCellReports_cover pub mac s m l cs q description setup.framePointer setup.priorZero
      (by simpa only [cs,List.length_map] using setup.seeded) setup.frameRoom setup.controlRoom
      (by simpa only [cs,List.length_map] using setup.headersRoom) setup.rawRoom setup.arena run'
    let bs := ev'.flatMap TeamRAM.Event.choices
    have bl : bs.length=(reportBits cs).length := by
      have e := covered.2.1.trans (tapeCells_bits b 0 cs)
      simp only [bs,e,reportSlice,List.length_ofFn]
    have actual := (haux (lookup bs) 0 choices').mp pass'
    have be : bs=expected := (slice_read bs bl).symm.trans
      ((tapeCells_bits (lookup bs) 0 cs).symm.trans actual.1)
    obtain ⟨rfl,rfl,rfl⟩ := prepareCellReports_unique run' run (be.trans stream.symm)
    have er : choices'=choices := actual.2
    subst choices'
    rfl

/-- The true producer and every private call determine a unique path over this
fixed passing team assignment. -/
theorem prepare_checked_unique {l : ReportLayout} {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (q : ReportCursor) (description order : ℕ) (ss : List (AssignedCell l))
    (setup : ReportSetup pub m q description ss) (ok : ∀ v ∈ ss, v.Passing w order) :
    ∃ p : PreparedReturn w, p.Passing pub mac s m order ss ∧
      TraceOK p.events (ss.flatMap AssignedCell.spelling) p.events.length ∧
      (∀ ret ∈ p.cells, ret.2=false) ∧
      (∀ p' : PreparedReturn w, p'.Passing pub mac s m order ss → p'=p) := by
  obtain ⟨p,run,trace,sign,_,unique⟩ := prepare_checked_image pub mac s m q description order ss setup ok
  exact ⟨p,run,trace,sign,unique⟩

/-- The whole team product, at a fixed physical routing/payload assignment.
There is exactly one family of returning native report histories and private
residual tapes, with the canonical bits and positive event signs at each team. -/
theorem all_team_checked_reports {Team : Type*} {w : ℕ} (l : Team → ReportLayout)
    (pub : Team → Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (regs : Team → Bank w) (memory : Team → Memory w) (q : Team → ReportCursor)
    (description : Team → ℕ) (order : ℕ) (ss : ∀ t, List (AssignedCell (l t)))
    (setup : ∀ t, ReportSetup (pub t) (memory t) (q t) (description t) (ss t))
    (ok : ∀ t v, v ∈ ss t → v.Passing w order) :
    ∃! paths : Team → PreparedReturn w, ∀ t, (paths t).Passing (pub t) mac (regs t) (memory t) order (ss t) := by
  choose p hp using fun t => prepare_checked_unique (pub t) mac (regs t) (memory t) (q t) (description t) order
    (ss t) (setup t) (ok t)
  exact ⟨p,fun t => (hp t).1,fun paths passing => funext fun t => (hp t).2.2.2 _ (passing t)⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveReportChoices.lean
section

/-! # Canonical physically received report fields and residual native choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellSparse DiagonalResidueRAM
open scoped Classical

variable {w order : ℕ} {l : ReportLayout} (ss : List (AssignedCell l))
    (ok : ∀ v ∈ ss, v.Passing w order)

/-- All received counts and use flags and all residual private choices at the
fixed original assignments. The erased geometry is the received geometry. -/
abbrev ReportChoice (w order : ℕ) (ss : List (AssignedCell l)) :=
  {v : ReportAssignments (ss.map AssignedCell.report) × List (List Bool × Bool) //
    BatchReturns w order ss v.1.val v.2}

include ok in
/-- There is exactly one passing physically addressed assignment, including
the residual choice tapes of all its cells. Its native report stream consists
of the canonical count and use spellings, with positive signs throughout. -/
theorem reportChoice_unique : ∃ z : ReportChoice w order ss,
    reportBits z.val.1.val=ss.flatMap AssignedCell.spelling ∧
      (∀ t∈z.val.2, t.2=false) ∧ ∀ y : ReportChoice w order ss,y=z := by
  let cs := ss.map AssignedCell.report
  let spell := ss.flatMap AssignedCell.spelling
  have len := batch_spelling_length w order ss ok
  let tape : ReportTape cs := fun i => spell[i.val]'(i.isLt.trans_eq len.symm)
  have spelling : List.ofFn tape=spell := by
    apply List.ext_getElem
    · exact List.length_ofFn.trans len.symm
    · intro j hj _; simp [tape]
  obtain ⟨aux,haux⟩ := batch_native w order ss ok
  let rows := reportAssignmentEquiv cs tape
  let ret := aux.map fun u => (u,false)
  have actual (a : ReportTape cs) (r : List (List Bool × Bool)) :
      BatchReturns w order ss (cellsOfTape cs a) r ↔
      reportBits (cellsOfTape cs a)=spell ∧ r=ret :=
    haux (fun i => if h : i < (reportBits cs).length then a ⟨i,h⟩ else false) 0 r
  have image : reportBits rows.val=spell := (cellsOfTape_bits cs tape).trans spelling
  let z : ReportChoice w order ss := ⟨(rows,ret),(actual tape ret).mpr ⟨image,rfl⟩⟩
  refine ⟨z,image,?_,?_⟩
  · intro t ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    rfl
  · intro y
    let b := (reportAssignmentEquiv cs).symm y.val.1
    have rowEq : reportAssignmentEquiv cs b = y.val.1 := Equiv.apply_symm_apply ..
    have rowVal : cellsOfTape cs b = y.val.1.val := congrArg Subtype.val rowEq
    have witnessed := (actual b y.val.2).mp (rowVal ▸ y.property)
    have same : b=tape := List.ofFn_injective ((cellsOfTape_bits cs b).symm.trans (witnessed.1.trans spelling.symm))
    exact Subtype.ext (Prod.ext (rowEq.symm.trans (congrArg (reportAssignmentEquiv cs) same)) witnessed.2)

include ok in
/-- Transport the sole checked report assignment into the actual report-stage
return. The chronological choices and every resulting memory word are retained. -/
theorem reportChoice_native {pub : Arg → Word w} {m : Memory w} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub m (ss.map AssignedCell.report) q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (y : ReportChoice w order ss) :
    let a := assignedReportReturnEquiv seed mac s y.val.1
    TraceOK a.val.1 (ss.flatMap AssignedCell.spelling) a.val.1.length ∧
      readings a.val.2.2=Function.update (cellImages y.val.1.val q (readings m))
        (l.frame+35) (cellOperands y.val.1.val q).length ∧ ∀ t∈y.val.2,t.2=false := by
  obtain ⟨z,bits,sign,unique⟩ := reportChoice_unique ss ok
  rw [unique y]
  obtain ⟨trace,image⟩ := assignedReportReturnEquiv_spec seed mac s z.val.1
  exact ⟨bits ▸ trace,image,sign⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveReportWeights.lean
section

/-! # Recovering the accepted report choices from unscreened physical cell weights -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse FiniteDiagonal.CellTrace
open scoped Classical

variable {l : ReportLayout} {w order : ℕ}

/-- Integer weight of the actual guessed private bank and the delivered report
on its original cell. -/
noncomputable def AssignedCell.reportWeight (s : AssignedCell l) (r : ReportCell l) : ℤ :=
  s.augmented.weight (lookup (s.pre++r.bits))

/-- The true sign-free checker is nonzero on an arbitrary stream exactly when
there is a genuine native residual choice for that stream. -/
theorem AssignedCell.nonzero_iff_returns (s : AssignedCell l) (h : s.Passing w order)
    (a : ℕ → Bool) (p : ℕ) :
    s.reportWeight (s.report.withTape a p) ≠ 0 ↔ ∃ t,s.Returns w order (s.report.withTape a p) t := by
  let r := s.report.withTape a p
  obtain ⟨u,result⟩ := s.native w order h
  have len : s.pre.length=s.privateWires+s.boundary.length := by simp [AssignedCell.pre]
  have weight := checked_report_weight r s.initial s.pre s.bundles s.observations h.unsigned (len ▸ h.layout)
    (h.seen r.bits) h.core (by simpa only [r,ReportCell.withTape,tapeBundles_useCount] using h.uses) h.range h.fit
  dsimp only at weight
  rw [len] at weight
  change s.augmented.weight (lookup (s.pre++r.bits)) ≠ 0 ↔ _
  change s.augmented.weight (lookup (s.pre++r.bits)) = (if r.bits=s.spelling then 1 else 0) at weight
  rw [weight]
  by_cases same : r.bits=s.spelling
  · refine ⟨fun _ => ⟨(u,false),(result a p _).mpr ⟨same,rfl⟩⟩,fun _ => ?_⟩
    rw [ite_eq_left same]
    decide
  · constructor
    · intro nonzero
      exact (nonzero (ite_eq_right same)).elim
    · rintro ⟨t,ret⟩
      exact (same ((result a p t).mp ret).1).elim

private theorem tapeRows_iff (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss,s.Passing w order)
    (a : ℕ → Bool) (p : ℕ) :
    let rows := tapeCells a p (ss.map AssignedCell.report)
    List.Forall₂ (fun s r => s.reportWeight r ≠ 0) ss rows ↔ ∃ ts, BatchReturns w order ss rows ts := by
  induction ss generalizing p with
  | nil => exact ⟨fun _ => ⟨[],trivial⟩,fun _ => .nil⟩
  | cons s ss ih =>
    let r := s.report.withTape a p
    let tail := tapeCells a (p+s.report.tailWidth) (ss.map AssignedCell.report)
    have check := s.nonzero_iff_returns (ok s List.mem_cons_self) a p
    have rest := ih (fun v hv => ok v (.tail s hv)) (p+s.report.tailWidth)
    change List.Forall₂ _ (s::ss) (r::tail) ↔ ∃ ts, BatchReturns w order (s::ss) (r::tail) ts
    constructor
    · intro pair
      obtain ⟨hv,ht⟩ := List.forall₂_cons.mp pair
      obtain ⟨t,rt⟩ := check.mp hv
      obtain ⟨ts,rs⟩ := rest.mp ht
      exact ⟨t::ts,rt,rs⟩
    · rintro ⟨_ | ⟨t,ts⟩,h⟩
      · exact h.elim
      · exact .cons (check.mpr ⟨t,h.1⟩) (rest.mpr ⟨ts,h.2⟩)

/-- An arbitrary physical report assignment has the frozen number of rows. -/
theorem assignedRows_length {ss : List (AssignedCell l)} (r : ReportAssignments (ss.map AssignedCell.report)) :
    r.val.length=ss.length := by
  have same := congrArg List.length r.property
  simpa only [eraseReportBits,tapeCells_length,List.length_map] using same

/-- Unscreened received report fields pass on their owned cell weights if
and only if actual native choices exist for every cell. -/
theorem assignedRows_iff (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss,s.Passing w order)
    (r : ReportAssignments (ss.map AssignedCell.report)) :
    (∀ i : Fin ss.length, (ss.get i).reportWeight (r.val.get (Fin.cast (assignedRows_length r).symm i)) ≠ 0) ↔
      ∃ ts, BatchReturns w order ss r.val ts := by
  let tape := (reportAssignmentEquiv (ss.map AssignedCell.report)).symm r
  have rows : cellsOfTape (ss.map AssignedCell.report) tape = r.val :=
    congrArg Subtype.val ((reportAssignmentEquiv (ss.map AssignedCell.report)).apply_symm_apply r)
  have same := tapeRows_iff ss ok (fun i => if h : i<(reportBits (ss.map AssignedCell.report)).length then tape ⟨i,h⟩ else false) 0
  change List.Forall₂ _ ss (cellsOfTape _ tape) ↔ ∃ ts,BatchReturns w order ss (cellsOfTape _ tape) ts at same
  rw [rows,List.forall₂_iff_get] at same
  constructor
  · intro h
    exact same.mp ⟨(assignedRows_length r).symm,fun i hi _ => h ⟨i,hi⟩⟩
  · intro h i
    exact (same.mpr h).2 i.val i.isLt (i.isLt.trans_eq (assignedRows_length r).symm)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedReportBundles.lean
section

/-! # Exact chronological source bundles of a returned physical cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports CellSparse
open scoped Classical

/-- Each source's restored selected-wire reads, in its original occurrence and
copy order, are exactly the bits prescribed by its private input prefix. -/
theorem physicalBundle_choiceList (b : Bundle) (body : List Factor) (pre : List Bool) :
    List.ofFn (physicalBundle b.header body b.factors (lookup pre)).uses = List.ofFn (b.useChoice pre) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,physicalBundle,positions_length,Bundle.useBits]
    exact (List.length_ofFn (f := b.useChoice pre)).symm
  · intro i h₁ h₂
    simp only [List.getElem_ofFn]
    rfl

private theorem tapeBundles_choices {I : Type} (bs : I → Bundle) (body : I → List Factor)
    (old : I → ℕ → Bool) (pre : List Bool) (tape : ℕ → Bool) (rows : List I) (p : ℕ)
    (correct : (tapeBundles tape p (rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors
        (old j))).flatMap (fun b => List.ofFn b.uses) = useTape pre (rows.map bs)) :
    tapeBundles tape p (rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors (old j)) =
      rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors (lookup pre) := by
  induction rows generalizing p with
  | nil => rfl
  | cons j tail ih =>
    let make := physicalBundle (bs j).header (body j) (bs j).factors
    let first := (make (old j)).withTape tape p
    have parts := List.append_inj
      (show List.ofFn first.uses ++ _ = List.ofFn ((bs j).useChoice pre) ++ _ from correct)
      (by
        simp only [first,make,ReportBundle.withTape,List.length_ofFn,physicalBundle,positions_length,Bundle.useBits]
        exact (List.length_ofFn (f := (bs j).useChoice pre)).symm)
    have bits := List.ofFn_injective (parts.1.trans (physicalBundle_choiceList (bs j) (body j) pre).symm)
    have head : first=make (lookup pre) := congrArg
      (ReportBundle.mk (bs j).header (body j) (positions (bs j).header.orig (bs j).factors)) bits
    exact congrArg₂ List.cons head (ih _ parts.2)

/-- An actual passing native return makes every source bundle of this cell
equal to its physical bundle on the retained private bits: immutable header,
one-copy body, marked positions, and every guessed use bit. -/
theorem AssignedCell.returned_bundles {l : ReportLayout} (s : AssignedCell l) {w n : ℕ} (pass : s.Passing w n)
    {I : Type} (rows : List I) (bs : I → Bundle) (body : I → List Factor) (old : I → ℕ → Bool)
    (inventory : s.bundles = rows.map bs)
    (stored : s.report.bundles=rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors (old j))
    (tape : ℕ → Bool) (p : ℕ) (ret : List Bool × Bool)
    (returns : s.Returns w n (s.report.withTape tape p) ret) :
    (s.report.withTape tape p).bundles =
      rows.map (fun j => physicalBundle (bs j).header (body j) (bs j).factors (lookup s.pre)) := by
  obtain ⟨_,classify⟩ := s.native w n pass
  let row := s.report.withTape tape p
  have spell := ((classify tape p ret).mp returns).1
  have split := List.append_inj (show countPart row.counts ++ row.bundles.flatMap (fun b => List.ofFn b.uses) =
      countPart (observationCounts s.observations l.gadgets l.countWidth) ++ useTape s.pre s.bundles from spell)
    (by simp only [countPart_length])
  have chosen := split.2
  rw [inventory] at chosen
  change tapeBundles tape (p+l.gadgets*l.countWidth) s.report.bundles=_
  rw [stored]
  apply tapeBundles_choices bs body old s.pre tape rows _
  simpa only [row,ReportCell.withTape,stored] using chosen

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalAssignedReport.lean
section

/-! # Passing report fibers on the genuine owner-sorted terminal program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellAddresses CellSparse DiagonalTallyCellReports BottomReports
open RoutingISA RoutingISA.TypedBatch FiniteDiagonal.CellTrace
open scoped Classical
open private load from OAI.Computability.BorderVNP.TransmissionStartupRate

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {l : ReportLayout}
    (N : Network D P bits) (cell : N.Site → ℕ) (c : ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (report : ReportCell l)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (bs : List Bundle) (obs : List (Bool × Option ℕ))

private noncomputable abbrev coreBank := CellAddresses.bank N cell c (fun v => (state v).size) g a x
private noncomputable abbrev reports := countFields (countBase N cell state c) l.gadgets l.countWidth
private noncomputable abbrev dir := directory owner N cell siteID edgeID portID state c (reports (l := l) N cell c state)

/-- The exact physical directory, wire choices and immutable weighted
metadata consumed by the native report-preparation uniqueness theorem. -/
noncomputable def assignedReport : AssignedCell l :=
  ⟨report,dir (l := l) N cell c siteID edgeID portID owner state,privateBits N cell state c,Fin.append g a,
    List.ofFn x,bs,obs⟩

/-- The actual sorted packed cell supplies the per-cell hypotheses of the
all-team native fiber. The original positive tag is checked once, before
guessing any reports. The actual tile visit bound controls every count word. -/
theorem assigned_passing (w order M : ℕ) (hw : 0<w) (howner : ∀ v, owner (siteID v)=cell v)
    (hin : ∀ v, (state v).incoming=incoming N v) (hs : ∀ v, (state v).Schema)
    (hlocal : ∀ v, (state v).Local) (hrel : ∀ v, (state v).RelativeBoxes)
    (unsigned : (dir (l := l) N cell c siteID edgeID portID owner state).SignFree)
    (observed : (dir (l := l) N cell c siteID edgeID portID owner state).guardedObservations
      (lookup (coreBank N cell c state g a x))=some obs)
    (ids : ∀ v ∈ sites siteID owner c, ∀ fs ∈ (state v).boxes, ∀ f ∈ fs, f.IDRange l.gadgets)
    (expanded : load N cell state c true ≤ M) (digits : M < 2^l.countWidth)
    (core : ∀ b ∈ bs, b.CorePass (coreBank N cell c state g a x))
    (sourceCounts : (report.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum)
    (clock : ∀ z : Fin report.tailWidth → Bool,
      let task := withWiring (cellInput N cell siteID edgeID portID owner state c l.gadgets l.countWidth (List.ofFn x++List.ofFn z))
        (supplements (countBase N cell state c+l.gadgets*l.countWidth) bs)
      cellClock w task ≤ order^25) :
    (assignedReport N cell c siteID edgeID portID owner state report g a x bs obs).Passing w order := by
  let init := dir (l := l) N cell c siteID edgeID portID owner state
  let asg := assignedReport N cell c siteID edgeID portID owner state report g a x bs obs
  have pre : asg.pre=coreBank N cell c state g a x := by
    change List.ofFn (Fin.append g a) ++ List.ofFn x = List.ofFn g ++ (List.ofFn a ++ List.ofFn x)
    rw [List.ofFn_fin_append,List.append_assoc]
  have ps : asg.privateWires+asg.boundary.length=countBase N cell state c := by
    simp only [asg,assignedReport,List.length_ofFn,countBase]
  have stored (fs : List Factor) (hf : fs ∈ init.boxes) : ∀ f ∈ fs, f.IDRange l.gadgets := by
    obtain ⟨v,hv,here⟩ := List.mem_flatMap.mp hf
    exact ids v hv fs here
  obtain ⟨range,bounds⟩ := Directory.observed_range_counts stored _ observed
  have cap := (directory_load owner N cell siteID edgeID portID state c (reports (l := l) N cell c state)
    howner hs).2.2.2.trans expanded
  change asg.Passing w order
  refine ⟨hw,unsigned,?_,?_,?_,sourceCounts,range,fun i => ((bounds i.val).trans cap).trans_lt digits,?_,?_⟩
  · rw [ps]; rfl
  · intro tail
    rw [pre]
    exact (guarded_tail N cell c siteID edgeID portID owner state _ howner hin hs hlocal hrel g a x tail).trans observed
  · rw [pre]; exact core
  · exact directory_profileWidths owner N cell siteID edgeID portID state c _ (fun v _ => hs v)
  · intro z
    have bound := clock z
    change Copied.FitsClock (appendRows init (supplements (asg.privateWires+asg.boundary.length+l.gadgets*l.countWidth) bs))
      w order asg.privateWires (List.ofFn x++List.ofFn z)
    rw [ps]
    exact bound

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalAssignedRetained.lean
section

/-! # Authentic private report fibers for all sufficiently large orders -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses TeamScales BottomReports DiagonalTallyCellReports
open scoped Classical
open private load from OAI.Computability.BorderVNP.TransmissionStartupRate

set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

/-- A native report row uses the actual marked positions of the same original
bundles. Arbitrary choices of their use bits preserve this length. -/
theorem physical_use_counts {J : Type*} (origins : List J) (bundle : J → Bundle) (body : J → List Factor)
    (bank : J → ℕ → Bool) (tape : ℕ → Bool) (offset : ℕ) :
    ((tapeBundles tape offset (origins.map fun j => physicalBundle (bundle j).header (body j)
      (bundle j).factors (bank j))).map ReportBundle.useCount).sum =
    ((origins.map bundle).map Bundle.useBits).sum := by
  simp only [tapeBundles_useCount,List.map_map,Function.comp_def,physicalBundle,ReportBundle.useCount,
    positions_length,Bundle.useBits]

/-- For each large order the true sparse evaluator has sufficient time on
every candidate report spelling. A successful original tagged assignment
therefore determines a passing native report fiber on the full actual cell. -/
theorem eventually_retained_passing (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c : ℕ) {l : ReportLayout}
        (report : ReportCell l) (host : J ↪ N.Site) (bundle : J → Bundle) (origins : List J),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → (∀ v, (state v).Local) → (∀ v, (state v).RelativeBoxes) →
      load N cell state c false ≤ M → load N cell state c true ≤ M →
      l.gadgets ≤ M+1 → l.countWidth ≤ M+1 → l.countWidth ≤ R*(logWidth r order+1)^k →
      M < 2^l.countWidth → 3*M+l.gadgets*l.countWidth ≤ E →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      (∀ v ∈ sites siteID owner c, ∀ fs ∈ (state v).boxes, ∀ f ∈ fs, f.IDRange l.gadgets) →
      RetainedBirths N cell state siteID host bundle → origins.Nodup →
      (∀ j ∈ origins, cell (host j)=c) →
      (∀ j ∈ origins, 0<(bundle j).header.copies ∧ 0<(bundle j).header.stride) →
      (report.bundles.map ReportBundle.useCount).sum=((origins.map bundle).map Bundle.useBits).sum →
      ∀ (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
        (x : Fin (suppliedSize N cell c) → Bool) (obs : List (Bool × Option ℕ)),
      let reps := countFields (countBase N cell state c) l.gadgets l.countWidth
      let init := directory owner N cell siteID edgeID portID state c reps
      let pre := CellAddresses.bank N cell c (fun v => (state v).size) g a x
      init.SignFree → init.guardedObservations (lookup pre)=some obs →
      (assignedReport N cell c siteID edgeID portID owner state report g a x (origins.map bundle) obs).Passing w order := by
  obtain ⟨ω,hω,hw⟩ := eventually_supplemented_cell T H B j R k hH
  refine ⟨ω,hω,?_⟩
  filter_upwards [hw] with order bound
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P J instP instJ bits
    N cell siteID edgeID portID owner state c l report host bundle origins aligned incoming schema localSite relative
    hp he hg hd hdigits fits room scalar rows tables factors ids inventory nodup belongs positive counts
    g a x obs reps init pre unsigned seen
  let birth (j : J) := (inventory j).2.choose
  have cores := retained_use_cores N cell siteID edgeID portID owner aligned state c reps pre origins host bundle birth
    belongs (fun j _ => (inventory j).2.choose_spec.1) (fun j _ => (inventory j).2.choose_spec.2)
    (fun j _ => (inventory j).1) (by simp [pre,CellAddresses.bank]) seen
  obtain ⟨hrows,htail,hbundles⟩ := retained_call_bounds N cell state siteID host bundle inventory c M E
    l.gadgets l.countWidth origins nodup belongs positive incoming hp he room
  apply assigned_passing N cell c siteID edgeID portID owner state report g a x (origins.map bundle) obs
    w order M hw aligned incoming schema localSite relative unsigned seen ids he fits cores counts
  intro z
  have length : (List.ofFn x ++ List.ofFn z).length ≤ E := by
    rw [List.length_append,List.length_ofFn,List.length_ofFn]
    simpa only [ReportCell.tailWidth,counts,Nat.add_assoc] using htail
  exact (bound r M E w Z high hr hrω hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state c
    l.gadgets l.countWidth _ aligned incoming schema hp he hg hd hdigits length scalar rows tables factors
    (origins.map bundle) hrows htail hbundles).2.1

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCheckedSeedReportRows.lean
section

/-! # Read one original seed's report directly from the passing cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.AssignedCell

open Packing.BottomReports CellSparse
open scoped Classical


/-- The uniquely spelled canonical report on a passing local core really
passes its augmented directory. This uses the cell's saved guard and ordered
bottom bundles before the global tally check or the lead reader runs. -/
theorem Passing.canonical_augmented {l : ReportLayout} {s : AssignedCell l} {w order : ℕ}
    (h : s.Passing w order) (out : ReportCell l)
    (uses : (out.bundles.map ReportBundle.useCount).sum=(s.bundles.map Bundle.useBits).sum)
    (correct : out.bits=s.spelling) :
    (appendRows s.initial (supplements (s.pre.length+l.gadgets*l.countWidth) s.bundles)).guardedObservations
      (lookup (s.pre++out.bits)) = some s.observations := by
  have length : s.pre.length=s.privateWires+s.boundary.length := by simp [pre]
  let extra := supplements (s.pre.length+l.gadgets*l.countWidth) s.bundles
  let D := appendRows s.initial extra
  let raw := lookup (s.pre++out.bits)
  have weight := checked_report_weight out s.initial s.pre s.bundles s.observations h.unsigned (length ▸ h.layout)
    (h.seen _) h.core uses h.range h.fit
  have good : D.weight raw=1 := weight.trans (ite_eq_left correct)
  have unsigned : D.SignFree := h.unsigned
  rw [unsigned.weight_guarded] at good
  split at good
  · rename_i accepted
    obtain ⟨os,seen,_⟩ := accepted
    have old := ((append_checked extra (supplements_wiring _ _) raw os).mp seen).1
    have identified := Option.some.inj (old.symm.trans (h.seen _))
    exact seen.trans (congrArg some identified)
  · contradiction

end DiagonalTallyCellReports.AssignedCell

namespace Packing.DeckGrid.WiredWitness

open CellSparse BottomReports Inherited DiagonalTallyCellReports
open OAI.Computability.BorderVNP.DiagonalTallyCellReports (append_checked)

/-- In a successful physical cell the copy's row tests belong to the actual
supplement at the cursor after the preceding report bundles. The report bits
are read directly after that cell's full private prefix and supply. -/
def SeedBirthReceipt.ofDirectory {copies base : ℕ} {layout : Slab} {birth : Site} {factors : List Factor}
    (report : ReportBundle) {l : ReportLayout} (out : ReportCell l) (before after : List ReportBundle)
    (parts : out.bundles=before++report::after) (pre : List Bool) (extent : pre.length=out.privateWires+out.supplied)
    (D : Directory) (previous rest : List Bundle) (source : Bundle)
    (header : source.header.boxBase=base ∧ source.header.orig=layout.orig ∧ source.header.cap=layout.capReport ∧
      source.header.copies=copies) (body : source.factors=factors)
    (prefixCount : (previous.map Bundle.useBits).sum=(before.map ReportBundle.useCount).sum)
    {obs : List (Bool × Option ℕ)}
    (accepted : (appendRows D (supplements (pre.length+l.gadgets*l.countWidth) (previous++source::rest))).guardedObservations
      (lookup (pre++out.bits))=some obs)
    (guess : Fin copies → Fin layout.guessed → Bool) (original : ℕ → Bool)
    (window : ∀ (i : Fin copies) (j : Fin layout.stride), lookup (pre++out.bits) (base+i.val*layout.stride+j.val)=
      original (i.val*layout.stride+j.val))
    (guesses : ∀ (i : Fin copies) (j : Fin layout.guessed), original (i.val*layout.stride+j.val)=guess i j)
    (seen : (birth.observe original).isSome=true) :
    SeedBirthReceipt copies base layout birth factors report (lookup (pre++out.bits)) guess l original := by
  refine ⟨D.boxes,out,before,after,parts,?_,window,guesses,seen,?_⟩
  · intro k hk
    rw [← extent]
    simp [lookup,List.head?_drop,hk]
  · have passed := ((append_checked _ (supplements_wiring _ _) _ _).mp accepted).2
    intro row hrow
    apply passed row
    rw [supplements_append,List.mem_append]
    right
    apply List.mem_append_left
    simpa only [nextCursor,extent,prefixCount,header.1,header.2.1,header.2.2.1,header.2.2.2,body] using hrow

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalReturnedCellRead.lean
section

/-! # Scalar operands on the actual returned private count tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing CellSparse Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open OAI.Computability.BorderVNP.DiagonalTallyCellReports (countPart_injective)
open scoped Classical

/-- The public site list, in increasing physical row order and with empty slots removed. -/
noncomputable def cellSiteOrder {V : Type} {C ns : ℕ} (cell : V → Fin C) (id : V ↪ Fin ns)
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (id v)=(cell v).val) (c : Fin C) :
    Fin (FinalCell.sites id owner c.val).length ≃ {v // cell v=c} :=
  ((FinalCell.sites_nodup id owner c.val).getEquiv _).trans (Equiv.subtypeEquivRight fun v => by
    constructor
    · intro hv
      exact Fin.ext ((ho v).symm.trans (FinalCell.site_owner id owner hv))
    · intro hv
      exact FinalCell.mem_sites_of_owner id owner v c.val ((ho v).trans (congrArg Fin.val hv)))

/-- Observations in the passed directory occur in the same order as the native cell rows. -/
theorem cellSiteOrder_flatMap {V α : Type} {C ns : ℕ} (cell : V → Fin C) (id : V ↪ Fin ns)
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (id v)=(cell v).val) (c : Fin C)
    (reads : {v // cell v=c} → List α) :
    (List.ofFn (cellSiteOrder cell id owner ho c)).flatMap reads =
      (FinalCell.sites id owner c.val).flatMap (fun v => if h : cell v=c then reads ⟨v,h⟩ else []) := by
  let l := FinalCell.sites id owner c.val
  let order := cellSiteOrder cell id owner ho c
  let chunk := fun v => if h : cell v=c then reads ⟨v,h⟩ else []
  have eq : (List.ofFn order).map Subtype.val = l := by
    rw [List.map_ofFn]
    exact List.ofFn_get l
  have part (v : {v // cell v=c}) : reads v = chunk v.val := by
    simp only [chunk,dite_eq_left v.property]
  calc
    _ = (List.ofFn order).flatMap (chunk ∘ Subtype.val) := congrArg (fun f => (List.ofFn order).flatMap f) (funext part)
    _ = ((List.ofFn order).map Subtype.val).flatMap chunk := by simp only [Function.comp_def,List.flatMap_map]
    _ = _ := congrArg (List.flatMap chunk) eq

variable {l : ReportLayout} {V : Type} {C ns w n : ℕ} (cell : V → Fin C) (id : V ↪ Fin ns)
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (id v)=(cell v).val) (c : Fin C)
    (s : AssignedCell l) (pass : s.Passing w n) (r : ReportCell l)
    (canonical : r.bits=s.spelling) (seen : {v // cell v=c} → List (Bool × Option ℕ))
    (split : (FinalCell.sites id owner c.val).flatMap (fun v => if h : cell v=c then seen ⟨v,h⟩ else []) =
      s.observations) (refs : Fin l.gadgets → ℕ)

/-- A canonical native return checks every reported digit against the observations of
the original compact cell. The address is relative to its actual private and boundary
bit prefix, independently of the position of this cell in the outer report table. -/
noncomputable def returnedCellRead : CellRead {v // cell v=c} l.gadgets where
  count := (FinalCell.sites id owner c.val).length
  order := cellSiteOrder cell id owner ho c
  directory := s.initial
  bank := lookup (s.pre++r.bits)
  reportLength := (congrArg List.length pass.layout).trans (countFields_length ..)
  observed := seen
  reads := (Directory.guarded_some.mp (pass.seen r.bits)).2.trans (congrArg some
    (split.symm.trans (cellSiteOrder_flatMap cell id owner ho c seen).symm))
  pass := by
    have parts := List.append_inj (show countPart r.counts ++ (r.bundles.flatMap fun b => List.ofFn b.uses) =
      countPart (observationCounts s.observations l.gadgets l.countWidth) ++ useTape s.pre s.bundles from canonical)
      (by rw [countPart_length,countPart_length])
    have valid := (r.checkedCounts s.pre s.observations pass.range pass.fit).mpr (countPart_injective parts.1)
    have length : s.pre.length = s.privateWires+s.boundary.length := by simp [AssignedCell.pre]
    rw [length,←pass.layout] at valid
    rw [pass.unsigned.weight_guarded,ite_eq_left (show ∃ os, _ from ⟨_,pass.seen r.bits,valid⟩)]
    decide
  zeroAddr := l.zeroAddr
  references := refs

/-- The relative count fields checked by the sparse evaluator and the physical
digits read by the writer start at the same offset in this cell. -/
theorem returnedCellRead_fields (prefixSize : r.privateWires+r.supplied = s.privateWires+s.boundary.length) :
    let read := returnedCellRead cell id owner ho c s pass r canonical seen split refs
    read.directory.reportedCounts = countFields (r.privateWires+r.supplied) l.gadgets l.countWidth ∧
      ∀ g j, r.counts g j = read.bank (r.privateWires+r.supplied+g.val*l.countWidth+j.val) := by
  intro read
  rw [prefixSize]
  refine ⟨pass.layout,?_⟩
  intro g j
  have length : s.pre.length = s.privateWires+s.boundary.length := by simp [AssignedCell.pre]
  change r.counts g j = lookup (s.pre++r.bits) (s.privateWires+s.boundary.length+g.val*l.countWidth+j.val)
  rw [←length]
  exact ((r.bankRead s.pre).1 g j).symm

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRegisteredHostScan.lean
section

/-! # The original host reader on its registered routed assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Cube.Physical Cube.Physical.NativeAssignments

/-- Apply a registered reader to the matching physical transmission and its same native
observation. The requested output keeps both endpoint payloads of the original route. -/
theorem registeredHostScan {R w : Nat} {ar : CubeArena.Layout}
    {registered resident : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {group : Fin ar.header.d → Fin (R+1)} {owned : TeamRows.Returns (Fin (R+1)) ar w}
    (names : registered=resident) (matched : Matching ar resident decl raw)
    (seen : ObservedOwned ar decl group owned resident raw matched.val)
    {claim : Routed (b:=ar.b) (s:=ar.s) registered → Prop}
    (read : ∀ mat : Matching ar registered decl raw, ObservedOwned ar decl group owned registered raw mat.val →
      claim mat.val) :
    claim (matched.val.atRegisteredOwner names) := by
  cases names
  exact read matched seen

end TeamContraction

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited

/-- Padding outside the live slots reads the same complete payload after recovering the registered owner. -/
theorem Routed.pins_atRegisteredOwner {D C n d blocks K h b s : Nat} {P Team : Type}
    {bits : P → Nat} (N : Network D P bits) (cell : N.Site → Fin C)
    {registered resident : (Packet n d blocks → Selector n K h) → Fin d → Team}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (physical : Routed (b:=b) (s:=s) resident) (names : registered=resident) :
    RoutedPins N cell registered slot (physical.atRegisteredOwner names) ↔ RoutedPins N cell resident slot physical := by
  cases names
  rfl

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end
