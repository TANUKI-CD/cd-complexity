-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedCompleteInnerHistory
import OAI.Computability.BorderVNP.PackedBottomSelectedReports
import OAI.Computability.BorderVNP.PackedBottomScalarWiring
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Computability.BorderVNP.PackedBottomRetainedBudget
import OAI.Computability.BorderVNP.ShortenPublicEndpointDense
import OAI.Computability.BorderVNP.PackedGridSelectedNames
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
import OAI.Computability.BorderVNP.PackedReportPrivateWords
import OAI.Computability.BorderVNP.PackedInheritedWorkSave
import OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
import OAI.Computability.BorderVNP.CubeLabelCommonTeams

-- OAI/Computability/BorderVNP/PackedBottomWeightedValue.lean
section

/-! # Ordinary guard value of the weighted original site

Before a final cell checks externally named uses, each private report is
already forced by its selected fine wire. Reindexing the private work sum
therefore counts each passing fine assignment once. All observations in
this immutable box have the positive sign and carry no gadget position.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical
open private bits_right from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "s₀" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules
local notation "birth" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "box₀" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "idx" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

private def HeadChecks (s : Slab) (read : ℕ → Bool) (u : Fin s.supplied → Bool) (x : Fin s.incoming → Bool) : Prop :=
  (∀ j : Fin s.supplied, read (s.guessed+j.val) = u j) ∧
  (∀ j < s.capFine-(s.guessed+s.supplied), read (s.guessed+s.supplied+j) = false) ∧
  ∀ j : Fin s.incoming, read (s.capFine+j.val) = x j

private theorem heads (copies capFine capReport : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool) (work : Fin (copies*(s₀ capFine capReport hf hc).stride) → Bool)
    (boxes : List (List Factor)) :
    let s := s₀ capFine capReport hf hc
    let bank := bits work input
    ((∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine s.stride, r.Valid boxes bank) ∧
      ∀ i : Fin copies, ∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
    (∀ i : Fin copies, HeadChecks s (fun j => bank (i.val*s.stride+j)) (fine₀ copies input i) (slice₀ copies input i)) ∧
      ∀ i, pad (slice₀ copies input i) := by
  intro s bank
  have sc : s.capFine = capFine := rfl
  let x := slice₀ copies input
  let qAddr := channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine
  have hx : copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
      copies s.stride bank = x := by funext i k; apply bits_right
  rw [public_ties_iff (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v, hx]
  let bound (i : Fin copies) := ∀ j : Fin (incoming G v), bank (i.val*s.stride+capFine+j.val) = x i j
  have row (i : Fin copies) (t : bound i) :
      (∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
      HeadChecks s (fun j => bank (i.val*s.stride+j)) (fine₀ copies input i) (x i) ∧ pad (x i) := by
    simp only [wiring,List.forall_mem_append]
    rw [← List.all_eq_true, fineTies_pass,← List.all_eq_true, fineZeros_pass,← List.all_eq_true]
    have p := GridPadding.factors_pass pack v qAddr
      (fun q k => x i (sourceOrder G channelID groupID v (.inl ⟨q,k⟩))) bank (i.val*s.stride) i.val
      (fun l => by simpa only [qAddr,channelAddress,Nat.add_assoc] using t (sourceOrder G channelID groupID v (.inl ⟨l.1,l.2⟩)))
    rw [p]
    constructor
    · rintro ⟨⟨ft,fz⟩,pd⟩
      refine ⟨⟨fun j => (ft j).trans ?_,fz,fun j => ?_⟩,pd⟩
      · simpa only [scalarFine,Nat.add_assoc] using t (idx j)
      · simpa only [sc,Nat.add_assoc] using t j
    · rintro ⟨⟨ft,fz,_⟩,pd⟩
      refine ⟨⟨fun j => (ft j).trans ?_,fz⟩,pd⟩
      simpa only [scalarFine,Nat.add_assoc] using (t (idx j)).symm
  constructor
  · rintro ⟨hp,hw⟩
    exact ⟨fun i => ((row i (hp i)).mp (hw i)).1,fun i => ((row i (hp i)).mp (hw i)).2⟩
  · rintro ⟨hs,hp⟩
    have hb (i : Fin copies) : bound i := by
      intro j
      simpa only [sc,Nat.add_assoc] using (hs i).2.2 j
    exact ⟨hb,fun i => (row i (hb i)).mpr ⟨hs i,hp i⟩⟩

/-- Ordinary gate checks in a single copy on its original fine wire bank.
The weighted unary locations have already determined their private report. -/
noncomputable def finePass (g : Fin (guessedSize N cell v) → Bool) (u : Fin (suppliedSize N cell v) → Bool) : Prop :=
  ∀ w, (rules w).base (fun l => copyBits N cell v g u (GridBoxes.lane N cell v edgeID portID w l)) = true


/-- Each weighted vertex's actual selected bit, read on the same fine hidden
wire assignment used by every ordinary Boolean guard. -/
noncomputable def selectedUses (g : Fin (guessedSize N cell v) → Bool) (u : Fin (suppliedSize N cell v) → Bool)
    (j : Fin (count fs)) : Bool :=
  copyBits N cell v g u (selectedWire N cell v siteID edgeID portID rules j)

local notation "select₀" => selectedUses N cell siteID edgeID portID v rules
local notation "pass₀" => finePass N cell edgeID portID v rules

/-- The unsupplemented native birth site already forces every real report bit
and every padding bit. Its only independent choices are the original fine
wire guesses passing the ordinary Boolean guards. -/
theorem weighted_acceptance (copies capFine capReport : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (work : Fin (copies*(s₀ capFine capReport hf hc).stride) → Bool) :
    let s := s₀ capFine capReport hf hc
    let u := fine₀ copies input
    let x := slice₀ copies input
    let uses := fun (g : Fin copies → Fin s.guessed → Bool) (i : Fin copies) => select₀ (g i) (u i)
    ((birth copies capFine capReport).observe (bits work input)).isSome = true ↔
      s.DynamicChecks copies u x uses work ∧ (∀ i, pad (x i)) ∧
        ∀ i, pass₀ (s.decodeWork copies work i) (u i) := by
  intro s u x uses
  let bank := bits work input
  let g := s.decodeWork copies work
  let box := box₀ capFine capReport
  let row (f : Factor) (i : Fin copies) := (f.observe bank (i.val*s.stride) i.val).isSome = true
  let ties := ∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine s.stride, r.Valid [box] bank
  let wire := ∀ (i : Fin copies) f, f ∈ W capFine → row f i
  let staged (i : Fin copies) := ∀ f ∈ stage s.orig fs, row f i
  let zero (i : Fin copies) := ∀ f ∈ reportZeros s.orig s.used capReport, row f i
  have actual : ((birth copies capFine capReport).observe bank).isSome = true ↔
      (ties ∧ wire) ∧ ∀ i, staged i ∧ zero i := by
    have h := BottomRepeat.bornWith_accepts G channelID groupID v copies capFine s.stride box bank
    apply h.trans
    have hmem (i : Fin copies) : (∀ f ∈ box, row f i) ↔
        (staged i ∧ ∀ f ∈ W capFine, row f i) ∧ zero i := by
      simp only [box,stored,List.forall_mem_append]
      rfl
    constructor
    · rintro ⟨ht,hb⟩
      have h₁ (i : Fin copies) := (hmem i).mp (hb i i.isLt)
      exact ⟨⟨ht,fun i => (h₁ i).1.2⟩,fun i => ⟨(h₁ i).1.1,(h₁ i).2⟩⟩
    · rintro ⟨⟨ht,hw⟩,hrest⟩
      exact ⟨ht,fun i hi => (hmem ⟨i,hi⟩).mpr ⟨⟨(hrest ⟨i,hi⟩).1,hw ⟨i,hi⟩⟩,(hrest ⟨i,hi⟩).2⟩⟩
  have hh := heads N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
    copies capFine capReport hf hc input work [box]
  have selected (i : Fin copies) (head : HeadChecks s (fun j => bank (i.val*s.stride+j)) (u i) (x i)) :
      staged i ↔ pass₀ (g i) (u i) ∧
        ∀ j : Fin s.used, bank (i.val*s.stride+(s.orig+j.val)) = uses g i j := by
    have fineRead (k : Fin (GridBoxes.stride N cell v)) :
        bank (i.val*s.stride+k.val) = copyBits N cell v (g i) (u i) k :=
      s.readFine copies work input i (u i) head.1 k
    have h := stage_pass bank (i.val*s.stride) i.val s.orig fs
    refine h.trans (and_congr ?_ ?_)
    · refine (ordinary_grid N cell v siteID edgeID portID rules bank (i.val*s.stride) i.val).trans ?_
      simp only [finePass,fineRead]
    · apply forall_congr'
      intro j
      have w := fineRead (selectedWire N cell v siteID edgeID portID rules j)
      change (bank (i.val*s.stride+s.orig+j.val) = bank (i.val*s.stride+(selectedWire N cell v siteID edgeID portID rules j).val)) ↔ _
      rw [Nat.add_assoc,w]
      rfl
  have ziff (i : Fin copies) : zero i ↔ ∀ j < s.capReport-s.used,
      bank (i.val*s.stride+(s.orig+s.used+j)) = false := by
    change (∀ f ∈ reportZeros s.orig s.used s.capReport, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔ _
    rw [← List.all_eq_true,reportZeros_pass]
  have chk := s.workChecks_bits copies u x work input (uses g)
  constructor
  · intro ha
    obtain ⟨wiring,hrows⟩ := actual.mp ha
    obtain ⟨head,hpad⟩ := hh.mp wiring
    have sel (i : Fin copies) := (selected i (head i)).mp (hrows i).1
    refine ⟨chk.mpr ?_,hpad,fun i => (sel i).1⟩
    intro i
    exact ⟨(head i).1,(head i).2.1,(head i).2.2,(sel i).2,(ziff i).mp (hrows i).2⟩
  · rintro ⟨good,hpad,passing⟩
    have ok := chk.mp good
    have head (i : Fin copies) : HeadChecks s (fun j => bank (i.val*s.stride+j)) (u i) (x i) :=
      ⟨(ok i).1,(ok i).2.1,(ok i).2.2.1⟩
    exact actual.mpr ⟨hh.mpr ⟨head,hpad⟩,fun i =>
      ⟨(selected i (head i)).mpr ⟨passing i,(ok i).2.2.2.1⟩,(ziff i).mpr (ok i).2.2.2.2⟩⟩


private theorem mapM_constant {α β : Type*} (xs : List α) (f : α → Option β) (b : β)
    (h : ∀ x ∈ xs, f x = some b) : xs.mapM f = some (List.replicate xs.length b) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp h
    simp only [List.mapM_cons,ha,ih ht,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.replicate_succ]

/-- All observations of a passing original box are the same positive untagged
read, one for each of its real private factor occurrences. -/
theorem weighted_observations (copies capFine capReport : ℕ) (bank : ℕ → Bool)
    (passing : ((birth copies capFine capReport).observe bank).isSome = true) :
    (birth copies capFine capReport).observe bank =
      some (List.replicate (copies*(box₀ capFine capReport).length) (false,none)) := by
  let sz := bottomStride (capFine+incoming G v) capReport
  let box := box₀ capFine capReport
  let state := BottomRepeat.bornWith G channelID groupID v copies capFine sz box
  change state.observe bank = _
  obtain ⟨ht,hf⟩ := (BottomRepeat.bornWith_accepts G channelID groupID v copies capFine sz box bank).mp passing
  rw [Site.observe,ite_eq_left ((BottomRepeat.bornWith_rows_valid G channelID groupID v copies capFine sz box bank).mpr ht),
    Directory.observations,BottomRepeat.bornWith_occurrences]
  rw [mapM_constant _ _ (false,none)]
  · simp [List.length_flatMap,box]
  · intro o ho
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp ho
    obtain ⟨f,hmem,rfl⟩ := List.mem_map.mp hm
    have ok := hf i (List.mem_range.mp hi) f hmem
    obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules capFine capReport f hmem
    change (Factor.truth ws rs).observe bank (i*sz) i = some (false,none)
    unfold Factor.observe at ok ⊢
    split <;> simp_all

/-- The field-valued local table of the unlinked weighted source site sums each
passing tuple of original fine wires once. The report bits are included in the
physical sum and eliminated by their checked bijection. -/
theorem weighted_value {K : Type*} [Field K] (values : ℕ → K) (copies capFine capReport : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool) :
    (birth copies capFine capReport).value (fieldWeight values) input =
      if ∀ i, pad (slice₀ copies input i) then ∑ g : Fin copies → Fin (guessedSize N cell v) → Bool,
        ∏ i : Fin copies, if pass₀ (g i) (fine₀ copies input i) then (1:K) else 0 else 0 := by
  let s := s₀ capFine capReport hf hc
  let u := fine₀ copies input
  let x := slice₀ copies input
  let uses (g : Fin copies → Fin s.guessed → Bool) (i : Fin copies) := select₀ (g i) (u i)
  let valid := s.DynamicChecks copies u x uses
  let pass (g : Fin copies → Fin s.guessed → Bool) := ∀ i, pass₀ (g i) (u i)
  let state := birth copies capFine capReport
  have point (work : Fin (copies*s.stride) → Bool) :
      (state.observe (bits work input)).elim 0 (fieldWeight values) =
        if valid work ∧ (∀ i, pad (x i)) ∧ pass (s.decodeWork copies work) then 1 else 0 := by
    have h := weighted_acceptance N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport hf hc input work
    by_cases p : (state.observe (bits work input)).isSome = true
    · rw [ite_eq_left (h.mp p),weighted_observations N cell position pack width owner lane aligned siteID edgeID portID
        channelID groupID v rules copies capFine capReport (bits work input) p]
      simp [fieldWeight_eq_prod,fieldEntry]
    · rw [ite_eq_right (fun q => p (h.mpr q))]
      cases e : state.observe (bits work input) with
      | none => rfl
      | some => simp [e] at p
  change (∑ work : Fin (copies*s.stride) → Bool, (state.observe (bits work input)).elim 0 (fieldWeight values)) = _
  simp_rw [point]
  by_cases hp : ∀ i, pad (x i)
  · rw [ite_eq_left hp]
    let read (work : Fin (copies*s.stride) → Bool) : K := if pass (s.decodeWork copies work) then 1 else 0
    have sep (work : Fin (copies*s.stride) → Bool) :
        (if valid work ∧ (∀ i, pad (x i)) ∧ pass (s.decodeWork copies work) then (1:K) else 0) =
        if valid work then read work else 0 := by by_cases hh : valid work <;> simp [hh,hp,read]
    simp_rw [sep]
    rw [← Finset.sum_filter,Finset.sum_subtype (p := valid) _ (fun _ => by simp) read]
    rw [← (s.dynamicGuessEquiv copies u x uses).sum_comp (fun w => read w.val)]
    apply Finset.sum_congr rfl
    intro g _
    change (if pass (s.decodeWork copies ((s.checkedGuessEquiv copies u x (uses g) g).val)) then (1:K) else 0) = _
    refine (congrArg (fun y => if pass y then (1:K) else 0) (s.decode_checked copies u x (uses g) g)).trans ?_
    rw [Fintype.prod_boole]
    by_cases hg : pass g <;> simp only [pass,u] at hg ⊢ <;> simp [hg]
  · rw [ite_eq_right hp]
    simp [hp]

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridCompactRead.lean
section

/-! # Native repeated bottom-bank addresses read the actual conditioned seed factors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses Diagonal.CellEntries Inherited BottomGridBank
open scoped Classical
variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
    (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
    (pack : (N.cellNetwork cell position).ChannelPacking src dst H) (hidden : ∀ i, N.InsideAssignment cell i)
    (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
    (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
    {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (c : C)
local notation "G" => grouped (H := H) (src := src) (dst := dst) N cell position width owner

omit [Fintype Q] in
/-- The guarded one-copy test in the native compact fine bank checks precisely
the Boolean base factors on the chosen hidden and exposed grid words. -/
theorem finePass_cellRead (rules : ∀ v, Rule N v) (a x) :
    finePass N cell edgeID portID c (fun v => rules v.val)
      ((guessedWords N cell c edgeID).symm (hidden c))
      ((suppliedWords N cell c edgeID portID).symm (publicWords cell position pack c a x)) ↔
      ∀ v, cellRead cell position hidden pack (baseTable rules) c v a x = true := by
  let bits := physicalBits cell position hidden pack edgeID portID c a x
  let bank (j : ℕ) := if h : j < stride N cell c then bits ⟨j,h⟩ else false
  have hb (i : Fin (stride N cell c)) : bank (0+i.val) = bits i := by simp [bank,i.isLt]
  apply forall_congr'
  intro v
  let baseRules (v : N.Site) : Rule N v := .truth (rules v).base
  have hr := accepts_cellRead cell position hidden pack edgeID portID baseRules c v a x bank 0 0 hb
  change (rules v.val).base (fun l => bits (GridBoxes.lane N cell c edgeID portID v l)) = true ↔ _
  change (rules v.val).base (fun l => bank (0+(GridBoxes.lane N cell c edgeID portID v l).val)) =
    cellRead cell position hidden pack (baseTable rules) c v a x at hr
  simp only [hb] at hr
  exact (congrArg (· = true) hr).to_iff

/-- The grouped word's true argument lane is read at each exposed fine input. -/
abbrev argumentWords (x : ∀ p : {p : A // owner p = c}, Fin (width p.val) → Bool)
    (p : {p : P // cell (N.attach p) = c}) (_ : Fin 1) : Bool :=
  x ⟨(lane p.val).1,(aligned p.val).trans p.property⟩ (lane p.val).2

/-- On an actual one-copy grouped input, the fine address lookup is exactly
the inverse of the compact supplied-word encoding. -/
theorem supplied_pull (a : Incident G c → Fin H → Bool) (x : ∀ p : Attached G c, Fin (width p.val) → Bool) :
    (fun k => inputWords G channelID groupID c a x
      (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID c k)) =
    (suppliedWords N cell c edgeID portID).symm
      (publicWords cell position pack c a (argumentWords N cell width owner lane aligned c x)) := by
  apply (suppliedWords N cell c edgeID portID).injective
  rw [Equiv.apply_symm_apply]
  funext u k
  change inputWords G channelID groupID c a x
    (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID c
      (suppliedOrdinal N cell c edgeID portID u k)) = _
  rw [publicIndex_supplied]
  cases u with
  | inl e => exact inputWords_wire G channelID groupID c a x _ _
  | inr p => exact inputWords_port G channelID groupID c a x _ _

open private slice_words from OAI.Computability.BorderVNP.PackedCompleteInnerHistory

/-- Each copy of the real wide grouped input reads the true compact boundary
vector of its own seed-grid term. -/
theorem copy_supplied_pull (copies : ℕ) (i : Fin copies)
    (a : Incident (BottomRepeat.wide G copies) c → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) c, Fin (copies*width p.val) → Bool) :
    scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID c copies
      (inputWords (BottomRepeat.wide G copies) channelID groupID c a x) i =
    (suppliedWords N cell c edgeID portID).symm (publicWords cell position pack c
      (fun e k => a e (finProdFinEquiv (i,k))) (argumentWords N cell width owner lane aligned c
        (fun p k => x p (finProdFinEquiv (i,k))))) := by
  unfold scalarFine
  rw [slice_words]
  exact supplied_pull N cell position pack width owner lane aligned edgeID portID channelID groupID c _ _

omit [Fintype P] in
/-- The public grouped padding check sees the original unused directed cable
lanes of the copy and tests each at its true address. -/
theorem copy_publicPad (copies : ℕ) (i : Fin copies)
    (a : Incident (BottomRepeat.wide G copies) c → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) c, Fin (copies*width p.val) → Bool) :
    publicPad N cell position pack width owner channelID groupID c
      (scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID c copies
        (inputWords (BottomRepeat.wide G copies) channelID groupID c a x) i) ↔
      padOK pack c (fun e k => a e (finProdFinEquiv (i,k))) (argumentWords N cell width owner lane aligned c
        (fun p k => x p (finProdFinEquiv (i,k)))) := by
  rw [slice_words]
  simp only [publicPad,padOK,inputWords_wire]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomWeightedFiber.lean
section

/-! # Observation fibers of unlinked weighted original boxes

The positive native observation sequence has one physical work assignment for
each passing fine-wire tuple. The equivalence exposes the exact canonical
completion and its prescribed selected bits at all physical copy offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical
open private checked_lane from OAI.Computability.BorderVNP.PackedCompleteInnerHistory

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)
variable (copies capFine capReport : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "s" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules capFine capReport hf hc
local notation "state" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules copies capFine capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v copies
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v copies
local notation "select₀" => selectedUses N cell siteID edgeID portID v rules
local notation "pass₀" => finePass N cell edgeID portID v rules
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

variable (input : Fin (incoming (BottomRepeat.wide
  (grouped (src := src) (dst := dst) (H := H) N cell position width owner) copies) v) → Bool)

set_option maxHeartbeats 450000 in
/-- Passing original guesses are precisely the inputs yielding the actual positive
native observation sequence. The inverse decodes just the fine-wire prefix of
each original copy. -/
noncomputable def weightedFiberEquiv :
    {g : Fin copies → Fin (guessedSize N cell v) → Bool //
      (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ (g i) (fine₀ input i)} ≃
      (state).Fiber input (List.replicate (copies*(box).length) (false,none)) := by
  let uses (g : Fin copies → Fin (s).guessed → Bool) (i : Fin copies) := select₀ (g i) (fine₀ input i)
  let E := (s).dynamicGuessEquiv copies (fine₀ input) (slice₀ input) uses
  let ok := weighted_acceptance N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
    v rules copies capFine capReport hf hc input
  have decode (g : Fin copies → Fin (s).guessed → Bool) :
      (s).decodeWork copies (E g).val = g :=
    (s).decode_checked copies (fine₀ input) (slice₀ input) (uses g) g
  have passing (w : (state).Fiber input (List.replicate (copies*(box).length) (false,none))) :
      (s).DynamicChecks copies (fine₀ input) (slice₀ input) uses w.val ∧
      (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ ((s).decodeWork copies w.val i) (fine₀ input i) := by
    apply (ok w.val).mp
    exact congrArg Option.isSome w.property
  refine ⟨fun g => ⟨(E g.val).val,?_⟩,fun w => ⟨(s).decodeWork copies w.val,(passing w).2⟩,
    fun g => Subtype.ext (decode g.val),?_⟩
  · apply weighted_observations N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
    apply (ok (E g.val).val).mpr
    exact ⟨(E g.val).property,g.property.1,fun i =>
      (congrArg (fun h => pass₀ (h i) (fine₀ input i)) (decode g.val)).mpr (g.property.2 i)⟩
  · intro w
    apply Subtype.ext
    let good := (s).DynamicChecks copies (fine₀ input) (slice₀ input) uses
    let w' : {work // good work} := ⟨w.val,(passing w).1⟩
    exact congrArg (fun q : {work // good work} => q.val) (E.apply_symm_apply w')

set_option maxHeartbeats 450000 in
/-- Every represented private work bit belongs to the actual one-copy completion
of its fine guesses, the packed input and the selected report values. -/
theorem weightedFiber_lane (g : {g : Fin copies → Fin (guessedSize N cell v) → Bool //
      (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ (g i) (fine₀ input i)})
    (i : Fin copies) (k : Fin (s).stride) :
    ((weightedFiberEquiv N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      rules copies capFine capReport hf hc input g).val) (finProdFinEquiv (i,k)) =
      (s).complete (g.val i) (fine₀ input i) (slice₀ input i) (select₀ (g.val i) (fine₀ input i)) k :=
  checked_lane (s) copies (fine₀ input) (slice₀ input) (fun i => select₀ (g.val i) (fine₀ input i)) g.val i k

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridSeedValue.lean
section

/-! # Seed-term survival on the exact native repeated grouped input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank CellAddresses Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (report : WeightSites n g r d → Port)
    {m p qe qa : ℕ} (edgeID : (W.routedFine position).Edge ↪ Fin m) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    (c : Fin q → Deck (depth+2)) (copies : ℕ)

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance seedValueDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "width₀" => fun _ : Fin (GridHosts.tileCount q depth) => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G (GridHosts.tileCount q depth) Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "G₀" => W.seedGrouped position
local notation "N₀" => W.routedFine position
local notation "cell₀" => cell position W.route
local notation "H₀" => seedChannelWidth n r q depth
local notation "input₀" => inputWords (BottomRepeat.wide G₀ copies) channelID groupID c

/-- For each copy, the actual native padding/Boolean tests agree with the true
formal seed tag on the wide cable lanes and the grouped processor word supplied
to this physical site. -/
theorem seed_alive_compact (z : W.Hidden position) (i : Fin copies)
    (a : Incident (BottomRepeat.wide G₀ copies) c → Fin (copies*H₀) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G₀ copies) c, Fin (copies*width₀ p.val) → Bool) :
    W.seedTags (Gadget := Gadget) position z c (fun e k => a e (finProdFinEquiv (i,k)))
      (argumentWords N₀ cell₀ width₀ order lane₀ (W.seedLane_aligned position) c (fun p k => x p (finProdFinEquiv (i,k)))) ≠ 0 ↔
      publicPad N₀ cell₀ position pack₀ width₀ order channelID groupID c
        (scalarSlice (H := H₀) (src := fun e : (Fin q → Deck (depth+2)) × Direction q => e.1)
          (dst := fun e => e.1*step q (depth+2) e.2) N₀ cell₀ position width₀ order channelID groupID c copies (input₀ a x) i) ∧
      finePass N₀ cell₀ edgeID portID c (fun v => W.routedRules position report v.val) ((guessedWords N₀ cell₀ c edgeID).symm (z c))
        (scalarFine N₀ cell₀ position pack₀ width₀ order lane₀ (W.seedLane_aligned position) edgeID portID channelID groupID c copies (input₀ a x) i) := by
  apply (W.seed_alive (Gadget := Gadget) position report z c _ _).trans
  apply and_congr
  · exact (copy_publicPad N₀ cell₀ position pack₀ width₀ order lane₀ (W.seedLane_aligned position) channelID groupID c copies i a x).symm
  · have hu := copy_supplied_pull N₀ cell₀ position pack₀ width₀ order lane₀ (W.seedLane_aligned position) edgeID portID
      channelID groupID c copies i a x
    have hf := finePass_cellRead N₀ cell₀ position pack₀ z edgeID portID c (W.routedRules position report)
      (fun e k => a e (finProdFinEquiv (i,k))) (argumentWords N₀ cell₀ width₀ order lane₀ (W.seedLane_aligned position) c
        (fun p k => x p (finProdFinEquiv (i,k))))
    exact hf.symm.trans (Iff.of_eq (congrArg (finePass N₀ cell₀ edgeID portID c (fun v => W.routedRules position report v.val)
      ((guessedWords N₀ cell₀ c edgeID).symm (z c))) hu.symm))

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBottomBundleAlive.lean
section

/-! # Survival of the original physically grouped tile on its independent copies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing Packing.Inherited

/-- Transport of a local table when just the external attachment map is rewritten. -/
theorem cast_attach_read {D exp : ℕ} {Team Param Gadget P : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} (N : Network D P bits) (f : P → N.Site) (eq : N.attach=f)
    (t : Tracked Team Param Gadget exp N) (v : N.Site)
    (a : ∀ e : Incident N v, Fin (N.width e.val) → Bool)
    (x : ∀ p : {p : P // f p=v}, Fin (bits p.val) → Bool) :
    (t.castLayout (M:={N with attach:=f}) (by subst f; rfl)).tags v a x =
      t.tags v a (fun p => x ⟨p.val,(congrFun eq p.val).symm.trans p.property⟩) := by
  subst f
  rfl

end Diagonal.CellEntries.Tracked

namespace Packing.DeckGrid.WiredWitness

open Crossing Inherited GridBoxes GridPlacement BottomGridBank CellAddresses Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch.Prewire
open scoped BigOperators Classical

set_option maxHeartbeats 1800000
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (c : Fin q → Deck (depth+2)) {copies : ℕ}

/-- Use the finite-site equality of the actual routed seed table. -/
noncomputable local instance seedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "width₀" => fun _ : Fin (GridHosts.tileCount q depth) => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G (GridHosts.tileCount q depth) Fintype.card_pos
local notation "G₀" => W.seedGrouped position
local notation "N₀" => W.routedFine position
local notation "cell₀" => cell position W.route
local notation "H₀" => seedChannelWidth n r q depth

/-- A genuine bundled table is nonzero exactly when every copy passes on
its original private fine wires and the addressed slices of the actual supplied word. -/
theorem bundle_alive_compact (z : Fin copies → W.Hidden position)
    (a : Incident (BottomRepeat.wide G₀ copies) c → Fin (copies*H₀) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G₀ copies) c, Fin (copies*width₀ p.val) → Bool) :
    (W.bundle (Gadget := Gadget) position copies z).tags c a x ≠ 0 ↔
      ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (fun e k => a e (finProdFinEquiv (i,k)))
        (argumentWords N₀ cell₀ width₀ order lane₀ (W.seedLane_aligned position) c (fun p k => x p (finProdFinEquiv (i,k)))) ≠ 0 := by
  let attached := (wiredGrid G q depth order position).attach
  have attach_eq : (W.seedGrid position).attach=attached :=
    funext fun p => (W.seedLane_aligned position p).symm
  let part := fun i : Fin copies => (W.seed (Gadget := Gadget) position (z i)).tags c
    (fun e k => a e (finProdFinEquiv (i,k)))
    (fun p _ => x ⟨(lane₀ p.val).1,(GridHosts.wired_aligned G q depth order position p.val).trans p.property⟩
      (finProdFinEquiv (i,(lane₀ p.val).2)))
  change (∏ i, part i) ≠ 0 ↔ _
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
  apply forall_congr' fun i => ?_
  apply Iff.of_eq
  apply congrArg (· ≠ 0)
  exact Tracked.cast_attach_read (W.seedGrid position) attached attach_eq
    ⟨W.seedTags (Gadget := Gadget) position (z i),W.seedWords position (z i)⟩ c _ _

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomWeightedTagRead.lean
section

/-! # The pointwise tagged read of an original weighted sparse box

Fixing the original guesses leaves exactly one compatible passing work vector
when the corresponding term is live. Every reported scalar observation in this
box has positive sign and carries no gadget identifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Inherited.Site.Programs

/-- Equality of the extracted original guess tuple is exactly agreement at
the numerical copy-stride offsets of the offset-zero birth region. -/
theorem Slab.decodeWork_eq_iff (s : Slab) (copies : ℕ) (work : Fin (copies*s.stride) → Bool)
    (guess : Fin copies → Fin s.guessed → Bool) :
    s.decodeWork copies work = guess ↔
      ∀ (i : Fin copies) (k : Fin s.guessed), extendWork work (i.val*s.stride+k.val) = guess i k := by
  have atGuess (i : Fin copies) (k : Fin s.guessed) :
      s.decodeWork copies work i k = extendWork work (i.val*s.stride+k.val) := by
    have kfit : k.val < s.stride := by
      have h := s.fineFits
      have h' := k.isLt
      simp only [Slab.stride, Slab.orig, bottomStride]
      omega
    let p := finProdFinEquiv (i,(⟨k.val,kfit⟩ : Fin s.stride))
    have ix : p.val = i.val*s.stride+k.val := by dsimp [p, finProdFinEquiv]; ac_rfl
    rw [←ix, extendWork, dite_eq_left p.isLt]
    rfl
  constructor
  · intro h i k
    exact (atGuess i k).symm.trans (congrFun (congrFun h i) k)
  · intro h
    exact funext fun i => funext fun k => (atGuess i k).trans (h i k)

end Packing.BottomReports

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited Diagonal.CellEntries
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)
variable (copies capFine capReport : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "s" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules capFine capReport hf hc
local notation "state" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules copies capFine capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v copies
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v copies
local notation "select₀" => selectedUses N cell siteID edgeID portID v rules
local notation "pass₀" => finePass N cell edgeID portID v rules
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

variable (input : Fin (incoming (BottomRepeat.wide
  (grouped (src := src) (dst := dst) (H := H) N cell position width owner) copies) v) → Bool)

/-- All compatible physical observations of the weighted box, including a
canonical work vector when the designated term fails. The compatibility
predicate refers only to the original independent digits. -/
noncomputable def weightedTagRead {Param Gadget : Type*} (tag : Entry Param Gadget) (number : Gadget ↪ ℕ)
    (guess : Fin copies → Fin (guessedSize N cell v) → Bool)
    (live : tag ≠ 0 ↔ (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ (guess i) (fine₀ input i))
    (empty : (counters tag).2 = 0) :
    Site.TagRead state input (fun work => ∀ (i : Fin copies) (k : Fin (s).guessed),
      Site.Programs.extendWork work (i.val*(s).stride+k.val) = guess i k) tag number := by
  let uses := fun (g : Fin copies → Fin (s).guessed → Bool) i => select₀ (g i) (fine₀ input i)
  let E := (s).dynamicGuessEquiv copies (fine₀ input) (slice₀ input) uses
  have decode : (s).decodeWork copies (E guess).val = guess := E.symm_apply_apply guess
  let obs := List.replicate (copies*(box).length) ((false,none) : Bool × Option ℕ)
  refine ⟨(E guess).val, obs, ((s).decodeWork_eq_iff copies _ _).mp decode, ?_, ?_⟩
  · intro work os agree
    have gEq := ((s).decodeWork_eq_iff copies _ _).mpr agree
    have accepted := weighted_acceptance N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport hf hc input work
    constructor
    · intro seen
      have pass := congrArg Option.isSome seen
      obtain ⟨checked,padding,guards⟩ := accepted.mp pass
      let w : {w // (s).DynamicChecks copies (fine₀ input) (slice₀ input) uses w} := ⟨work, checked⟩
      have orig : E.symm w = guess := gEq
      have eqWork : work = (E guess).val :=
        congrArg Subtype.val ((E.apply_symm_apply w).symm.trans (congrArg E orig))
      rw [gEq] at guards
      have value := weighted_observations N cell position pack width owner lane aligned siteID edgeID portID
        channelID groupID v rules copies capFine capReport (bits work input) pass
      exact ⟨live.mpr ⟨padding,guards⟩, eqWork, Option.some.inj (seen.symm.trans value)⟩
    · rintro ⟨alive,rfl,rfl⟩
      obtain ⟨padding,guards⟩ := live.mp alive
      apply weighted_observations N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      apply accepted.mpr
      rw [decode]
      exact ⟨(E guess).property,padding,guards⟩
  · intro _ g
    simp only [obs, List.filterMap_replicate_of_none (show Prod.snd ((false,none) : Bool × Option ℕ) = none from rfl),
      List.count_nil, empty, Finsupp.zero_apply]

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridSeedTagRead.lean
section

/-! # Pointwise read of the actual tagged seed program at its original inputs

Every original copy may prescribe its own hidden fine assignment. Its grouped
tile then has a unique compatible successful work bank exactly when the tagged
tile term survives. Its observations record no replacement-gadget occurrences.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2200000

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "cardV" => GridHosts.tileCount q depth
local notation "net₀" => W.routedFine position
local notation "owner₀" => GridPlacement.cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "liveLane" => GridHosts.wiredLane G cardV Fintype.card_pos
local notation "width₀" => (fun _ : Fin cardV => GridHosts.inputBlockWidth r n q depth)
local notation "cap₀" => seedSiteCapacity n r q depth
local notation "h₀" => seedChannelWidth n r q depth
local notation "rule₀" => W.routedRules position (sidecarReport code)
local notation "pack₀" => W.seedGrouped position
local notation "at₀" => W.seedLane_aligned position

/-- Equality used in the true conditioned prewire tables at each public tile. -/
noncomputable local instance tagReadDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

variable {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

variable {copies : ℕ} {Gadget : Type} (number : Gadget ↪ ℕ)

local notation3 "sl" => W.seedSlab position code siteID edgeID portID c
local notation3 "birth" => W.seedBorn position code siteID edgeID portID channels groups c copies

/-- The original guessed digits at this host lie at the start of each
one-copy work slab, whose physical extent is paid separately for every copy. -/
theorem seedBorn_work : (birth).work = copies*(sl).stride := rfl

/-- Fix precisely the independent internal fine wires of each original copy;
supplied lanes, staged use bits and the zero tail are checked by the actual program. -/
noncomputable def seedBirthPredicate (z : Fin copies → W.Hidden position) (work : ℕ → Bool) : Prop :=
  ∀ (i : Fin copies) (k : Fin (sl).guessed), work (i.val*(sl).stride+k.val) =
    ((guessedWords net₀ owner₀ c edgeID).symm (z i c)) k

/-- The complete tagged fiber of the routed grouped seed at arbitrary original
cable and port words and every tuple of original hidden assignments. -/
noncomputable def seedTagRead (z : Fin copies → W.Hidden position)
    (a : Incident (BottomRepeat.wide pack₀ copies) c → Fin (copies*h₀) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide pack₀ copies) c, Fin (copies*width₀ p.val) → Bool) :
    Site.TagRead birth (inputWords (BottomRepeat.wide pack₀ copies) channels groups c a x)
      (fun work => W.seedBirthPredicate position code siteID edgeID portID c z (Site.Programs.extendWork work))
      ((W.bundle (Gadget := Gadget) position copies z).tags c a x) number := by
  apply weightedTagRead net₀ owner₀ position packing₀ width₀ order liveLane at₀ siteID edgeID portID channels groups
    c (fun v => rule₀ v.val) copies (3*cap₀) cap₀ (W.seed_stride_le position c) (W.seed_sites_le position c)
  · rw [W.bundle_alive_compact position c z a x]
    have hc (i : Fin copies) := W.seed_alive_compact (Gadget := Gadget) position (sidecarReport code) edgeID portID
      channels groups c copies (z i) i a x
    exact ⟨fun h => ⟨fun i => ((hc i).mp (h i)).1,fun i => ((hc i).mp (h i)).2⟩,
      fun h i => (hc i).mpr ⟨h.1 i,h.2 i⟩⟩
  · exact W.bundle_no_gadgets position z c a x

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBottomSeedLaneRead.lean
section

/-! # Recovering original fine input bits from the actual retained public input

The supplied region at a bottom site reads copy-major cable slices and the
grouped lane of every attached fine port. The transport from the canonical
public grid to the routed verifier preserves these individual coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerInput

open Crossing

/-- Transport of a full input along an equality of layouts preserves the
assignment and the exterior values, up to their induced type equalities. -/
theorem cast_coordinates {D : ℕ} {P : Type} {bits : P → ℕ} {N M : Network D P bits}
    (h : N=M) (a : PowerInput M) :
    HEq (Eq.mpr (congrArg PowerInput h) a).edges a.edges ∧
      (Eq.mpr (congrArg PowerInput h) a).ports = a.ports := by
  subst M
  exact ⟨HEq.rfl,rfl⟩

end Diagonal.CellEntries.PowerInput

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1800000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The equality used by the routed seed's actual deck-grid table. -/
noncomputable local instance birthGridEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position

variable {copies : ℕ} (a : PowerInput ((wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => GridHosts.inputBlockWidth r n q depth) order copies)) (i : Fin copies)

/-- The true bottom-copy pullback gives the indicated slice of every old grid cable. -/
theorem seedCopyInput_edge (e : (W.seedGrid position).Edge) (j : Fin ((W.seedGrid position).width e)) :
    (W.seedCopyInput position a i).edges e j = a.edges e (finProdFinEquiv (i,j)) := by
  let old := PowerInput.groupedCopy (N := wired₀) width₀ lane₀ order i a
  have he : (W.seedCopyInput position a i).edges = old.edges :=
    eq_of_heq (PowerInput.cast_coordinates (W.seedGrid_eq position) old).1
  exact congrFun (congrFun he e) j

/-- The old fine exterior port recovers its numbered bit in the original
processor's grouped word, inside the selected copy. -/
theorem seedCopyInput_port (p : Fin r × Fin (publicWidth G)) (j : Fin 1) :
    (W.seedCopyInput position a i).ports p j =
      a.ports (lane₀ p).1 (finProdFinEquiv (i,(lane₀ p).2)) := by
  let old := PowerInput.groupedCopy (N := wired₀) width₀ lane₀ order i a
  exact congrFun (congrFun (PowerInput.cast_coordinates (W.seedGrid_eq position) old).2 p) j

variable {ne np qe qa : ℕ} (edges : (W.routedFine position).Edge ↪ Fin ne) (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The native compact fine-supply vector, read from its original repeated
public site input, equals all of the true fine verifier's exposed wires and ports. -/
theorem seedCopyInput_fine :
    scalarFine net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position)
      edges ports channels groups c copies
      (inputWords (BottomRepeat.wide grouped₀ copies) channels groups c (fun e => a.edges e.val) (fun p => a.ports p.val)) i =
    (suppliedWords net₀ owner₀ c edges ports).symm (publicWords owner₀ position packing₀ c
      (fun e => (W.seedCopyInput position a i).edges e.val) (fun p => (W.seedCopyInput position a i).ports p.val)) := by
  have h := copy_supplied_pull net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position)
    edges ports channels groups c copies i (fun e => a.edges e.val) (fun p => a.ports p.val)
  refine h.trans (congrArg (suppliedWords net₀ owner₀ c edges ports).symm ?_)
  apply congrArg₂ (publicWords owner₀ position packing₀ c)
  · funext e j
    exact (W.seedCopyInput_edge position a i e.val j).symm
  · funext p j
    exact (W.seedCopyInput_port position a i p.val j).symm

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBottomSeedCheckedWords.lean
section

/-! # True supplied cable and exterior words of the original passing site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open private slice_words from OAI.Computability.BorderVNP.PackedCompleteInnerHistory
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

/-- Equality of deck tiles in the original supplied-word checker. -/
noncomputable local instance checkedWordDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position
local notation "h₀" => seedChannelWidth n r q depth
variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2)) {copies : ℕ} (a : PowerInput ((wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => GridHosts.inputBlockWidth r n q depth) order copies))
    (birthBank : ℕ → Bool) (i : Fin copies)
local notation "slab" => W.seedSlab position code sites edges ports c
local notation "wide₀" => BottomRepeat.wide grouped₀ copies
local notation "slice₀" => copyInput (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "input₀" => inputWords wide₀ channels groups c (fun e => PowerInput.edges a (Subtype.val e)) (fun p => PowerInput.ports a (Subtype.val p))

local notation "wire₀" => channelRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "port₀" => argumentRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order lane₀
    (W.seedLane_aligned position) channels groups c

/-- The channel and argument words used by the physical original-box test
are exactly the mathematical seed's cable and exterior bits for this copy. -/
theorem seedCopyInput_checkerWords
    (suffix : ∀ j : Fin (incoming wide₀ c), birthBank (copies*(slab).stride+j.val) = input₀ j) :
    wire₀ (slice₀ copies (slab).stride birthBank i) = (fun e => (W.seedCopyInput position a i).edges e.val) ∧
    port₀ (slice₀ copies (slab).stride birthBank i) = (fun p => (W.seedCopyInput position a i).ports p.val) := by
  let narrow := scalarSlice (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
    (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c copies input₀ i
  have eqn : slice₀ copies (slab).stride birthBank i = narrow := funext fun k => suffix _
  have words := slice_words (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
    (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
    copies (fun e => a.edges e.val) (fun p => a.ports p.val) i
  rw [eqn]
  let cables := fun e : Incident grouped₀ c => fun j => a.edges e.val (finProdFinEquiv (i,j))
  let arguments := fun p : Attached grouped₀ c => fun j => a.ports p.val (finProdFinEquiv (i,j))
  constructor
  · funext e j
    exact (congrFun words _).trans ((inputWords_wire grouped₀ channels groups c cables arguments e j).trans
      (W.seedCopyInput_edge position a i e.val j).symm)
  · funext p j
    let u : Attached grouped₀ c := ⟨(lane₀ p.val).1,(W.seedLane_aligned position p.val).trans p.property⟩
    exact (congrFun words _).trans ((inputWords_port grouped₀ channels groups c cables arguments u (lane₀ p.val).2).trans
      (W.seedCopyInput_port position a i p.val j).symm)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedWiredSeedTagModels.lean
section

/-! # The initial grouped seed models every tagged term in the selected history

The finite-port enumeration changes at the initial epoch. The same native
work predicate and tagged observations are read at the actual returned edge
rows and the original tile ordinals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Inherited BottomGridBank BottomReports DeckGrid.WiredWitness
open Diagonal.CellEntries Inherited.Site.Programs
open scoped Classical
set_option maxHeartbeats 2200000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (copies : ℕ)

/-- Use the same deck-site equality as the original sparse seed checker. -/
noncomputable local instance tagModelsDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation "L₀" => seedBundle G axes d order position copies

variable {Gadget : Type} (number : Gadget ↪ ℕ) (z : Fin copies → W.Hidden position)
local notation3 "tags" => (W.bundle (Gadget := Gadget) position copies z).tags
local notation3 "pred" => fun c => W.seedBirthPredicate position tag siteID edgeID portID c z

omit [NeZero D] in
/-- All the sparse programs installed on the grouped source grid model the
true bundled tags on the original row-major cable and port order. -/
theorem wiredSeedPrograms_tagModels :
    TagModels L₀ channels groups (wiredSeedPrograms W position tag siteID edgeID portID copies)
      tags number pred := by
  intro c a x
  exact ⟨W.seedTagRead position tag siteID edgeID portID channels groups c number z a x⟩

open BorderVNP.Epoch.Round
attribute [local instance] portFintype

variable {w : ℕ} (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)

local notation3 (prettyPrint := false) "a₀" => seedState S G d order position copies table words
local notation3 "states" => wiredSeedStatePrograms S W position tag siteID edgeID portID copies table words

/-- The saved initial machine, including its actual returned row names and
layer-zero finite-port enumeration, reads every hidden tuple correctly. -/
theorem wiredSeedStatePrograms_tagModels :
    TagModels (a₀).pack.layout (a₀).rows.edge groups states tags number pred := by
  let outer := portFintype (k := fan S) (b := 0) (P := Fin tiles)
  have actual := wiredSeedPrograms_tagModels W position tag siteID edgeID portID copies number z
  have changed := TagModels.changePrivate (Fin.fintype tiles) outer L₀ channels groups
    (wiredSeedPrograms W position tag siteID edgeID portID copies) tags number pred actual
  exact @TagModels.renumber _ _ _ _ outer _ _ _ L₀ channels groups states tags number pred _ _ changed (a₀).rows.edge groups
    (congrArg Shortening.PublicCapacity.Shape.edges (gridShape_zero S d)) rfl
    (seedState_rows S G d order position copies table words).2 (fun _ => rfl)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomInstalledFine.lean
section

/-! # Fine wire reads in an installed, retained original box

Reading the beginning of a physically completed copy recovers the exact
concatenation of its hidden fine wires and its supplied fine ports. The later
site-prefix installation and the compact report suffix preserve this read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

/-- Each true fine address is below the original copy stride. -/
theorem Slab.fine_room (s : Slab) (k : Fin (s.guessed+s.supplied)) : k.val < s.stride :=
  k.isLt.trans_le (s.fineFits.trans (by simp only [Slab.stride,Slab.orig,bottomStride]; omega))

/-- At an original fine-wire address the full copy completion reads the true
guessed or supplied bit, independent of its other padding and reports. -/
theorem Slab.complete_fine (s : Slab) (guess : Fin s.guessed → Bool) (supplied : Fin s.supplied → Bool)
    (input : Fin s.incoming → Bool) (report : Fin s.used → Bool) (k : Fin (s.guessed+s.supplied)) :
    s.complete guess supplied input report ⟨k.val,s.fine_room k⟩ = (finSumFinEquiv.symm k).elim guess supplied := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective k
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl j =>
    change s.complete guess supplied input report ⟨j.val,_⟩ = guess j
    simp only [Slab.complete,dite_eq_left j.isLt]
  | inr j =>
    change s.complete guess supplied input report ⟨s.guessed+j.val,_⟩ = supplied j
    have h : ¬ s.guessed+j.val < s.guessed := by omega
    simp only [Slab.complete,dite_eq_right h,dite_eq_left (Nat.add_lt_add_left j.isLt s.guessed),
      Nat.add_sub_cancel_left]

end Packing.BottomReports

namespace Packing.Inherited.Placement

open Crossing CellSparse CellAddresses BottomReports GridBoxes CellMacro
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {ext : P → ℕ} (N : Network D P ext)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site) (hs : ∀ v,(state v).incoming = incoming N v)
    (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (work : Work N cell c state)

local notation "aux₀" => Site.size ∘ state
local notation "installed₀" => install N cell c siteID edgeID portID state hs g x work
local notation "bank₀" => bank N cell c aux₀ g installed₀ x

/-- Reading a fine wire in a real installed cell equals the hidden/supplied
value from the canonical original copy, at the row-major absolute address. -/
theorem installed_fine_at (v : {v : N.Site // cell v = c}) {a : Site} (p : a.Retention (state v.val))
    (s : Slab) (copies : ℕ) (size : a.work = copies*s.stride) (birth : Fin a.work → Bool)
    (termInput : Fin (state v.val).incoming → Bool) (complete : work v = p.complete termInput birth)
    (guess : Fin copies → Fin s.guessed → Bool) (supplied : Fin copies → Fin s.supplied → Bool)
    (inputs : Fin copies → Fin s.incoming → Bool) (reports : Fin copies → Fin s.used → Bool)
    (image : ∀ i k, birth ((finProdFinEquiv (i,k)).cast size.symm) =
      s.complete (guess i) (supplied i) (inputs i) (reports i) k)
    (i : Fin copies) (k : Fin (s.guessed+s.supplied)) (tail : List Bool) :
    lookup (bank₀++tail) (siteBase N cell c siteID aux₀ v+i.val*s.stride+k.val) =
      (finSumFinEquiv.symm k).elim (guess i) (supplied i) := by
  let lane : Fin s.stride := ⟨k.val,s.fine_room k⟩
  let j : Fin a.work := (finProdFinEquiv (i,lane)).cast size.symm
  have hj : j.val = i.val*s.stride+k.val := by change k.val+s.stride*i.val = _; ac_rfl
  rw [Nat.add_assoc,← hj]
  apply (installed_birth_at N cell c siteID edgeID portID state hs g x work v p termInput birth complete j tail).trans
  exact (image i lane).trans (s.complete_fine (guess i) (supplied i) (inputs i) (reports i) k)

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBottomSeedPhysicalBits.lean
section

/-! # Exact fine prefix of a physically passing bottom-site occurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Diagonal.CellEntries Site.Programs
open private bits_right from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

/-- A retained checker presents the original public input immediately after
the original work. Each valid address reads the corresponding actual birth lane. -/
theorem birthBank_input {D ne np : ℕ} {P : Type} [Fintype P] {bitsP : P → ℕ}
    (N : Network D P bitsP) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np) (v : N.Site)
    (p : Lineage (Inherited.incoming N v)) (x : PowerInput N) (work : Fin p.birth.work → Bool) (j : Fin p.birth.incoming) :
    let current := inputWords N edges ports v (fun u => x.edges u.val) (fun u => x.ports u.val) ∘ Fin.cast p.size
    bits work (p.retention.readInput current) (p.birth.work+j.val) = birthInput N edges ports v p x j.val := by
  intro current
  refine (bits_right work (p.retention.readInput current) j).trans ?_
  simp only [birthInput,extendWork,dite_eq_left j.isLt,current]

end Packing.Inherited.Site.Lineage

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

/-- Equality of deck tiles in the named native fine slab. -/
noncomputable local instance birthBitEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position
local notation "h₀" => seedChannelWidth n r q depth
variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2)) {copies : ℕ} (a : PowerInput ((wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => GridHosts.inputBlockWidth r n q depth) order copies))
    (birthBank bank : ℕ → Bool) (base : ℕ) (i : Fin copies) (z : W.Hidden position)
local notation "slab" => W.seedSlab position code sites edges ports c
local notation "wide₀" => BottomRepeat.wide grouped₀ copies
local notation "slice₀" => copyInput (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "idx₀" => publicIndex net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position) edges ports channels groups c
local notation "input₀" => inputWords wide₀ channels groups c (fun e => PowerInput.edges a (Subtype.val e)) (fun p => PowerInput.ports a (Subtype.val p))

/-- A real checked copy's original fine bits consist of its free hidden choices
and the physically tied inputs of that same copy. Here the full restored input
may depend on the retained site and on the particular cube path. -/
theorem seedCopyInput_physicalBits
    (suffix : ∀ j : Fin (incoming wide₀ c), birthBank (copies*(slab).stride+j.val) = input₀ j)
    (window : ∀ j : Fin (slab).stride, bank (base+i.val*(slab).stride+j.val) = birthBank (i.val*(slab).stride+j.val))
    (guesses : ∀ j : Fin (slab).guessed, birthBank (i.val*(slab).stride+j.val) = ((guessedWords net₀ owner₀ c edges).symm (z c)) j)
    (reported : Fin (slab).used → Bool)
    (checks : (slab).Checks (fun j => birthBank (i.val*(slab).stride+j))
      (fun j => slice₀ copies (slab).stride birthBank i (idx₀ j)) (slice₀ copies (slab).stride birthBank i) reported)
    (j : Fin (stride net₀ owner₀ c)) :
    bank (base+i.val*(slab).stride+j.val) = physicalBits owner₀ position z packing₀ edges ports c
      (fun u => (W.seedCopyInput position a i).edges u.val) (fun u => (W.seedCopyInput position a i).ports u.val) j := by
  have boundary (k : Fin (slab).supplied) : slice₀ copies (slab).stride birthBank i (idx₀ k) =
      scalarFine net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position)
        edges ports channels groups c copies input₀ i k := suffix _
  have fine := W.seedCopyInput_fine position a i edges ports channels groups c
  refine (window ⟨j.val,(slab).fine_room j⟩).trans ?_
  obtain ⟨g,rfl⟩ := (finSumFinEquiv (m := guessedSize net₀ owner₀ c) (n := suppliedSize net₀ owner₀ c)).surjective j
  rcases g with k | k
  · simpa only [physicalBits,copyBits,finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl,finSumFinEquiv_apply_left,Fin.val_castAdd] using guesses k
  · simp only [physicalBits,copyBits,finSumFinEquiv_apply_right,finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr,Fin.val_natAdd]
    exact (checks.1 k).trans ((boundary k).trans (congrFun fine k))

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPassingSeedCopy.lean
section

/-! # Recovering the fine seed bits from a passing original site's report

The birth checker and the physical row suffix together supply the original
copy's forced operands and its surviving fine tag. The original incidence
suffix is stated separately so that it can be obtained along the attained
history and exterior path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open DiagonalTallyCellReports
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

/-- The native bottom grid uses decidable equality of its physical deck vertices. -/
noncomputable local instance passingSeedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position
local notation "h₀" => seedChannelWidth n r q depth
variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2)) {copies : ℕ} (a : PowerInput ((wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => GridHosts.inputBlockWidth r n q depth) order copies))
    (physicalBank : ℕ → Bool) (slot base : ℕ) (z : Fin copies → W.Hidden position)
local notation "slab" => W.seedSlab position code sites edges ports c
local notation "wide₀" => BottomRepeat.wide grouped₀ copies
local notation "slice₀" => copyInput (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "idx₀" => publicIndex net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position) edges ports channels groups c
local notation "input₀" => inputWords wide₀ channels groups c (fun e => PowerInput.edges a (Subtype.val e)) (fun p => PowerInput.ports a (Subtype.val p))


local notation "fs" => W.nativeFactors position code sites edges ports c
local notation "pr" => W.seedBorn position code sites edges ports channels groups c
local notation "cap₀" => seedSiteCapacity n r q depth

/-- Concrete checked birth and cell-report data for one original routed site. -/
structure SeedSourceReceipt (copies base : ℕ) (layout : Slab) (birth : Site) (factors : List Factor)
    (bundle : ReportBundle) (physicalBank : ℕ → Bool) (guess : Fin copies → Fin layout.guessed → Bool)
    (l : ReportLayout) where
  /-- Birth work followed by the site's reconstructed incidence suffix and reports. -/
  birthBank : ℕ → Bool
  /-- Original report-start address in the birth view. -/
  cursor : ℕ
  /-- Actual local box rows on which the supplemental validity check runs. -/
  boxes : List (List Factor)
  /-- Physical cell report containing this original bundle. -/
  out : ReportCell l
  /-- Other bundles preceding this original bundle in the actual cell. -/
  before : List ReportBundle
  /-- Other bundles following this original bundle in the actual cell. -/
  after : List ReportBundle
  /-- The reported cell carries the exact source and both chronological neighbors. -/
  sequence : out.bundles = before ++ bundle :: after
  /-- All physically emitted suffix bits occupy their reported address. -/
  tape : ∀ k < out.bits.length, physicalBank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false
  /-- The source's actual work window is the offset-zero birth region for each copy. -/
  window : ∀ (i : Fin copies) (j : Fin layout.stride), physicalBank (base+i.val*layout.stride+j.val) = birthBank (i.val*layout.stride+j.val)
  /-- Each marked report read uses its own rank and copy in the final cell suffix. -/
  use : ∀ (i : Fin copies) (rank : Fin (count factors)), birthBank (cursor+rank.val*copies+i.val) =
    physicalBank (out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum+rank.val*copies+i.val)
  /-- The original guessed words encode the chosen hidden assignment. -/
  guesses : ∀ (i : Fin copies) (j : Fin layout.guessed), birthBank (i.val*layout.stride+j.val) =
    guess i j
  /-- The actual original birth observations pass. -/
  seen : (birth.observe birthBank).isSome = true
  /-- All rebased marked operand rows agree with their checked physical box entries. -/
  rows : ∀ row ∈ reportRows base layout.orig layout.capReport copies
    (out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum) factors,
    row.Valid boxes physicalBank

/-- The report receipt at the actual wired seed program, grammar marks and
original hidden fine assignment of this physical source. -/
noncomputable abbrev PassingSeedSource (l : ReportLayout) :=
  SeedSourceReceipt copies base (slab) (pr copies) fs
    (W.seedUseBundle position code sites edges ports channels groups c slot base copies physicalBank)
    physicalBank (fun i => (guessedWords net₀ owner₀ c edges).symm (z i c)) l

/-- Actual reported work lanes and the passing fine verifier are recovered
simultaneously on every copy of this original host. -/
theorem seedPassingCopy {Gadget : Type} {l : ReportLayout}
    (source : W.PassingSeedSource position code sites edges ports channels groups c physicalBank slot base z l)
    (suffix : ∀ j : Fin (incoming wide₀ c), source.birthBank (copies*(slab).stride+j.val) = input₀ j)
    (i : Fin copies) :
    (∀ j : Fin (stride net₀ owner₀ c), physicalBank (base+i.val*(slab).stride+j.val) =
      physicalBits owner₀ position (z i) packing₀ edges ports c
        (fun e => (W.seedCopyInput position a i).edges e.val) (fun p => (W.seedCopyInput position a i).ports p.val) j) ∧
    (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z i)) (W.seedCopyInput position a i).edges
      (W.seedCopyInput position a i).ports c ≠ 0 := by
  obtain ⟨forced,pass⟩ := (W.seed_physical_iff (Gadget := Gadget) position code sites edges ports channels groups c
    slot base copies source.cursor source.birthBank physicalBank source.boxes source.out source.before source.after z
    source.sequence source.tape source.window source.use source.guesses).mp ⟨source.seen,source.rows⟩
  refine ⟨W.seedCopyInput_physicalBits position code sites edges ports channels groups c a source.birthBank physicalBank base
    i (z i) suffix (source.window i) (source.guesses i) (fun k => source.birthBank (source.cursor+k.val*copies+i.val)) (forced i),?_⟩
  obtain ⟨he,hp⟩ := W.seedCopyInput_checkerWords position code sites edges ports channels groups c a source.birthBank i suffix
  intro zero
  exact pass i ((congrArg₂ (W.seedTags (Gadget := Gadget) position (z i) c) he hp).trans zero)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedNativeDemandIntervals.lean
section

/-! # Physical directed interval reads on the same history-only packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical Cube.NativeIntervals
open scoped Classical

/-- Every sparse chooser return aligned to these cable addresses uses the
history's fixed increasing enumeration, even across empty address slots. -/
theorem cableOrder_eq_of_aligned {D C ne : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
    (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin ne) (aligned : ∀ e, row (ord e) = edge e.val) :
    ord = cableOrder N cell edge := by
  let occupied := Finset.univ.map ((Function.Embedding.subtype (fun e : N.Edge => cell (N.src e) ≠ cell (N.dst e))).trans edge)
  have size : occupied.card = Fintype.card (N.CrossingEdge cell) := by simp [occupied]
  have unique (o : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
      (s : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin ne) (agree : ∀ e, s (o e) = edge e.val) :
      s = occupied.orderEmbOfFin size := by
    apply Finset.orderEmbOfFin_unique' size
    intro i
    obtain ⟨e,rfl⟩ := o.surjective i
    rw [agree]
    exact Finset.mem_map.mpr ⟨e,Finset.mem_univ _,rfl⟩
  obtain ⟨r,stored⟩ := cableOrder_stored N cell edge
  have same : row = r := (unique ord row aligned).trans (unique _ r stored).symm
  subst r
  exact Equiv.ext fun e => row.injective ((aligned e).trans (stored e).symm)

variable {D C np r : ℕ} {P Team K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (l : NativeIntervals.Layout)
    (edge : N.Edge ↪ Fin l.count) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds)
    (cube : FixedCube K) (teams : Fin (r+1) ≃ Team) {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width
variable (budget : PackedLabelBudget N cell (receiver N cell edge port dir old live gap bounds)
    (fun i : Fin (rows N cell edge port dir old live gap).length => (rows N cell edge port dir old live gap)[i.val].width)
    volume cap (d^(cube.pred+1)))
local notation3 (prettyPrint := false) "packet₀" => packet N cell edge port dir old live gap bounds cube teams hd budget

/-- Both physical end labels and the exact offset stored by the prefix scan
are the address of the very packet used in the signed expansion. -/
theorem packet_interval {before mem : ℕ → ℕ} (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
    (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count) (aligned : ∀ e, row (ord e) = edge e.val)
    (code : Fin C ↪ ℕ) (enc : Label (cube.pred+1) d ↪ Fin l.alphabet)
    (physical : PhysicalRows N cell l before ord row code (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd) enc)
    (image : l.Image before l.count mem) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let s := (packet₀).slot ⟨e,j⟩
    l.key before (edge e.val) = pairCode enc s.1 ∧ s.2.val = mem (l.ordinals+(edge e.val).val)+j.val := by
  obtain rfl := (cableOrder_eq_of_aligned N cell edge ord row aligned).symm
  rw [←aligned e]
  exact PhysicalRows.meanPackedSlot recv cost (List.finRange C) (List.nodup_finRange _) (by ext; simp)
    hd cube.block_pos budget physical image e j

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end
