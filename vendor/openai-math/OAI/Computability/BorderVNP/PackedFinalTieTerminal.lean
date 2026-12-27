-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedFrozenTapePreTransport
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.PackedCompilerRows
import OAI.Computability.BorderVNP.PackedFieldBoundSites
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
import OAI.Computability.BorderVNP.PackedSubdivisionCompilerRows
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
import OAI.Computability.BorderVNP.PackedInheritedWorkJointImage
import OAI.Computability.BorderVNP.PackedInheritedWorkPortPath
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.PackedInheritedWorkSave
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover

-- OAI/Computability/BorderVNP/PackedFrozenHookSection.lean
section

/-! # Executable terminal-hook section on a sewn successor

A single physical tile capacity and a bound on the predecessor's bin populations
cover every immutable profile prefix and clipped hook address, even for empty
clipped bands. The compiled tape contributes its exact hook suffix at terminals
and the empty list at all other successor sites.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

private noncomputable abbrev dense := densePack p slot
private noncomputable abbrev which := CutCircuit.denseBin p.layout slot bin
private noncomputable abbrev priorID := CutCircuit.denseRows p.layout slot
private noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (dense p slot) (which p slot bin) perm)
private noncomputable abbrev G := (output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q).layout
variable (oldSite : (dense p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (G perm e p slot bin positive first q).Site → Fin C)
variable (aux : (G perm e p slot bin positive first q).Site → ℕ)

local notation3 "p₀" => dense p slot
local notation3 "b₀" => which p slot bin
local notation3 "old₀" => priorID p slot
local notation3 "or₀" => orient p slot positive
local notation3 "G₀" => G perm e p slot bin positive first q
local notation3 "sID" => siteRows e p₀ oldSite seed
local notation3 "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

/-- Actual terminal hook suffix of a sewn site, empty at each other site kind. -/
noncomputable def records (v : (G₀).Site) : List Record :=
  match v with
  | .inr ⟨a,.inr (.inl t)⟩ => InheritedProfile.hookRows e p₀ b₀ perm or₀ first q a sID eID portID
      (fun a => (binCode a).val) t
  | _ => []

/-- The numerical room shared by the main seed packet emitter and the independent
hook suffix. The latter's clipped ordinal can reach the entire original bin count. -/
noncomputable def sourceRoom (e : PaidIdentity K D m) (first : Fin D × Bool) (M B : ℕ) : ℕ :=
  BankJoint.addressCoefficient e first*(BankCharges.bound e*M+M+1)+B

omit [NeZero D] in
/-- The one public numerical bound supplies both emitter fits and unit-tag room. -/
theorem sourceRoom_fits (M B : ℕ) (hf : sourceRoom e first M B < 2^w) :
    BankJoint.addressCoefficient e first*(BankCharges.bound e*M+M+1) < 2^w ∧
      BankCharges.bound e*M+M+B < 2^w ∧ 1 < 2^w := by
  have hpos : 0 < BankJoint.addressCoefficient e first := by unfold BankJoint.addressCoefficient; omega
  have hle := Nat.le_mul_of_pos_left (BankCharges.bound e*M+M+1) hpos
  unfold sourceRoom at hf
  omega

/-- One physical receipt on the genuine saved precursor and sewn successor.
Population widths, profile histogram entries, edge occupancy and stable
addresses are all observations of the concrete input assignment. -/
structure SourceData (x : σ → Bool) (prior payload : (p₀).layout.Site → ℕ) (M B : ℕ) : Prop where
  /-- Real predecessor bin labels, occupied slots and their widths. -/
  population : PublicPopulation.Represents pop p.layout bin slot binCode x
  /-- Width of each actual old cable. -/
  widths : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z
  /-- Simultaneous upper bound on actual old bin populations. -/
  bins : ∀ a,count p.layout bin a ≤ B
  /-- Actual successor owner, incidence and width columns. -/
  geometry : Represents G₀ cell aux sID eID portID F x
  /-- Every successor edge and only a true successor edge is enabled. -/
  enabled : ∀ k,x (occupied k) = true ↔ k ∈ Set.range eID
  /-- Both the per-seed multiplicity and each accepted histogram component. -/
  histogram : ∀ a i,value (fun k => counts.eval x (a,i,k)) = i.elim (blocks (p₀).layout b₀ perm m a) (q a).val
  /-- Expanded record capacity on each actual successor tile. -/
  capacity : ∀ c,localRecords G₀ true (Sum.elim prior (fun _ => 0))
    (Sum.elim payload (fun z => bankUses e (blocks (p₀).layout b₀ perm m z.1) (q z.1).val z.2))
    (fun v => cell v = c) ≤ M
  /-- The fixed word width covers the intrinsic profile fields and the old clipped ordinal. -/
  room : sourceRoom e first M B < 2^w

/-- The native frozen hook program defines a physical section of the whole successor
under its actual named site embedding. -/
theorem successor_section (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (prior payload : (p₀).layout.Site → ℕ) (M B : ℕ)
    (data : SourceData pop binCode perm e seed F counts occupied p slot bin positive first q oldSite portID cell aux
      x prior payload M B) :
    (schema old D w).Section ((asTape (native e seed F counts cut occupied)).eval x)
      ((sID).trans (F.sites.trans Fin.valEmbedding))
      (records binCode perm e seed p slot bin positive first q oldSite portID) := by
  obtain ⟨_,room,hone⟩ := sourceRoom_fits e first M B data.room
  have hin (v : (G₀).Site) : incoming G₀ v < 2^w := by
    have h := incoming_le_cap e p₀ b₀ perm or₀ first q cell prior payload M data.capacity v
    exact h.trans_lt (by omega)
  constructor
  · intro r _ active
    exact owners e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
      data.geometry data.enabled r active
  · intro v
    change SiteShape e p₀ S at v
    rcases v with oldV | ⟨a,(_ | t | ⟨i,v⟩)⟩
    · exact at_other e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
        data.geometry data.enabled (.inl oldV) (by intro _ _ h; cases h)
    · apply at_other e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
        data.geometry data.enabled (.inr ⟨a,.inl ()⟩)
      intro b t h
      have he := congrArg (fun x : Σ _ : S, TemplateSite e => x.2) (Sum.inr.inj h)
      cases he
    · apply saved_at_terminal pop binCode perm cut e seed F counts occupied p slot bin positive first q oldSite portID cell aux
        hc x data.population (fun b => (data.bins b).trans_lt (by omega)) data.widths data.geometry hin data.enabled
        a t hone (data.histogram a none)
      intro z
      let src := decide (or₀ z.val = t.2)
      let side := if src then or₀ z.val else !(or₀ z.val)
      have hd := (hook_fields e p₀ b₀ perm or₀ first q (fun a => (binCode a).val) a t.1 z src).2.1
      have hi := seed_slab_le e p₀ b₀ perm or₀ first q cell prior payload M data.capacity a (.inr (.inl (t.1,side)))
      have hc' : count (p₀).layout b₀ (perm t.1 a) ≤ B :=
        (CutCircuit.dense_count p.layout slot bin (perm t.1 a)).le.trans (data.bins _)
      rw [hd]
      exact (Nat.add_le_add hi hc').trans_lt room
    · apply at_other e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
        data.geometry data.enabled (.inr ⟨a,.inr (.inr ⟨i,v⟩)⟩)
      intro b t h
      have he := congrArg (fun x : Σ _ : S, TemplateSite e => x.2) (Sum.inr.inj h)
      cases Sum.inr.inj he

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankHookWordRoom.lean
section

/-! # Hook address room at every selected inner node

At each node the measured population constant depends on its prepared bins.
The sum of the finitely many node coefficients is fixed before the input and
processor counts. The expanded bank bound at the selected horizon controls
both the scaled hook addresses and the doubled successor extent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Packing Packing.Inherited Packing.InheritedBank Packing.CoverScale
open Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The explicit physical hook address bound at every selected shortening node. -/
def Compiled.HookRoom (S : SiteSchedule e) (T w B : ℕ) : Prop :=
  ∀ t < T, ∀ i : Fin S.rounds,
    let b := widthBudget S (S.publicProgramFactor^t*B) i.val
    HookTape.sourceRoom e (0,false) (loadMultiplier e*(S.source.pattern i).record*S.fanIn*b)
      ((measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose*
        ((S.source.pattern i).record*S.fanIn*b)) < 2^w

private theorem sourceRoom_scaled_le (a b T : ℕ) :
    HookTape.sourceRoom e (0,false) (a*T) (b*T) ≤ HookTape.sourceRoom e (0,false) a b*(T+1) := by
  let extra := BankJoint.addressCoefficient e (0,false)*(BankCharges.bound e*a+a+T)+b
  exact (Nat.le_add_right (HookTape.sourceRoom e (0,false) (a*T) (b*T)) extra).trans_eq
    (by dsimp only [extra, HookTape.sourceRoom]; ring)

private theorem fixed_factor_word_fit {n r A M : ℕ} (hr : 1 ≤ r) (ha : A ≤ n) (hm : M ≤ n) :
    A*(M+1) < 2^(60*logWidth r n) := by
  have fits := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  calc
    A*(M+1) < 2^logWidth r n*(M+1) := Nat.mul_lt_mul_of_pos_right (ha.trans_lt fits) (Nat.succ_pos _)
    _ ≤ 2^logWidth r n*2^logWidth r n := Nat.mul_le_mul_left _ (hm.trans_lt fits)
    _ = 2^(logWidth r n+logWidth r n) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The native hook source and twice the successor budget fit the selected word at
every stage of every active epoch, using the original seed multiplicity and epoch count. -/
theorem eventually_calibrated_hook_word_room {a x : ℕ} (s : EpochScales S a x) (dim : 1 ≤ a)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      ∀ t < epochs (s.τ : ℝ) n, ∀ i : Fin S.rounds,
      let B := initialMass (D := D) n r d (width n (s.α : ℝ)) headerFactor
      let bound := widthBudget S (S.publicProgramFactor^t*B)
      let step := (S.source.pattern i).record*S.fanIn
      HookTape.sourceRoom e (0,false) (loadMultiplier e*(S.source.pattern i).record*S.fanIn*bound i.val)
          ((measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose*
            (step*bound i.val)) < 2^(60*logWidth r n) ∧
        2*bound (i.val+1) < 2^(60*logWidth r n) := by
  let V (i : Fin S.rounds) := (measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin)
    e S.saving).choose
  let step (i : Fin S.rounds) := (S.source.pattern i).record*S.fanIn
  let bank (i : Fin S.rounds) := loadMultiplier e*(S.source.pattern i).record*S.fanIn
  let coefficient (i : Fin S.rounds) := HookTape.sourceRoom e (0,false) (bank i) (V i*step i)
  obtain ⟨ω, hω, caps⟩ := eventually_calibrated_bank_word_room S s dim headerFactor
  refine ⟨ω, hω, ?_⟩
  filter_upwards [caps, eventually_ge_atTop (∑ i, coefficient i), eventually_ge_atTop 1] with n room hcoeff hn
  intro r hr maxR d hd t ht i B bound
  let T := epochs (s.τ : ℝ) n
  let M := S.publicProgramFactor^T*B
  have cap : 7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) := (room r hr maxR d hd).2
  have child : bound i.val ≤ M := widthBudget_horizon S B ht i.isLt.le
  have next : bound (i.val+1) ≤ M := widthBudget_horizon S B ht i.isLt
  have rounded : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num : (1/5:ℝ) ≤ 1))
  have total : M ≤ n := (Nat.le_mul_of_pos_left _ (by decide : 0 < 7)).trans (cap.1.trans rounded)
  have coeff := (Finset.single_le_sum (f := coefficient) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hcoeff
  constructor
  · change HookTape.sourceRoom e (0,false) (bank i*bound i.val) (V i*(step i*bound i.val)) < _
    rw [← Nat.mul_assoc (V i)]
    exact (sourceRoom_scaled_le (e := e) (bank i) (V i*step i) (bound i.val)).trans_lt
      (fixed_factor_word_fit hr coeff (child.trans total))
  · exact (Nat.mul_le_mul (by decide : 2 ≤ 7) next).trans_lt cap.2

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkPrepFrame.lean
section

/-! # Compiling the subdivision's two width columns for a whole tuple of children -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.Prep

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressViews
open scoped Classical

variable {s : Shape} {V E w n : ℕ} (extra : ℕ) (hv : V = (s.subdivide extra).sites)
variable {σ B : Type} [Fintype σ]
variable (previous : Fin s.sites × Fin w → σ) (endpoint : Inputs B V E w w → σ)
variable (p : Ports n) (fit : V ≤ 2^w)

/-- Alias each original full extent, and introduce the shared zero for the inserted and
reserved sites. Transport the result to the stage's scheduled site rectangle. -/
noncomputable def workTable : Frame (σ ⊕ Bool) (Fin V × Fin w) :=
  (subdivision extra (Frame.initial (Sum.inl ∘ previous))).select fun z => (Fin.cast hv z.1,z.2)

private abbrev fields := TerminalCells.endpointFields fit endpoint p.host p.width

/-- One physical child's work and full extent. The width adder takes its incidence
area from the actual newly subdivided endpoint directory. -/
noncomputable def cell : Frame σ (Fin V × Bool × Fin w) :=
  (exists_directory (fields endpoint p fit) (workTable extra hv previous)).choose.subst (constants σ)

/-- Complete row cost, including the virtual endpoint sort and the row additions. -/
noncomputable def charge (V E n w : ℕ) :=
  6 + gateBound V E n V w w w + labelBound V E n w w +
    Fintype.card (View V E n V)*w*(60*w+16) + V*3*(100*(w+1)^2)

theorem cell_size : (cell extra hv previous endpoint p fit).size ≤ charge V E n w := by
  have hwork := subdivision_size extra (Frame.initial (Sum.inl ∘ previous : _ → σ ⊕ Bool))
  have hs := (exists_directory (fields endpoint p fit) (workTable extra hv previous)).choose_spec.1
  have hg := Views.frame_size (fields endpoint p fit)
  have hc := constants_size σ
  simp only [Frame.initial_size,zero_add] at hwork
  have h₀ : (workTable extra hv previous).size ≤ 1 := hwork
  simp only [cell,Frame.subst_size,charge]
  exact (Nat.add_le_add hc hs).trans (by omega)

variable {D : ℕ} {Q : Type} [Fintype Q] {bits : Q → ℕ} (N : Network D Q bits)
variable (sites : N.Site ↪ Fin V) (edges : N.Edge ↪ Fin E) (dummy : Fin E → N.Site) (ports : Q ↪ Fin n)
variable (x : σ → Bool) (programs : Site.Programs N)

/-- Reading the two generated rows at a named site gives the work or the full extent of
the actual installed program. Both words vanish on every vacant row. -/
theorem cell_covers
    (raw : Covers sites (fun v => (programs v).program.work) (workTable extra hv previous) ((constants σ).eval x))
    (ready : Represents N sites edges dummy (x ∘ endpoint)) (portOK : p.Reads N sites ports)
    (width : ∀ r, p.width r < 2^w) (room : ∀ v, (programs v).program.size < 2^w) (b : Bool) :
    Covers sites (fun v => if b then (programs v).program.size else (programs v).program.work)
      (column (cell extra hv previous endpoint p fit) b) x := by
  let fld := fields endpoint p fit
  let wrk := workTable extra hv previous
  let y := (constants σ).eval x
  have rep := TerminalCells.named_endpoints fit endpoint p.host p.width N sites edges dummy ports x ready
    portOK.attach portOK.size width portOK.hole
  have ⟨_,hw,he⟩ := (exists_directory fld wrk).choose_spec
  have res := directory_covers fld wrk N sites edges ports rep (fun v => (programs v).program)
    (fun v => (programs v).size) raw room (exists_directory fld wrk).choose (hw y) (he y)
  cases b
  · exact res.1.of_bits (fun _ _ => by simp only [cell,column,Frame.select_eval,Frame.subst_eval,fld,wrk])
  · exact res.2.of_bits (fun _ _ => by simp only [cell,column,Frame.select_eval,Frame.subst_eval,fld,wrk])

variable {k : ℕ} {Old : Type} [Fintype Old] [Fintype B]
local notation3 "old" => WithWidths Old s.sites w
local notation3 "geo" => SavedPins B V E w
local notation3 "allPins" => (Fin k × old) ⊕ (Fin k × geo)

variable (g : Frame (Fin k × Old) (Fin k × SavedPins B V E w))

/-- Read only the old extent of this child. Its geometric inputs are handled by the
common pass over the whole tuple. -/
def prevPin (i : Fin k) (z : Fin s.sites × Fin w) : allPins :=
  .inl (i,.inr (z.1,true,z.2))

/-- Newly computed cable pointer/width fields, selected from this child's geometric rows. -/
def endPin (i : Fin k) (z : Inputs B V E w w) : allPins := .inr (i,.inr (.inr z))

private noncomputable abbrev shapePass : Frame (Fin k × old) (Fin k × geo) :=
  g.subst (Frame.initial fun z => (z.1,.inl z.2))

private noncomputable abbrev children := fun i : Fin k => cell extra hv
  (prevPin (Old := Old) (B := B) (V := V) (E := E) i)
  (endPin (s := s) (Old := Old) i) p fit

/-- Evaluate the geometric subdivision just once, then compute both widths independently
on the endpoint table of each physical child. -/
noncomputable def batch : Frame (Fin k × WithWidths Old s.sites w)
    (Fin k × WithWidths (SavedPins B V E w) V w) :=
  let f := (exists_parallelFrames (children (Old := Old) (B := B) (E := E) (k := k) extra hv p fit)).choose
  (f.withInput.select (fun z => match z.2 with
    | .inl j => .inl (.inr (z.1,j))
    | .inr a => .inr ⟨z.1,a⟩)).subst (shapePass g).withInput

theorem batch_size : (batch extra hv p fit g).size ≤ g.size + 1 + k*charge V E n w := by
  let f := children (Old := Old) (B := B) (E := E) (k := k) extra hv p fit
  have h := (exists_parallelFrames f).choose_spec.1
  have each (i : Fin k) : (f i).size ≤ charge V E n w := cell_size ..
  have total : ∑ i, (f i).size ≤ k*charge V E n w := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  change ((exists_parallelFrames f).choose.withInput.select _ |>.subst (shapePass g).withInput).size ≤ _
  simp only [shapePass,Frame.subst_size,Frame.withInput_size,Frame.select_size,Frame.initial_size,zero_add]
  omega

variable (x' : Fin k × WithWidths Old s.sites w → Bool)

/-- The geometric assignment of each child in the augmented pre-frame. -/
theorem batch_geo (i : Fin k) (j : geo) : (batch extra hv p fit g).eval x' (i,.inl j) =
    g.eval (fun z => x' (z.1,.inl z.2)) (i,j) := by
  have eq : (Frame.initial (fun z : Fin k × Old => (z.1,Sum.inl z.2))).eval x' =
      fun z => x' (z.1,.inl z.2) := by funext z; exact Frame.initial_eval ..
  simp [batch,shapePass,Frame.subst_eval,eq]

/-- Each width pin belongs to the child whose incidence pass was evaluated on these
exact geometric outputs. -/
theorem batch_width (i : Fin k) (b : Bool) (r : Fin V) (j : Fin w) :
    (batch extra hv p fit g).eval x' (i,.inr (r,b,j)) =
      (cell extra hv (prevPin i) (endPin i) p fit).eval
        (Sum.elim x' (g.eval (fun z => x' (z.1,.inl z.2)))) (r,b,j) := by
  let f := children (Old := Old) (B := B) (E := E) (k := k) extra hv p fit
  let full := Sum.elim x' (g.eval (fun z => x' (z.1,.inl z.2)))
  have geom : (Frame.initial (fun z : Fin k × Old => (z.1,Sum.inl z.2))).eval x' =
      fun z => x' (z.1,.inl z.2) := by funext z; exact Frame.initial_eval ..
  have eq : (shapePass g).withInput.eval x' = full := by
    funext z
    cases z with
    | inl z => simp [full]
    | inr z => simp [full,shapePass,Frame.subst_eval,geom]
  have h := (exists_parallelFrames f).choose_spec.2 full i (r,b,j)
  simpa only [batch,Frame.subst_eval,Frame.select_eval,Frame.withInput_eval_inr,eq] using h

end Packing.Inherited.WorkWords.Prep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkPrep.lean
section

/-! # The work and extent computed at every true leaf of an outer compilation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "outer" => Pins S start shape w
local notation "child" => WithWidths (outer t) (Shape.sites (shape t)) w
local notation "leafPins" => WithWidths (stagePins 0) (V 0) w
local notation3 "leafData" => Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)

variable (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites) {n : ℕ} (p : WorkWords.Ports n) (fit : V 0 ≤ 2^w)

/-- The true batched subdivision, with the inherited work and its updated extent at each
scheduled site. The two static port arrays are shared by all children. -/
noncomputable def widthPre : Frame (Fin (fan S) × child) (Fin (fan S) × leafPins) :=
  Prep.batch (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre

theorem widthPre_size : (A.widthPre hv p fit).size ≤ A.pre.size + 1 + fan S*Prep.charge (V 0) (E 0) n w :=
  Prep.batch_size (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre

variable (y : Fin (fan S) → WithWidths (Pins S start shape w t) (shape t).sites w → Bool)

/-- Geometric pins from this common pass are the previously compiled subdivision pins. -/
theorem widthPre_geo (i : Fin (fan S)) (j : stagePins 0) :
    (A.widthPre hv p fit).eval (Function.uncurry y) (i,.inl j) = A.pre.eval (fun z => y z.1 (.inl z.2)) (i,j) :=
  Prep.batch_geo (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre (Function.uncurry y) i j

variable (rows : A.epoch.F.SiteRows)
variable (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
variable (old : ∀ i, Site.Programs (c i).val.pack.layout)
variable (port : WorkWords.Ports (rows.nPort 0))
local notation3 (prettyPrint := false) "a" => (A.epoch.run c).flat

/-- Attached exterior arguments have the same integer site address after the actual
subdivision. Their constant widths and zero padding also carry into its named leaves. -/
theorem widthPre_ports
    (portOK : ∀ i, port.Reads (c i).val.pack.layout (c i).val.rows.site (rows.ports 0))
    (i : Fin (fan S)) :
    port.Reads (a i).val.placed.pack.layout (a i).val.names.sites (rows.ports 0) := by
  have loc (z : Port (fan S) P t) :
      ((a i).val.names.sites ((a i).val.placed.pack.layout.attach z)).val =
        ((c i).val.rows.site ((c i).val.pack.layout.attach z)).val := by
    let atRow (u : Inner S start t V E cap w P bits 0) := (u.val.names.sites (u.val.placed.pack.layout.attach z)).val
    exact (congrArg atRow (congrFun (A.returned c).leaves i)).trans ((A.input c).originalSiteRow i z)
  exact ⟨fun z => ((portOK i).attach z).trans (loc z).symm,(portOK i).size,(portOK i).hole⟩

/-- The complete geometric result on the real named child. -/
theorem widthPre_assigned (geo : ∀ i, y i ∘ Sum.inl = (c i).val.words) (i : Fin (fan S)) :
    (fun j => (A.widthPre hv p fit).eval (Function.uncurry y) (i,.inl j)) = (a i).val.words := by
  have hc : (fun z : Fin (fan S) × outer t => y z.1 (.inl z.2)) = childWords c := by
    funext z
    exact congrFun (geo z.1) z.2
  funext j
  rw [A.widthPre_geo hv p fit y i j,hc]
  exact congrFun (A.epoch.initial c i) j

/-- Physical readback of both augmented pre-frame columns on every child of the actual
compiled epoch. The same bound and same fixed gate program handle all admissible tuples. -/
theorem widthPre_covers (geo : ∀ i, y i ∘ Sum.inl = (c i).val.words)
    (previous : ∀ i, WorkWords.Covers (c i).val.rows.site (fun v => (old i v).program.size) (assignedColumn true) (y i))
    (portOK : ∀ i, port.Reads (c i).val.pack.layout (c i).val.rows.site (rows.ports 0))
    (width : ∀ j, port.width j < 2^w)
    (room : ∀ i v, (A.epoch.installedPrivatePrograms rows c old i v).program.size < 2^w)
    (i : Fin (fan S)) (b : Bool) :
    WorkWords.Covers (a i).val.names.sites
      (fun v => let s := (A.epoch.installedPrivatePrograms rows c old i v).program; if b then s.size else s.work)
      (assignedColumn b) (fun j => (A.widthPre hv port fit).eval (Function.uncurry y) (i,j)) := by
  let g := A.pre.eval (fun z => y z.1 (.inl z.2))
  let x := Sum.elim (Function.uncurry y) g
  let readOld := Prep.prevPin (Old := outer t) (s := shape t) (V := V 0) (E := E 0) (w := w)
    (B := leafData) i
  let ep := Prep.endPin (s := shape t) (Old := outer t) (V := V 0) (E := E 0) (w := w)
    (B := leafData) i
  let prev := Frame.initial (Sum.inl (β := Bool) ∘ readOld)
  let aug := (constants _).eval x
  have oldRead : WorkWords.Covers (c i).val.rows.site (fun v => (old i v).program.size) prev aug :=
    (previous i).of_bits (fun r j => by
      rw [show prev.eval aug (r,j) = aug (.inl (readOld (r,j))) from Frame.initial_eval ..]
      rw [show aug = Sum.elim x id from constants_eval x]
      exact (Frame.initial_eval (fun z : Fin (shape t).sites × Fin w => (Sum.inr (z.1,true,z.2) : child))
        (y i) (r,j)).symm)
  have sub := A.installedWork_covers rows c old i hv prev aug oldRead
  have hc : (fun z : Fin (fan S) × outer t => y z.1 (.inl z.2)) = childWords c := by
    funext z
    exact congrFun (geo z.1) z.2
  have saved : (fun j => g (i,j)) = (a i).val.words := by
    dsimp only [g]
    rw [hc]
    exact A.epoch.initial c i
  let placed := (a i).val.placed
  let dir := (a i).val.names
  have ready : Shortening.PublicEndpoints.Represents placed.pack.layout dir.sites dir.cables dir.dummy (x ∘ ep) := by
    have eq : x ∘ ep = ((a i).val.words ∘ Sum.inr) ∘ Sum.inr := by
      funext j
      exact congrFun saved (.inr (.inr j))
    rw [eq]
    exact (a i).property.reads.geometry.names
  have hp := A.widthPre_ports rows c port portOK i
  have out := Prep.cell_covers ⌈S.budget/S.radius⌉₊ hv readOld ep port fit placed.pack.layout dir.sites dir.cables dir.dummy
    (rows.ports 0) x (A.epoch.installedPrivatePrograms rows c old i) sub ready hp width (room i) b
  apply out.of_bits
  intro r j
  simp only [assignedColumn,Frame.initial_eval,column,Frame.select_eval]
  exact Prep.batch_width (s := shape t) (B := leafData) ⌈S.budget/S.radius⌉₊ hv port fit A.pre
    (Function.uncurry y) i b r j

/-- The actual per-tile bank budget before subdivision pays for the extent of every
new leaf, including the previous tape and all of its new incident wires. -/
theorem widthPre_room {B : ℕ}
    (within : ∀ i, SiteCap (c i).val.route (Subdivision.publicProgramData (old i)) true B)
    (bound : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (i : Fin (fan S)) (v) :
    (A.epoch.installedPrivatePrograms rows c old i v).program.size < 2^w := by
  let leaf := A.epoch.view 0 ((A.epoch.run c).flat i)
  let pr := A.epoch.installedPrivatePrograms rows c old i
  let data := Subdivision.publicProgramData pr
  let tile := fun u => productAddress (S.level (offset S start t) 0) (leaf.site u)
  have cap := A.epoch.installedPrivatePrograms_bank_within rows c old true B within i (tile v)
  have loaded := InheritedBank.payload_incoming_le leaf.pack.layout data.prior data.payload v (fun u => tile u = tile v) rfl
  have size : (pr v).program.size ≤ data.payload v+incoming leaf.pack.layout v :=
    Nat.add_le_add (Nat.le_add_right _ _) (pr v).size.le
  exact size.trans_lt ((loaded.trans ((Nat.le_add_left _ 1).trans cap)).trans_lt bound)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenPrepRoom.lean
section

/-! # Width of the actual subdivision banks at a compiled epoch input

A retained bank stores the old site's entire program followed by the new incoming words.
At a relay the new incoming words are also part of the installed bank. The tracked
child capacity therefore pays for all three numerical guards of the frozen prep writer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.PhysicalEpochs Packing.Inherited Shortening.PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem raw_room {D d j np w : ℕ} {P K : Type} [Field K] [fin : Fintype P]
    {bits : P → ℕ} (outFin : Fintype P) {L δ : ℝ} {hδ : 0 < δ} {s : Shape}
    (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hδ)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L)
    (hl : j = d) (hp : init.pack = p) (hr : HEq init.routes r)
    (row : Rows s p.layout) (old : @Site.Programs D P fin bits p.layout) (ports : P ↪ Fin np)
    (fit : let orig := congrArg Pack.layout hp.symm
      let saved := congrArg (fun q => q.pack.layout) init.realizes.symm
      let raw := RowTrace.sameRows orig row
      let new := raw.siteRoutes init.routes δ
      let prior := @samePrivatePrograms D P fin bits _ _ orig old
      let sub := @Subdivision.subdividePrivatePrograms D _ _ np P outFin bits init.pack.layout
        (init.routes.routes δ) raw.edge new.edge ports (changePrivateInstance (fin := fin) (fin' := outFin) _ prior)
      let actual := @samePrivatePrograms D P outFin bits _ _ saved sub
      ∀ v, (actual v).program.size < 2^w) :
    (∀ v, @incoming D P fin bits p.layout v < 2^w) ∧ (∀ v, @incoming D P fin bits (r.subdivided δ).layout v < 2^w) ∧
      ∀ v, (old v).program.size + @incoming D P fin bits (r.subdivided δ).layout (.inl v) < 2^w := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst d; subst p
  obtain rfl := eq_of_heq hr
  rcases init with ⟨p,r,rfl⟩
  let new := row.siteRoutes r δ
  let sub := Subdivision.subdividePrivatePrograms p.layout (r.routes δ) row.edge new.edge ports old
  have bound (v) : (sub v).program.size < 2^w := fit v
  have retained (v) : (old v).program.size + incoming (r.subdivided δ).layout (.inl v) < 2^w :=
    bound (.inl v)
  refine ⟨?_,?_,retained⟩
  · intro v
    calc incoming p.layout v = (old v).program.incoming := (old v).size.symm
         _ ≤ (old v).program.size := Nat.le_add_left _ _
         _ < 2^w := (Nat.le_add_right _ _).trans_lt (retained v)
  · intro v
    calc incoming (r.subdivided δ).layout v = (sub v).program.incoming := (sub v).size.symm
         _ ≤ (sub v).program.size := Nat.le_add_left _ _
         _ < 2^w := bound v

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

set_option maxHeartbeats 1600000 in
/-- The real child tile capacity and the actual leaf word bound imply all three guards on
the raw route consumed by the selected prep writer, before it is renamed to its saved layout. -/
theorem prep_room (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) {B : ℕ}
    (childCap : ∀ i, SiteCap (c i).val.route (Subdivision.publicProgramData (old i)) true B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (i : Fin (fan S)) :
    (∀ v, incoming (c i).val.pack.layout v < 2^w) ∧
      (∀ v, incoming ((routes deep ht c i).subdivided S.radius).layout v < 2^w) ∧
      ∀ v, (old i v).program.size+incoming ((routes deep ht c i).subdivided S.radius).layout (.inl v) < 2^w := by
  let run := (A.returned c).run
  exact raw_room (P := Port (fan S) P t) (fin := portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0))
    (run.flat i).val.placed (run.initialSites i) (c i).val.pack (routes deep ht c i)
    (S.start_level (offset S start t)) (run.originalPack i) (run.originalRoutes i)
    (c i).val.rows (old i) (rows.ports 0) (A.widthPre_room rows c old childCap leafFit i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkCompiledTree.lean
section

/-! # The complete width-augmented tree on the selected machine's native histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords EnrichedOuter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

local notation "bounds" => boundaryShape S start
local notation "outer" => Boundary.Pins S start bounds w
local notation "aug" => (fun t => WithWidths (outer t) (Shape.sites (bounds t)) w)
local notation "sites" => (fun t j => Shape.sites (before S start t j))
local notation "edges" => (fun t j => Shape.edges (before S start t j))
local notation "inner" => (fun t j => WithWidths
  (S.source.StatePins S.last (S.high (offset S start t)) (sites t) (edges t) w j) (sites t j) w)
local notation "guesses" => Machine.Guess S start (fun _ _ => w)
local notation "admitted" => Admissible (Boundary.Good (S := S) (start := start) (bits := bits) (shape := bounds) (w := w) budget)

variable (C : Compiled bits deep budget cap w)

/-- The fixed batched subdivision and width-augmented source nodes on every active processor
rectangle. The outer return uses the minimizing frame of the same compilation. -/
structure WidthFrames (C : Compiled bits deep budget cap w) where
  /-- Subdivision frame that converts the width-augmented outer children to the inner leaf inputs. -/
  pre : ∀ t, t<T → Frame (Fin (fan S) × aug t) (Fin (fan S) × inner t 0)
  /-- Crossing-round circuits on the width-augmented inner states and their count pins. -/
  innerStep : ∀ t, t<T → Steps S.fanIn S.rounds (inner t) (Count S start t (fun _ => w))

variable {C} (frames : WidthFrames C)

/-- The native width-bearing outer circuit steps. Each step is one wrapped physical epoch. -/
noncomputable def WidthFrames.steps : Steps (fan S) T aug guesses :=
  fun t ht => (C.atLevel t ht).widthStep (frames.pre t ht) (frames.innerStep t ht)

variable (rows : ∀ t ht, (C.machine t ht).F.SiteRows) (number : e.Entry → ℕ)
    (invariant : ∀ t (a : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t), Site.Programs a.val.pack.layout → Prop)

/-- Local inner readback on the actual canonical word, and the numerical or placement
invariants needed by the succeeding subdivision. -/
def WidthFrames.InnerReads : Prop :=
  ∀ t (ht : t<T) (c : Fin (fan S) → admitted t) (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (y : Fin (fan S) → aug t → Bool),
    (∀ i, invariant t (c i) (old i) ∧ Boundary.WidthReads (c i).val (old i) (y i)) →
    ∀ q : (C.machine t ht).F.Hist ((C.machine t ht).run c).flat,
    let A := C.atLevel t ht
    let x := fun z : Fin (fan S) × aug t => y z.1 z.2
    invariant (t+1) (A.epoch.term c q) (A.epoch.privatePrograms (rows t ht) c old number q) ∧
    A.RootWidthReads (rows t ht) number c old q (A.widthRoot (frames.pre t ht) (frames.innerStep t ht) c q x)

private theorem transferChoice {α I : Type*} (program : α → Type*) (test : ∀ a : α, program a → I → Prop)
    {a b : ProfileSum α} (h : a=b) (p : ∀ q : b.Index, program (b.term q)) (z : b.Index → I)
    (ok : ∀ q, test (b.term q) (p q) (z q)) :
    ∀ q : a.Index, test (a.term q)
      ((Eq.mpr (congrArg (fun r : ProfileSum α => ∀ q : r.Index, program (r.term q)) h) p) q)
      (z (Equiv.cast (congrArg ProfileSum.Index h) q)) := by
  subst b; exact ok

variable {σ : Type} [Fintype σ] (base : Frame σ (Boundary.OuterWidthPins S start (boundaryShape S start) w 0)) (x : σ → Bool)
    (seed : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0) (old : Site.Programs seed.val.pack.layout)

/-- The output of the complete augmented circuit on each native packed histogram has
exact geometry and both named widths of its actual recursively installed programs. -/
theorem WidthFrames.pack_read (startRead : invariant 0 seed old ∧ Boundary.WidthReads seed.val old (base.eval x))
    (ok : frames.InnerReads rows number invariant) (n : ℕ) (hn : n ≤ T)
    (q : (packHistory seed C.machine.epoch n).Index) :
    Boundary.WidthReads ((packHistory seed C.machine.epoch n).term q).val
      (C.machine.historyPrivatePrograms rows number seed old n hn q)
      (output frames.steps n hn (repeatLeaf (fan S) base n) x (C.machine.packBits seed n hn q)) := by
  let read t (a : admitted t) (p : Site.Programs a.val.pack.layout) (y : aug t → Bool) :=
    invariant t a p ∧ Boundary.WidthReads a.val p y
  apply (C.machine.private_pack_output seed frames.steps rows number read base x old startRead ?_ n hn q).2
  intro t ht c programs y childRead
  let E := C.machine t ht
  let test (a : admitted (t+1)) (p : Site.Programs a.val.pack.layout) (g : guesses t → Bool) :=
    read (t+1) a p (fun j => (frames.steps t ht).eval (Sum.elim (fun z => y z.1 z.2) g) (.inl j))
  have hlocal (j : E.F.Hist (E.run c).flat) :
      test (E.term c j) (E.privatePrograms (rows t ht) c programs number j) ((E.run c).word E.room j) := by
    obtain ⟨inv,root⟩ := ok t ht c programs y childRead j
    exact ⟨inv,(C.atLevel t ht).widthStep_read (frames.pre t ht) (frames.innerStep t ht) (rows t ht) number c
      programs j (fun z => y z.1 z.2) (fun i => (childRead i).2) root⟩
  have he : C.machine.epoch t c = E.choice c := dite_eq_left ht
  exact transferChoice (fun a : admitted (t+1) => Site.Programs a.val.pack.layout) test he
    (E.privatePrograms (rows t ht) c programs number) ((E.run c).word E.room) hlocal

/-- In the flattened terminal network the same site directory indexes the work and complete
extent of the true terminal program at each host, and every vacant word is zero. -/
theorem WidthFrames.terminal_read
    (startRead : invariant 0 seed old ∧ Boundary.WidthReads seed.val old (base.eval x))
    (ok : frames.InnerReads rows number invariant) (q : (packHistory seed C.machine.epoch T).Index) :
    let a := ((packHistory seed C.machine.epoch T).term q).val
    let y := output frames.steps T le_rfl (repeatLeaf (fan S) base T) x (C.machine.packBits seed T le_rfl q)
    y ∘ Sum.inl = a.words ∧ ∀ b, WorkWords.Covers a.rows.flatten.site
      (fun v => let p := (C.machine.terminalPrivatePrograms rows number seed old q v).program
                if b then p.size else p.work) (assignedColumn b) y := by
  let h := frames.pack_read rows number invariant base x seed old startRead ok T le_rfl q
  exact ⟨h.geometry,h.covers⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkSelectedFrames.lean
section

/-! # The actual width-bearing gate families at every selected processor level -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.PhysicalEpochs EnrichedOuter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
variable (C : Compiled bits deep budget cap w) (p : WorkWords.Ports np) (port : P ↪ Fin np)
variable (ranges : WidthRanges S start T w)
/-- The single sequence of gates used by every history. The site rectangles and static
exterior-port columns depend on the schedule, before any histogram is supplied. -/
noncomputable def widthFrames : WidthFrames C where
  pre t ht := (C.atLevel t ht).widthPre rfl (p.outer S start t) (ranges.initial t ht)
  innerStep t ht := (C.atLevel t ht).program.widthSteps (p.outer S start t)
    (width_rectangle S deep ht) (ranges.successor t ht)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalNativeWidth.lean
section

/-! # Reading terminal program widths from the native profile broadcast

The terminal address exporter accepts the raw reserved broadcast and the
geometry columns. The work and extent projections read the same active
broadcast positions as the geometry guard. The projection introduces no gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open PackedHistoryCircuit PackedHistoryCircuit.Normalized
open Packing.Inherited.WorkWords VPVNP.VerifierNetwork
open scoped Classical

variable {X G Geo : Type} [Fintype X] [Fintype G] [Fintype Geo] {V w active reserve : ℕ}
    (hist : Frame (X ⊕ G) (WithWidths Geo V w ⊕ Unit)) (ord : G ≃ Fin active) (fit : active ≤ reserve)
local notation "Γ" => (X ⊕ Fin reserve) ⊕ Geo

/-- Project the chosen terminal width column and attach the reserved native
broadcast wires of each active chronological profile slot. -/
noncomputable def broadcastColumn (extent : Bool) : Frame Γ (Fin V × Fin w) :=
  (hist.select (fun j => .inl (.inr (j.1,extent,j.2)))).subst
    (Frame.initial (fun z => .inl (z.elim Sum.inl fun g => .inr ((ord g).castLE fit))))

@[simp] theorem broadcastColumn_size (extent : Bool) : (broadcastColumn hist ord fit extent).size = hist.size := by
  simp [broadcastColumn]

/-- The auxiliary input's numerical words are exactly the selected true
history values, regardless of the separate route outputs. -/
theorem broadcastColumn_read (extent : Bool) (x : X → Bool) (word : Fin reserve → Bool) (route : Geo → Bool) :
    (broadcastColumn hist ord fit extent).eval (Sum.elim (Sum.elim x word) route) =
      (assignedColumn extent).eval (fun j => hist.eval (Sum.elim x (readProfile ord fit word)) (.inl j)) := by
  have plug : (Frame.initial (fun z : X ⊕ G => (Sum.inl (z.elim Sum.inl fun g => .inr ((ord g).castLE fit)) : Γ))).eval
      (Sum.elim (Sum.elim x word) route) = Sum.elim x (readProfile ord fit word) := by
    funext z; cases z <;> simp [readProfile]
  funext j
  simp only [broadcastColumn,Frame.subst_eval,plug,Frame.select_eval,assignedColumn,Frame.initial_eval]

/-- Both occupied rows and vacant slots are preserved on the actual decoded
chronological histogram. -/
theorem broadcastColumn_covers {U : Type*} (id : U ↪ Fin V) (size : U → ℕ) (extent : Bool)
    (x : X → Bool) (word : Fin reserve → Bool) (route : Geo → Bool) {g : G → Bool}
    (native : readProfile ord fit word = g)
    (read : Covers id size (assignedColumn extent) (fun j => hist.eval (Sum.elim x g) (.inl j))) :
    Covers id size (broadcastColumn hist ord fit extent) (Sum.elim (Sum.elim x word) route) := by
  constructor
  · intro u
    simpa only [broadcastColumn_read,native] using read.live u
  · intro i hi
    simpa only [broadcastColumn_read,native] using read.hole i hi

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkNamed.lean
section

/-! # The true width and port image of the fixed named node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 (prettyPrint := false) "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w
local notation3 (prettyPrint := false) "Pins" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin) (src.asPath.depth last high) e.count (fun _ => w)
local notation3 (prettyPrint := false) "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1)=siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

variable (seeds : ∀ i : Fin b, (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1))) → ℕ) (number : e.Entry → ℕ) (bound : ℕ → ℕ)
variable (base : (PortTable.mk np leaf header).Widths bits w) (positive : ∀ i : Fin b, 0 < bound i.val)
variable (growth : ∀ i : Fin b, loadMultiplier e*(src.pattern i).record*k*bound i.val ≤ bound (i.val+1))
variable (word : ∀ i : Fin b, 2*bound (i.val+1) < 2^w)
variable (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (q : (r.program.stage i c).Index e)
variable (old : ∀ j, Site.Programs (c j).val.placed.pack.layout) (y : Fin k → WithWidths (src.StatePins last high V E w i.val) (V i.val) w → Bool)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
local notation3 (prettyPrint := false) "g" => (r.program.codec r.fits).word i.val i.isLt c q
local notation3 (prettyPrint := false) "native" => NamedReceipt.word st (r.fits i c) q
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf i.val
local notation3 (prettyPrint := false) "ids" => Parallel.portRows k port
local notation3 (prettyPrint := false) "tape" => (st).privatePrograms e q old (dir).sites (dir).cables ids (seeds i) number
local notation3 (prettyPrint := false) "result" => r.program.advance i c q
local notation3 (prettyPrint := false) "assign" => Sum.elim (fun z : Fin k × Words i.val => y z.1 z.2)
local notation3 (prettyPrint := false) "out" => ((r.widthSteps header rect fits i.val i.isLt).eval (assign g)) ∘ Sum.inl

include base positive growth word in
/-- The raw work node on the true histogram word computes both fields at the
actual second dense save, for the very same private programs as the named geometry. -/
theorem widthNode_read (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (y j)) :
    WidthRead header leaf bound (i.val+1) result
      (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number i c q old)
      ((r.widthNode header rect fits i).eval (assign native) ∘ Sum.inl) := by
  have oldGeo : (fun z : Fin k × src.StatePins last high V E w i.val => y z.1 (.inl z.2)) =
      fun z => (c z.1).val.words z.2 := funext fun z => congrFun (previous z.1).geometry z.2
  have hrows := (r.directorySeed_spec i c q).1
  have hs : (dir).sites.trans (finCongr (rect i)).toEmbedding =
      siteRows e (st).input (parallelName fun j => (c j).val.names.sites) (r.widthSeed i).toEmbedding :=
    DFunLike.ext _ _ fun v => Fin.ext (hrows v)
  have ep := r.geometry_endpoints i c q
  let T := loadMultiplier e*(src.pattern i).record*k*bound i.val
  have capT : 2*T < 2^w := (Nat.mul_le_mul_left 2 (growth i)).trans_lt (word i)
  let data := fun j => (old j).bankFields
  let fields := header.nested k V i.val
  have fieldOK := header.nested_widths leaf k V base i.val
  have prevOK := fun j => (previous j).ports
  have branch := jointAt_image (Old := src.StatePins last high V E w i.val)
    (B := Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (src.asPath.depth last high (i.val+1)+1) ⊕ ↥(src.catalog (i.val+1)))
    e fields (rect i) (fits i) st q old (fun j => (c j).val.names.sites) dir
    (r.widthSeed i).toEmbedding port (seeds i) number (nodes i) y (r.fits i c) hs
    (fun j => (previous j).widths true) (by rw [oldGeo]; exact ep)
    prevOK fieldOK.fit fieldOK.holes data (positive i) (r.installed i c).records
    (fun j => (previous j).capacity) (fun _ _ => ⟨le_rfl,le_rfl⟩) capT
  constructor
  · have geom := branch.1
    rw [oldGeo] at geom
    exact geom.trans (r.geometry_words i c q)
  · intro b
    let measure (s : Site) := if b then s.size else s.work
    exact Covers.stored dir (result).val.names (r.stored i c q) (r.saved_names i c q) tape
      (assignedColumn b) _ measure (branch.2 b)
  · let p := (st).result e q
    have hp : (fields.parallel k (V i.val)).Reads p.pack.layout (dir).sites ids := by
      constructor
      · rintro ⟨j,a⟩
        have he := finProdFinEquiv.symm_apply_apply (j,port a)
        change (finProdFinEquiv.symm (finProdFinEquiv (j,port a))).1.val*V i.val +
          fields.host (finProdFinEquiv.symm (finProdFinEquiv (j,port a))).2 = _
        rw [he,(prevOK j).attach a,hrows]
        change j.val*V i.val+_ = _+V i.val*j.val
        ac_rfl
      · exact (header.nested_widths leaf k V base (i.val+1)).live
      · exact (header.nested_widths leaf k V base (i.val+1)).holes
    exact Ports.Reads.stored p (result).val.placed dir (result).val.names (r.stored i c q)
      _ _ (r.saved_names i c q) hp
  · have ht := (st).privatePrograms_bankWithin e q old (dir).sites (dir).cables ids (seeds i) number data
      (r.installed i c).records true (positive i) (fun j => (previous j).capacity) (fun _ _ => ⟨le_rfl,le_rfl⟩)
    have stored := bankWithin_stored (fin' := portFintype (P := P) (k := k) (b := i.val+1)) ((st).result e q) (result).val.placed dir (r.stored i c q)
      tape true T ht
    exact fun t => (stored t).trans (growth i)

include base positive growth word in
/-- Reindexing the node's guess wires gives the same readback on the normalized
inner compiler's public history encoding. -/
theorem widthSteps_read (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (y j)) :
    WidthRead header leaf bound (i.val+1) result
      (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number i c q old) out := by
  let localGuess := pinEquiv (I := Cube D) (B := fun i => (src.pattern i).bins.Bin) (depth := src.asPath.depth last high)
    (e := e) (fun _ => w) i
  have hw : g ∘ localGuess = native := word_at_pin (B := fun i => (src.pattern i).bins.Bin)
    (lev := src.asPath.depth last high) (w := fun _ => w) i st (r.fits i c) q
  have wire := scheduled_eval (r.widthNode header rect fits i) localGuess id (fun z : Fin k × Words i.val => y z.1 z.2) g
  rw [hw] at wire
  have outEq : out = (r.widthNode header rect fits i).eval (assign native) ∘ Sum.inl :=
    funext fun z => congrFun wire (.inl z)
  rw [outEq]
  exact r.widthNode_read header leaf rect fits seeds number bound base positive growth word i c q old y previous

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkInner.lean
section

/-! # Executing the complete inner work-width compiler on its actual outer history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.StaticRows Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank
open SourcePath.NamedRun Packing.PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2100000
set_option maxRecDepth 3000

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation3 (prettyPrint := false) "child" => OuterWidthPins S start shape w t
local notation3 (prettyPrint := false) "slots" => 1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))
variable (header : WorkWords.Ports np) (port : Port (fan S) P t ↪ Fin np)
variable (seedNum : ∀ i : Fin S.rounds, ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
variable (number : e.Entry → ℕ)
variable (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites) (fit0 : V 0 ≤ 2^w)
variable (rect : ∀ i : Fin S.rounds, V (i.val+1) = siteCapacity e (S.fanIn*V i.val)
    (Fintype.card (Shortening.PublicDenseReceipt.Seed (S.source.pattern i).bins (S.level (offset S start t) (i.val+1)))))
variable (fits : ∀ i : Fin S.rounds, V (i.val+1) ≤ 2^w)
variable (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
variable (old : ∀ i, Site.Programs (c i).val.pack.layout)
variable (y : Fin (fan S) → OuterWidthPins S start shape w t → Bool)
variable (bound : ℕ → ℕ) (B : ℕ)

local notation3 (prettyPrint := false) "rows" => A.program.privateSiteRows port seedNum
local notation3 (prettyPrint := false) "pre" => A.widthPre hv header fit0
local notation3 (prettyPrint := false) "steps" => A.program.widthSteps header rect fits
local notation3 (prettyPrint := false) "run" => A.epoch.run c
local notation3 (prettyPrint := false) "inputBits" => Function.uncurry y

/-- The subdivision and every selected arithmetic node compute the complete named root
state, both permanent site words and the port directory of the same private history. -/
theorem widthInner_read
    (baseWidths : (PortTable.mk np port header).Widths (width bits (fan S) t) w)
    (childRead : ∀ i, WidthReads (c i).val (old i) (y i))
    (portReads : ∀ i, header.Reads (c i).val.pack.layout (c i).val.rows.site port)
    (childCap : ∀ i, SiteCap (c i).val.route (old i).bankFields true B)
    (baseBound : 1040*(slots)*B ≤ bound 0) (leafFit : 1040*(slots)*B < 2^w)
    (positive : ∀ i : Fin S.rounds, 0 < bound i.val)
    (growth : ∀ i : Fin S.rounds, loadMultiplier e*(S.source.pattern i).record*S.fanIn*bound i.val ≤ bound (i.val+1))
    (word : ∀ i : Fin S.rounds, 2*bound (i.val+1) < 2^w)
    (q : A.epoch.F.Hist (run).flat) :
    WidthRead header port bound S.rounds ((A.returned c).run.root q) (A.rootPrivate rows c old number q)
      (A.widthRoot pre steps c q inputBits) := by
  let pr := A.epoch.installedPrivatePrograms rows c old
  let read := WidthRead (k := S.fanIn) (bits := width bits (fan S) t) (src := S.source) (keep := fun _ _ => True) (last := S.last)
    (high := S.high (offset S start t)) (cap := cap) (V := V) (E := E) (w := w) (Extra := fun _ => Unit)
    header port bound
  have hl (i : Fin (fan S)) : read 0 ((run).flat i) (pr i) (fun j => (pre).eval inputBits (i,j)) := by
    constructor
    · exact A.widthPre_assigned hv header fit0 y c (fun a => (childRead a).geometry) i
    · exact fun b => A.widthPre_covers hv fit0 y rows c old header (fun a => (childRead a).geometry)
        (fun a => (childRead a).covers true) portReads baseWidths.fit
        (A.widthPre_room rows c old childCap leafFit) i b
    · exact A.widthPre_ports rows c header portReads i
    · have hcap := A.epoch.installedPrivatePrograms_bank_within rows c old true B childCap i
      exact fun tile => (hcap tile).trans baseBound
  exact A.epoch.F.private_flat_output A.program.saveNames rows number (A.program.program.codec A.program.fits)
    steps read (fun i states hist prior assigned previous => A.program.widthSteps_read header port rect fits
      seedNum number bound baseWidths positive growth word i states hist prior assigned previous)
    (run).flat pr ((pre).eval inputBits) hl q

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkSelected.lean
section

/-! # The physical width compiler for the entire selected processor schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.PhysicalEpochs EnrichedOuter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
variable (C : Compiled bits deep budget cap w) (p : WorkWords.Ports np) (port : P ↪ Fin np)
variable (ranges : WidthRanges S start T w)
variable (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
variable (number : e.Entry → ℕ) (B : ℕ)

/-- The static exterior header and the true expanded budget on a state reached by the
outer recursion. -/
def WidthInvariant (t : ℕ)
    (a : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t) (pr : Site.Programs a.val.pack.layout) : Prop :=
  (p.outer S start t).Reads a.val.pack.layout a.val.rows.site (privatePorts S port t) ∧
    SiteCap a.val.route pr.bankFields true (S.publicProgramFactor^t*B)

/-- Every wrapped selected node has the required root readback and propagates the outer
invariant. A single word bound at the full horizon pays for all internal depth budgets. -/
theorem widthFrames_innerReads (small : (PortTable.mk np port p).Widths bits w)
    (room : 2*(S.publicProgramFactor^T*B) < 2^w) :
    (C.widthFrames p ranges).InnerReads (C.privateSiteRows port seeds) number
      (WidthInvariant (S := S) (bits := bits) (budget := budget) (start := start) (w := w) p port B) := by
  intro t ht c old y child q
  let A := C.atLevel t ht
  let childB := S.publicProgramFactor^t*B
  let stageB := widthBudget S childB
  have childCaps (i) : SiteCap (c i).val.route (old i).bankFields true childB := (child i).1.2
  have childPort (i) : (p.outer S start t).Reads (c i).val.pack.layout (c i).val.rows.site
      (privatePorts S port t) := (child i).1.1
  have hB : 0 < childB :=
    (Nat.add_pos_left (by decide : 0<1) _).trans_le (childCaps ⟨0,pow_pos S.positiveFanIn _⟩ 1)
  have fits (j) (hj : j ≤ S.rounds) : 2*stageB j < 2^w :=
    (Nat.mul_le_mul_left 2 (widthBudget_horizon S B ht hj)).trans_lt room
  have leafFits : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*childB < 2^w := by
    have h := fits 0 (Nat.zero_le _)
    simp only [stageB,widthBudget,pow_zero,one_mul] at h
    omega
  have leafBound : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*childB ≤ stageB 0 := by
    simp only [stageB,widthBudget,pow_zero,one_mul,le_refl]
  have read := A.widthInner_read (header := p.outer S start t) (port := privatePorts S port t)
    (seedNum := seeds t) (number := number) (hv := rfl) (fit0 := ranges.initial t ht)
    (rect := width_rectangle S deep ht) (fits := ranges.successor t ht) (c := c) (old := old) (y := y)
    (bound := stageB) (B := childB) (p.outer_widths port S start small t) (fun i => (child i).2)
    childPort childCaps leafBound leafFits (fun i => widthBudget_pos S hB i.val)
    (widthBudget_step S childB) (fun i => fits _ i.isLt) q
  refine ⟨⟨?_,?_⟩,⟨read.geometry,read.widths⟩⟩
  · exact A.widthReturn_ports c q _ _ read.ports
  · have bound := A.epoch.privatePrograms_bankCap (C.privateSiteRows port seeds t ht)
      number c old true childB childCaps q
    simpa only [childB,pow_succ',Nat.mul_assoc] using bound

variable {σ : Type} [Fintype σ]
    (base : Frame σ (Boundary.OuterWidthPins S start (boundaryShape S start) w 0)) (x : σ → Bool)
    (seed : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0) (old : Site.Programs seed.val.pack.layout)

/-- Evaluating the literal width-bearing selected tree computes the geometry and the
work or complete extent of every actual terminal site program, with zero in every hole. -/
theorem terminal_widths (small : (PortTable.mk np port p).Widths bits w)
    (room : 2*(S.publicProgramFactor^T*B) < 2^w)
    (basePorts : p.Reads seed.val.pack.layout seed.val.rows.site port)
    (baseCap : SiteCap seed.val.route old.bankFields true B)
    (baseRead : Boundary.WidthReads seed.val old (base.eval x))
    (q : (packHistory seed C.machine.epoch T).Index) :
    let a := ((packHistory seed C.machine.epoch T).term q).val
    let y := output (C.widthFrames p ranges).steps T le_rfl (repeatLeaf (fan S) base T) x
      (C.machine.packBits seed T le_rfl q)
    y ∘ Sum.inl = a.words ∧ ∀ b, WorkWords.Covers a.rows.flatten.site
      (fun v => let pr := (C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) number seed old q v).program
                if b then pr.size else pr.work) (assignedColumn b) y := by
  let inv := WidthInvariant (S := S) (bits := bits) (budget := budget) (start := start) (w := w) p port B
  have first : inv 0 seed old ∧ Boundary.WidthReads seed.val old (base.eval x) :=
    ⟨⟨basePorts,by simpa only [pow_zero,one_mul] using baseCap⟩,baseRead⟩
  exact (C.widthFrames p ranges).terminal_read (C.privateSiteRows port seeds) number inv base x seed old first
    (C.widthFrames_innerReads p port ranges seeds number B small room) q

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSelectedWidth.lean
section

/-! # Auxiliary address widths of every selected native history

The exporter obtains work and full extents from one fixed width-augmented
selected schedule. Both are those of the recursively installed terminal
site programs of the history encoded in the input broadcast.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.PhysicalEpochs EnrichedOuter TerminalCells
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (C : Compiled bits deep budget cap w)
    (p : WorkWords.Ports np) (ranges : WidthRanges S start T w) {X : Type} [Fintype X] {reserve : ℕ}
    (widthBase : Frame X (Boundary.OuterWidthPins S start (boundaryShape S start) w 0))
    (widths : ℕ → ℕ) (ord : ∀ j, Machine.Guess S start (fun _ _ => w) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation "widthHist" => compile (WidthFrames.steps (widthFrames C p ranges)) T le_rfl (repeatLeaf (fan S) widthBase T)
local notation "sh" => boundaryShape S start T
local notation "geo" => Boundary.Pins S start (boundaryShape S start) w T

/-- The history-independent projection used as the route exporter's actual
auxiliary width source. -/
noncomputable def nativeWidthColumn (extent : Bool) :
    Frame ((X ⊕ Fin reserve) ⊕ geo) (Fin (sh).sites × Fin w) :=
  broadcastColumn widthHist (broadcastOrder (fan S) widths ord T) fit extent

/-- Connecting the augmented history to the native word costs only its
own gates, with no gate charge per copied input or output. -/
theorem nativeWidthColumn_size (extent : Bool) :
    (C.nativeWidthColumn p ranges widthBase widths ord fit extent).size = (widthHist).size := by
  exact broadcastColumn_size ..

variable (port : P ↪ Fin np)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) (B : ℕ) (x : X → Bool)
    (leaf : Admissible (Boundary.Good (S:=S) (start:=start) (bits:=bits) (shape:=boundaryShape S start) (w:=w) budget) 0)
    (old : Site.Programs leaf.val.pack.layout)
    (base : Frame X (Boundary.Pins S start (boundaryShape S start) w 0)) (initial : base.eval x = leaf.val.words)

set_option maxHeartbeats 1500000 in
/-- For the same broadcast and any terminal route-word view, the actual fixed
auxiliary frame names exactly the work or total size of each surviving site
program. It emits zero in every unoccupied slot of the scheduled rectangle. -/
theorem terminal_native_widths (small : (PortTable.mk np port p).Widths bits w)
    (room : 2*(S.publicProgramFactor^T*B)<2^w) (basePorts : p.Reads leaf.val.pack.layout leaf.val.rows.site port)
    (baseCap : SiteCap leaf.val.route old.bankFields true B) (baseRead : Boundary.WidthReads leaf.val old (widthBase.eval x))
    (q : (packHistory leaf C.machine.epoch T).Index) (extent : Bool) (route : geo → Bool) :
    let word := (C.machine.nativeCode leaf base x initial widths ord fit q).val
    WorkWords.Covers ((packHistory leaf C.machine.epoch T).term q).val.rows.flatten.site
      (fun v => let prog := (C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) number leaf old q v).program
                if extent then prog.size else prog.work)
      (C.nativeWidthColumn p ranges widthBase widths ord fit extent) (Sum.elim (Sum.elim x word) route) := by
  intro word
  apply broadcastColumn_covers widthHist (broadcastOrder (fan S) widths ord T) fit _ _ extent x word route
    (C.machine.nativeCode_readProfile leaf base x initial widths ord fit q)
  exact (C.terminal_widths p port ranges seeds number B widthBase x leaf old small room basePorts baseCap baseRead q).2 extent

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalTieSewn.lean
section

/-! # Live final binding slots on the actual sewn endpoint directory

Internal occupation comes from the returned route, independently of its
cable widths. The extra four-slot rectangle uses the same exterior probe as
the exported endpoint and width fields. Grouped exterior ports fill their
entire static rectangle. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening Shortening.PublicCapacity Cover Cover.AddressCircuit PackedHistoryCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
open private routed from OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields

/-- Occupied exterior probes are precisely the stable ordinals of true cables. -/
theorem exterior_present (p : Params) (hp : p.Valid) (i : Fin p.slots) :
    (p.record i).live = true ↔ i ∈ Set.range (p.ordinal hp) := by
  have row := FourSlot.row_live_iff hp.block hp.small (by omega : p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link)
    hp.room (p.key i)
  constructor
  · intro active
    obtain ⟨c,he⟩ := row.mp active
    refine ⟨c,(FourSlot.slotOrdinal _ _).symm.injective ?_⟩
    exact ((FourSlot.slotOrdinal _ _).symm_apply_apply _).trans he
  · rintro ⟨c,rfl⟩
    exact row.mpr ⟨c,((FourSlot.slotOrdinal _ _).symm_apply_apply _).symm⟩

/-- Fixed pin of each occupied endpoint of the combined terminal cable table. -/
def sewnPresent {old : ℕ} {σ : Type*} (p : Params) (occupied : Fin old → σ) (i : Fin (old+p.slots)) : σ ⊕ Bool :=
  (finSumFinEquiv.symm i).elim (fun j => .inl (occupied j)) (fun j => .inr (p.record j).live)

/-- The complete live incidence flag on the actual combined sparse fields. -/
theorem sewn_present {old : ℕ} {σ γ E : Type*} [Fintype σ] [Fintype γ] (p : Params) (hp : p.Valid)
    (edgeID : E ↪ Fin old) (occupied : Fin old → σ) (source : Frame γ σ) (x : γ → Bool)
    (h : ∀ i, source.eval x (occupied i) = true ↔ i ∈ Set.range edgeID) (i : Fin (old+p.slots)) :
    (withSewnFields source).eval x (sewnPresent p occupied i) = true ↔
      i ∈ Set.range (mergedEdges p hp edgeID) := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl j =>
    simp only [withSewnFields,Frame.subst_eval,constants_eval,sewnPresent,Equiv.symm_apply_apply,Sum.elim_inl,h]
    constructor
    · rintro ⟨e,rfl⟩; exact ⟨.inl e,rfl⟩
    · rintro ⟨e,he⟩
      cases e with
      | inl e => exact ⟨e,Sum.inl.inj (finSumFinEquiv.injective he)⟩
      | inr c =>
        have falseEq : (Sum.inr (p.ordinal hp c) : Fin old ⊕ Fin p.slots) = .inl j := finSumFinEquiv.injective he
        cases falseEq
  | inr j =>
    simp only [withSewnFields,Frame.subst_eval,constants_eval,sewnPresent,Equiv.symm_apply_apply,Sum.elim_inr,
      id_eq,exterior_present p hp]
    constructor
    · rintro ⟨c,rfl⟩; exact ⟨.inr c,rfl⟩
    · rintro ⟨e,he⟩
      cases e with
      | inr c => exact ⟨c,Sum.inr.inj (finSumFinEquiv.injective he)⟩
      | inl e =>
        have falseEq : (Sum.inl (edgeID e) : Fin old ⊕ Fin p.slots) = .inr j := finSumFinEquiv.injective he
        cases falseEq

/-- Every grouped exterior port has a live row, including its zero-use fiber. -/
theorem grouped_port_present (p : Params) (j : Fin ((p.R+1)*p.sites)) :
    (true = true) ↔ j ∈ Set.range (finProdFinEquiv.toEmbedding : FreeBlock p.R p.sites ↪ _) :=
  ⟨fun _ => ⟨finProdFinEquiv.symm j,finProdFinEquiv.apply_symm_apply j⟩,fun _ => rfl⟩

/-- Pin of the cable occupancy returned by the actual retained route computation. -/
def routePresent {q d V E w b : ℕ} {Move : Type*} (i : Fin E) : TerminalCells.Wires Move q d V E w b :=
  routed (.inl (i,.inl ()))

/-- The original occupancy bits remain available through the true terminal allocation frame. -/
theorem route_present {D q d w C b : ℕ} {P K σ : Type*} {I : Type} {bits : P → ℕ} [Fintype σ] [Fintype I]
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L) {s : Shape}
    (rows : Rows s N.layout) (dummy : Fin s.edges → N.layout.Site)
    (route : Frame σ (RouteRows.Pins (allowedMoves I L) q (d+1) s.sites s.edges w))
    (aux : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (ready : RouteRows.Ready enum N r rows dummy (route.eval x)) (i : Fin s.edges) :
    (TerminalCells.boundFrame enum number cf route aux).eval x (routePresent i) = true ↔ i ∈ Set.range rows.edge := by
  simpa only [TerminalCells.boundFrame,routePresent,routed,Frame.subst_eval,constants_eval,Sum.elim_inl,
    Frame.withInput_eval_inl,parallelFrame_eval_inl] using ready.present i

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFinalTieTerminal.lean
section

/-! # Uniform final binding tape on the original terminal output pins

The shared field frame supplies the complete final site and cable geometry,
including work extents. Recovery and all sparse commands run before the
specific accepted history is chosen. On the terminal ordinal codebook the
native frozen rows already carry the sparse site IDs expected by the packet
template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork FrozenTape

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s.sites s.edges np C d k w σ)
    (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)

/-- Work is recovered directly from the already exported full staging extent. -/
noncomputable def workFrame := Classical.choose (recover F)

/-- The newly exposed endpoint work words lie immediately alongside the original geometry. -/
def recoveredPins (i : Fin s.sites) (j : Fin w) : σ ⊕ (Fin s.sites × Fin w) := .inr (i,j)

/-- Uniform final sparse binding tape computed from the actual terminal geometry. -/
noncomputable def terminalTape :=
  (codeTape (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).subst (workFrame F).withInput

/-- Work recovery, shared allocation scans, and the one sparse equality per incident word. -/
theorem terminalTape_size : (terminalTape F occupied portUsed).size ≤
    (Views.frame F).size + 1 + s.sites*3*(100*(w+1)^2) +
    ((inputs (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).size + 1 +
      (2*s.edges+np)*(4500*(w+1)^2)) := by
  have emitCost := (Classical.choose_spec (Layer.emit d w
    (inputs (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed))).1
  rw [terminalTape,Frame.subst_size,Frame.withInput_size,codeTape,NineWords.adapt_size,numeric]
  apply Nat.add_le_add (Classical.choose_spec (recover F)).1
  simpa only [Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Nat.mul_comm s.edges 2] using emitCost

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    (x : σ → Bool) (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w)
    (hin : ∀ v, (state v).incoming = incoming N v) (one : 1 < 2^w)
    (live : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
    (used : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)

include rep fit hin one live used in
/-- Exact native row sequence of absolute final ties at every site, including all
true zero-width incidences, using only the geometry output and true occupancy. -/
theorem terminal_section :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      ((rows.site.trans F.sites).trans Fin.valEmbedding)
      (fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩) := by
  let wf := workFrame F
  let y := wf.withInput.eval x
  have cover := recover_value F N cell state rows.site rows.edge ports rep hin wf
    ((Classical.choose_spec (recover F)).2 x)
  have workRead (v : N.Site) : value (y ∘ recoveredPins (σ := σ) (rows.site v)) = (state v).work := by
    simpa only [y,recoveredPins,Function.comp_def,Frame.withInput_eval_inr] using cover.live v
  have present (i : Fin s.edges) : y ((Sum.inl ∘ occupied) i) = true ↔ i ∈ Set.range rows.edge := by
    simpa only [y,Function.comp_apply,Frame.withInput_eval_inl] using live i
  have image := codeTape_section (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed one
    N rows ports cell state (retained_rep F N cell (fun u => (state u).size) rows.site rows.edge ports wf x rep)
    fit hin workRead present used
  have eqn : (terminalTape F occupied portUsed).eval x =
      (codeTape (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).eval y :=
    funext fun j => Frame.subst_eval _ _ _ _
  rw [eqn]; exact image

include rep fit hin one live used in
/-- With the terminal routing codebook, these true owner keys are exactly the ordinary row IDs. -/
theorem terminal_id_section (ordinal : ∀ i, (F.sites i).val = i.val) :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding)
      (fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩) := by
  have eqn : ((rows.site.trans F.sites).trans Fin.valEmbedding) = (rows.site.trans Fin.valEmbedding) :=
    Function.Embedding.ext (fun v => ordinal (rows.site v))
  exact eqn ▸ terminal_section F occupied portUsed N rows ports cell state x rep fit hin one live used

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end
