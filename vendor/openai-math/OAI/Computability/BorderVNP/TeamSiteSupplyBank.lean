-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.TeamSiteSupply
import OAI.Computability.BorderVNP.RoutingISACallInversion
import OAI.Computability.BorderVNP.DiagonalResidueRAM
import OAI.Computability.BorderVNP.TeamSiteSupplyGuard
import OAI.Computability.BorderVNP.TeamBurstCallbackReplay

-- OAI/Computability/BorderVNP/TeamSiteConsistency.lean
section

/-! # Unique physical team histories of native signed-RAM paths

The charged per-processor executions fix the greedy blocks and all register frames.
The actual input/output rows fix all interior sorter and boundary bits. Together these
checks establish both directions of native path correctness and preserve the signed
path contribution, including a legitimate zero weight.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMTape.PublicExprMachine TeamRAM TeamTapeHandoff TeamContraction.Wires
open TeamTapeSorting TeamTapeInputRoute.Verify
open BurstRAM (Word)
variable {teams w p r k a e : ℕ}

/-- The locally charged events and real shared bits validating a specified finite path.
The trace specifies its entire choice list, including the internal native choices of
each private call. The old-word and record correctness is decided by the physical sorter. -/
def RawHistory.Valid (z : RawHistory teams r w e) (P : TeamOpcode.Program p r k a)
    (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (hw : 2 ≤ w+1)
    (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)) (es : List (Event w)) (bits : List (List Bool)) : Prop :=
  Scheduled P pub lib start H limit cap es z.blocks z.frames ∧ es.map Event.choices = bits ∧
    z.WireChecks (initial (packed w start.pc.val) start.reg) input hw hc

private theorem valid_block_cost {α : Type*} {f : α → ℕ} {H : ℕ} {bs : List (List α)}
    (h : Team.ValidBlocks f H bs) : ∀ b ∈ bs, RAMBuckets.cost f b ≤ H := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.1
    · exact ih h.2 _ hx

private theorem scheduled_size (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (fits : p ≤ 2^w) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (es : List (Event w))
    (bound : ∀ z ∈ es, z.action.extra ≤ cap.val)
    (own : ∀ j, (input j).length ≤ 3*H.val) (space : 2*H.val ≤ 2^e)
    (blocks : Fin teams → List (Event w)) (out : Fin teams → Frame w r)
    (h : Scheduled P pub lib start H limit cap es blocks out) :
    ∀ j, (realRows input blocks j).length ≤ 4*2^e := by
  obtain ⟨flat,charged,_⟩ := h
  have hb := (charged.spec fits (fun z hz => bound z (flat ▸ hz))).1
  intro j
  have costJ := valid_block_cost hb _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  exact (realRows_length_le input blocks j H.val (own j) costJ).trans (by omega)

/-- Each passing complete physical history yields a true accepting RAM computation.
Soundness is for every individual witness, without a uniqueness assumption. -/
theorem RawHistory.execute_of_valid (z : RawHistory teams r w e) (P : TeamOpcode.Program p r k a)
    (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (hr : 0 < teams) (fits : p ≤ 2^w)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1))
    (header : (List.ofFn input).flatten.length ≤ 2^w) (own : ∀ j, (input j).length ≤ 3*H.val)
    (space : 2*H.val ≤ 2^e) (es : List (Event w)) (bits : List (List Bool))
    (bound : ∀ x ∈ es, x.action.extra ≤ cap.val) (time : cost es ≤ limit.val)
    (ok : z.Valid P pub lib start H limit cap input hw hc es bits) :
    execute (P.fetch pub lib) start (inputMemory w input) bits = some es ∧
      z.links = canonicalLinks hw (internalFrames z.frames) (array e input z.blocks) := by
  obtain ⟨sched,choices,wires⟩ := ok
  have flat := sched.1
  have charged := sched.2.1
  have ne : List.ofFn z.blocks ≠ [] := by simp [List.ofFn_eq_nil_iff,hr.ne']
  have loc := charged.local_initial fits ne
  have clock : 1+cost (List.ofFn z.blocks).flatten ≤ 2^w := by rw [flat]; have := limit.isLt; omega
  have size := scheduled_size P pub lib fits start H limit cap input es bound own space _ _ sched
  have result := (z.wireChecks_iff_execute _ input hr hw hc loc clock header size).mp wires
  rw [flat,choices] at result
  exact ⟨result.2,result.1⟩

/-- A genuine bounded accepting computation extends to one and only one full history:
the actual greedy finite-PC rows, their complete outgoing frames, and every physical
shared sorting and register bit. Every path retains its native choices and sign. -/
theorem execute_iff_unique_rawHistory (P : TeamOpcode.Program p r k a)
    (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a) (start : TeamOpcode.State w p r)
    (H limit cap : Word w) (input : Fin teams → List Bool) (hr : 0 < teams) (fits : p ≤ 2^w)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1))
    (header : (List.ofFn input).flatten.length ≤ 2^w) (own : ∀ j, (input j).length ≤ 3*H.val)
    (space : 2*H.val ≤ 2^e) (es : List (Event w)) (bits : List (List Bool))
    (bound : ∀ x ∈ es, x.action.extra ≤ cap.val) (time : cost es ≤ limit.val)
    (capacity : cost es ≤ teams*(H.val-cap.val)) :
    execute (P.fetch pub lib) start (inputMemory w input) bits = some es ↔
      ∃! z : RawHistory teams r w e, z.Valid P pub lib start H limit cap input hw hc es bits := by
  constructor
  · intro native
    obtain ⟨loc,_,choices⟩ := execute_spec native
    obtain ⟨⟨blocks,out⟩,sched,unique⟩ :=
      TeamSite.existsUnique_schedule P pub lib H limit cap fits hr start es loc bound time capacity
    change Scheduled P pub lib start H limit cap es blocks out at sched
    let z : RawHistory teams r w e := ⟨blocks,out,canonicalLinks hw (internalFrames out) (array e input blocks)⟩
    have flat := sched.1
    have loc' : Local (P.fetch pub lib) start (List.ofFn z.blocks).flatten := flat ▸ loc
    have clock : 1+cost (List.ofFn z.blocks).flatten ≤ 2^w := by rw [show z.blocks = blocks from rfl,flat]; have := limit.isLt; omega
    have size := scheduled_size P pub lib fits start H limit cap input es bound own space _ _ sched
    refine ⟨z,⟨sched,choices,(z.wireChecks_iff_execute _ input hr hw hc loc' clock header size).mpr ⟨rfl,?_⟩⟩,?_⟩
    · simpa only [z,flat,choices] using native
    · rintro ⟨other,frames,links⟩ ok
      have eq := unique (other,frames) ok.1
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have link := (RawHistory.execute_of_valid _ P pub lib start H limit cap input hr fits hw hc header own space
        es bits bound time ok).2
      exact congrArg (RawHistory.mk other frames) link
  · rintro ⟨z,ok,_⟩
    exact (z.execute_of_valid P pub lib start H limit cap input hr fits hw hc header own space es bits bound time ok).1

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteConsistencyPaths.lean
section

/-! # Weight-preserving bijection between genuine native paths and team histories

A raw history stores the individual physical interior bit assignment and the full
choice-labeled events at each processor. Its flattening is the original native path.
Genuine zero paths are included in the first bijection. Restricting both sides to
nonzero weight gives the indexing needed for the accepting-leaf contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamRAM TeamContraction TeamTapeHandoff
open BurstRAM (Word)
variable {teams w p r k a e : ℕ}

/-- Fixed data and word bounds for the physical team implementing a particular RAM. -/
structure Setup (teams w p r k a e : ℕ) where
  /-- The signed instruction table. -/
  program : TeamOpcode.Program p r k a
  /-- Shared public input words. -/
  pub : Fin k → Word w
  /-- Native routines called at the private instructions. -/
  lib : TeamOpcode.Macros w a
  /-- Initial finite-PC control. -/
  start : TeamOpcode.State w p r
  /-- Per-processor charged tick bound. -/
  block : Word w
  /-- Whole-team charged tick bound. -/
  limit : Word w
  /-- Largest admitted consecutive read. -/
  cap : Word w
  /-- Maximum native choice bits at each instruction. -/
  privateClock : ℕ
  /-- Real local memory portions initialized by the processor input parser. -/
  input : Fin teams → List Bool
  /-- Positive processor count. -/
  positive : 0 < teams
  /-- Each finite PC is representable in the transmitted frame. -/
  pcs : p ≤ 2^w
  /-- Sufficient width for physical tags and phase bits. -/
  width : 2 ≤ w+1
  /-- Global sorter indices fit the physical width. -/
  sorter : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)
  /-- All header addresses fit the logical width. -/
  header : (List.ofFn input).flatten.length ≤ 2^w
  /-- Input prefix bound per real processor. -/
  localInput : ∀ j, (input j).length ≤ 3*block.val
  /-- Doubling each logical record fits the physical array. -/
  rowCapacity : 2*block.val ≤ 2^e
  /-- Global ticks fit after allowing idle suffixes at handoff. -/
  schedule : limit.val ≤ teams*(block.val-cap.val)

namespace Setup

variable (g : Setup teams w p r k a e)

/-- Native RAM and its complete initialized input on the same physical layout. -/
def machine : MachineInput w (TeamOpcode.State w p r) :=
  ⟨g.program.fetch g.pub g.lib,g.start,(List.ofFn g.input).flatten.length,
    TeamTapeInputEmit.headerWord w (List.ofFn g.input).flatten⟩

/-- Native accepting paths under the charged, burst and private path bounds. -/
abbrev Paths := NativePath g.machine g.limit.val g.cap.val g.privateClock

/-- The complete semantic histories with an actual interior assignment and all the
physically imposed native resource bounds. -/
abbrev Histories := {z : RawHistory teams r w e //
  let es := (List.ofFn z.blocks).flatten
  z.Valid g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.width g.sorter es (es.map Event.choices) ∧
    Within g.limit.val g.cap.val g.privateClock es}

private theorem unique_raw (path : g.Paths) : ∃! z : RawHistory teams r w e,
    z.Valid g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.width g.sorter path.val
      (path.val.map Event.choices) :=
  (execute_iff_unique_rawHistory g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.positive g.pcs
    g.width g.sorter g.header g.localInput g.rowCapacity _ _ path.property.2.length path.property.2.cost
    (path.property.2.cost.trans g.schedule)).mp path.property.1

private def recover (z : g.Histories) : g.Paths := by
  refine ⟨(List.ofFn z.val.blocks).flatten,?_,z.property.2⟩
  have ok := z.property.1
  have within := z.property.2
  exact (z.val.execute_of_valid g.program g.pub g.lib g.start g.block g.limit g.cap g.input g.positive g.pcs g.width
    g.sorter g.header g.localInput g.rowCapacity _ _ within.length within.cost ok).1

private noncomputable def expand (path : g.Paths) : g.Histories := by
  let z := (g.unique_raw path).exists.choose
  have ok := (g.unique_raw path).exists.choose_spec
  have eq : (List.ofFn z.blocks).flatten = path.val := ok.1.1
  exact ⟨z,eq ▸ ⟨ok,path.property.2⟩⟩

/-- The native path and its unique bit-level shared history are mutually inverse.
The inverse reads the actual chronological list from the local blocks. -/
noncomputable def rawEquivNative : g.Histories ≃ g.Paths where
  toFun := g.recover
  invFun := g.expand
  left_inv z := by
    apply Subtype.ext
    exact (g.unique_raw (g.recover z)).unique (g.unique_raw (g.recover z)).exists.choose_spec z.property.1
  right_inv path := Subtype.ext (g.unique_raw path).exists.choose_spec.1.1

/-- The inverse's native event list is literally the processor-block flattening. -/
theorem rawEquivNative_events (z : g.Histories) : (g.rawEquivNative z).val = (List.ofFn z.val.blocks).flatten := rfl

/-- Signed products agree on every path, including a valid zero-weight history. -/
theorem rawEquivNative_weight (z : g.Histories) : z.val.weight = pathWeight (g.rawEquivNative z).val :=
  z.val.weight_eq

/-- Real raw histories corresponding to accepting nonzero leaves. -/
abbrev NonzeroHistories := { z : g.Histories // z.val.weight ≠ 0 }

/-- Restrict the complete path bijection to the nonzero leaves observed by the signed
universal machine. -/
noncomputable def nonzeroEquiv : g.NonzeroHistories ≃ NonzeroPath g.machine g.limit.val g.cap.val g.privateClock :=
  g.rawEquivNative.subtypeEquiv (fun z => by rw [g.rawEquivNative_weight z])

/-- Sum of weights over the actual native-equivalent finite set of interior assignments
and complete local event paths. -/
noncomputable def rawValue : ℤ :=
  letI : Fintype g.Paths := Fintype.ofFinite g.Paths
  letI : Fintype g.Histories := Fintype.ofEquiv g.Paths g.rawEquivNative.symm
  ∑ z : g.Histories, z.val.weight

/-- The finite sum over physical interior histories is exactly the paper's native
signed path value on the real initialized input. -/
theorem rawValue_eq_native : g.rawValue = nativeValue g.machine g.limit.val g.cap.val g.privateClock := by
  classical
  let : Fintype g.Paths := Fintype.ofFinite g.Paths
  let : Fintype g.Histories := Fintype.ofEquiv g.Paths g.rawEquivNative.symm
  unfold rawValue nativeValue
  exact Finset.sum_equiv g.rawEquivNative (by simp) (fun z _ => g.rawEquivNative_weight z)

end Setup
end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteConsistencyScale.lean
section

/-! # Instantiating the team path bijection at the paper's exact clock and widths

A single sufficiently large input length works for every positive team size. The native
word width is a positive integral power of the rounded binary logarithm of the global
input capacity. The extra physical bit holds the paired-record phase ordinal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamScales TeamContraction.Wires Filter
open BurstRAM (Word)

/-- Numerical range of every public field and physical block of the one-team path bijection. -/
structure Geometry (teams n p w H q T e : ℕ) : Prop where
  /-- Finite native program counter fits. -/
  pcs : p ≤ 2^w
  /-- Physical tags fit. -/
  width : 2 ≤ w+1
  /-- Charged local block length fits its logical word. -/
  blockWord : H < 2^w
  /-- Largest private burst fits its logical word. -/
  capWord : q < 2^w
  /-- Entire global tick cutoff fits its logical word. -/
  tickWord : T < 2^w
  /-- Every virtual sorter index fits the phase-extended width. -/
  sorter : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)
  /-- All real local initialized memory words fit in the shared logical address space. -/
  header : teams*(3*H) ≤ 2^w
  /-- Physical slot allocation accommodates paired read/write records. -/
  rowCapacity : 2*H ≤ 2^e
  /-- The greedy charged schedule admits the entire native cutoff. -/
  schedule : T ≤ teams*(H-q)
  /-- Padded local sorter block parameter fits within processor input length. -/
  localSort : 2^e ≤ n

/-- All RAM and physical-sorter word hypotheses hold uniformly in the real team size at
the paper's exact rounded time, burst, local-block and polylogarithmic word widths. -/
theorem eventually_setupGeometry {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3/2) (p D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams →
      Geometry teams n p (logWidth teams n^(D+1)) (block ξ n) (width n (1/2))
        (ticks ξ teams n) (sortExponent (block ξ n)) := by
  filter_upwards [eventually_rpow_gap (show 1-ξ/3 < 1 by linarith) 4,
    eventually_ticks_fit hξ hξ', eventually_ge_atTop (max p 2)] with n sub schedule hn
  intro teams ht
  have hnpos : 0 < n := by omega
  let H := block ξ n
  let L := logWidth teams n
  let w := L^(D+1)
  have floor := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1-ξ/3))
  change (H : ℝ) ≤ (n : ℝ)^(1-ξ/3) at floor
  rw [Real.rpow_one] at sub
  have four : 4*H ≤ n := by exact_mod_cast (show 4*(H : ℝ) ≤ n by linarith)
  have pack := schedule teams ht
  change ticks ξ teams n < teams*(H-width n (1/2)) at pack
  have qlt : width n (1/2) < H := by
    by_contra! no
    rw [Nat.sub_eq_zero_of_le no, Nat.mul_zero] at pack
    omega
  have hL : L = Nat.clog 2 (2*n*teams) := by
    unfold L logWidth; rw [← Real.natCeil_logb_natCast]; norm_cast
  have scale : 2*n*teams ≤ 2^L := hL ▸ Nat.le_pow_clog (by decide) _
  have positive : 0 < L := by
    by_contra! hz
    have eq : L=0 := by omega
    rw [eq,pow_zero] at scale
    have := Nat.le_mul_of_pos_right (2*n) ht
    omega
  have lower : L ≤ w := by
    dsimp [w]; rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos positive _)
  have bound := scale.trans (Nat.pow_le_pow_right (by decide : 0<2) lower)
  have big : n < 2^w := by have := Nat.le_mul_of_pos_right (2*n) ht; omega
  have dpad := TeamSorting.padding_lt_twice ht
  have epad := TeamSorting.padding_lt_twice (show 0<2*H by omega)
  have localSort : 2^sortExponent H ≤ n := by unfold sortExponent; omega
  change Geometry teams n p w H (width n (1/2)) (ticks ξ teams n) (sortExponent H)
  refine ⟨by omega, by omega, by omega, by omega,
    (TeamTapeHandoff.ticks_fit_word hξ.le hnpos ht).trans_le (Nat.pow_le_pow_right (by decide) lower),
    ?_,?_,Nat.le_pow_clog (by decide) _,pack.le,localSort⟩
  · calc
      2^Nat.clog 2 teams * 2^sortExponent H < (2*teams)*2^sortExponent H :=
        Nat.mul_lt_mul_of_pos_right dpad (Nat.two_pow_pos _)
      _ ≤ (2*teams)*n := Nat.mul_le_mul_left _ localSort
      _ = 2*n*teams := by ring
      _ ≤ 2^w := bound
      _ ≤ 2^(w+1) := Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      teams*(3*H) ≤ teams*(2*n) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*n*teams := by ring
      _ ≤ 2^w := bound

/-- Concatenating all real header chunks respects their common per-processor input cap. -/
theorem header_length_le {teams B : ℕ} (input : Fin teams → List Bool) (fit : ∀ j, (input j).length ≤ B) :
    (List.ofFn input).flatten.length ≤ teams*B := by
  induction teams with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,Nat.succ_mul]
    have h := ih (fun j => input j.succ) (fun j => fit j.succ)
    have head := fit 0
    omega

/-- Supply the native machine, its actual input bits, and the private clock to the
verified path bijection with all numerical obligations discharged by the paper's geometry. -/
def Geometry.setup {teams n p w H q T e r k a : ℕ} (geo : Geometry teams n p w H q T e)
    (hr : 0 < teams) (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (start : TeamOpcode.State w p r) (privateClock : ℕ) (input : Fin teams → List Bool)
    (own : ∀ j, (input j).length ≤ 3*H) : Setup teams w p r k a e :=
  ⟨P,pub,lib,start,⟨H,geo.blockWord⟩,⟨T,geo.tickWord⟩,⟨q,geo.capWord⟩,privateClock,input,hr,geo.pcs,
    geo.width,geo.sorter,(header_length_le input own).trans geo.header,own,geo.rowCapacity,geo.schedule⟩

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamContractionSpelling.lean
section

/-! # Exact shared links, local branch scripts and signed weights

A physical witness spells a checked history by reading the same interior links
and consuming precisely its native event choices, including the old-word guesses.
Each site sign is the sign reached by its actual accumulator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents
open scoped BigOperators Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program p regs pub a} {lib : Fin a → Macro Q Γ m g}
variable {G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))}
variable {pin : Fin d → Bool} {ext : Exterior R teams link → Bool} {team : Fin (R+1)}

/-- The link assignment, each complete native choice spelling, and each nonzero local
sign agree between an actual physical universal witness and a checked team history. -/
structure Spells (z : RawHistory teams regs w e) (s : SiteWitness G P lib pin ext team) : Prop where
  /-- The concrete assignment on the shared register and sorter fields. -/
  links : s.1 = z.links
  /-- Every guessed word and every native choice bit appears in the physical script. -/
  bits : ∀ j, chunkBits (z.blocks j) = (s.2 j).val.1
  /-- Actual terminal sign of the accumulator on every real site. -/
  sign : ∀ j, chunkSign (some false) (z.blocks j) = some (s.2 j).val.2

/-- The integer contribution in a checked history factors over exactly its real sites. -/
theorem rawWeight_prod (z : RawHistory teams regs w e) :
    z.weight = ∏ j, (TeamPrivateCall.sign (chunkSign (some false) (z.blocks j))).value := by
  rw [RawHistory.weight,← List.ofFn_comp', Fin.prod_ofFn]

/-- Exactly the histories without an absorbed zero in any real processor have nonzero weight. -/
theorem rawWeight_ne_zero_iff (z : RawHistory teams regs w e) :
    z.weight ≠ 0 ↔ ∀ j, (chunkSign (some false) (z.blocks j)).isSome = true := by
  rw [rawWeight_prod,Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro j
  cases chunkSign (some false) (z.blocks j) with
  | none => decide
  | some b => cases b <;> decide

/-- The sign of the physical tensor factor is the product of the actual native signs. -/
theorem Spells.weight {z : RawHistory teams regs w e} {s : SiteWitness G P lib pin ext team}
    (h : Spells z s) : siteWeight s = z.weight := by
  rw [siteWeight,rawWeight_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [h.sign]
  cases (s.2 j).val.2 <;> rfl

/-- Every checked history has at most one physical witness with the specified spellings. -/
theorem Spells.physical_unique {z : RawHistory teams regs w e} {s₁ s₂ : SiteWitness G P lib pin ext team}
    (h₁ : Spells z s₁) (h₂ : Spells z s₂) : s₁ = s₂ := by
  obtain ⟨f₁,s₁⟩ := s₁
  obtain ⟨f₂,s₂⟩ := s₂
  obtain rfl : f₁ = f₂ := h₁.links.trans h₂.links.symm
  apply congrArg (Sigma.mk f₁)
  funext j
  apply Subtype.ext
  exact Prod.ext ((h₁.bits j).symm.trans (h₂.bits j)) (Option.some.inj ((h₁.sign j).symm.trans (h₂.sign j)))

/-- A nonzero history specifies its physical scripts and terminal sign bits exactly;
only membership of those exact pairs in the actual replay-leaf sets remains to check. -/
theorem spells_exists_iff (z : RawHistory teams regs w e) (hz : z.weight ≠ 0) :
    (∃ s : SiteWitness G P lib pin ext team, Spells z s) ↔
      ∀ j, (chunkBits (z.blocks j), (chunkSign (some false) (z.blocks j)).getD false) ∈
        physicalLeaves G Layout.input (Processor.code P lib) Processor.negative Processor.start
          36 pin ext z.links team j := by
  have hs := (rawWeight_ne_zero_iff z).mp hz
  constructor
  · rintro ⟨⟨f,s⟩,h⟩
    obtain rfl : f = z.links := h.links
    intro j
    rw [h.bits j,h.sign j]
    exact (s j).property
  · intro h
    refine ⟨⟨z.links,fun j => ⟨_,h j⟩⟩,rfl,fun _ => rfl,?_⟩
    intro j
    cases eq : chunkSign (some false) (z.blocks j) with
    | none => have := hs j; simp [eq] at this
    | some b => simp [eq]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamContractionSiteEquiv.lean
section

/-! # Signed reindexing from actual finite site leaves to checked native executions

The branch scripts, raw links and accumulator signs determine the finite-site witness.
When the endpoint replay produces a unique checked history for those spellings, this
identification composes with the native RAM history equivalence, preserving signs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents
open scoped BigOperators Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable {M : Setup teams w p regs pub a e} {lib : Fin a → Macro Q Γ m g}
variable {G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))}
variable {pin : Fin d → Bool} {ext : Exterior R teams link → Bool} {team : Fin (R+1)}

/-- The verified physical parsing and the checked row reconstruction supply these two
directions. Their common relation contains the exact machine input bits and sign, so
finite terminal paths are never counted by a guessed multiplicity. -/
structure SpellingBijection (M : Setup teams w p regs pub a e) (G : Wiring R teams t d link inner n (Edge teams regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (team : Fin (R+1)) : Prop where
  /-- Each actual collection of successful processor scripts recovers one native history. -/
  sound : ∀ s : SiteWitness G M.program lib pin ext team, ∃! z : M.Histories, Spells z.val s
  /-- Each nonzero history runs its exact script successfully on every real processor. -/
  complete : ∀ z : M.NonzeroHistories, ∃ s : SiteWitness G M.program lib pin ext team, Spells z.val.val s

variable (b : SpellingBijection M G lib pin ext team)

/-- The explicit bijection from physical finite scripts and shared bits to nonzero
checked histories. It retains the original links, private choices and endpoint sign. -/
noncomputable def SpellingBijection.rawEquiv : SiteWitness G M.program lib pin ext team ≃ M.NonzeroHistories where
  toFun s := ⟨(b.sound s).choose, ((b.sound s).choose_spec.1.weight ▸ siteWeight_ne_zero s)⟩
  invFun z := (b.complete z).choose
  left_inv s := (b.complete _).choose_spec.physical_unique (b.sound s).choose_spec.1
  right_inv z := Subtype.ext (((b.sound _).choose_spec.2 _ (b.complete z).choose_spec).symm)

/-- Every bit and sign agree pointwise under the physical-to-raw identification. -/
theorem SpellingBijection.spells_equiv (s : SiteWitness G M.program lib pin ext team) :
    Spells (b.rawEquiv s).val.val s := (b.sound s).choose_spec.1

/-- Physical accepted witnesses correspond to genuine nonzero RAM paths on the entire
shared mutable memory, with their complete native tapes and original word bounds. -/
noncomputable def SpellingBijection.nativeEquiv :
    SiteWitness G M.program lib pin ext team ≃ NonzeroPath M.machine M.limit.val M.cap.val M.privateClock :=
  b.rawEquiv.trans M.nonzeroEquiv

/-- Physical terminal weights agree pointwise with the product of signs on actual RAM instructions. -/
theorem SpellingBijection.native_weight (s : SiteWitness G M.program lib pin ext team) :
    siteWeight s = pathWeight (b.nativeEquiv s).val.val :=
  (b.spells_equiv s).weight.trans (M.rawEquivNative_weight (b.rawEquiv s).val)

include b in
/-- Reindexing the actual finite integer sum along the proved path equivalence preserves
the full native signed RAM value, including the harmless zero contributions. -/
theorem SpellingBijection.sum_eq_native :
    (∑ s : SiteWitness G M.program lib pin ext team, siteWeight s) =
      nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  let := Fintype.ofFinite (NativePath M.machine M.limit.val M.cap.val M.privateClock)
  rw [nativeValue_nonzero]
  apply Finset.sum_equiv b.nativeEquiv (by simp)
  intro s _
  exact b.native_weight s

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteConsistencyEndpoints.lean
section

/-! # Direct local endpoint checks for a concrete team history

Each processor inspects its own guarded charged run, the actual handoff bytes and
the raw memory checks. On the last processor only the halt flag is tested. The
final timestamp, total clock, maximal burst and private choice length are recovered
from the physically checked instructions, with no access to a future native path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency.Setup

open VPVNP RAMTape RAMTape.PublicExprMachine TeamRAM TeamTapeHandoff TeamSite TeamContraction
open BurstRAM (Word)
variable {teams w p r k a e m g : ℕ} {Q Γ : Type}
variable (cfg : Setup teams w p r k a e)

/-- Prescribed public incoming state of the first physical processor. -/
def first : Frame w r := initial (packed w cfg.start.pc.val) cfg.start.reg

/-- Conditions observed locally at the raw endpoints. Their final halt-bit check
does not compare the cumulative timestamp against the complete event list. -/
def EndpointChecks (z : RawHistory teams r w e) : Prop :=
  (∀ j, EndpointRow cfg.program cfg.pub cfg.lib cfg.block cfg.limit cfg.cap
    (predecessor cfg.first z.frames j) (z.blocks j) (z.frames j)) ∧
  (∀ j, j.val+1 = teams → (z.frames j).halted = true) ∧
  z.WireChecks cfg.first cfg.input cfg.width cfg.sorter

private def finalIndex : Fin teams := ⟨teams-1,by have := cfg.positive; omega⟩

private theorem last_output (z : RawHistory teams r w e) :
    (List.ofFn z.frames).getLast? = some (z.frames cfg.finalIndex) := by
  have hne : List.ofFn z.frames ≠ [] := mt List.ofFn_eq_nil_iff.mp cfg.positive.ne'
  rw [List.getLast?_eq_some_getLast hne,List.getLast_ofFn]
  rfl

/-- The endpoint-only local verifier is equivalent to full physical-history validity,
and its true guards imply every one of the declared native resource bounds. -/
theorem endpointChecks_iff_fuel (z : RawHistory teams r w e) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (hlib : cfg.lib = TeamSiteEvents.macros lib fuel) (clock : max 1 (fuel-1) ≤ cfg.privateClock) :
    cfg.EndpointChecks z ↔ let es := (List.ofFn z.blocks).flatten
      z.Valid cfg.program cfg.pub cfg.lib cfg.start cfg.block cfg.limit cfg.cap cfg.input cfg.width cfg.sorter
        es (es.map Event.choices) ∧ Within cfg.limit.val cfg.cap.val cfg.privateClock es := by
  let es := (List.ofFn z.blocks).flatten
  let j := cfg.finalIndex
  have endj : j.val+1 = teams := by dsimp [j,finalIndex]; have := cfg.positive; omega
  have last := cfg.last_output z
  have point := endpointRows_iff_pointwise cfg.program cfg.pub cfg.lib cfg.block cfg.limit cfg.cap cfg.first z.blocks z.frames
  constructor
  · rintro ⟨rows,halt,wires⟩
    have hs := point.mpr rows
    have hf := hs.final_frame (zero := rfl) last (halt j endj)
    have finalHalted : ∀ f, (List.ofFn z.frames).getLast? = some f → f.halted = true := by
      intro f he; rw [hf, Option.some.injEq] at he; subst f; rfl
    have charged := hs.charged cfg.pcs finalHalted
    have time := hs.last_elapsed last
    change (z.frames j).elapsed.val = 0+cost es at time
    have stop := (rows j).elapsed_cost.2
    have ne : List.ofFn z.blocks ≠ [] := mt List.ofFn_eq_nil_iff.mp cfg.positive.ne'
    have loc := hs.local_initial cfg.pcs ne finalHalted
    rw [hlib] at loc
    have choices := local_choice_bounds_pred cfg.program cfg.pub lib fuel loc
    refine ⟨⟨⟨rfl,charged,hf⟩,rfl,wires⟩,?_,endpoint_bursts hs,fun e he => (choices e he).trans clock⟩
    exact (Nat.zero_add _ ▸ time.symm).trans_le stop
  · rintro ⟨⟨⟨_,charged,hf⟩,_,wires⟩,_⟩
    refine ⟨point.mp charged.endpoints,?_,wires⟩
    intro i hi
    have eq : i = j := Fin.ext (by omega)
    subst i
    have he := Option.some.inj (last.symm.trans hf)
    rw [he]; rfl

/-- A same-clock form for callers already allowing the halting check in their
private choice envelope. -/
theorem endpointChecks_iff (z : RawHistory teams r w e) (lib : Fin a → Macro Q Γ m g)
    (hlib : cfg.lib = TeamSiteEvents.macros lib cfg.privateClock) (clock : 0 < cfg.privateClock) :
    cfg.EndpointChecks z ↔ let es := (List.ofFn z.blocks).flatten
      z.Valid cfg.program cfg.pub cfg.lib cfg.start cfg.block cfg.limit cfg.cap cfg.input cfg.width cfg.sorter
        es (es.map Event.choices) ∧ Within cfg.limit.val cfg.cap.val cfg.privateClock es :=
  cfg.endpointChecks_iff_fuel z lib cfg.privateClock hlib (by omega)

end TeamSiteConsistency.Setup

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteWork.lean
section

/-! # Work stacks at a team processor's instruction boundaries

The record emitter is shared by ordinary loads, stores and private bursts.
The same bank invariant applies while the ordered words of a burst are waiting
on the private input stack. All architectural and clock words have separate ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP BurstRAM RAMTape TeamPrivateFragment
open RAMSerialization (WordRecord)

variable {w H p r k d a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}

/-- Additional workspace cleared when a new burst begins. -/
inductive Aux
  | reverse | marks | width | saved | high | guard (i : TeamBurstGuard.Port)

/-- Physical location of the guard, counter, and private-input assembly scratch. -/
def Aux.port : Aux → Port r k d
  | .reverse => .burst .privateReverse
  | .marks => .burst .marks
  | .width => .burst .width
  | .saved => .burst .saved
  | .high => .high
  | .guard i => .guard i

/-- A complete shared workspace at a callback boundary. The private input can be
occupied between a burst and the native routine to which it is passed. -/
structure Bank (hw : 2 ≤ w+1) (H : ℕ) (rs : List (WordRecord (w+1)))
    (input : List Bool) (s : Stacks (Port r k d)) : Prop where
  /-- The four old probe operands each fit one RAM word. -/
  short : ∀ i, (s (probe (.operand i))).length ≤ w
  /-- Shared widening and arithmetic scratch is available. -/
  scratch : s (probe .temp) = []
  /-- Four widened emitter words fit the sorting word width. -/
  lifted : ∀ i, (s (probe (.lifted i))).length ≤ w+1
  /-- Slots already serialized, with their exact order and remaining capacity. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ probe ∘ TeamProbeEmit.Port.buffer)
  /-- Reusable serializer fields fit one sorting word. -/
  fields : ∀ j, (s (probe (.buffer (.field j)))).length ≤ w+1
  /-- Remaining scratch discarded before a new burst takes at most a word per port. -/
  aux : ∀ i : Aux, (s i.port).length ≤ w
  /-- The real binary input supplied to the private call. -/
  raw : s (.burst .privateInput) = input
  /-- The private loader's other work stack is empty. -/
  temp : s .privateTemp = []
  /-- Native tapes start empty on every call. -/
  tracks : ∀ j, s (.track j) = []

/-- At an ordinary instruction boundary, the private input has also been cleared. -/
abbrev Ready (hw : 2 ≤ w+1) (H : ℕ) (rs : List (WordRecord (w+1))) (s : Stacks (Port r k d)) :=
  Bank hw H rs [] s

variable {rs : List (WordRecord (w+1))} {input : List Bool} {s : Stacks (Port r k d)}

/-- After raw input initialization the only occupied site ports belong to the
architectural clock and record buffer. Any such bank with the specified
serialized prefix is ready for the first instruction. -/
theorem initial_ready (s : Stacks (Port r k d))
    (empty : ∀ j, (∀ u, j ≠ .clock u) → (∀ u, j ≠ probe (.buffer u)) → s j = [])
    (holds : RecordBuffer.Holds hw H rs (s ∘ probe ∘ TeamProbeEmit.Port.buffer))
    (fields : ∀ j, (s (probe (.buffer (.field j)))).length ≤ w+1) : Ready hw H rs s := by
  have blank (j) (hc : ∀ u, j ≠ .clock u) (hb : ∀ u, j ≠ probe (.buffer u)) : s j = [] :=
    empty j hc hb
  refine ⟨?_,blank _ (by simp) (by simp),?_,holds,fields,?_,
    blank _ (by simp) (by simp),blank _ (by simp) (by simp),fun j => blank _ (by simp) (by simp)⟩
  · intro i; rw [blank _ (by simp) (by simp)]; simp
  · intro i; rw [blank _ (by simp) (by simp)]; simp
  · intro i; cases i <;> rw [blank _ (by simp [Aux.port]) (by simp [Aux.port])] <;> simp

/-- Replacing only clock and architecture stacks preserves the entire work invariant. -/
theorem Bank.installClock (h : Bank hw H rs input s) (c : Stacks (TeamLocalClock.Port r k)) :
    Bank hw H rs input (installStacks Port.clock s c) := by
  have burst (j) : installStacks Port.clock s c (.burst j) = s (.burst j) :=
    installStacks_outside _ _ (by simp)
  have pr : installStacks Port.clock s c ∘ probe = s ∘ probe := funext fun j => burst _
  have aux (i : Aux) : installStacks Port.clock s c i.port = s i.port := by
    cases i <;> apply installStacks_outside <;> simp [Aux.port]
  refine ⟨fun i => (burst _ ▸ h.short i), (burst _).trans h.scratch,
    fun i => (burst _ ▸ h.lifted i), ?_, fun j => (burst _ ▸ h.fields j),
    fun i => (aux i ▸ h.aux i), (burst _).trans h.raw, ?_, ?_⟩
  · change RecordBuffer.Holds hw H rs ((installStacks Port.clock s c ∘ probe) ∘ _)
    rw [pr]; exact h.buffer
  · exact (installStacks_outside _ _ (by simp)).trans h.temp
  · exact fun j => (installStacks_outside _ _ (by simp)).trans (h.tracks j)

/-- Clearing the previous probe's timestamp preserves the complete workspace. -/
theorem Bank.reset (h : Bank hw H rs input s) :
    Bank hw H rs input (Function.update s (.clock .stamp) []) := by
  have eq := installStacks_eq (fun _ _ he => Port.clock.inj he) s (s ∘ Port.clock) (fun _ => rfl)
  rw [← eq, installStacks_update (fun _ _ he => Port.clock.inj he)]
  exact h.installClock _

/-- The common bank gives all operands and scratch required by one ordinary opcode. -/
theorem Bank.memoryReady (h : Bank hw H rs input s) {pub : Fin k → Word w} {reg : Fin r → Word w}
    {tick : Word w} (registers : s ∘ isa = ISA.bank pub 0 reg [])
    (stamp : s (.clock .stamp) = wordBits tick) (scratch : s (.clock .copyScratch) = []) :
    TeamMemoryCallback.Ready hw H pub reg tick rs (s ∘ memory) :=
  ⟨registers,stamp,scratch,h.short,h.scratch,h.lifted,h.buffer,h.fields⟩

/-- The same blank-input bank can be used for any pair of private-call registers,
including equal registers. The burst cap is supplied by the separate clock bank. -/
theorem Bank.burstReady (h : Ready hw H rs s) (addr len : Fin r) {a q tick cap : Word w}
    (address : s (isa (.reg addr)) = wordBits a) (length : s (isa (.reg len)) = wordBits q)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap) :
    TeamBurstCallbackSetup.Ready hw H addr len a q tick cap rs (s ∘ Loop.burstPort) := by
  refine ⟨address,length,stamp,maxBurst,?_,h.lifted,h.buffer,h.fields⟩
  intro i hi
  simp only [TeamBurstCallbackSetup.overwritten,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst i
  all_goals first
    | exact h.short _
    | exact h.aux .width
    | exact h.aux .saved
    | exact h.aux .marks
    | exact h.aux .reverse
    | exact h.aux .high
    | exact h.aux (.guard _)
    | (change (s (probe .temp)).length ≤ w; simp [h.scratch])
    | (change (s (.burst .privateInput)).length ≤ w; simp [h.raw])

/-- The physical view of an ordinary callback's returned local bank. -/
def withMemory (s : Stacks (Port r k d)) (b : Stacks (TeamMemoryCallback.Port r k)) : Stacks (Port r k d)
  | .clock (.isa j) => b (.inl j)
  | .clock .stamp => b (.inr (.inr false))
  | .clock .copyScratch => b (.inr (.inr true))
  | .burst (.probe j) => b (.inr (.inl j))
  | j => s j

/-- Mounting the ordinary callback changes precisely the stacks in its port map. -/
theorem installMemory (s : Stacks (Port r k d)) (b : Stacks (TeamMemoryCallback.Port r k)) :
    installStacks memory s b = withMemory s b := by
  apply installStacks_frame memory_injective
  · rintro (i | j | bit) <;> first | cases bit <;> rfl | rfl
  · intro i hi
    cases i with
    | clock j =>
      cases j with
      | isa j => exact (hi (.inl j) rfl).elim
      | stamp => exact (hi (.inr (.inr false)) rfl).elim
      | copyScratch => exact (hi (.inr (.inr true)) rfl).elim
      | _ => rfl
    | burst j =>
      cases j with
      | probe j => exact (hi (.inr (.inl j)) rfl).elim
      | _ => rfl
    | _ => rfl

/-- Ordinary loads and stores replace the emitter prefix and retain the full burst
and private workspace, so either kind of operation may follow. -/
theorem Bank.withMemory {rs' : List (WordRecord (w+1))} {pub : Fin k → Word w}
    {reg : Fin r → Word w} {tick : Word w} {b : Stacks (TeamMemoryCallback.Port r k)}
    (h : Bank hw H rs input s) (out : TeamMemoryCallback.Ready hw H pub reg tick rs' b) :
    Bank hw H rs' input (withMemory s b) := by
  refine ⟨out.short,out.scratch,out.lifted,out.buffer,out.fields,?_,h.raw,h.temp,h.tracks⟩
  intro j; have hj := h.aux j; cases j <;> exact hj


/-- The dispatcher's exit corresponding to a fixed ordinary memory operation. -/
def memoryExit (pc : Fin p) : TeamMemoryCallback.Op r → TeamOpcode.Exit p r a
  | .load dst addr => .native (.read dst addr pc)
  | .store addr src => .native (.write addr src pc)

/-- The real loop takes one ordinary memory instruction all the way to its common
resume label. It consumes the previous word's bits, emits the pair, commits the
new register file, and preserves every countdown and the probe timestamp. -/
theorem memory_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (pc : Fin p) (op : TeamMemoryCallback.Op r) (old : Word w) (suffix : List Bool)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (pub : Fin k → Word w)
    (state : TeamOpcode.State w p r) (meter : Fin 6 → Word w) (tick cap : Word w)
    (clock : s ∘ Port.clock = TeamLocalClock.banks pub state.logged meter cap (wordBits tick))
    (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 186*w+227 ∧ StackRuns (replay (Loop.code P lib)) t
      (.clock sg (.exit (.callback (memoryExit pc op))), (wordBits old).reverse ++ suffix) s
      (Loop.resume sg pc,suffix) out ∧ Ready hw H (rs ++ TeamMemoryCallback.pair op state.reg tick old) out ∧
      out ∘ Port.clock = TeamLocalClock.banks pub
        (TeamOpcode.State.logged ⟨pc,TeamMemoryCallback.registers op state.reg old⟩) meter cap (wordBits tick) := by
  have ready := h.memoryReady (pub := pub) (reg := state.reg) (tick := tick)
    (funext fun j => congrFun clock (.isa j)) (congrFun clock .stamp) (congrFun clock .copyScratch)
  obtain ⟨t,b,ht,run,out⟩ := TeamMemoryCallback.run op old suffix ready free
  let label := Loop.Label.memory (P := P) (Q := Q) (m := m) (g := g) sg pc op
  have path := TeamLink.replay_lift run (Loop.code P lib) memory memory_injective label s (by
    intro j hj; cases j <;> first | rfl | simp [TeamMemoryCallback.code] at hj)
  have first : StackRuns (replay (Loop.code P lib)) 1
      (.clock sg (.exit (.callback (memoryExit pc op))), (wordBits old).reverse ++ suffix) s
      (label (TeamMemoryCallback.entry op), (wordBits old).reverse ++ suffix) s := by
    cases op <;> exact .cons (.goto rfl) (.nil ..)
  have last : StackRuns (replay (Loop.code P lib)) 1 (label .done,suffix) (withMemory s b)
      (Loop.resume sg pc,suffix) (withMemory s b) := .cons (.goto rfl) (.nil ..)
  rw [installStacks_eq memory_injective s (s ∘ memory) (fun _ => rfl), installMemory] at path
  refine ⟨_,_,by omega,(first.trans path).trans last,h.withMemory out,?_⟩
  funext j
  cases j with
  | isa j => exact congrFun out.registers j
  | stamp => exact out.time
  | copyScratch => exact out.tmp
  | meter j => exact congrFun clock (.meter j)
  | maxBurst => exact congrFun clock .maxBurst

end TeamSite.Work

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessorBank.lean
section

/-! # Shared processor stacks after parsing the physical input

Time-zero initialization writes directly to the same record buffer used by ordinary
instructions and private calls. The fixed literal fills the public words and clock
limits. The incident handoff decoder then fills the initially empty ISA registers and
elapsed clock, without changing the sorter metadata or comparison wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Bank

open VPVNP BurstRAM RAMTape Layout TeamTapeSorting
open RAMSerialization (WordRecord)

variable {r k d w : ℕ}

/-- All of the raw parser's retained stacks, with the processor work area still empty. -/
def fromEntry (s : Stacks TeamTapeInput.Entry.Port) : Stacks (Layout.Port r k d)
  | .route (.inr (.entry p)) => s p
  | _ => []

/-- Public and constant words loaded before the incident handoff is decoded.
Architectural registers and the incoming elapsed time have empty destinations. -/
def preClock (pub : Fin k → Word w) (H limit max : Word w) : Stacks (TeamLocalClock.Port r k)
  | .isa (.pub i) => wordBits (pub i)
  | .isa .persistent | .meter .persistent => wordBits (0 : Word w)
  | .meter (.reg i) => ![wordBits H,wordBits limit,[],wordBits (0 : Word w),
      wordBits (1 : Word w),wordBits (0 : Word w)] i
  | .maxBurst => wordBits max
  | _ => []

/-- Loaded clock words, unary frame geometry and the unconsumed portions of the physical
streams. All other input-parser stacks, including the actual record buffer, are retained. -/
def loaded (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w) (H limit max : Word w)
    (literalTail wires marks ingress egress : List Bool) : Stacks (Layout.Port r k d)
  | .route (.inr (.entry (.inl (.peek .input)))) => literalTail
  | .route (.inr (.entry (.inl (.cut .incident)))) => wires
  | .work (.clock u) => preClock pub H limit max u
  | .width => List.replicate w true
  | .frameWidth => marks
  | .incoming => ingress
  | .outgoing => egress
  | u => fromEntry s u


variable (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w) (H limit max : Word w)
    (literalTail wires marks ingress egress : List Bool)

/-- The three subprograms see the same pre-decoding bank. In particular the PC, each
architectural register, and the elapsed clock are empty until the frame is read. -/
theorem startup_view :
    (loaded (r := r) (d := d) s pub H limit max literalTail wires marks ingress egress ∘ endpoint ∘
      Endpoint.startup) = TeamLocalClock.Startup.input pub H limit max ingress := by
  symm
  apply installStacks_frame TeamLocalClock.Startup.codecPorts_injective
  · intro i
    cases i with
    | field i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · refine Fin.lastCases ?_ (fun j => ?_) j <;>
          simp [TeamLocalClock.Startup.codecPorts, TeamLocalClock.Startup.fieldPort,
            Function.comp_def, Endpoint.startup, endpoint, site, loaded, preClock,
            TeamTapeHandoff.Codec.incoming]
    | _ => rfl
  · intro u hu
    cases u with
    | wire => exact (hu .wire rfl).elim
    | width => exact (hu .width rfl).elim
    | tmp => exact (hu .tmp rfl).elim
    | tag => exact (hu .tag rfl).elim
    | pc => exact (hu (.field 0) rfl).elim
    | clock x =>
      cases x with
      | isa v =>
        cases v with
        | reg j =>
          exact (hu (.field j.castSucc.succ) (by simp [TeamLocalClock.Startup.codecPorts,
            TeamLocalClock.Startup.fieldPort])).elim
        | logPort j => cases j <;> rfl
        | _ => rfl
      | meter v =>
        cases v with
        | reg j =>
          have ne : j ≠ 2 := by
            rintro rfl
            exact hu (.field (Fin.last r).succ) (by simp [TeamLocalClock.Startup.codecPorts,
              TeamLocalClock.Startup.fieldPort])
          fin_cases j <;> first | rfl | contradiction
        | logPort j => cases j <;> rfl
        | pub j => exact Fin.elim0 j
        | _ => rfl
      | _ => rfl

/-- The initial word records emitted from this site's own input tape are the starting
prefix for all subsequent read, write, and private-burst operations. -/
theorem workReady {hw : 2 ≤ w+1} {capacity a : ℕ} {bits : List Bool}
    {rs : List (WordRecord (w+1))}
    (ready : TeamTapeInputEmit.Ready hw capacity a bits rs
      (s ∘ TeamTapeInput.Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit)) :
    Work.Ready hw capacity rs
      (loaded (r := r) (d := d) s pub H limit max literalTail wires marks ingress egress ∘ site) := by
  refine ⟨fun _ => Nat.zero_le _, rfl, fun _ => Nat.zero_le _, ready.buffer,
    ready.fields, ?_, rfl, rfl, fun _ => rfl⟩
  intro i
  cases i <;> exact Nat.zero_le _

variable {m g n e D : ℕ}

/-- The retained sorter geometry and parser scratch prepare both virtual lanes on
the physical owner. The public and wire streams may have arbitrary unused suffixes. -/
theorem routeReady (f : Fields D e (w+1)) (v : Word D) (other : Option (Word D))
    (literal : ∃ t, literalTail = TeamTapeInputRoute.metadataBits n e (w+1) v other ++ t)
    (incident : ∃ t, wires = TeamTapeInputRoute.ownerBits f v other ++ t)
    (width : (s (.inr .start)).length = w+1) (bucket : (s (.inr .bucket)).length = 2^e)
    (bits : s (.inl .bits) = []) (high : s (.inl .high) = []) (scratch : s (.inl .scratch) = []) :
    RouteReady n f v other (loaded (r := r) (d := m*g) s pub H limit max literalTail wires marks ingress egress) :=
  ⟨literal,incident,width,bucket,rfl,bits,high,scratch,rfl,rfl,fun _ _ => rfl,fun _ => rfl⟩

end TeamSite.Processor.Bank

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout TeamTapeSorting

variable {r k m g d e w n : ℕ}

/-- Endpoint work can write the record buffer but cannot change the sorter's raw
comparison wires, parameters, or parsing workspace. -/
theorem RouteReady.installEndpoint {f : Fields d e w} {v other}
    {s : Stacks (Layout.Port r k (m*g))} (ready : RouteReady n f v other s)
    (out : Stacks (Endpoint.Port r k (m*g))) :
    RouteReady n f v other (installStacks endpoint s out) := by
  have eq (u : TeamTapeInputRoute.Verify.Port) (outside : ∀ i, buffer (r := r) (k := k) (d := m*g) i ≠ Layout.Port.route u) :
      installStacks endpoint s out (.route u) = s (.route u) := by
    apply installStacks_outside
    intro j
    cases j with
    | site v =>
      cases v with
      | burst b =>
        cases b with
        | probe p =>
          cases p with
          | buffer i => exact outside i
          | _ => simp [endpoint,site]
        | _ => simp [endpoint,site]
      | _ => simp [endpoint,site]
    | _ => simp [endpoint]
  rcases ready.literal with ⟨t,ht⟩; rcases ready.wires with ⟨z,hz⟩
  refine ⟨⟨t,(eq _ (by simp)).trans ht⟩, ⟨z,(eq _ (by simp)).trans hz⟩, ?_, ?_,
    (eq _ (by simp)).trans ready.suffix, (eq _ (by simp)).trans ready.bits,
    (eq _ (by simp)).trans ready.high, (eq _ (by simp)).trans ready.tmp,
    (eq _ (by simp)).trans ready.count, (eq _ (by simp)).trans ready.scratch,
    fun b i => (eq _ (by simp)).trans (ready.post b i), fun i => (eq _ (by simp)).trans (ready.guard i)⟩
  · rw [eq _ (by simp)]; exact ready.width
  · rw [eq _ (by simp)]; exact ready.bucket

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessorEntry.lean
section

/-! # Running the input and parameter loaders on the full processor

The first phase reads the raw input stack and emits time-zero records into the shared
sort buffer. The next phase measures the retained address word and consumes the
contiguous RAM operands and clock parameters from the literal. Its return preserves
the input parser's other stacks and the entire incident stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor
open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g d w : ℕ}

private theorem entry_injective : Function.Injective (entry (r := r) (k := k) (d := d)) := by
  intro i j e
  cases e
  rfl

private theorem initial_installed (raw : List Bool) :
    installStacks (entry (r := r) (k := k) (d := d)) (fun _ => [])
      (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) = StackCompiler.labeledInput input raw := by
  funext p
  by_cases hi : ∃ i, entry i = p
  · obtain ⟨i,rfl⟩ := hi
    rw [installStacks_at entry_injective]
    change _ = (if entry i = entry (.inl (.cut .input)) then raw else [])
    simp only [entry_injective.eq_iff]
    rcases i with i | i
    · cases i with
      | cut p => cases p <;> rfl
      | _ => rfl
    · rfl
  · have hn : p ≠ input := fun h => hi ⟨.inl (.cut .input),h.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp hi)]
    simp only [StackCompiler.labeledInput,hn,↓reduceIte]

private theorem fromEntry_installed (small : Stacks TeamTapeInput.Entry.Port) :
    installStacks (entry (r := r) (k := k) (d := d)) (fun _ => []) small = Bank.fromEntry small := by
  funext j
  cases j with
  | route j =>
    rcases j with j | j
    · exact installStacks_outside _ _ (fun i h => by cases h)
    · cases j with
      | entry i => exact installStacks_at entry_injective _ _ i
      | _ => exact installStacks_outside _ _ (fun i h => by cases h)
  | _ => exact installStacks_outside _ _ (fun i h => by cases h)

/-- Every physical input initialization run lifts from the sole occupied raw input stack
to the corresponding full processor bank, retaining its exact cost. -/
theorem initialize_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (raw : List Bool) (small : Stacks TeamTapeInput.Entry.Port) {t : ℕ}
    (run : TeamTapeInput.Entry.program.Runs t
      (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) small) :
    StackRuns (code P lib) t start (StackCompiler.labeledInput input raw)
      (.parameters (TeamPublicStartup.program (k+8)).body.entry) (Bank.fromEntry small) := by
  have lifted := TeamLink.routine run (code P lib)
    entry entry_injective Label.initialize (.parameters (TeamPublicStartup.program (k+8)).body.entry)
    (fun _ => []) (fun _ => rfl)
  rwa [initial_installed,fromEntry_installed] at lifted

private abbrev blankPublic (s : Stacks TeamTapeInput.Entry.Port) : Stacks (TeamPublicStartup.Port (k+8)) :=
  Sum.elim s (fun _ => [])

private theorem public_before (s : Stacks TeamTapeInput.Entry.Port) (i : TeamPublicStartup.Port (k+8)) :
    Bank.fromEntry s (publicPort (r := r) (d := d) i) = blankPublic s i := by
  rcases i with i | i
  · rfl
  · cases i with
    | pub i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [publicPort,paramPort,Fin.append_left]
        rfl
      · simp only [publicPort,paramPort,Fin.append_right]
        fin_cases j <;> rfl
    | _ => rfl

private abbrev paramsLoaded (small : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool) : Stacks (Layout.Port r k d) :=
  Bank.loaded small pub H limit max tail (small (.inl (.cut .incident))) [] [] []

private theorem public_after (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool) (i : TeamPublicStartup.Port (k+8)) :
    paramsLoaded (r := r) (d := d) s pub H limit max tail (publicPort i) =
      TeamPublicStartup.loaded (blankPublic s) (parameters pub H limit max) tail i := by
  rcases i with i | i
  · rcases i with i | i
    · cases i with
      | cut u | peek u => cases u <;> rfl
      | _ => rfl
    · rfl
  · cases i with
    | pub i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [TeamPublicStartup.loaded,publicPort,paramPort,parameters,Fin.append_left]
        rfl
      · simp only [TeamPublicStartup.loaded,publicPort,paramPort,parameters,Fin.append_right]
        fin_cases j <;> rfl
    | _ => rfl

private theorem public_outside (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool) (j : Layout.Port r k d)
    (hj : ∀ i, publicPort i ≠ j) :
    paramsLoaded s pub H limit max tail j = Bank.fromEntry s j := by
  have hp (i : Fin k) := hj (.inr (.pub (i.castAdd 8)))
  have hh (i : Fin 8) := hj (.inr (.pub (i.natAdd k)))
  simp only [publicPort,paramPort,Fin.append_left] at hp
  simp only [publicPort,paramPort,Fin.append_right] at hh
  cases j with
  | route j =>
    rcases j with j | j
    · rfl
    · cases j with
      | entry i => exact (hj (.inl i) rfl).elim
      | _ => rfl
  | width => exact (hj (.inr .width) rfl).elim
  | work j =>
    cases j with
    | clock u =>
      cases u with
      | isa v =>
        cases v with
        | pub i => exact (hp i rfl).elim
        | persistent => exact (hh 3 rfl).elim
        | _ => rfl
      | meter v =>
        cases v with
        | reg i =>
          fin_cases i <;> first | rfl | exact (hh 0 rfl).elim | exact (hh 1 rfl).elim |
            exact (hh 5 rfl).elim | exact (hh 6 rfl).elim | exact (hh 7 rfl).elim
        | persistent => exact (hh 4 rfl).elim
        | _ => rfl
      | maxBurst => exact (hh 2 rfl).elim
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- The common processor loads all RAM parameters and eight meter words, consumes
exactly their public bytes, and resumes at frame measurement on its original incident bits. -/
theorem parameters_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (small : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool)
    (width : (small (.inr .start)).length = w+1)
    (literal : small (.inl (.peek .input)) = TeamPublicWords.bytes (parameters pub H limit max) ++ tail) :
    StackRuns (code P lib) ((5*(w+1)+2+2) + ((k+8)*(6*w+2)+1))
      (.parameters (TeamPublicStartup.program (k+8)).body.entry) (Bank.fromEntry small)
      (.measure frameMarks.body.entry)
      (Bank.loaded small pub H limit max tail (small (.inl (.cut .incident))) [] [] []) := by
  let args := parameters pub H limit max
  let base : Stacks (Layout.Port r k (m*g)) := Bank.fromEntry small
  let out := TeamPublicStartup.loaded (blankPublic small) args tail
  have run := TeamPublicStartup.runs (blankPublic small) args tail width literal rfl rfl (fun _ => rfl)
  have before : installStacks publicPort base (blankPublic small) = base :=
    installStacks_eq publicPort_injective _ _ (public_before small)
  have after : installStacks publicPort base out = paramsLoaded small pub H limit max tail := by
    funext j
    by_cases hi : ∃ i, publicPort i = j
    · obtain ⟨i,rfl⟩ := hi
      exact (installStacks_at publicPort_injective base out i).trans (public_after ..).symm
    · exact (installStacks_outside _ _ (not_exists.mp hi)).trans
        (public_outside small pub H limit max tail j (not_exists.mp hi)).symm
  have lifted := TeamLink.routine run (code P lib) publicPort publicPort_injective Label.parameters
    (.measure frameMarks.body.entry) base (fun _ => rfl)
  rwa [before,show installStacks publicPort base (TeamPublicStartup.loaded (blankPublic small) args tail) =
    paramsLoaded small pub H limit max tail from after] at lifted

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessorPrelude.lean
section

/-! # Execution from the raw n-bit input to a signed processor block

The real parser's time-zero memory initialization is followed by public word loading,
frame measurement and role dispatch. All of these steps use deterministic rows, so the
first block instruction receives exactly the original choice stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout TeamPrivateFragment

variable {Q Γ : Type} {p r k a m g w d : ℕ}

private theorem loaded_marks (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (literalTail wires marks incoming outgoing marks' : List Bool) :
    Function.update (Bank.loaded (d := d) (r := r) s pub H limit max literalTail wires marks incoming outgoing)
      .frameWidth marks' = Bank.loaded s pub H limit max literalTail wires marks' incoming outgoing := by
  funext j
  cases j with
  | work j => cases j <;> rfl
  | route j =>
    rcases j with j | j
    · rfl
    · cases j with
      | entry j =>
        rcases j with j | j
        · cases j with
          | cut i | peek i => cases i <;> rfl
          | _ => rfl
        · rfl
      | _ => rfl
  | _ => rfl

private theorem loaded_staged (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (literalTail wires marks incoming outgoing lit' wires' in' out' : List Bool) :
    staged (r := r) (m := m) (g := g) (Bank.loaded s pub H limit max literalTail wires marks incoming outgoing)
      lit' wires' in' out' = Bank.loaded s pub H limit max lit' wires' marks in' out' := by
  funext j
  cases j with
  | work j => cases j <;> rfl
  | route j =>
    rcases j with j | j
    · rfl
    · cases j with
      | entry j =>
        rcases j with j | j
        · cases j with
          | cut i | peek i => cases i <;> rfl
          | _ => rfl
        · rfl
      | _ => rfl
  | _ => rfl

/-- Source-stack time for the deterministic prefix, including the actual initialization
run and all role-dependent frame reads. -/
def preludeTime (entryTicks r k w : ℕ) (last : Bool) :=
  entryTicks + ((5*(w+1)+2+2)+((k+8)*(6*w+2)+1)) + ((r+2)*(5*w+2)+1) + roleTime last (frameSize r w)

/-- One actual raw-input initialization run passes through the public loader and both
field cutters. This is valid for all frame bits, regardless of what the subsequent
canonicality and RAM checks decide. -/
theorem prelude_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (raw : List Bool) (s : Stacks TeamTapeInput.Entry.Port) {t : ℕ}
    (init : TeamTapeInput.Entry.program.Runs t (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) s)
    (pub : Fin k → Word w) (H limit max : Word w) (first last : Bool)
    (ingress egress literalTail wireTail : List Bool) (width : (s (.inr .start)).length = w+1)
    (literal : s (.inl (.peek .input)) =
      TeamPublicWords.bytes (parameters pub H limit max) ++ roleBytes first last ingress literalTail)
    (wires : s (.inl (.cut .incident)) = incidentBytes first last ingress egress wireTail)
    (inSize : ingress.length = frameSize r w) (outSize : last = false → egress.length = frameSize r w) :
    StackRuns (code P lib) (preludeTime t r k w last) start (StackCompiler.labeledInput input raw)
      (beginBlock last) (Bank.loaded s pub H limit max literalTail wireTail
        (List.replicate (frameSize r w) true) ingress (if last then [] else egress)) := by
  let lit := roleBytes first last ingress literalTail
  let route := incidentBytes first last ingress egress wireTail
  let marks := List.replicate (frameSize r w) true
  let initBank := Bank.loaded (r := r) (d := m*g) s pub H limit max lit route [] [] []
  let marked := Bank.loaded (r := r) (d := m*g) s pub H limit max lit route marks [] []
  have parsed :=  initialize_run P lib raw s init
  have words := parameters_run P lib s pub H limit max lit width literal
  rw [wires] at words
  have measure := frameMarks_runs initBank (show (initBank .width).length = w from List.length_replicate)
    (show initBank .frameWidth = [] from rfl) (show initBank .tmp = [] from rfl)
  rw [loaded_marks] at measure
  have linked : StackRuns (code P lib) ((r+2)*(5*w+2)+1)
      (.measure frameMarks.body.entry) initBank .first marked :=
    TeamLink.routine_id measure (code P lib) .measure .first (fun _ => rfl)
  have roles := roles_run P lib marked first last ingress egress literalTail wireTail rfl rfl
    (by rw [inSize]; rfl) (fun hl => (outSize hl).trans inSize.symm) rfl rfl rfl
  rw [inSize,loaded_staged] at roles
  exact ((parsed.trans words).trans linked).trans roles

/-- The complete endpoint path sits inside the assembled signed processor and consumes
exactly the same choice prefix. The record close and sorter receive its actual final bank. -/
theorem endpoint_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    {t q bits localBank q' rest out} (hr : StackRuns (replay (Endpoint.code P lib)) t (q,bits) localBank (q',rest) out)
    (s : Stacks (Layout.Port r k (m*g))) (ready : s ∘ endpoint = localBank) :
    StackRuns (replay (code P lib)) t (.block q,bits) s (.block q',rest) (installStacks endpoint s out) := by
  have h := TeamLink.replay_lift hr (code P lib) endpoint endpoint_injective .block s (by
    intro q hc; cases q <;> first | rfl | simp [Endpoint.code] at hc)
  rwa [installStacks_eq endpoint_injective s localBank (congrFun ready)] at h

/-- The endpoint's successful consistency result enters the shared record closer even
when its accumulated private weight is zero. -/
theorem endpoint_done (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (s : Stacks (Layout.Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (code P lib)) 1 (.block (.done sg),bits) s
      (.close sg RecordBuffer.close.body.entry,bits) s := .cons (.goto rfl) (.nil ..)

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteSupplyBank.lean
section

/-! # Exact register banks on every processor clock exit

This calculation covers admitted callbacks even when their arithmetic guard or
private address check subsequently fails. On all earlier refusals the complete
physical word bank is restored to its fetch representation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP BurstRAM RAMTape TeamTapeHandoff

variable {w p r k a : ℕ}

/-- Physical register bank returned by the guarded fetch. -/
abbrev outputBank (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) :=
  (TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap).2

private def expected (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) : TeamLocalClock.Loop.Exit p r a → Stacks (TeamLocalClock.Port r k)
  | .callback _ => (c.charge (opcodeBurst P s).val).callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first
  | _ => c.bank pub s

private theorem guarded (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (q : Word w) (burst : q = opcodeBurst P s) :
    let result := TeamLocalClock.Loop.afterGuard P pub s c.block c.global c.elapsed q c.cap
    result.2 = expected P pub s c result.1 := by
  intro result
  cases h : decision c.block.val c.global.val q.val with
  | handoff | reject => simp [result,TeamLocalClock.Loop.afterGuard,h,expected,Window.bank]
  | execute =>
    simp only [result,TeamLocalClock.Loop.afterGuard,h,expected]
    funext u
    obtain ⟨persist,writes⟩ := prepared_clean P pub s
    cases u with
    | isa j => simp [TeamLocalClock.banks, Window.callbackBank, ISA.configBank,persist,writes]
    | meter j => simp [TeamLocalClock.banks, Window.callbackBank,Window.charge,burst]
    | stamp | copyScratch | maxBurst => rfl

private theorem bank_exit (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) :
    outputBank P pub s c = expected P pub s c (exit P pub s c) := by
  have burst := kind_burst P s
  cases h : TeamLocalClock.Loop.kind P s.pc with
  | accept | reject => simp [outputBank,exit,TeamLocalClock.Loop.result,h,expected,Window.bank]
  | ordinary =>
    exact (show (TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap).2 = _ by
      simpa only [outputBank,exit,TeamLocalClock.Loop.result,h] using guarded P pub s c 0 (by simpa only [h] using burst))
  | burst len =>
    by_cases cap : s.reg len ≤ c.cap
    · simpa only [outputBank,exit,TeamLocalClock.Loop.result,h,cap,↓reduceIte] using
        guarded P pub s c (s.reg len) (by simpa only [h] using burst)
    · simp [outputBank,exit,TeamLocalClock.Loop.result,h,cap,expected,Window.bank]

/-- Terminal acceptance, a refused handoff, and pre-instruction rejection each preserve
the complete architectural registers and both countdowns. -/
theorem noncallback_bank (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w)
    (terminal : ∀ out, exit P pub s c ≠ .callback out) :
    outputBank P pub s c = c.bank pub s := by
  rw [bank_exit]
  cases h : exit P pub s c with
  | accepted | reject | handoff => rfl
  | callback out => exact (terminal out h).elim

/-- Every admitted callback sees the prepared architecture, charged clock and exact
first-probe word. No valid-event or positive-sign hypothesis is required. -/
theorem callback_bank (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (out : TeamOpcode.Exit p r a)
    (admitted : exit P pub s c = .callback out) :
    outputBank P pub s c = (c.charge (opcodeBurst P s).val).callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first := by
  rw [bank_exit,admitted]; rfl

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end
