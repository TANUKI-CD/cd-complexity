-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CoverLorentzFrames
import OAI.Computability.BorderVNP.ParseBatchPrewireBudget
import OAI.Computability.BorderVNP.FiniteProcessorFrames
import OAI.Computability.BorderVNP.CrossingProfileValue
import Mathlib.Order.Interval.Finset.Fin
import OAI.Computability.BorderVNP.DiagonalPostInputMap
import OAI.Computability.BorderVNP.GeometryAdvicePrepareGather
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

-- OAI/Computability/BorderVNP/TeamProcessorInstallation.lean
section

/-!
# The scaled RAM setup and measured physical processor contexts

The same exact literal, its optional pin copy and its exterior fields initialize
the native RAM and the physical row. The complete setup is valid for all choices
of their data. At every sufficiently large length the real processor context on
each such row fits the universal n³⁶ clock, including its private computations
and the concrete comparison sort.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP RAMTape BurstRAM TeamTapeHandoff TeamSite TeamSite.Processor TeamScales Filter

variable {pc reg k routines m g teams other n e w d : ℕ} {Q Γ : Type} [Fintype Q]
variable {P : TeamOpcode.Program pc reg k routines} {lib : Fin routines → Macro Q Γ m g}
variable {α ξ : ℝ}

/-- Supply arbitrary public registers and bits at the physical word width, while
fixing the three encoded clock parameters to the manuscript's actual integers. -/
noncomputable def SiteGeometry.data (geo : SiteGeometry P lib α ξ teams n other w e)
    (publicWords : Fin (other+1) → Fin k → Word w) (registers : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (siteFree P lib α teams w n) → Bool) :
    SiteData other teams reg k w (siteFree P lib α teams w n) :=
  ⟨publicWords,⟨block ξ n,geo.baseline.blockWord⟩,⟨ticks ξ teams n,geo.baseline.tickWord⟩,
    ⟨width n (1/2),geo.baseline.capWord⟩,registers,advice,free⟩

/-- At least half the reserved literal can carry the arbitrary original site
descriptions and the two striped public packets. -/
theorem SiteGeometry.free_half (geo : SiteGeometry P lib α ξ teams n other w e) :
    literal α n ≤ 2*siteFree P lib α teams w n := by
  have := geo.reserved
  unfold siteFree
  omega

/-- The actual parsed row length equals the charged stride for arbitrary exterior
bits and arbitrary optional pin assignments. -/
theorem SiteGeometry.input_length (geo : SiteGeometry P lib α ξ teams n other w e)
    (S : SiteData other teams reg k w (siteFree P lib α teams w n)) (u : Fin (other+1)) (j : Fin teams)
    (pin : Fin d → Bool) (ext : Exterior other teams (link ξ (other+1) n) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d (link ξ (other+1) n) n e geo.fits
    let F := G.processorFields u pin ext ibase hbase starbase
    (F.row j).length = 2*literal α n+other*link ξ (other+1) n := by
  intro G F
  apply (F.row_length j).trans
  let t := entryLiteral (Processor.machine P lib) (w+1) n
    (prefixCapacity teams k reg w n+1+siteFree P lib α teams w n)
  change t+(other+1-1)*link ξ (other+1) n+t = _
  have he : t = literal α n := geo.literalSize
  rw [he,Nat.add_sub_cancel]; ring

/-- The complete native Setup for the literal, exterior bits and optional pins of
this specific physical contraction. The checked initialization uses one bit per
RAM word, exactly as the physical parser does. -/
noncomputable def SiteGeometry.nativeSetup (geo : SiteGeometry P lib α ξ teams n other w e)
    (hr : 0 < teams) (S : SiteData other teams reg k w (siteFree P lib α teams w n))
    (u : Fin (other+1)) (pin : Fin d → Bool) (ext : Exterior other teams (link ξ (other+1) n) → Bool)
    (ibase hbase starbase fuel privateClock : ℕ) : TeamSiteConsistency.Setup teams w pc reg k routines e :=
  let G := wiring P lib S d (link ξ (other+1) n) n e geo.fits
  let F := G.processorFields u pin ext ibase hbase starbase
  geo.baseline.setup hr P (S.publicWords u) (TeamSiteEvents.macros lib fuel) ⟨P.base.entry,S.registers u⟩
    privateClock F.row (fun j => (geo.input_length S u j pin ext ibase hbase starbase).trans_le geo.localInput)

/-- When the site literals carry the prescribed caps, the physical validator and the
native Setup use identical words for the block, cumulative cutoff and private burst.
The canonical `SiteGeometry.data` constructor satisfies the three premises definitionally. -/
theorem SiteGeometry.nativeSetup_words (geo : SiteGeometry P lib α ξ teams n other w e)
    (hr : 0 < teams) (S : SiteData other teams reg k w (siteFree P lib α teams w n))
    (blockEq : S.block.val = block ξ n) (limitEq : S.limit.val = ticks ξ teams n)
    (capEq : S.burst.val = width n (1/2)) (u : Fin (other+1)) (pin : Fin d → Bool)
    (ext : Exterior other teams (link ξ (other+1) n) → Bool) (ibase hbase starbase fuel privateClock : ℕ) :
    let native := geo.nativeSetup hr S u pin ext ibase hbase starbase fuel privateClock
    native.block = S.block ∧ native.limit = S.limit ∧ native.cap = S.burst :=
  ⟨Fin.ext blockEq.symm,Fin.ext limitEq.symm,Fin.ext capEq.symm⟩

/-- At this geometry every incoming verified frame has a measured physical context
on the actual input tape, for arbitrary pins, comparator wires and successor guess. -/
def SiteGeometry.measured (geo : SiteGeometry P lib α ξ teams n other w e) : Prop :=
  ∀ (S : SiteData other teams reg k w (siteFree P lib α teams w n)), S.block.val = block ξ n →
    ∀ (fuel : ℕ), fuel ≤ n^25+1 → ∀ {d : ℕ} (u : Fin (other+1)) (j : Fin teams) (pin : Fin d → Bool)
    (ext : Exterior other teams (link ξ (other+1) n) → Bool) (int : Wires.Edge teams reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) (f : Frame w reg), f.bits = ingress (S.start P u) int j →
    let G := wiring P lib S d (link ξ (other+1) n) n e geo.fits
    let F := G.processorFields u pin ext ibase hbase starbase
    let stride := 2*literal α n+other*link ξ (other+1) n
    ∃ X : Row.Context P lib n (Nat.clog 2 teams) e w,
      RowInstalled S u j int f (List.ofFn (G.word pin ext int u j)) (F.row j) (j.val*stride) X ∧
      X.coversClock fuel (n^36) (fun es => X.cost (Row.nativeCost w m g fuel es) es)

/-- The universal clock covers every row at the validated numerical geometry. -/
theorem SiteGeometry.measured_of_clock (geo : SiteGeometry P lib α ξ teams n other w e)
    (clock : ∀ (X : Row.Context P lib n (Nat.clog 2 teams) e w) (fuel dataLength : ℕ),
      X.block.val ≤ n → 2+e+Nat.clog 2 teams ≤ n → dataLength ≤ n → fuel ≤ n^25+1 →
      X.preludeTicks ≤ Budget.inputCost n w (2^e) dataLength + Budget.prefixCost reg k w X.last →
      X.coversClock fuel (n^36) (fun es => X.cost (Row.nativeCost w m g fuel es) es)) : geo.measured := by
  intro S hBlock fuel hfuel d u j pin ext int ibase hbase starbase f incoming G F stride
  have len : (F.row j).length = stride := geo.input_length S u j pin ext ibase hbase starbase
  have localCap : stride ≤ 3*block ξ n := geo.localInput
  have atEnd : (j.val+1)*stride ≤ 2^w :=
    (Nat.mul_le_mul j.isLt localCap).trans geo.baseline.header
  have hwidth := geo.baseline.width
  have dim := geo.dimensions
  have prepare := siteRowContext P lib S d (link ξ (other+1) n) n e geo.fits (by omega)
    geo.baseline.localSort (by omega) geo.widened geo.comparators geo.baseline.sorter geo.baseline.pcs
    u j pin ext int ibase hbase starbase f incoming
  change (2*(j.val*(entryStride (Processor.machine P lib) (w+1) n
    (prefixCapacity teams k reg w n+1+siteFree P lib α teams w n) other (link ξ (other+1) n)) + (F.row j).length) ≤ 2^(w+1)) →
    2*(F.row j).length + 2*S.block.val ≤ 4*2^e → _ at prepare
  rw [geo.stride] at prepare
  obtain ⟨X,hX⟩ := prepare
    (by rw [len,pow_succ]; change 2*(j.val*stride+stride) ≤ 2^w*2; rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_left 2 atEnd).trans_eq (Nat.mul_comm ..))
    (by rw [len,hBlock]; have := geo.baseline.rowCapacity; omega)
  have hn : block ξ n ≤ n := by have h₁ := geo.baseline.rowCapacity; have h₂ := geo.baseline.localSort; omega
  exact ⟨X,hX,clock X fuel _ (hX.blockEq ▸ hBlock ▸ hn) dim hX.dataWithin hfuel hX.prefix_le⟩

/-- Uniform instantiation of the quantitative team layout and the whole physical row clock.
The positive team exponent is fixed before the RAM program. Every permitted team size and
every setting of the optional pins, public data and exterior/interior bits is covered. -/
theorem eventually_measured_sites (D : ℕ) {α ξ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
      (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g),
      ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
      ∀ other : ℕ, ∃ geo : SiteGeometry P lib α ξ teams n other (logWidth teams n^(D+1))
        (Wires.sortExponent (block ξ n)), geo.measured := by
  obtain ⟨ω,hω,hgeom⟩ := eventually_siteGeometry D hα hξ hsmall horder
  refine ⟨ω,hω,?_⟩
  intro pc reg k routines m g Q Γ inst P lib
  filter_upwards [hgeom P lib,Row.eventually_row_clock P lib] with n geometry clock
  intro teams hr bound other
  have geo := geometry teams hr bound other
  exact ⟨geo,geo.measured_of_clock (fun X => clock X)⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamProcessorUniform.lean
section

/-!
# One admissible exponent for every quantitative team-simulation condition

Fix the word power and all logarithmic degrees first. Choose a single positive
exponent for the real team count which simultaneously pays for the actual
interior wiring in little-o scale, the processor's whole measured computation,
and the requested logarithmic overhead allowance.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open TeamScales Wires Filter

private theorem eventually_port_ratio (D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (hsmall : ξ < 3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams →
      (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
      let w := logWidth teams n^D
      c*innerWidth teams reg w (sortExponent (block ξ n)) (w+1) ≤ n := by
  obtain ⟨ω,hω,cap⟩ := eventually_sorting_links (D+2) hξ
  refine ⟨ω,hω,fun reg c => ?_⟩
  filter_upwards [cap (c*(2*reg+686)),eventually_ge_atTop 1] with n hc hn
  intro teams ht bound w
  have H : 0 < block ξ n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ))
      (show 0 ≤ 1-ξ/3 by linarith)
  exact (Nat.mul_le_mul_left c (innerWidth_bound ht hn H reg D)).trans
    (by simpa only [Nat.mul_assoc] using hc teams ht bound)

/-- Uniform quantitative installation at the full processor range of §§7.1–7.2.
The logarithmic allowance `γ` can be `Δ/100`. The arbitrary constant multiple
in the second conjunct expresses the physical per-site interior port count as
`o(n)` uniformly in the team size. The third conjunct constructs the actual
word/register/clock geometry and verifies the physical path clock. -/
theorem uniform_installation (D logDegree : ℕ) {α ξ γ : ℝ} (hα : α < 3)
    (hξ : 0 < ξ) (hsmall : ξ < 3/2) (horder : ξ ≤ α) (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧
      (∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
        (logWidth teams n : ℝ)^logDegree ≤ (n : ℝ)^γ) ∧
      (∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
        let w := logWidth teams n^(D+1)
        c*innerWidth teams reg w (sortExponent (block ξ n)) (w+1) ≤ n) ∧
      (∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
        (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g),
        ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
        ∀ other : ℕ, ∃ geo : SiteGeometry P lib α ξ teams n other (logWidth teams n^(D+1))
          (sortExponent (block ξ n)), geo.measured) := by
  obtain ⟨u,hu,logs⟩ := exists_polylog_budget logDegree hγ
  obtain ⟨v,hv,ports⟩ := eventually_port_ratio (D+1) hξ (by linarith)
  obtain ⟨z,hz,measured⟩ := eventually_measured_sites D hα hξ hsmall horder
  let ω := min u (min v z)
  refine ⟨ω,lt_min hu (lt_min hv hz),?_,?_,?_⟩
  · filter_upwards [logs,eventually_ge_atTop 1] with n cap hn
    intro teams ht bound
    exact cap teams ht (admissible_smaller hn (min_le_left ..) bound)
  · intro reg c
    filter_upwards [ports reg c,eventually_ge_atTop 1] with n cap hn
    intro teams ht bound
    exact cap teams ht (admissible_smaller hn ((min_le_right ..).trans (min_le_left ..)) bound)
  · intro pc reg k routines m g Q Γ inst P lib
    filter_upwards [measured P lib,eventually_ge_atTop 1] with n cap hn
    intro teams ht bound
    exact cap teams ht (admissible_smaller hn ((min_le_right ..).trans (min_le_right ..)) bound)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingProfileSize.lean
section

/-!
# Description and expanded size of a profile

A histogram of a `j`-letter word over an `A`-letter alphabet can be sent as
`A * ⌈log₂(j+1)⌉` bits. For a fixed identity, the profile wiring reads
linearly many bit positions and evaluates linearly many of the original local
tables. The constants below count all selector, feeder and internal cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Profiles attainable by the given word length and alphabet. -/
def profiles (A j : ℕ) : Finset (Fin A → ℕ) := Finset.univ.image (@histogram A j)

/-- An attainable histogram has every count in `[0, j]`. -/
def countDigits (p : profiles A j) : Fin A → Fin (j + 1) := fun a => ⟨p.val a, by
  obtain ⟨w, _, hw⟩ := Finset.mem_image.mp p.property
  rw [← hw]
  have h : (positions w a).card ≤ j := by simpa using (positions w a).card_le_univ
  exact Nat.lt_succ_of_le h⟩

/-- No two profiles have the same fixed tuple of counts. -/
theorem countDigits_injective : Function.Injective (@countDigits A j) := by
  intro p q h
  exact Subtype.ext (funext fun a => congrArg Fin.val (congrFun h a))

/-- At most polynomially many profiles in `j`, with the identity fixed. -/
theorem profile_count (A j : ℕ) : (profiles A j).card ≤ (j + 1) ^ A := by
  simpa using Fintype.card_le_of_injective (@countDigits A j) countDigits_injective

/-- A single description of the public histogram using `A * clog 2 (j+1)` bits. -/
def profileDescription (p : profiles A j) : Fin (A * Nat.clog 2 (j + 1)) → Bool :=
  spokeBlocks.symm (fun a => encode (countDigits p a))

/-- The histogram description is lossless. -/
theorem profileDescription_injective : Function.Injective (@profileDescription A j) := by
  intro p q h
  apply countDigits_injective
  have he := spokeBlocks.symm.injective h
  funext a
  apply Fin.ext
  simpa only [encode, Equiv.apply_symm_apply, Fin.val_castLE] using
    congrArg (fun s => (finFunctionFinEquiv s).val) (congrFun he a)

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

/-- Sum of the bit widths of all the selector spokes, zero-length feeders,
and internal term-bank cables. -/
theorem totalWidth (j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j) :
    (∑ e, (network N place hball j p).width e) =
      j * (Fintype.card P * Nat.clog 2 A + ∑ u, bits u) +
        ∑ a, p a * (∑ e, (N a).width e) := by
  dsimp (config := { instances := true }) only [network]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  dsimp only
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hp]
  simp only [Nat.cast_id]
  ring

/-- Count the external bit positions, both endpoint reads of every cable
position, and every one-copy local table used at the banks. This total is
bounded linearly in `j` by a constant fixed by the finite identity. -/
theorem expanded_reads_le (j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j) :
    (∑ u, j * bits u) + 2 * (∑ e, (network N place hball j p).width e) +
      (∑ a, p a * Fintype.card (N a).Site) ≤
      j * ((∑ u, bits u) + 2 * (Fintype.card P * Nat.clog 2 A + (∑ u, bits u) +
        ∑ a, ∑ e, (N a).width e) + ∑ a, Fintype.card (N a).Site) := by
  have hbound (f : Fin A → ℕ) : ∑ a, p a * f a ≤ j * ∑ a, f a := by
    rw [← hp, Finset.sum_mul]
    gcongr with a
    exact Finset.single_le_sum (fun b _ => Nat.zero_le (f b)) (Finset.mem_univ a)
  rw [← Finset.mul_sum, totalWidth N place hball j p hp]
  calc
    _ ≤ j * (∑ u, bits u) + 2 * (j * (Fintype.card P * Nat.clog 2 A + ∑ u, bits u) +
        j * ∑ a, ∑ e, (N a).width e) + j * ∑ a, Fintype.card (N a).Site := by
      gcongr <;> apply hbound
    _ = _ := by ring

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingProfileScan.lean
section

/-!
# Reading a selector word in order

The occurrence ordinal used by each terminal is the prefix count for
that letter. One scan of the public alphabet counters produces all
ordinals and the final histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j : ℕ}

/-- Count occurrences of a given term strictly before the scan position. -/
def prefixCount (w : Fin j → Fin A) (n : ℕ) (a : Fin A) : ℕ :=
  ((positions w a).filter (fun k => k.val < n)).card

/-- The histogram counters start at zero. -/
theorem prefixCount_zero (w : Fin j → Fin A) (a : Fin A) : prefixCount w 0 a = 0 := by
  simp [prefixCount]

/-- Reading one letter increments only its own counter. -/
theorem prefixCount_step (w : Fin j → Fin A) (i : Fin j) (a : Fin A) :
    prefixCount w (i.val + 1) a = prefixCount w i.val a + if w i = a then 1 else 0 := by
  by_cases h : w i = a
  · have hf : ((positions w a).filter (fun k => k.val < i.val + 1)) =
        insert i ((positions w a).filter (fun k => k.val < i.val)) := by
      ext k
      simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hk, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with ht | heq
        · exact Or.inr ⟨hk, ht⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hk, ht⟩)
        · exact ⟨h, Nat.lt_succ_self _⟩
        · exact ⟨hk, Nat.lt_succ_of_lt ht⟩
    unfold prefixCount
    rw [hf]
    simp [h]
  · have hf : ((positions w a).filter (fun k => k.val < i.val + 1)) =
        ((positions w a).filter (fun k => k.val < i.val)) := by
      ext k
      simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hk, hi⟩
        exact ⟨hk, lt_of_le_of_ne (Nat.lt_succ_iff.mp hi)
          (fun heq => h ((Fin.ext heq : k = i) ▸ hk))⟩
      · rintro ⟨hk, ht⟩
        exact ⟨hk, Nat.lt_succ_of_lt ht⟩
    unfold prefixCount
    rw [hf]
    simp [h]

/-- The final counters are the exact word histogram. -/
theorem prefixCount_end (w : Fin j → Fin A) (a : Fin A) :
    prefixCount w j a = histogram w a := by
  simp [prefixCount, histogram]

/-- The prefix count at a routed position is the ordinal of that term
copy. A terminal can therefore route the next input directly to its
counter's current position before performing the update. -/
theorem prefixCount_slot (w : Fin j → Fin A) {p : Fin A → ℕ} (hp : histogram w = p)
    (a : Fin A) (l : Fin (p a)) :
    prefixCount w (slots w a hp l).val.val a = l.val := by
  let e := slots w a hp
  let slot (i : Fin (p a)) : Fin j := (e i).val
  have hslot : Function.Injective slot := Subtype.val_injective.comp e.injective
  have himage : (Finset.Iio l).image slot =
      (positions w a).filter (fun i => i.val < (slot l).val) := by
    ext i
    constructor
    · intro hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨(e k).property, e.strictMono (Finset.mem_Iio.mp hk)⟩
    · intro hi
      obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hi
      let k := e.symm ⟨i, hmem⟩
      have he : e k = ⟨i, hmem⟩ := e.apply_symm_apply _
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Iio.mpr (e.lt_iff_lt.mp ?_), congrArg Subtype.val he⟩
      rw [he]
      exact hlt
  calc
    _ = ((Finset.Iio l).image slot).card := congrArg Finset.card himage.symm
    _ = (Finset.Iio l).card := Finset.card_image_of_injective _ hslot
    _ = l.val := Fin.card_Iio l

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCellLeaves.lean
section

/-! # Reading the expanded factors in one private cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing

/-- The three events recorded by the bit checker after it reads the private
assignment and routes any selector subsequence. -/
inductive Leaf (Param Gadget : Type*)
  | check (accepted : Bool)
  | scalar (position : Gadget)
  | power (parameter : Param) (place : ℕ) (selected : Bool)
  deriving DecidableEq

variable {Param Gadget E : Type*}

/-- A scalar entry is counted independently of its value. Only a failed
Boolean gate, equality, histogram or pin test rejects the assignment. -/
def Leaf.accepted : Leaf Param Gadget → Bool
  | .check ok => ok
  | .scalar .. | .power .. => true

/-- A surviving unary factor supplies its parameter and the binary power
that it contributed. -/
def Leaf.powerEvent : Leaf Param Gadget → Option (Param × ℕ)
  | .power p j true => some (p, 2 ^ j)
  | _ => none

/-- A lookup of a fixed table records its exact position. -/
def Leaf.scalarEvent : Leaf Param Gadget → Option Gadget
  | .scalar g => some g
  | _ => none

/-- Mathematical tagged value of one expanded local observation. -/
noncomputable def Leaf.entry : Leaf Param Gadget → Entry Param Gadget
  | .check b => if b then 1 else 0
  | .scalar g => gadget g
  | .power p j b => unary p j b

/-- Accumulate the actual selected powers in a polynomial exponent. -/
noncomputable def powerCounts (ls : List (Leaf Param Gadget)) : Param →₀ ℕ :=
  ((ls.filterMap Leaf.powerEvent).map (fun z => Finsupp.single z.1 z.2)).sum

/-- Accumulate each occurrence of a gadget position, including repetitions. -/
noncomputable def scalarCounts (ls : List (Leaf Param Gadget)) : Gadget →₀ ℕ :=
  ((ls.filterMap Leaf.scalarEvent).map (fun g => Finsupp.single g 1)).sum

private theorem passed_mul (x y : Param →₀ ℕ) (a b : Gadget →₀ ℕ) :
    passed x a * passed y b = passed (x+y) (a+b) := rfl

/-- A private scan's Boolean flag and counter arrays recover the same
tagged product as multiplying every expanded local factor separately. -/
theorem list_entries (ls : List (Leaf Param Gadget)) :
    (ls.map Leaf.entry).prod =
      if ls.all Leaf.accepted then passed (powerCounts ls) (scalarCounts ls) else 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases h : ls.all Leaf.accepted <;> cases l with
    | check b =>
      cases b <;> simp [ih, h, Leaf.entry, Leaf.accepted, powerCounts, scalarCounts,
        List.filterMap_cons, Leaf.powerEvent, Leaf.scalarEvent]
    | scalar g =>
      simp [ih, h, Leaf.entry, Leaf.accepted, gadget, passed_mul, powerCounts, scalarCounts,
        List.filterMap_cons, Leaf.powerEvent, Leaf.scalarEvent]
    | power p j b =>
      cases b <;> simp [ih, h, Leaf.entry, Leaf.accepted, unary, passed_mul, powerCounts,
        scalarCounts, List.filterMap_cons, Leaf.powerEvent, Leaf.scalarEvent]

/-- The local check on a passing assignment forces *both* tallies to their
unique values. Passing a zero gadget scalar cannot change these tallies. -/
theorem claimed_iff (ls : List (Leaf Param Gadget)) (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) :
    (ls.map Leaf.entry).prod = passed μ δ ↔
      ls.all Leaf.accepted = true ∧ powerCounts ls = μ ∧ scalarCounts ls = δ := by
  rw [list_entries]
  cases h : ls.all Leaf.accepted <;> simp [passed]

variable {A D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} [CommSemiring E]

/-- The existing physical profile tables can be run directly on counter
records. At their origin and terminals the tests are Boolean, and inside
the term bank they multiply the records of the chosen one-copy table. -/
theorem interpret_profile (N : Fin A → Network D P bits)
    (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)
    (j : ℕ) (p : Fin A → ℕ) (first : P) (tags : ∀ a, (N a).Tables (Entry Param Gadget))
    (values : Gadget → E) (site : (Profile.network N place hball j p).Site) (y x) :
    interpret values (Profile.tables N place hball j p first tags site y x) =
      Profile.tables N place hball j p first (fun a v z e => interpret values (tags a v z e))
        site y x :=
  Profile.map_tables N place hball j p first tags (interpret values) site y x

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyRAMRecords.lean
section

/-!
# Sparse subtotal records emitted for a private cell

One native record is needed per weighted unary occurrence and per fixed gadget position.
The private cell's own checker accounts for every scalar occurrence, including zero entries,
before reporting the counts of the fixed positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open Diagonal.CellEntries DiagonalTallyScatter

variable {h u : ℕ}

/-- Emit each unary occurrence's two public words, including a zero increment for
a false use bit. Ordinary tests and private scalar reads emit no unary record. -/
def unaryRecord : Leaf (Fin h) (Fin u) → Option (ℕ × ℕ)
  | .power i j b => some (i.val, if b then 2^j else 0)
  | _ => none

/-- A private cell reports the total number of selections of each fixed gadget entry. -/
def gadgetRecords (h : ℕ) (counts : Fin u → ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun g => (h+g.val, counts g)

/-- Actual sparse stream for a cell with a private assignment and checked counts. -/
noncomputable def cellRecords (ls : List (Leaf (Fin h) (Fin u))) : List (ℕ × ℕ) :=
  ls.filterMap unaryRecord ++ gadgetRecords h (scalarCounts ls)

private theorem increment_append (base a : ℕ) (xs ys : List (ℕ × ℕ)) :
    incrementAt base a (xs++ys) = incrementAt base a xs + incrementAt base a ys := by
  induction xs with
  | nil => simp [incrementAt]
  | cons x xs ih => simp [incrementAt,ih,Nat.add_assoc]

private theorem increment_gadget (base a offset : ℕ) (c : Fin u → ℕ) :
    incrementAt base a (gadgetRecords offset c) =
      ∑ g, if base+(offset+g.val) = a then c g else 0 := by
  induction u generalizing offset with
  | zero => simp [gadgetRecords,incrementAt]
  | succ u ih =>
    rw [Fin.sum_univ_succ]
    unfold gadgetRecords
    rw [List.ofFn_succ,incrementAt]
    have htail :
        (List.ofFn (fun g : Fin u => (offset+(g.succ).val,c g.succ))) =
          gadgetRecords (offset+1) (fun g => c g.succ) := by
      simp [gadgetRecords,Fin.val_succ,Nat.add_comm,Nat.add_left_comm]
    rw [htail,ih]
    simp [Fin.val_succ,Nat.add_comm,Nat.add_left_comm]

private theorem increment_unary (ls : List (Leaf (Fin h) (Fin u))) (base : ℕ) (i : Fin h) :
    incrementAt base (base+i.val) (ls.filterMap unaryRecord) = powerCounts ls i := by
  classical
  induction ls with
  | nil => simp [incrementAt,powerCounts]
  | cons l ls ih =>
    cases l with
    | check b | scalar b =>
      simpa [unaryRecord,powerCounts,List.filterMap_cons,Leaf.powerEvent] using ih
    | power p j b =>
      cases b <;> by_cases he : p = i <;>
        simp_all [unaryRecord,powerCounts,List.filterMap_cons,Leaf.powerEvent,
          Finsupp.single_apply,incrementAt,Fin.ext_iff]

private theorem increment_unary_outside (ls : List (Leaf (Fin h) (Fin u))) (base a : ℕ) (ha : h ≤ a) :
    incrementAt base (base+a) (ls.filterMap unaryRecord) = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases l with
    | check b | scalar b => simpa [List.filterMap_cons,unaryRecord] using ih
    | power p j b =>
      have he : p.val ≠ a := by omega
      simp [unaryRecord,incrementAt,he,ih]

/-- The external sparse update accumulates precisely the private assignment's
selected binary powers for this parameter. -/
theorem cellRecords_parameter (ls : List (Leaf (Fin h) (Fin u))) (base : ℕ) (p : Fin h) :
    incrementAt base (base+p.val) (cellRecords ls) = powerCounts ls p := by
  classical
  rw [cellRecords,increment_append,increment_unary,increment_gadget]
  have hz (g : Fin u) : h+g.val ≠ p.val := by omega
  simp [hz]

/-- The external update adds the private checker's count for a particular table
position, regardless of the scalar stored in that position. -/
theorem cellRecords_gadget (ls : List (Leaf (Fin h) (Fin u))) (base : ℕ) (g : Fin u) :
    incrementAt base (base+(h+g.val)) (cellRecords ls) = scalarCounts ls g := by
  classical
  rw [cellRecords,increment_append,increment_unary_outside ls base _ (by omega),zero_add,
    increment_gadget]
  simp [← Fin.ext_iff]

/-- Reading a cell's summaries requires one external update per weighted occurrence
and one per fixed gadget position. -/
theorem cellRecords_length (ls : List (Leaf (Fin h) (Fin u))) :
    (cellRecords ls).length = (ls.filterMap unaryRecord).length+u := by
  simp [cellRecords,gadgetRecords]

/-- Several cells with the same owner contribute additively even when their
record coordinates coincide. -/
theorem increment_flatMap {α : Type*} (base a : ℕ) (xs : List α) (records : α → List (ℕ × ℕ)) :
    incrementAt base a (xs.flatMap records) =
      (xs.map fun x => incrementAt base a (records x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [increment_append,ih]

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingCellProfile.lean
section

/-!
# Reading a profile selector in a private cell

The sparse address map reads consecutive copies and lanes at their declared
strides. Its little-endian label and prefix count agree with the physical
selector decoder and occurrence ordinal for every bank assignment, including
an empty selector when the alphabet has one term.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile.Cell

open CellSparse
variable {A j b : ℕ}

private theorem lanes_eq_ofFn (s : Port) (i width : ℕ) :
    s.lanes i width = List.ofFn (fun l : Fin width => s.atBit i l.val) := by
  apply List.ext_getElem
  · simp [Port.lanes]
  · intro n hn hm
    simp [Port.lanes]

/-- The physical selector obtained by reading each advertised cell-bank port. -/
def selector (bank : ℕ → Bool) (s : Port) :
    Fin j → Fin (Nat.clog 2 A) → Fin 2 :=
  fun i l => finTwoEquiv.symm (bank (s.atBit i l))

/-- The sparse label is the unsigned index of the same physical selector code. -/
theorem label_selector (bank : ℕ → Bool) (s : Port) (i : Fin j) :
    label bank s (Nat.clog 2 A) i =
      (finFunctionFinEquiv (selector (A := A) (j := j) bank s i)).val := by
  rw [label, lanes_eq_ofFn, word_ofFn]
  rfl

/-- Decoding a physical word is equivalent to equality of all its sparse numeric labels. -/
theorem decode_selector_iff (bank : ℕ → Bool) (s : Port) (w : Fin j → Fin A) :
    decode (selector bank s) = some w ↔
      ∀ i : Fin j, label bank s (Nat.clog 2 A) i = (w i).val := by
  rw [decode_eq_some_iff]
  constructor
  · intro h i
    rw [label_selector, congrFun h i]
    simp [encode]
  · intro h
    funext i
    apply finFunctionFinEquiv.injective
    apply Fin.ext
    simpa only [encode, Equiv.apply_symm_apply, Fin.val_castLE, label_selector] using h i

/-- The ordinal computed by scanning the record equals the physical prefix
histogram on every prefix of a decoded word. -/
theorem earlier_eq_prefixCount (bank : ℕ → Bool) (s : Port) {w : Fin j → Fin A}
    (hw : decode (selector bank s) = some w) (a : Fin A) {n : ℕ} (hn : n ≤ j) :
    earlier bank s (Nat.clog 2 A) a.val n = prefixCount w n a := by
  induction n with
  | zero => simp [earlier, prefixCount_zero]
  | succ n ih =>
    let i : Fin j := ⟨n, hn⟩
    have he := (decode_selector_iff bank s w).mp hw i
    have hr := prefixCount_step w i a
    change prefixCount w (n + 1) a = _ at hr
    rw [hr, ← ih (by omega)]
    simp only [earlier, List.range_succ, List.map_append, List.map_singleton, List.count_append]
    rw [show label bank s (Nat.clog 2 A) n = (w i).val from he]
    simp [List.count_cons, Fin.ext_iff]

/-- The sparse header accepts exactly the physical words with the advertised histogram. -/
theorem header_iff (bank : ℕ → Bool) (s : Port) (p : Fin A → ℕ) :
    ((∀ i < j, label bank s (Nat.clog 2 A) i < A) ∧
      ∀ a : Fin A, earlier bank s (Nat.clog 2 A) a.val j = p a) ↔
    ∃ w : Fin j → Fin A, decode (selector bank s) = some w ∧ histogram w = p := by
  constructor
  · rintro ⟨hlabel, hhist⟩
    let w (i : Fin j) : Fin A := ⟨label bank s (Nat.clog 2 A) i, hlabel i i.isLt⟩
    have hw := (decode_selector_iff bank s w).mpr (fun _ => rfl)
    refine ⟨w, hw, funext fun a => ?_⟩
    rw [← prefixCount_end w a, ← earlier_eq_prefixCount bank s hw a le_rfl]
    exact hhist a
  · rintro ⟨w, hw, hp⟩
    refine ⟨fun i hi => ?_, fun a => ?_⟩
    · rw [show label bank s (Nat.clog 2 A) i = (w ⟨i, hi⟩).val from
        (decode_selector_iff bank s w).mp hw ⟨i, hi⟩]
      exact (w ⟨i, hi⟩).isLt
    · rw [earlier_eq_prefixCount bank s hw a le_rfl, prefixCount_end, hp]

/-- Feeders in the cell's assignment bank, ordered by each term's occurrences. -/
def feeders (p : Fin A → ℕ) (bank : ℕ → Bool) (ports : Fin A → Port) :
    ∀ a, Fin (p a) → Fin b → Bool := fun a i l => bank ((ports a).atBit i l)

/-- The bundle of original external copy slots read from the cell bank. -/
def external (bank : ℕ → Bool) (original : Port) : Fin (j * b) → Bool :=
  blocks.symm fun i l => bank (original.atBit i l)

/-- One sparse ordinal-routing rule per term, using the same source bundle. -/
def routes (A b : ℕ) (original : Port) (compact : Fin A → Port) : List Route :=
  List.ofFn fun a => ⟨a.val, b, original, compact a⟩

/-- After decoding the header, all sparse lane comparisons are exactly the
physical terminal's one-copy block comparisons. -/
private theorem routes_iff (bank : ℕ → Bool) (s original : Port) (compact : Fin A → Port)
    {w : Fin j → Fin A} {p : Fin A → ℕ} (hd : decode (selector bank s) = some w)
    (hp : histogram w = p) :
    (∀ r ∈ routes A b original compact, r.term < A ∧
      ∀ i < j, label bank s (Nat.clog 2 A) i = r.term →
        ∀ l < r.lanes, bank (r.original.atBit i l) =
          bank (r.compact.atBit (earlier bank s (Nat.clog 2 A) r.term i) l)) ↔
    ∀ a i, feeders (b := b) p bank compact a i =
      blocks (external (j := j) bank original) (slots w a hp i) := by
  simp only [routes, List.forall_mem_ofFn_iff, Fin.isLt, true_and, external, Equiv.apply_symm_apply]
  constructor
  · intro h a i
    let k := (slots w a hp i).val
    have hsel : w k = a := (Finset.mem_filter.mp (slots w a hp i).property).2
    have hlabel : label bank s (Nat.clog 2 A) k = a.val :=
      ((decode_selector_iff bank s w).mp hd k).trans (congrArg Fin.val hsel)
    have hord : earlier bank s (Nat.clog 2 A) a.val k = i.val := by
      rw [earlier_eq_prefixCount bank s hd a k.isLt.le]
      exact prefixCount_slot w hp a i
    funext l
    simpa only [hord, feeders] using (h a k k.isLt hlabel l l.isLt).symm
  · intro h a n hn hl l hlt
    let k : Fin j := ⟨n, hn⟩
    have hsel : w k = a := Fin.ext (((decode_selector_iff bank s w).mp hd k).symm.trans hl)
    let v : positions w a := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsel⟩⟩
    let i := (slots w a hp).symm v
    have hk : (slots w a hp i).val = k := congrArg Subtype.val ((slots w a hp).apply_symm_apply v)
    have hord : earlier bank s (Nat.clog 2 A) a.val n = i.val := by
      rw [earlier_eq_prefixCount bank s hd a hn.le]
      change prefixCount w k.val a = i.val
      rw [← hk]
      exact prefixCount_slot w hp a i
    rw [hord]
    simpa only [feeders, hk] using (congrFun (h a i) (⟨l, hlt⟩ : Fin b)).symm

/-- Reading a row of the explicit public histogram gives its actual multiplicity. -/
theorem histRow_iff (f : ℕ → ℕ) (p : Fin A → ℕ) :
    (∀ a : Fin (List.ofFn p).length, f a.val = (List.ofFn p)[a.val]) ↔
      ∀ a : Fin A, f a.val = p a := by
  constructor
  · intro h a
    let a' : Fin (List.ofFn p).length := ⟨a.val, by simp⟩
    simpa [a'] using h a'
  · intro h a
    let a' : Fin A := ⟨a.val, by simpa using a.isLt⟩
    simpa [a'] using h a'

/-- The sparse terminal record has precisely the acceptance predicate of
the physical terminal table for the explicit selector, feeder and input ports. -/
theorem terminal_record_iff (bank : ℕ → Bool) (s original : Port) (compact : Fin A → Port)
    (j b : ℕ) (p : Fin A → ℕ) :
    profileValid bank j s (Nat.clog 2 A) (List.ofFn p) (routes A b original compact) ↔
      terminalTest p (selector bank s) (feeders p bank compact) (external (j := j) (b := b) bank original) := by
  simp only [profileValid, List.length_ofFn]
  have hhrow := histRow_iff (fun a => earlier bank s (Nat.clog 2 A) a j) p
  constructor
  · rintro ⟨hl, hh, hr⟩
    obtain ⟨w, hd, hp⟩ := (header_iff bank s p).mp ⟨hl, hhrow.mp hh⟩
    exact ⟨w, hp, hd, (routes_iff bank s original compact hd hp).mp hr⟩
  · rintro ⟨w, hp, hd, hr⟩
    have h := (header_iff bank s p).mpr ⟨w, hd, hp⟩
    exact ⟨h.1, hhrow.mpr h.2, (routes_iff bank s original compact hd hp).mpr hr⟩

end Crossing.Profile.Cell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingCellProfileRecords.lean
section

/-!
# Sparse records for the profile origin and its terminals

Each terminal needs one profile record. The origin reads a route-free profile
on its reference spoke and compares all selector spokes with that spoke.
The resulting record predicates equal the local physical network tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile.Cell

open CellSparse
open scoped Classical
variable {A j D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- One private cell record at a terminal, with one compact feeder for each term. -/
def terminalRecord (j b : ℕ) (p : Fin A → ℕ) (s original : Port) (compact : Fin A → Port) :
    Record :=
  .profile j s (Nat.clog 2 A) (List.ofFn p) (routes A b original compact)

/-- One reference header and one whole-selector equality per terminal spoke. -/
noncomputable def originRecords (j : ℕ) (p : Fin A → ℕ) (first : P) (spokes : P → Port) :
    List Record :=
  .profile j (spokes first) (Nat.clog 2 A) (List.ofFn p) [] ::
    List.ofFn fun i : Fin (Fintype.card P) =>
      .equal j (Nat.clog 2 A) (spokes ((Fintype.equivFin P).symm i)) (spokes first)

/-- Equality of all addressed binary lanes is exactly equality of the physical selector blocks. -/
theorem equalValid_selector (bank : ℕ → Bool) (s t : Port) (j A : ℕ) :
    equalValid bank j (Nat.clog 2 A) s t ↔
      selector (A := A) (j := j) bank s = selector bank t := by
  constructor
  · intro h
    funext i l
    exact congrArg finTwoEquiv.symm (h i i.isLt l l.isLt)
  · intro h i hi l hl
    exact finTwoEquiv.symm.injective (congrFun (congrFun h (⟨i, hi⟩ : Fin j))
      (⟨l, hl⟩ : Fin (Nat.clog 2 A)))

/-- The route-free reference record checks exactly the common selector's codes and counts. -/
theorem reference_record_iff (bank : ℕ → Bool) (s : Port) (j : ℕ) (p : Fin A → ℕ) :
    profileValid bank j s (Nat.clog 2 A) (List.ofFn p) [] ↔
      ∃ w : Fin j → Fin A, decode (selector bank s) = some w ∧ histogram w = p := by
  simp only [profileValid, List.length_ofFn, List.not_mem_nil, false_implies, implies_true, and_true]
  exact (and_congr_right fun _ => histRow_iff (fun a => earlier bank s (Nat.clog 2 A) a j) p).trans
    (header_iff bank s p)

/-- Simultaneous validity of the origin's sparse records is exactly the origin table predicate. -/
theorem origin_records_iff (bank : ℕ → Bool) (j : ℕ) (p : Fin A → ℕ) (first : P)
    (spokes : P → Port) (boxes : List (List Factor)) :
    (∀ r ∈ originRecords j p first spokes, r.Valid boxes bank) ↔
      originTest (j := j) first p (fun u => selector bank (spokes u)) := by
  simp only [originRecords, List.forall_mem_cons, Record.Valid, List.forall_mem_ofFn_iff,
    reference_record_iff, equalValid_selector]
  constructor
  · rintro ⟨⟨w, hd, hp⟩, hs⟩
    have he (u : P) : selector (A := A) (j := j) bank (spokes u) = selector bank (spokes first) := by
      simpa using hs (Fintype.equivFin P u)
    refine ⟨w, ?_, hp⟩
    rw [readSpokes, ite_eq_left he]
    exact hd
  · rintro ⟨w, hd, hp⟩
    have hb := (readSpokes_eq_some_iff first _ w).1 hd
    refine ⟨⟨w, (decode_eq_some_iff _ w).2 (congrFun hb first), hp⟩, fun i => ?_⟩
    exact (congrFun hb _).trans (congrFun hb first).symm

variable (N : Fin A → Network D P bits) (place : P → EuclideanSpace ℝ (Fin D))
variable (hball : ∀ u, ‖place u‖ ≤ 1) (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K)
variable (y : (network N place hball j p).Assignment) (x : Ports (fun u => j * bits u))

/-- Evaluating the actual terminal table agrees with the sparse record whenever
its selector, external bundle and compact feeders address those physical ports. -/
theorem terminal_read_record (u : P) (bank : ℕ → Bool) (s original : Port)
    (compact : Fin A → Port) (boxes : List (List Factor))
    (hs : selector bank s = (assignmentEquiv N place hball j p y).1 u)
    (hf : feeders p bank compact = fun a i => (assignmentEquiv N place hball j p y).2.1 a i u)
    (hx : external (j := j) (b := bits u) bank original = x u) :
    (network N place hball j p).read (tables N place hball j p first T) y x (.inr (.inl u)) =
      if (terminalRecord j (bits u) p s original compact).Valid boxes bank then 1 else 0 := by
  change (if terminalTest p ((assignmentEquiv N place hball j p y).1 u)
      (fun a i => (assignmentEquiv N place hball j p y).2.1 a i u) (x u) then 1 else 0) = _
  rw [← hs, ← hf, ← hx]
  rw [terminalRecord, Record.Valid, terminal_record_iff]

/-- Evaluating the actual origin table agrees with its sparse row list when
the origin reads the same selector bundles at its physical spokes. -/
theorem origin_read_records (bank : ℕ → Bool) (spokes : P → Port) (boxes : List (List Factor))
    (hs : (fun u => selector bank (spokes u)) = (assignmentEquiv N place hball j p y).1) :
    (network N place hball j p).read (tables N place hball j p first T) y x (.inl ()) =
      if ∀ r ∈ originRecords j p first spokes, r.Valid boxes bank then 1 else 0 := by
  change (if originTest first p (assignmentEquiv N place hball j p y).1 then 1 else 0) = _
  rw [← hs]
  have h := origin_records_iff bank j p first spokes boxes
  by_cases ho : originTest (j := j) first p (fun u => selector bank (spokes u))
  · rw [ite_eq_left ho, ite_eq_left (h.mpr ho)]
  · rw [ite_eq_right ho, ite_eq_right (mt h.mp ho)]

end Crossing.Profile.Cell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingCellProfileBank.lean
section

/-!
# Concrete assignment banks for physical profile sites

For the local comparison a bank can be laid out as a finite collection of
fixed-stride rows. Each row stores its blocks consecutively. Padding has the
unique default value false. This realizes the sparse records for every actual
assignment, including zero-width bundles and terms of multiplicity zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile.Cell

open CellSparse
open scoped Classical
variable {R : Type*} [Fintype R]

/-- Rectangular slices addressed by sparse ports. -/
structure BankLayout (R : Type*) where
  /-- Number of blocks on each slice. -/
  copies : R → ℕ
  /-- Number of bits in each block. -/
  lanes : R → ℕ

/-- A fixed row stride containing every slice of the bank. -/
def BankLayout.stride (L : BankLayout R) := ∑ r, L.copies r * L.lanes r

/-- Explicit strided port for one slice. -/
noncomputable def BankLayout.port (L : BankLayout R) (r : R) : Port :=
  ⟨(Fintype.equivFin R r).val * L.stride, L.lanes r, 1⟩

/-- The physical block data stored at the addresses in a layout. -/
abbrev BankLayout.Data (L : BankLayout R) := ∀ r, Fin (L.copies r) → Fin (L.lanes r) → Bool

private theorem fits (L : BankLayout R) (r : R) : L.copies r * L.lanes r ≤ L.stride :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (L.copies i * L.lanes i)) (Finset.mem_univ r)

private noncomputable def bitIndex (L : BankLayout R)
    (z : Σ r, Fin (L.copies r) × Fin (L.lanes r)) : Fin (Fintype.card R * L.stride) :=
  finProdFinEquiv (Fintype.equivFin R z.1, (finProdFinEquiv z.2).castLE (fits L z.1))

private theorem bitIndex_injective (L : BankLayout R) : Function.Injective (bitIndex L) := by
  rintro ⟨r, a⟩ ⟨s, b⟩ h
  have he := finProdFinEquiv.injective h
  have hrs : r = s := (Fintype.equivFin R).injective (congrArg Prod.fst he)
  subst s
  have hab : a = b := finProdFinEquiv.injective (Fin.ext (congrArg (fun z => z.2.val) he))
  subst b
  rfl

private theorem bitIndex_val (L : BankLayout R) (r : R) (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    (bitIndex L ⟨r, (i, k)⟩).val = (L.port r).atBit i k := by
  change k.val + L.lanes r * i.val + L.stride * (Fintype.equivFin R r).val =
    (Fintype.equivFin R r).val * L.stride + i.val * L.lanes r + k.val * 1
  ring

/-- Every active sparse address is in the allocated finite row bank. -/
theorem BankLayout.atBit_lt (L : BankLayout R) (r : R) (i : Fin (L.copies r))
    (k : Fin (L.lanes r)) : (L.port r).atBit i k < Fintype.card R * L.stride := by
  rw [← bitIndex_val L r i k]
  exact (bitIndex L ⟨r, (i,k)⟩).isLt

/-- Store all the slices and fill every unused bank address with zero. -/
noncomputable def BankLayout.bank (L : BankLayout R) (y : L.Data) : ℕ → Bool :=
  Function.extend (fun z => (bitIndex L z).val) (fun z => y z.1 z.2.1 z.2.2) (fun _ => false)

/-- Reading any lane at its sparse address returns the corresponding physical bit. -/
theorem BankLayout.bank_atBit (L : BankLayout R) (y : L.Data) (r : R)
    (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    L.bank y ((L.port r).atBit i k) = y r i k := by
  rw [← bitIndex_val L r i k]
  exact (Fin.val_injective.comp (bitIndex_injective L)).extend_apply _ _ ⟨r, (i,k)⟩

variable {A j b : ℕ}

/-- Terminal rows for the selector, original input, and each compact feeder, respectively. -/
def terminalLayout (j b : ℕ) (p : Fin A → ℕ) : BankLayout (Unit ⊕ Unit ⊕ Fin A) where
  copies := Sum.elim (fun _ => j) (Sum.elim (fun _ => j) p)
  lanes := Sum.elim (fun _ => Nat.clog 2 A) (fun _ => b)

/-- With a genuine histogram the allocated row stride is linear in multiplicity.
It includes the selector, all original slots, and all compact term slots. -/
theorem terminalStride (j b : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j) :
    (terminalLayout j b p).stride = j * (Nat.clog 2 A + 2 * b) := by
  unfold BankLayout.stride
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  change j * Nat.clog 2 A + (j * b + ∑ a, p a * b) = _
  rw [← Finset.sum_mul, hp]
  ring

/-- A terminal's three kinds of physical bit bundles in its sparse layout. -/
def terminalData (p : Fin A → ℕ) (s : Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Fin b → Bool) (x : Fin (j*b) → Bool) : (terminalLayout j b p).Data
  | .inl () => fun i k => finTwoEquiv (s i k)
  | .inr (.inl ()) => blocks x
  | .inr (.inr a) => f a

/-- The terminal descriptor expressed entirely in this layout's bit addresses. -/
noncomputable def canonicalTerminalRecord (j b : ℕ) (p : Fin A → ℕ) : Record :=
  let L := terminalLayout j b p
  terminalRecord j b p (L.port (.inl ())) (L.port (.inr (.inl ()))) (fun a => L.port (.inr (.inr a)))

/-- The canonical terminal bank realizes the physical predicate with no address-agreement premise. -/
theorem canonical_terminal_iff (boxes : List (List Factor)) (p : Fin A → ℕ)
    (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (f : ∀ a, Fin (p a) → Fin b → Bool)
    (x : Fin (j*b) → Bool) :
    (canonicalTerminalRecord j b p).Valid boxes ((terminalLayout j b p).bank (terminalData p s f x)) ↔
      terminalTest p s f x := by
  let L := terminalLayout j b p
  let y := terminalData p s f x
  have hs : selector (A := A) (j := j) (L.bank y) (L.port (.inl ())) = s := by
    funext i k
    exact congrArg finTwoEquiv.symm (L.bank_atBit y (.inl ()) i k) |>.trans (finTwoEquiv.symm_apply_apply _)
  have hf : feeders (b := b) p (L.bank y) (fun a => L.port (.inr (.inr a))) = f := by
    funext a i k
    exact L.bank_atBit y (.inr (.inr a)) i k
  have hx : external (j := j) (b := b) (L.bank y) (L.port (.inr (.inl ()))) = x := by
    apply blocks.injective
    funext i k
    rw [external, Equiv.apply_symm_apply]
    exact L.bank_atBit y (.inr (.inl ())) i k
  change profileValid (L.bank y) j _ _ _ _ ↔ _
  rw [terminal_record_iff, hs, hf, hx]

variable {P : Type} [Fintype P]

/-- The origin has one row of selector blocks per spoke. -/
def originLayout (P : Type) (j A : ℕ) : BankLayout P where
  copies := fun _ => j
  lanes := fun _ => Nat.clog 2 A

/-- Only the fixed number of terminal selector bundles enters the origin stride. -/
theorem originStride (j A : ℕ) : (originLayout P j A).stride =
    Fintype.card P * (j * Nat.clog 2 A) := by
  simp [originLayout, BankLayout.stride]

/-- The canonical origin bank realizes the physical predicate for every spoke assignment. -/
theorem canonical_origin_iff (boxes : List (List Factor)) (p : Fin A → ℕ) (first : P)
    (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    (∀ r ∈ originRecords j p first (originLayout P j A).port,
      r.Valid boxes ((originLayout P j A).bank (fun u i k => finTwoEquiv (s u i k)))) ↔
      originTest first p s := by
  rw [origin_records_iff]
  have hs : (fun u => selector (j := j) (A := A)
      ((originLayout P j A).bank (fun u i k => finTwoEquiv (s u i k))) ((originLayout P j A).port u)) = s := by
    funext u i k
    exact congrArg finTwoEquiv.symm ((originLayout P j A).bank_atBit _ u i k) |>.trans
      (finTwoEquiv.symm_apply_apply _)
  rw [hs]

end Crossing.Profile.Cell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPadding.lean
section

/-! # Canonical zero padding of sparse profile banks

The fixed-stride profile layout reserves one row for each bundle. A single
zero record constrains the whole unused suffix of each row. Consequently
padding cannot increase the number of admissible private assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open Crossing.Profile.Cell CellSparse
open scoped Classical

variable {R : Type*} [Fintype R] (L : BankLayout R)

/-- Occupied prefix of a row of the profile layout. -/
def active (r : R) : ℕ := L.copies r * L.lanes r

/-- Linear bit position in a reserved row. -/
noncomputable def address (r : R) (k : ℕ) : ℕ := (Fintype.equivFin R r).val * L.stride + k

/-- The one suffix descriptor required for this row, including empty suffixes. -/
noncomputable def padding (r : R) : Record :=
  .zero 1 (L.stride - active L r) ⟨address L r (active L r),0,1⟩

/-- Checking the suffix descriptor forces precisely the reserved but unused slots. -/
theorem padding_valid (r : R) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (padding L r).Valid boxes bank ↔
      ∀ k, active L r ≤ k → k < L.stride → bank (address L r k) = false := by
  constructor
  · intro h k hlo hhi
    have hz := h 0 (by decide) (k-active L r) (by omega)
    simpa only [Port.atBit,zero_mul,add_zero,mul_one,address,Nat.add_assoc,Nat.add_sub_of_le hlo] using hz
  · intro h i hi k hk
    have hzero : i = 0 := by omega
    subst i
    have hv := h (active L r+k) (Nat.le_add_right _ _) (by omega)
    simpa [Port.atBit,address,Nat.add_assoc] using hv

private theorem active_le (r : R) : active L r ≤ L.stride :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (L.copies i * L.lanes i)) (Finset.mem_univ r)

private noncomputable def rowSlot (r : R) (k : Fin L.stride) : Fin (Fintype.card R * L.stride) :=
  finProdFinEquiv (Fintype.equivFin R r,k)

private theorem rowSlot_val (r : R) (k : Fin L.stride) : (rowSlot L r k).val = address L r k.val := by
  simp [rowSlot,address,Nat.mul_comm,Nat.add_comm]

private noncomputable def slotData (y : L.Data) (r : R) (k : Fin L.stride) : Bool :=
  if h : k.val < active L r then
    let b := finProdFinEquiv.symm (⟨k.val,h⟩ : Fin (L.copies r * L.lanes r))
    y r b.1 b.2
  else false

private noncomputable def packed (y : L.Data) (z : Fin (Fintype.card R * L.stride)) : Bool :=
  let a := finProdFinEquiv.symm z
  slotData L y ((Fintype.equivFin R).symm a.1) a.2

/-- Store the actual finite physical data and zero all unused bits. -/
noncomputable def paddedBank (y : L.Data) (t : ℕ) : Bool :=
  if h : t < Fintype.card R * L.stride then packed L y ⟨t,h⟩ else false

private theorem padded_address (y : L.Data) (r : R) (k : Fin L.stride) :
    paddedBank L y (address L r k.val) =
      if h : k.val < active L r then
        let b := finProdFinEquiv.symm (⟨k.val,h⟩ : Fin (L.copies r * L.lanes r))
        y r b.1 b.2 else false := by
  rw [← rowSlot_val L r k]
  rw [paddedBank,dite_eq_left (rowSlot L r k).isLt]
  change packed L y (rowSlot L r k) = _
  simp only [packed,rowSlot,Equiv.symm_apply_apply]
  rfl

/-- The exact finite assignment satisfies each of the padding records. -/
theorem padded_valid (y : L.Data) (boxes : List (List Factor)) (r : R) :
    (padding L r).Valid boxes (paddedBank L y) := by
  rw [padding_valid]
  intro k hlo hhi
  rw [padded_address L y r ⟨k,hhi⟩, dite_eq_right (Nat.not_lt.mpr hlo)]

private theorem lane_address (r : R) (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    (L.port r).atBit i k = address L r (finProdFinEquiv (i,k)).val := by
  simp [BankLayout.port,Port.atBit,address,Nat.add_assoc,Nat.mul_comm,Nat.add_comm]

/-- Every occupied bit reads exactly the old physical bundle bit. -/
theorem padded_read (y : L.Data) (r : R) (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    paddedBank L y ((L.port r).atBit i k) = y r i k := by
  let u := finProdFinEquiv (i,k)
  let k' : Fin L.stride := ⟨u.val,u.isLt.trans_le (active_le L r)⟩
  have hu : k'.val < active L r := u.isLt
  rw [lane_address]
  change paddedBank L y (address L r k'.val) = _
  rw [padded_address L y r k', dite_eq_left hu]
  change y r (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 = _
  simp [u]

/-- The physical data and the suffix checks uniquely determine the entire allocated bank. -/
theorem padded_unique (y : L.Data) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hpad : ∀ r, (padding L r).Valid boxes bank)
    (hread : ∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)), bank ((L.port r).atBit i k) = y r i k)
    {t : ℕ} (ht : t < Fintype.card R * L.stride) : bank t = paddedBank L y t := by
  obtain ⟨⟨a,k⟩,ha⟩ := finProdFinEquiv.surjective (⟨t,ht⟩ : Fin (Fintype.card R * L.stride))
  let r := (Fintype.equivFin R).symm a
  have hr : address L r k.val = t := by
    rw [← rowSlot_val]
    simpa [rowSlot,r] using congrArg Fin.val ha
  rw [← hr]
  by_cases h : k.val < active L r
  · obtain ⟨⟨i,v⟩,hv⟩ := finProdFinEquiv.surjective (⟨k.val,h⟩ : Fin (L.copies r * L.lanes r))
    have hpos : (L.port r).atBit i v = address L r k.val := by rw [lane_address,hv]
    rw [← hpos, hread, padded_read]
  · have hlow := Nat.le_of_not_gt h
    exact ((padding_valid L r boxes bank).mp (hpad r) k hlow k.isLt).trans
      (((padding_valid L r boxes _).mp (padded_valid L y boxes r) k hlow k.isLt).symm)

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentBucketOrder.lean
section

/-!
# Stable addresses for sparse fragment records

The count pass allocates one contiguous interval per cell. The scatter pass appends each
input record at the current cursor of its cell. The resulting order is exactly the
original input order restricted to that cell, including when some or all cells are empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open Crossing.Profile

variable {n cells : ℕ} (w : Fin n → Fin cells)

/-- Number of records assigned to a cell. -/
abbrev count := histogram w

/-- Number of records assigned to a cell among inputs strictly before position `t`. -/
abbrev prior := prefixCount w

/-- Exclusive prefix sum of the cell counts. -/
def start (k : ℕ) : ℕ :=
  ∑ c ∈ Finset.range k, if h : c < cells then count w ⟨c,h⟩ else 0

/-- The prefix scan starts at address zero. -/
theorem start_zero : start w 0 = 0 := by simp [start]

/-- Advancing to the next cell adds the complete width of the current cell. -/
theorem start_step (c : Fin cells) : start w (c.val+1) = start w c.val + count w c := by
  simp [start, Finset.sum_range_succ, c.isLt]

/-- Every input record contributes one to the sum of the cell counts. -/
theorem sum_count : ∑ c, count w c = n := by
  simpa only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.cast_id] using (cableWidth w rfl (fun _ => 1)).symm

/-- The exclusive prefix just past the last cell is the number of records. -/
theorem start_end : start w cells = n := (Finset.sum_fin_eq_sum_range (count w)).symm.trans (sum_count w)

/-- All cell-local write cursors start at zero. -/
theorem prior_zero (c : Fin cells) : prior w 0 c = 0 := prefixCount_zero w c

/-- Reading one record increments precisely the cursor of its own cell. -/
theorem prior_step (i : Fin n) (c : Fin cells) :
    prior w (i.val+1) c = prior w i.val c + if w i = c then 1 else 0 :=
  prefixCount_step w i c

/-- When the scatter finishes, each cell has received its entire allocated count. -/
theorem prior_end (c : Fin cells) : prior w n c = count w c := prefixCount_end w c

private def inputSlot : (Σ c, Fin (count w c)) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun c => (slots w c rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun i => by simp [positions] : positions w c ≃ {i // w i = c})).trans
    (Equiv.sigmaFiberEquiv w)

private def outputSlot : (Σ c, Fin (count w c)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr (sum_count w))

/-- The flattened address of a particular entry of the contiguous cell block. -/
def cellPos (c : Fin cells) (k : Fin (count w c)) : Fin n := outputSlot w ⟨c,k⟩

/-- Block address as computed by the exclusive prefix scan. -/
theorem cellPos_val (c : Fin cells) (k : Fin (count w c)) :
    (cellPos w c k).val = start w c.val + k.val := by
  change (finSigmaFinEquiv (n := count w) ⟨c,k⟩).val = _
  rw [finSigmaFinEquiv_apply, start, Finset.sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [dite_eq_left (a.isLt.trans c.isLt)]
  rfl

/-- Stable scatter, as a bijection from input row IDs onto the allocated output addresses. -/
def dest : Fin n ≃ Fin n := (inputSlot w).symm.trans (outputSlot w)

/-- The native destination is the cell base plus its cursor before the current record. -/
theorem dest_val (i : Fin n) : (dest w i).val = start w (w i).val + prior w i.val (w i) := by
  obtain ⟨⟨c,k⟩,rfl⟩ := (inputSlot w).surjective i
  have own : w (inputSlot w ⟨c,k⟩) = c := by
    exact (Finset.mem_filter.mp (slots w c rfl k).property).2
  have offset : prior w (inputSlot w ⟨c,k⟩).val c = k.val := prefixCount_slot w rfl c k
  rw [own, offset]
  simpa only [dest, cellPos, Equiv.trans_apply, Equiv.symm_apply_apply] using cellPos_val w c k

private theorem read_cell (c : Fin cells) (k : Fin (count w c)) :
    (dest w).symm (cellPos w c k) = (positions w c).orderEmbOfFin (rfl : _ = count w c) k := by
  change (inputSlot w) ((outputSlot w).symm ((outputSlot w) ⟨c,k⟩)) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem sorted_positions (c : Fin cells) :
    (positions w c).sort = (List.finRange n).filter fun i => w i = c := by
  let ids := (List.finRange n).filter fun i => w i = c
  have positions_eq : positions w c = ids.toFinset := by
    ext i
    simp [positions, ids]
  rw [positions_eq]
  apply (List.toFinset_sort (· ≤ ·) ((List.nodup_finRange _).filter _)).mpr
  apply List.Pairwise.filter
  rw [← Fin.sort_univ]
  exact Finset.pairwise_sort _ _

/-- Reading the scattered records across a cell gives exactly the original rows filtered
to this cell, in their original order. Payloads can be arbitrary, including repeated records. -/
theorem stable_cell {A : Type*} (value : Fin n → A) (c : Fin cells) :
    (List.finRange (count w c)).map (fun k => value ((dest w).symm (cellPos w c k))) =
      ((List.finRange n).filter fun i => w i = c).map value := by
  simp_rw [read_cell]
  have ids := (Finset.listMap_orderEmbOfFin_finRange (positions w c) (rfl : _ = count w c)).trans
    (sorted_positions w c)
  simpa only [List.map_map, Function.comp_def] using congrArg (List.map value) ids

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochLocality.lean
section

/-!
# Locality and rounding bounds for a shortening epoch

A moved tile has only boundedly many possible destination neighbors, and each
destination has only boundedly many source neighbors. The first estimate
below bounds the change in the spatial concentration of the wire counts
under such a move. The second controls rounding back to tile sites, when a
positive-length segment crosses a tile boundary with probability at most
a fixed constant times its length. Neither estimate requires independence
between the segments of a pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Squared concentration of local counts after a move with bounded numbers
of source neighbors and destination neighbors. -/
theorem sum_sq_locality [DecidableEq α] (sources : β → Finset α) (old : α → ℝ) (new : β → ℝ)
    (fanIn fanOut : ℕ) (hnew : ∀ b, 0 ≤ new b)
    (hload : ∀ b, new b ≤ ∑ a ∈ sources b, old a)
    (hIn : ∀ b, (sources b).card ≤ fanIn)
    (hOut : ∀ a, (univ.filter fun b => a ∈ sources b).card ≤ fanOut) :
    ∑ b, new b ^ 2 ≤ (fanIn : ℝ) * fanOut * ∑ a, old a ^ 2 := by
  classical
  have hlocal (b : β) :
      new b ^ 2 ≤ (fanIn : ℝ) * ∑ a ∈ sources b, old a ^ 2 := by
    calc
      _ ≤ (∑ a ∈ sources b, old a) ^ 2 := by
        apply pow_le_pow_left₀ (hnew b) (hload b)
      _ ≤ ((sources b).card : ℝ) * ∑ a ∈ sources b, old a ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hIn b)
        (sum_nonneg fun a _ => sq_nonneg (old a))
  have hsum :
      (∑ b, ∑ a ∈ sources b, old a ^ 2) ≤ (fanOut : ℝ) * ∑ a, old a ^ 2 := by
    calc
      _ = ∑ b, ∑ a, if a ∈ sources b then old a ^ 2 else 0 := by
        simp_rw [← sum_filter]
        simp
      _ = ∑ a, ∑ b, if a ∈ sources b then old a ^ 2 else 0 := sum_comm
      _ ≤ ∑ a, (fanOut : ℝ) * old a ^ 2 := by
        apply sum_le_sum
        intro a _
        rw [← sum_filter]
        simpa using mul_le_mul_of_nonneg_right
          (show ((univ.filter fun b => a ∈ sources b).card : ℝ) ≤ fanOut
            by exact_mod_cast hOut a) (sq_nonneg (old a))
      _ = _ := (mul_sum _ _ _).symm
  calc
    _ ≤ ∑ b, (fanIn : ℝ) * ∑ a ∈ sources b, old a ^ 2 :=
      sum_le_sum fun b _ => hlocal b
    _ = (fanIn : ℝ) * ∑ b, ∑ a ∈ sources b, old a ^ 2 := (mul_sum _ _ _).symm
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- Some global motion leaves at most the expected upper bound on the total
nonlocal bits. The widths count multiplicities of the original segments. -/
theorem exists_site_rounding (prob : α → ℝ) (width length : β → ℝ)
    (separate : α → β → Bool) (C : ℝ) (hp : ∀ u, 0 ≤ prob u)
    (ht : ∑ u, prob u = 1) (hw : ∀ b, 0 ≤ width b)
    (hcross : ∀ b, (∑ u, if separate u b then prob u else 0) ≤ C * length b) :
    ∃ u, (∑ b, if separate u b then width b else 0) ≤ C * ∑ b, width b * length b := by
  classical
  let crossing (u : α) := ∑ b, if separate u b then width b else 0
  have hexp : ∑ u, prob u * crossing u ≤ C * ∑ b, width b * length b := by
    calc
      _ = ∑ b, width b * ∑ u, if separate u b then prob u else 0 := by
        unfold crossing
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro u _
        cases separate u b <;> simp [mul_comm]
      _ ≤ ∑ b, width b * (C * length b) := by
        exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hcross b) (hw b)
      _ = _ := by simp_rw [mul_left_comm (width _) C, mul_sum]
  by_contra! h
  obtain ⟨u, hu⟩ : ∃ u, 0 < prob u := by
    by_contra! hzero
    have : ∑ u, prob u ≤ 0 := sum_nonpos fun i _ => hzero i
    linarith
  have hstrict : ∑ u, prob u * (C * ∑ b, width b * length b) < ∑ u, prob u * crossing u :=
    sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_left (h v).le (hp v))
      ⟨u, mem_univ u, mul_lt_mul_of_pos_left (h u) hu⟩
  rw [← sum_mul, ht, one_mul] at hstrict
  linarith

end Epoch

end BorderVNP
end Computability
end OAI

end
