-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic
import OAI.Computability.BorderVNP.PackedResources
import Mathlib.Data.Finset.Sort
import OAI.Computability.BorderVNP.DiagonalPostInputMap

-- OAI/Computability/BorderVNP/PackedDeliveries.lean
section

/-!
# Consecutive private strings and public deliveries in Proposition 7.2

The public directory lists the initial sites of each bottom bundle in row-major order.
A string's offset is the sum of preceding string lengths. The consecutive processor tails
supply the storage, and the directory addresses every destination once, independently of the
strings' contents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

/-- Every index in an interval of length at most one block lies in its first or second block. -/
theorem interval_two_blocks (start len block : ℕ) (hlen : len ≤ block) (i : Fin len) :
    (start + i) / block = start / block ∨ (start + i) / block = start / block + 1 := by
  have hlo := Nat.div_le_div_right (c := block) (Nat.le_add_right start i)
  have hhi : (start + i) / block ≤ start / block + 1 := by
    rw [← Nat.add_div_right start (Nat.zero_lt_of_lt (i.isLt.trans_le hlen))]
    exact Nat.div_le_div_right (Nat.add_le_add_left (i.isLt.le.trans hlen) start)
  omega

/-- If two variable-width fields meet a half-open site block, at most one boundary separates
them when each field is at least the width of that site block. -/
theorem intersected_fields_adjacent (boundary : ℕ → ℕ) (ordered : Monotone boundary)
    (start width i j : ℕ) (wide : ∀ k, boundary k + width ≤ boundary (k + 1))
    (leftHit : start < boundary (i + 1)) (rightHit : boundary j < start + width) :
    j ≤ i + 1 := by
  by_contra! h
  have := (wide (i + 1)).trans (ordered (show i + 1 + 1 ≤ j by omega))
  omega

/-- The processor and position within its reserved tail for every bit in the public directory.
The capacity inequality is exactly the one for concatenating all the site strings. -/
def tailAddress {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) :
    ((j : Fin entries) × Fin (width j)) ↪ Fin processors × Fin tail :=
  (finSigmaFinEquiv.toEmbedding.trans (Fin.castLEEmb fits)).trans finProdFinEquiv.symm.toEmbedding

/-- Concatenation places a bit at its string's prefix offset plus its local position. -/
theorem tailAddress_linear {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) (j : Fin entries) (bit : Fin (width j)) :
    (finProdFinEquiv (tailAddress width fits ⟨j, bit⟩) : ℕ) =
      (∑ i : Fin j, width (Fin.castLE j.isLt.le i)) + bit := by
  change (finProdFinEquiv (finProdFinEquiv.symm _) : ℕ) = _
  rw [Equiv.apply_symm_apply]
  exact finSigmaFinEquiv_apply _

/-- The nonempty pieces of each short string come from at most two adjacent processor tails. -/
theorem private_string_two_tails {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) (j : Fin entries) (short : width j ≤ tail) :
    ∃ first : ℕ, ∀ bit : Fin (width j), ((tailAddress width fits ⟨j, bit⟩).1 : ℕ) = first ∨
      ((tailAddress width fits ⟨j, bit⟩).1 : ℕ) = first + 1 := by
  let start := ∑ i : Fin j, width (Fin.castLE j.isLt.le i)
  refine ⟨start / tail, fun bit ↦ ?_⟩
  change (finSigmaFinEquiv ⟨j, bit⟩ : ℕ) / tail = _ ∨ (finSigmaFinEquiv ⟨j, bit⟩ : ℕ) / tail = _
  simp only [finSigmaFinEquiv_apply]
  exact interval_two_blocks start _ tail short bit

/-- Fill occupied positions from the public directory and unused positions with zero. -/
def storeTails {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (strings : (j : Fin entries) → Fin (width j) → Bool)
    (address : Fin processors × Fin tail) : Bool :=
  let flat := finProdFinEquiv address
  if h : flat.val < ∑ j, width j then
    let bit := finSigmaFinEquiv.symm ⟨flat.val, h⟩
    strings bit.1 bit.2
  else false

/-- Reading the assigned tail position recovers the original private bit. -/
theorem read_stored_bit {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail)
    (strings : (j : Fin entries) → Fin (width j) → Bool) (bit : (j : Fin entries) × Fin (width j)) :
    storeTails width strings (tailAddress width fits bit) = strings bit.1 bit.2 := by
  have hflat : finProdFinEquiv (tailAddress width fits bit) = Fin.castLE fits (finSigmaFinEquiv bit) :=
    Equiv.apply_symm_apply finProdFinEquiv _
  unfold storeTails
  rw [hflat]
  simp only [Fin.val_castLE, Fin.is_lt, dite_true]
  exact congrArg (fun b : (j : Fin entries) × Fin (width j) ↦ strings b.1 b.2)
    (finSigmaFinEquiv.symm_apply_apply bit)

/-- Record of one public demand. Each bundle/site pair is numbered once regardless of how many
copies share its private string at the destination cell. -/
def privateDemand {bundles sites : ℕ} {Cell : Type*}
    (cell : Fin bundles × Fin sites → Cell) (j : Fin (bundles * sites)) :
    (Fin bundles × Fin sites) × Cell :=
  let key := finProdFinEquiv.symm j
  (key, cell key)

/-- The public order has exactly one record delivering the full private string of each bundle
and site to its assigned cell. All reads in that record return the intended bits. -/
theorem private_delivery_once {bundles sites processors tail : ℕ} {Cell : Type*}
    (cell : Fin bundles × Fin sites → Cell) (width : Fin (bundles * sites) → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) (strings : ∀ j, Fin (width j) → Bool)
    (key : Fin bundles × Fin sites) :
    ∃! j : Fin (bundles * sites), privateDemand cell j = (key, cell key) ∧
      ∀ bit : Fin (width j), storeTails width strings (tailAddress width fits ⟨j, bit⟩) = strings j bit := by
  refine ⟨finProdFinEquiv key, ⟨by simp [privateDemand], fun bit ↦ read_stored_bit ..⟩, ?_⟩
  intro j hj
  exact finProdFinEquiv.symm.injective ((congrArg Prod.fst hj.1).trans
    (finProdFinEquiv.symm_apply_apply key).symm)

/-- A team's private deliveries originate at distinct processor/bit addresses in its reserved
tails. This gives the required per-team bound even for uneven string lengths. -/
theorem private_origins_per_team {entries teams processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ teams * processors * tail) (team : Fin teams) :
    Fintype.card {bit : (j : Fin entries) × Fin (width j) //
      (finProdFinEquiv.symm ((tailAddress width fits bit).1)).1 = team} ≤ processors * tail := by
  let addr := tailAddress width fits
  let decode : Fin (teams * processors) × Fin tail ≃ (Fin teams × Fin processors) × Fin tail :=
    finProdFinEquiv.symm.prodCongr (Equiv.refl _)
  let e := addr.trans decode.toEmbedding
  let localAddr (bit : {bit : (j : Fin entries) × Fin (width j) //
      (finProdFinEquiv.symm ((tailAddress width fits bit).1)).1 = team}) : Fin processors × Fin tail :=
    ((e bit.val).1.2, (e bit.val).2)
  have inj : Function.Injective localAddr := by
    intro x y heq
    apply Subtype.ext
    apply e.injective
    have hl := congrArg (fun p : Fin processors × Fin tail ↦ p.1) heq
    have hr := congrArg (fun p : Fin processors × Fin tail ↦ p.2) heq
    exact Prod.ext (Prod.ext (x.property.trans y.property.symm) hl) hr
  simpa using Fintype.card_le_of_injective localAddr inj

/-- Adding the actual literal of every processor to the private requests costs at most twice
the total literal width of a team, as in Proposition 7.2(iii). -/
theorem private_and_literal_source_bound {entries teams processors tail literal : ℕ}
    (width : Fin entries → ℕ) (fits : ∑ j, width j ≤ teams * processors * tail)
    (tail_le : tail ≤ literal) (team : Fin teams) :
    Fintype.card {bit : (j : Fin entries) × Fin (width j) //
      (finProdFinEquiv.symm ((tailAddress width fits bit).1)).1 = team} +
        processors * literal ≤ 2 * (processors * literal) := by
  have h := (private_origins_per_team width fits team).trans (Nat.mul_le_mul_left processors tail_le)
  omega

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectory.lean
section

/-! # Public interval directory for the deliveries in Proposition 7.2

One row describes a positive-width intersection of a public field with a block. The private
directory crosses blocks of reserved processor-tail bits. The literal and additional-pin
directories cross blocks of consecutive slots at the initial sites.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Half-open intersection of the field starting at `start` with one block. The first
coordinate is the absolute start, and the second is the number of occupied bits. -/
def slice (start len block step : ℕ) : ℕ × ℕ :=
  let left := (start / block + step) * block
  let beginAt := max start left
  (beginAt, min (start + len) (left + block) - beginAt)

/-- The actual occupied positions are exactly the positions common to field and block. -/
theorem mem_slice_iff (start len block step i : ℕ) :
    let p := slice start len block step
    (p.1 ≤ i ∧ i < p.1 + p.2) ↔
      (start ≤ i ∧ i < start + len ∧
        (start / block + step)*block ≤ i ∧ i < (start / block + step)*block + block) := by
  dsimp [slice]
  omega

/-- Each field bit belongs to a unique intersecting block. At most `len / block + 2`
candidate intervals must be examined. -/
theorem slice_cover {start len block : ℕ} (hb : 0 < block) (i : Fin len) :
    ∃! k : Fin (len / block + 2), let p := slice start len block k
      p.1 ≤ start + i ∧ start + i < p.1 + p.2 := by
  have hstart := Nat.div_le_div_right (c := block) (Nat.le_add_right start i)
  have ha := Nat.mod_add_div start block
  have hx := Nat.mod_add_div (start+i) block
  have hl := Nat.mod_add_div len block
  have h1 := Nat.mod_lt start hb
  have h2 := Nat.mod_lt (start+i) hb
  have h3 := Nat.mod_lt len hb
  have h4 : (start+i)/block < start/block + len/block + 2 := by
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (start/block), Nat.mul_comm (len/block)]
    omega
  let k : Fin (len / block + 2) := ⟨(start+i)/block - start/block, by omega⟩
  have hk : start/block + k.val = (start+i)/block := Nat.add_sub_of_le hstart
  refine ⟨k, (mem_slice_iff ..).mpr ?_, fun j hj ↦ ?_⟩
  · rw [hk, Nat.mul_comm]
    have := i.isLt
    omega
  · have h := (mem_slice_iff ..).mp hj
    have hi : (start+i)/block = start/block + j.val := by
      apply Nat.le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.succ_mul] using h.2.2.2))
      · exact (Nat.le_div_iff_mul_le hb).mpr h.2.2.1
    exact Fin.ext (by omega)

/-- With one padded string at most as long as a processor tail, the third candidate is
unnecessary, even for a string beginning at the last bit of its tail. -/
theorem short_slice_cover {start len block : ℕ} (hb : 0 < block) (hs : len ≤ block) (i : Fin len) :
    ∃! k : Fin 2, let p := slice start len block k
      p.1 ≤ start + i ∧ start + i < p.1 + p.2 := by
  obtain ⟨k,hk,hu⟩ := slice_cover (start := start) hb i
  have hin := (mem_slice_iff ..).mp hk
  have lo := (Nat.le_div_iff_mul_le hb).mpr hin.2.2.1
  have hi := interval_two_blocks start len block hs i
  have small : k.val < 2 := by omega
  refine ⟨⟨k.val,small⟩,hk,fun j hj => ?_⟩
  have hj2 : j.val < len / block + 2 := lt_of_lt_of_le j.isLt (Nat.le_add_left 2 _)
  have h := hu ⟨j.val,hj2⟩ hj
  exact Fin.ext (congrArg (fun a : Fin (len / block + 2) => a.val) h)

/-- The fields fixed in the public placement frame. `fields` is one for ordinary literal
pins and two when the additional pinned field is also present. -/
structure Layout where
  /-- Number of teams. -/
  teams : ℕ
  /-- Number of processors per team. -/
  processors : ℕ
  /-- Width of a processor's literal field. -/
  literal : ℕ
  /-- Width of one exterior field in a processor's slots. -/
  link : ℕ
  /-- Number of initial sites per copy of the batch network. -/
  sites : ℕ
  /-- Number of raw slots in a site block. -/
  block : ℕ
  /-- Padded length of one private site description. -/
  description : ℕ
  /-- Number of bottom bundle/site pairs. -/
  entries : ℕ
  /-- Literal and optional extra pin fields per processor. -/
  fields : ℕ

/-- Seven public words consumed by the routing table builder. -/
structure Row where
  /-- Team supplying the live value. -/
  team : ℕ
  /-- Processor within that team. -/
  processor : ℕ
  /-- Zero for a literal, one for an additional pinned field. -/
  field : ℕ
  /-- First bit within the source field. -/
  offset : ℕ
  /-- Final cell receiving the data. -/
  cell : ℕ
  /-- First receiving slot within the chosen cell's bank. -/
  slot : ℕ
  /-- Number of consecutive bits copied. -/
  width : ℕ
  deriving DecidableEq

/-- Order used by the wire router's seven-word ABI. -/
def Row.words (row : Row) : List ℕ :=
  [row.team, row.processor, row.field, row.offset, row.cell, row.slot, row.width]

/-- Consecutive initial slots between the starts of successive processors' literal fields. -/
def Layout.stride (d : Layout) : ℕ := d.fields*d.literal + (d.teams-1)*d.link

/-- Padded descriptions are enumerated by bundle, site, and then tail piece. -/
def Layout.privateRow (d : Layout) (placed : ℕ → ℕ × ℕ) (j step : ℕ) : Row :=
  let tail := d.literal/2
  let start := j*d.description
  let p := slice start d.description tail step
  let processor := start/tail + step
  ⟨processor/d.processors, processor%d.processors, 0,
    d.literal-tail + (p.1-processor*tail), (placed j).1, (placed j).2+(p.1-start), p.2⟩

/-- Live deliveries are enumerated by team, processor, field and intersected site block.
The slot within the cell's bank advances by the bit's offset inside that site block. -/
def Layout.liveRow (d : Layout) (placed : ℕ → ℕ × ℕ) (team proc field step : ℕ) : Row :=
  let start := proc*d.stride + field*(d.literal+(d.teams-1)*d.link)
  let p := slice start d.literal d.block step
  let site := start/d.block + step
  let dest := placed (team*d.sites + site)
  ⟨team, proc, field, p.1-start, dest.1, dest.2+(p.1-site*d.block), p.2⟩

/-- Row-major candidate counts. Empty intersections are omitted by the writer. -/
def Layout.candidates (d : Layout) : ℕ :=
  2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2)

/-- Decode one candidate in directory order. The private placements are indexed by
bottom bundle and site and the live placements by team and initial site. -/
def Layout.row (d : Layout) (privatePlace livePlace : ℕ → ℕ × ℕ) (i : ℕ) : Row :=
  if i < 2*d.entries then d.privateRow privatePlace (i/2) (i%2)
  else
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let slot := j/k
    let proc := slot/d.fields
    d.liveRow livePlace (proc/d.processors) (proc%d.processors) (slot%d.fields) (j%k)

/-- Reading the actual rows in order visits exactly the positive intersections. -/
def Layout.directory (d : Layout) (privatePlace livePlace : ℕ → ℕ × ℕ) : List Row :=
  ((List.range d.candidates).map (d.row privatePlace livePlace)).filter (fun r => 0 < r.width)

/-- Sparse output never exceeds the number of candidates. -/
theorem Layout.directory_length_le (d : Layout) (p l : ℕ → ℕ × ℕ) :
    (d.directory p l).length ≤ d.candidates := by
  unfold directory
  simpa only [List.length_map, List.length_range] using List.length_filter_le _ ((List.range d.candidates).map (d.row p l))

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTailCapacity.lean
section

/-!
# Literal capacity for the private site descriptions

In Proposition 7.2 the public directory stores one description for each initial site of each
bottom bundle. The factor counting bottom bundles occurs on both sides of the storage budget.
The positive exponent gap absorbs the fixed index overhead uniformly in the allowed team size.
The floor of the literal width and its integer halving are both included.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- The volume and index overhead per processor, before dividing by the initial batch size,
are little-o of the batch size times the number of reserved bits in one processor's literal. -/
theorem eventually_private_tail_room {α τ : ℝ} (hα : 0 < α) (hsmall : α < 1 / 1000)
    (hτ : 0 < τ) (hτsmall : τ < α / 100) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A ε : ℝ, 0 ≤ A → 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
        A * (n : ℝ) ^ (1 + τ / 20) * (logWidth r n : ℝ) ^ D ≤
          ε * ((width n α * (literal α n / 2) : ℕ) : ℝ) := by
  obtain ⟨ω, hω, hlog⟩ := exists_polylog_budget D (show 0 < τ / 2000 by positivity)
  refine ⟨ω, hω, fun A ε hA hε ↦ ?_⟩
  have hlit : 0 < 1 - α / 3 := by linarith
  have batch := eventually_le_rounded_width (show α / 2 < α by linarith) hα
    (show (0 : ℝ) < 1 by norm_num) 1
  have data := eventually_le_rounded_width
    (show 1 + τ / 20 + τ / 2000 - α / 2 < 1 - α / 3 by linarith) hlit
    (show 0 < ε / 4 by positivity) A
  have two := eventually_le_rounded_width hlit hlit (show (0 : ℝ) < 1 by norm_num) 2
  filter_upwards [hlog, batch, data, two, eventually_ge_atTop 1] with n hl hb hd ht hn
  simp only [one_mul] at hb
  simp only [Real.rpow_zero, mul_one, one_mul] at ht
  have ht' : 2 ≤ literal α n := by exact_mod_cast ht
  have half : (literal α n : ℝ) ≤ 4 * ((literal α n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show literal α n ≤ 4 * (literal α n / 2) by omega)
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  intro r hr hrmax
  calc
    _ ≤ A * (n : ℝ) ^ (1 + τ / 20) * (n : ℝ) ^ (τ / 2000) :=
      mul_le_mul_of_nonneg_left (hl r hr hrmax) (by positivity)
    _ = (n : ℝ) ^ (α / 2) * (A * (n : ℝ) ^ (1 + τ / 20 + τ / 2000 - α / 2)) := by
      rw [mul_assoc, mul_left_comm _ A, ← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 2
      ring
    _ ≤ (width n α : ℝ) * (ε / 4 * literal α n) :=
      mul_le_mul hb hd (by positivity) (by positivity)
    _ ≤ (width n α : ℝ) * (ε / 4 * (4 * ((literal α n / 2 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left half (by positivity)) (by positivity)
    _ = _ := by rw [Nat.cast_mul]; ring

/-- All bottom bundles' site strings fit into the reserved tails of the actual number of
teams in (7.1), using the site-data bound from the volume in (7.2). -/
theorem eventually_private_directory_fits {α τ : ℝ} (hα : 0 < α) (hsmall : α < 1 / 1000)
    (hτ : 0 < τ) (hτsmall : τ < α / 100) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ r K V dB : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
        ((V * dB : ℕ) : ℝ) ≤ A * volume τ r n * (logWidth r n : ℝ) ^ D →
        K ^ epochs τ n * V * dB ≤ teams α τ K n * r * (literal α n / 2) := by
  obtain ⟨ω, hω, room⟩ := eventually_private_tail_room hα hsmall hτ hτsmall D
  refine ⟨ω, hω, fun A hA ↦ ?_⟩
  filter_upwards [room A 1 hA (by norm_num)] with n hn
  intro r K V dB hr hrmax hsite
  have hcap := hn r hr hrmax
  simp only [one_mul] at hcap
  have hper : V * dB ≤ r * (width n α * (literal α n / 2)) := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ (r : ℝ) * (A * (n : ℝ) ^ (1 + τ / 20) * (logWidth r n : ℝ) ^ D) := by
        simpa only [volume, mul_assoc, mul_left_comm] using hsite
      _ ≤ _ := by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hcap (by positivity)
  simpa only [teams, mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left (K ^ epochs τ n) hper

/-- Under the computed capacity, the publicly ordered directory recovers one string per
initial site and bottom bundle from the reserved processor tails. -/
theorem deliver_packed_directory {α τ : ℝ} {n K r V dB : ℕ} {Cell : Type*}
    (cell : Fin (K ^ epochs τ n) × Fin V → Cell)
    (fits : K ^ epochs τ n * V * dB ≤ teams α τ K n * r * (literal α n / 2))
    (strings : Fin (K ^ epochs τ n * V) → Fin dB → Bool)
    (key : Fin (K ^ epochs τ n) × Fin V) :
    let capacity : ∑ _j : Fin (K ^ epochs τ n * V), dB ≤
        teams α τ K n * r * (literal α n / 2) := by simpa using fits
    ∃! j, privateDemand cell j = (key, cell key) ∧ ∀ bit : Fin dB,
      storeTails (fun _ ↦ dB) strings (tailAddress (fun _ ↦ dB) capacity ⟨j, bit⟩) = strings j bit :=
  private_delivery_once cell (fun _ ↦ dB) _ strings key

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryBits.lean
section

/-! # Bitwise correspondence for compact private and live demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Every private bit is delivered once in one of the two possible tail pieces. The
source address is the original address in the concatenated reserved tails and the
destination is the proper offset at its assigned bundle/site. -/
theorem Layout.private_bit (d : Layout) (placed : ℕ → ℕ × ℕ) (j : ℕ)
    (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2) (bit : Fin d.description) :
    ∃! k : Fin 2, ∃ delta : ℕ,
      let row := d.privateRow placed j k
      delta < row.width ∧ row.cell = (placed j).1 ∧
        row.slot + delta = (placed j).2 + bit ∧
        (row.team * d.processors + row.processor)*(d.literal/2) +
          (row.offset + delta - (d.literal-d.literal/2)) = j*d.description + bit := by
  let start := j*d.description
  let tail := d.literal/2
  let sl (k : Fin 2) := slice start d.description tail k
  obtain ⟨k,hk,huniq⟩ := short_slice_cover (start := start) ht short bit
  have lower (x : Fin 2) : start ≤ (sl x).1 ∧ (start/tail+x)*tail ≤ (sl x).1 := by
    simp [sl,slice]
  refine ⟨k,⟨start+bit-(sl k).1,?_,rfl,?_,?_⟩,?_⟩
  · change start+bit-(sl k).1 < (sl k).2
    change (sl k).1 ≤ start+bit ∧ start+bit < (sl k).1 + (sl k).2 at hk
    omega
  · change (placed j).2 + ((sl k).1-start) + (start+bit-(sl k).1) = _
    have := (lower k).1
    change (sl k).1 ≤ start+bit ∧ _ at hk
    omega
  · let a := start/tail+k.val
    change (a/d.processors*d.processors+a%d.processors)*tail +
      (d.literal-tail+((sl k).1-a*tail)+(start+bit-(sl k).1)-(d.literal-tail)) = start+bit
    rw [Nat.div_add_mod' a d.processors]
    have hlow : a*tail ≤ (sl k).1 := (lower k).2
    change (sl k).1 ≤ start+bit ∧ _ at hk
    omega
  · rintro k' ⟨delta, hd, _, he, _⟩
    apply huniq
    change delta < (sl k').2 at hd
    change (placed j).2 + ((sl k').1-start) + delta = (placed j).2 + bit at he
    change (sl k').1 ≤ start+bit ∧ start+bit < (sl k').1 + (sl k').2
    have := (lower k').1
    omega

/-- Every bit of a literal or extra field is delivered in precisely one site-block
piece. Both offsets are measured in their actual ranges, and the block's placement
selects the receiving cell. -/
theorem Layout.live_bit (d : Layout) (placed : ℕ → ℕ × ℕ) (t p f : ℕ)
    (hb : 0 < d.block) (bit : Fin d.literal) :
    let start := p*d.stride + f*(d.literal+(d.teams-1)*d.link)
    let pos := start + bit
    let dest := placed (t*d.sites+pos/d.block)
    ∃! k : Fin (d.literal/d.block+2), ∃ delta : ℕ,
      let row := d.liveRow placed t p f k
      delta < row.width ∧ row.offset + delta = bit ∧ row.cell = dest.1 ∧
        row.slot + delta = dest.2 + pos%d.block := by
  dsimp only
  let start := p*d.stride + f*(d.literal+(d.teams-1)*d.link)
  let sl (k : ℕ) := slice start d.literal d.block k
  let pos := start + bit
  obtain ⟨k,hk,hu⟩ := slice_cover (start := start) hb bit
  have h : (sl k).1 ≤ pos ∧ pos < (sl k).1+(sl k).2 := hk
  have hi := (mem_slice_iff ..).mp hk
  have hp : pos / d.block = start/d.block+k.val := by
    apply Nat.le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.succ_mul] using hi.2.2.2))
    · exact (Nat.le_div_iff_mul_le hb).mpr hi.2.2.1
  have hlo : start ≤ (sl k).1 ∧ (start/d.block+k.val)*d.block ≤ (sl k).1 := by simp [sl,slice]
  refine ⟨k, ⟨pos-(sl k).1,?_,?_,?_,?_⟩,?_⟩
  · change pos-(sl k).1 < (sl k).2
    omega
  · change (sl k).1-start + (pos-(sl k).1) = bit.val
    dsimp [pos] at *
    omega
  · change (placed (t*d.sites + (start/d.block+k.val))).1 = (placed (t*d.sites+pos/d.block)).1
    rw [hp]
  · change (placed (t*d.sites+(start/d.block+k.val))).2 + ((sl k).1-(start/d.block+k.val)*d.block) +
      (pos-(sl k).1) = (placed (t*d.sites+pos/d.block)).2 + pos%d.block
    have hm := Nat.div_add_mod' pos d.block
    rw [hp] at hm ⊢
    omega
  · rintro k' ⟨delta,hd,he,_,_⟩
    apply hu
    change delta < (sl k').2 at hd
    change (sl k').1-start + delta = bit.val at he
    have hlow : start ≤ (sl k').1 := by simp [sl,slice]
    change (sl k').1 ≤ start+bit ∧ start+bit < (sl k').1+(sl k').2
    omega

/-- With the consecutive initial-site slot allocation, all three passes together inspect
at most eight candidates per team and initial site, independently of the bit widths. -/
theorem Layout.candidates_le (d : Layout) (hb : 0 < d.block) (fields : d.fields ≤ 2)
    (room : d.processors*d.literal ≤ d.sites*d.block) (sites : d.processors ≤ d.sites)
    (entries : d.entries ≤ d.teams*d.sites) : d.candidates ≤ 8*(d.teams*d.sites) := by
  have hmul : (d.processors*(d.literal/d.block))*d.block ≤ d.sites*d.block := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans room
  have hpieces : d.processors*(d.literal/d.block+2) ≤ 3*d.sites := by
    have h := Nat.le_of_mul_le_mul_right hmul hb
    rw [Nat.mul_add]
    omega
  calc
    d.candidates = 2*d.entries + (d.teams*d.fields)*(d.processors*(d.literal/d.block+2)) := by
      unfold candidates; ring
    _ ≤ 2*(d.teams*d.sites) + (d.teams*2)*(3*d.sites) := Nat.add_le_add
      (Nat.mul_le_mul_left _ entries) (Nat.mul_le_mul (Nat.mul_le_mul_left _ fields) hpieces)
    _ = _ := by ring

/-- Reading a private source through the concatenated processor tails returns the
original bit in the bundle/site description, with the same row-major offset as the router. -/
theorem Layout.private_storage (d : Layout) (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (strings : Fin d.entries → Fin d.description → Bool) (j : Fin d.entries) (b : Fin d.description) :
    let width : Fin d.entries → ℕ := fun _ => d.description
    let cap : ∑ x, width x ≤ d.teams*d.processors*(d.literal/2) := by simpa [width] using fits
    let a := tailAddress width cap ⟨j,b⟩
    (finProdFinEquiv a).val = j.val*d.description+b.val ∧ storeTails width strings a = strings j b := by
  dsimp only
  refine ⟨?_,read_stored_bit ..⟩
  rw [tailAddress_linear]
  simp

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryKeys.lean
section

/-! # Row-major candidate indices in the populated delivery table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Arithmetic index of one private bundle/site and one of its two tail pieces. -/
def privateIndex (j k : ℕ) := 2*j+k

/-- Arithmetic index of a live delivery piece in team, processor, field and site order. -/
def Layout.liveIndex (d : Layout) (t p f k : ℕ) :=
  2*d.entries + (d.literal/d.block+2)*(d.fields*(d.processors*t+p)+f)+k

private theorem pair_index_lt {n m i j : ℕ} (hi : i < n) (hj : j < m) : m*i+j < n*m := by
  have h := Nat.mul_le_mul_left m (show i+1 ≤ n from hi)
  rw [Nat.mul_succ] at h
  rw [Nat.mul_comm n m]
  omega

/-- Every private pair of indices decodes to its actual candidate, in its prefix of
the table. -/
theorem Layout.row_privateIndex (d : Layout) (pp lp : ℕ → ℕ × ℕ) (j : Fin d.entries) (k : Fin 2) :
    privateIndex j k < d.candidates ∧ d.row pp lp (privateIndex j k) = d.privateRow pp j k := by
  have h := pair_index_lt j.isLt k.isLt
  rw [Nat.mul_comm d.entries 2] at h
  refine ⟨h.trans_le (Nat.le_add_right ..),?_⟩
  simp only [Layout.row,privateIndex,h,ite_true,Nat.mul_add_div (by decide : 0 < 2),
    Nat.div_eq_of_lt k.isLt,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt]

/-- Every legal team, processor, field and intersected-site step decodes to that same
live-field candidate in the public directory. -/
theorem Layout.row_liveIndex (d : Layout) (pp lp : ℕ → ℕ × ℕ) (t : Fin d.teams) (p : Fin d.processors)
    (f : Fin d.fields) (k : Fin (d.literal/d.block+2)) :
    d.liveIndex t p f k < d.candidates ∧ d.row pp lp (d.liveIndex t p f k) = d.liveRow lp t p f k := by
  have h₁ := pair_index_lt t.isLt p.isLt
  have h₂ := pair_index_lt h₁ f.isLt
  have h₃ := pair_index_lt h₂ k.isLt
  refine ⟨?_,?_⟩
  · unfold liveIndex candidates
    omega
  · have hn : ¬ d.liveIndex t p f k < 2*d.entries := by unfold liveIndex; omega
    rw [Layout.row,ite_eq_right hn]
    simp only [liveIndex,Nat.add_assoc,Nat.add_sub_cancel_left,
      Nat.mul_add_div (Nat.zero_lt_of_lt k.isLt),Nat.mul_add_div (Nat.zero_lt_of_lt f.isLt),
      Nat.mul_add_div (Nat.zero_lt_of_lt p.isLt),Nat.div_eq_of_lt k.isLt,Nat.div_eq_of_lt f.isLt,
      Nat.div_eq_of_lt p.isLt,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt,
      Nat.mod_eq_of_lt f.isLt,Nat.mod_eq_of_lt p.isLt]

/-- The compact table contains precisely the nonempty rows at publicly enumerated
candidate positions. -/
theorem Layout.mem_directory_iff (d : Layout) (pp lp : ℕ → ℕ × ℕ) (r : Row) :
    r ∈ d.directory pp lp ↔ ∃ i < d.candidates, d.row pp lp i = r ∧ 0 < r.width := by
  simp only [directory,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  aesop

/-- Every private bit in the concatenation has a populated record carrying it from its
actual reserved processor tail to its receiving slot. -/
theorem Layout.private_delivered (d : Layout) (pp lp : ℕ → ℕ × ℕ) (j : Fin d.entries)
    (ht : 0 < d.literal/2) (hs : d.description ≤ d.literal/2) (bit : Fin d.description) :
    ∃ r ∈ d.directory pp lp, ∃ e < r.width,
      r.cell = (pp j).1 ∧ r.slot+e = (pp j).2+bit ∧
      (r.team*d.processors+r.processor)*(d.literal/2)+(r.offset+e-(d.literal-d.literal/2)) =
        j.val*d.description+bit := by
  obtain ⟨k,⟨e,he,hc,hd,hsrc⟩,_⟩ := d.private_bit pp j ht hs bit
  obtain ⟨hindex,hrow⟩ := d.row_privateIndex pp lp j k
  exact ⟨_,(d.mem_directory_iff ..).mpr ⟨_,hindex,hrow,Nat.zero_lt_of_lt he⟩,e,he,hc,hd,hsrc⟩

/-- Every processor pin, including the extra substituted pin field, reaches its original
site-block slot through an actually populated interval. -/
theorem Layout.live_delivered (d : Layout) (pp lp : ℕ → ℕ × ℕ) (t : Fin d.teams) (p : Fin d.processors)
    (f : Fin d.fields) (hb : 0 < d.block) (bit : Fin d.literal) :
    let pos := p.val*d.stride+f.val*(d.literal+(d.teams-1)*d.link)+bit
    let dest := lp (t.val*d.sites+pos/d.block)
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.team = t.val ∧ r.processor = p.val ∧
      r.field = f.val ∧ r.offset+e = bit.val ∧ r.cell = dest.1 ∧ r.slot+e = dest.2+pos%d.block := by
  obtain ⟨k,⟨e,he,ho,hc,hd⟩,_⟩ := d.live_bit lp t p f hb bit
  obtain ⟨hindex,hrow⟩ := d.row_liveIndex pp lp t p f k
  exact ⟨_,(d.mem_directory_iff ..).mpr ⟨_,hindex,hrow,Nat.zero_lt_of_lt he⟩,e,he,rfl,rfl,rfl,ho,hc,hd⟩

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewIntervals.lean
section

/-! # Ordered intervals shared by a pair of exterior fields

At offset `j`, the two ends may fall in different blocks of their respective
teams. A public cable is one nonempty intersection with a block at each end.
Its bits retain their original order in the field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {F : Type} {link : ℕ} (start : F → Bool → ℕ) (g : ℕ)

/-- The two site blocks containing offset `j` of a paired field. -/
def blockPair (f : F) (j : Fin link) : ℕ × ℕ :=
  ((start f false + j.val) / g, (start f true + j.val) / g)

/-- Only occupied pairs of site blocks receive a cable. -/
def Pieces (link : ℕ) := Σ f : F, ↥(Finset.univ.image (blockPair (link := link) start g f))

instance [Fintype F] : Fintype (Pieces start g link) :=
  inferInstanceAs (Fintype (Σ f : F, ↥(Finset.univ.image (blockPair (link := link) start g f))))

/-- Offsets in one cable, measured in the original ordered link field. -/
def pieceOffsets (c : Pieces start g link) : Finset (Fin link) :=
  univ.filter fun j => blockPair start g c.1 j = c.2.val

/-- Number of actual bit wires represented by one public cable. -/
def pieceWidth (c : Pieces start g link) : ℕ := (pieceOffsets start g c).card

/-- Every public cable contains at least one bit. -/
theorem pieceWidth_pos (c : Pieces start g link) : 0 < pieceWidth start g c := by
  obtain ⟨j, _, hj⟩ := mem_image.mp c.2.property
  exact card_pos.mpr ⟨j, by simp [pieceOffsets,hj]⟩

/-- Original ordered offset of a particular cable bit. -/
def pieceOffset (c : Pieces start g link) (j : Fin (pieceWidth start g c)) : Fin link :=
  ((pieceOffsets start g c).orderIsoOfFin rfl j).val

/-- Both ends agree on the original order of the bits in a cable. -/
theorem pieceOffset_strictMono (c : Pieces start g link) : StrictMono (pieceOffset start g c) :=
  fun _ _ h => ((pieceOffsets start g c).orderIsoOfFin rfl).strictMono h

/-- Both block addresses are constant throughout an ordered cable. -/
theorem pieceOffset_blocks (c : Pieces start g link) (j : Fin (pieceWidth start g c)) :
    blockPair start g c.1 (pieceOffset start g c j) = c.2.val :=
  (mem_filter.mp (((pieceOffsets start g c).orderIsoOfFin rfl j).property)).2

/-- Grouping by both endpoint blocks preserves every bit of every field exactly once. -/
noncomputable def pieceBits : (Σ c : Pieces start g link, Fin (pieceWidth start g c)) ≃ F × Fin link where
  toFun x := (x.1.1, pieceOffset start g x.1 x.2)
  invFun x :=
    let c : Pieces start g link := ⟨x.1, ⟨blockPair start g x.1 x.2, mem_image_of_mem _ (mem_univ _)⟩⟩
    ⟨c, ((pieceOffsets start g c).orderIsoOfFin rfl).symm ⟨x.2, by simp [pieceOffsets,c]⟩⟩
  left_inv := by
    rintro ⟨⟨f,⟨p,hp⟩⟩,j⟩
    have he := pieceOffset_blocks start g (⟨f,⟨p,hp⟩⟩ : Pieces start g link) j
    dsimp only at he ⊢
    generalize hz : pieceOffset start g (⟨f,⟨p,hp⟩⟩ : Pieces start g link) j = z at he ⊢
    subst p
    congr 1
    apply ((pieceOffsets start g _).orderIsoOfFin rfl).injective
    rw [OrderIso.apply_symm_apply]
    exact Subtype.ext hz.symm
  right_inv := by
    rintro ⟨f,j⟩
    simp [pieceOffset]

/-- The cable contains all offsets between any two of its offsets. -/
theorem pieceOffsets_between (c : Pieces start g link) {i j k : Fin link}
    (hi : i ∈ pieceOffsets start g c) (hk : k ∈ pieceOffsets start g c) (hij : i ≤ j) (hjk : j ≤ k) :
    j ∈ pieceOffsets start g c := by
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hk).2
  have ht (s : Bool) : (start c.1 s + i.val)/g = (start c.1 s + j.val)/g := by
    apply Nat.le_antisymm (Nat.div_le_div_right (Nat.add_le_add_left hij _))
    apply (Nat.div_le_div_right (Nat.add_le_add_left hjk _)).trans_eq
    cases s
    · exact congrArg Prod.fst (h₂.trans h₁.symm)
    · exact congrArg Prod.snd (h₂.trans h₁.symm)
  exact mem_filter.mpr ⟨mem_univ _, (Prod.ext (ht false).symm (ht true).symm).trans h₁⟩

/-- All wires meeting one source block fit in its `g` bit slots. -/
theorem pieceWidth_le (hg : 0 < g) (c : Pieces start g link) : pieceWidth start g c ≤ g := by
  let off (j : Fin (pieceWidth start g c)) : Fin g :=
    ⟨(start c.1 false + (pieceOffset start g c j).val) % g, Nat.mod_lt _ hg⟩
  have hinj : Function.Injective off := by
    intro i j h
    have hi := congrArg Prod.fst (pieceOffset_blocks start g c i)
    have hj := congrArg Prod.fst (pieceOffset_blocks start g c j)
    have hdiv := hi.trans hj.symm
    change (start c.1 false + (pieceOffset start g c i).val)/g =
      (start c.1 false + (pieceOffset start g c j).val)/g at hdiv
    have hmod := congrArg Fin.val h
    dsimp [off] at hmod
    have h₁ := Nat.div_add_mod' (start c.1 false + (pieceOffset start g c i).val) g
    have h₂ := Nat.div_add_mod' (start c.1 false + (pieceOffset start g c j).val) g
    rw [hdiv,hmod] at h₁
    exact (pieceOffset_strictMono start g c).injective (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective off hinj

/-- Clipped field-relative start and exclusive end for a pair of block records. -/
def pieceBounds (c : Pieces start g link) : ℕ × ℕ :=
  let a := c.2.val.1 * g
  let b := c.2.val.2 * g
  (max (a - start c.1 false) (b - start c.1 true),
    min link (min (a + g - start c.1 false) (b + g - start c.1 true)))

/-- The two endpoint block numbers determine the interval by elementary address
arithmetic, including partial blocks at both ends. -/
theorem mem_pieceBounds (hg : 0 < g) (c : Pieces start g link) (j : Fin link) :
    j ∈ pieceOffsets start g c ↔ (pieceBounds start g c).1 ≤ j.val ∧ j.val < (pieceBounds start g c).2 := by
  simp only [pieceOffsets,mem_filter,mem_univ,true_and,blockPair,Prod.ext_iff,
    Nat.div_eq_iff hg,pieceBounds, max_le_iff,lt_min_iff]
  have := j.isLt
  omega

private def intervalBit (c : Pieces start g link) (j : Fin ((pieceBounds start g c).2 - (pieceBounds start g c).1)) :
    Fin link :=
  ⟨(pieceBounds start g c).1+j.val, by
    have hj := j.isLt
    have h : (pieceBounds start g c).2 ≤ link := Nat.min_le_left _ _
    omega⟩

/-- The public interval width is the difference of its two clipped endpoints. -/
theorem pieceWidth_eq_bounds (hg : 0 < g) (c : Pieces start g link) :
    pieceWidth start g c = (pieceBounds start g c).2 - (pieceBounds start g c).1 := by
  let lo := (pieceBounds start g c).1
  let hi := (pieceBounds start g c).2
  let E : Fin (hi-lo) ≃ ↥(pieceOffsets start g c) := {
    toFun j := ⟨intervalBit start g c j,(mem_pieceBounds _ _ hg _ _).mpr (by
      change lo ≤ lo+j.val ∧ lo+j.val < hi
      have := j.isLt
      omega)⟩
    invFun j := ⟨j.val.val-lo,by
      have h := (mem_pieceBounds _ _ hg _ _).mp j.property
      change lo ≤ j.val.val ∧ j.val.val < hi at h
      omega⟩
    left_inv j := Fin.ext (by change lo+j.val-lo = j.val; omega)
    right_inv j := Subtype.ext (Fin.ext (by
      have h := (mem_pieceBounds _ _ hg _ _).mp j.property
      change lo ≤ j.val.val ∧ _ at h
      change lo + (j.val.val-lo) = j.val.val
      omega)) }
  simpa only [pieceWidth,Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr E).symm

/-- The `j`th shared bit is located by a single addition to the clipped start. -/
theorem pieceOffset_eq_start_add (hg : 0 < g) (c : Pieces start g link) (j : Fin (pieceWidth start g c)) :
    (pieceOffset start g c j).val = (pieceBounds start g c).1 + j.val := by
  let next (i : Fin (pieceWidth start g c)) := intervalBit start g c (Fin.cast (pieceWidth_eq_bounds _ _ hg c) i)
  have belongs (i : Fin (pieceWidth start g c)) : next i ∈ pieceOffsets start g c := by
    apply (mem_pieceBounds _ _ hg _ _).mpr
    change (pieceBounds start g c).1 ≤ (pieceBounds start g c).1+i.val ∧
      (pieceBounds start g c).1+i.val < (pieceBounds start g c).2
    have hi := i.isLt
    have he := pieceWidth_eq_bounds start g hg c
    omega
  have mono : StrictMono next := fun _ _ h => Nat.add_lt_add_left h _
  have he := Finset.orderEmbOfFin_unique (s := pieceOffsets start g c) rfl belongs mono
  exact congrArg Fin.val (congrFun he j).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewFieldCount.lean
section

/-! # Public exterior cable records at an initial site

Physical fields are named by team, processor, and skipped partner rank.
A block of at most a link width meets at most two such fields. For each
of those fields, the corresponding offsets at the partner meet at most
two of its blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {F T : Type} {r R : ℕ} (ends : Bool × F ↪ T × (Fin r × Fin R))
variable (literal stride link g : ℕ)

/-- Absolute start of the exterior field, in processor and partner-rank order. -/
def endStart (f : F) (s : Bool) : ℕ :=
  (ends (s,f)).2.1.val * stride + literal + (ends (s,f)).2.2.val * link

/-- One cable descriptor at the indicated end, including the team name of its block. -/
def endBlock (c : Pieces (endStart ends literal stride link) g link) (s : Bool) : T × ℕ :=
  ((ends (s,c.1)).1, if s then c.2.val.2 else c.2.val.1)

/-- Lexicographic processor and partner-rank ordinal. -/
def fieldOrdinal (v : Fin r × Fin R) : ℕ := v.1.val*R + v.2.val

private theorem ordinal_inj : Function.Injective (fieldOrdinal (r := r) (R := R)) := by
  intro v w h
  apply finProdFinEquiv.injective
  apply Fin.ext
  simpa [fieldOrdinal,finProdFinEquiv_apply_val,Nat.add_comm,Nat.mul_comm] using h

private theorem proc_le {v w : Fin r × Fin R} (h : fieldOrdinal v ≤ fieldOrdinal w) : v.1.val ≤ w.1.val := by
  by_contra! hz
  have hx := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hz)
  rw [Nat.succ_mul] at hx
  have := w.2.isLt
  dsimp [fieldOrdinal] at h
  omega

private theorem gap (fits : R*link ≤ stride) (a b : Bool × F) (k : ℕ)
    (h : fieldOrdinal (ends a).2 + k ≤ fieldOrdinal (ends b).2) :
    endStart ends literal stride link a.2 a.1 + k*link ≤ endStart ends literal stride link b.2 b.1 := by
  have hz (x : Bool × F) : endStart ends literal stride link x.2 x.1 =
      fieldOrdinal (ends x).2 * link + (ends x).2.1.val*(stride-R*link) + literal := by
    rcases x with ⟨s,f⟩
    unfold endStart fieldOrdinal
    rw [show stride = (stride-R*link)+R*link from (Nat.sub_add_cancel fits).symm] at ⊢
    rw [Nat.add_sub_cancel]
    ring
  have hl := Nat.mul_le_mul_right link h
  have hp := Nat.mul_le_mul_right (stride-R*link) (proc_le (show fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2 by omega))
  rw [Nat.add_mul] at hl
  rw [hz a,hz b]
  omega

private theorem same_block_lt {x y b : ℕ} (hb : 0 < b) (he : x/b = y/b) : x < y+b := by
  have hx := Nat.div_add_mod' x b
  have hy := Nat.div_add_mod' y b
  have hm := Nat.mod_lt x hb
  rw [he] at hx
  omega

private def sample (c : Pieces (endStart ends literal stride link) g link) : Fin link :=
  pieceOffset _ _ c ⟨0,pieceWidth_pos _ _ c⟩

private theorem sample_block (c : Pieces (endStart ends literal stride link) g link) (s : Bool) :
    (endStart ends literal stride link c.1 s + (sample ends literal stride link g c).val)/g =
      (endBlock ends literal stride link g c s).2 := by
  have h := pieceOffset_blocks _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  cases s
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

variable {ends literal stride link g}

/-- One fixed-width block meets at most two successive fields in the actual
processor-major order, including the gap for literal and additional pin fields. -/
theorem field_ordinal_le_succ {a b : Bool × F} {i j : Fin link}
    (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link)
    (he : (endStart ends literal stride link a.2 a.1 + i.val)/g =
      (endStart ends literal stride link b.2 b.1 + j.val)/g) :
    fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2+1 := by
  by_contra! h
  have hh := gap ends literal stride link fits b a 2 (by omega)
  have hc := same_block_lt hg he
  have hj := j.isLt
  omega

/-- The public descriptors for positive exterior cables at one site of one
team number at most four. Empty intervals receive no descriptors. -/
theorem ends_per_block [Fintype F] [DecidableEq T] (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link) (u : T) (s : ℕ) :
    (univ.filter fun x : Bool × Pieces (endStart ends literal stride link) g link =>
      endBlock ends literal stride link g x.2 x.1 = (u,s)).card ≤ 4 := by
  let L := endStart ends literal stride link
  let A := {x : Bool × Pieces L g link // endBlock ends literal stride link g x.2 x.1 = (u,s)}
  let code (x : A) : Fin 2 × Fin 2 :=
    (⟨fieldOrdinal (ends (x.val.1,x.val.2.1)).2 % 2, Nat.mod_lt _ (by decide)⟩,
     ⟨(endBlock ends literal stride link g x.val.2 (!x.val.1)).2 % 2, Nat.mod_lt _ (by decide)⟩)
  have inj : Function.Injective code := by
    rintro ⟨⟨a,c⟩,ha⟩ ⟨⟨b,d⟩,hb⟩ he
    have hx := congrArg (fun y : Fin 2 × Fin 2 => y.1.val) he
    have hy := congrArg (fun y : Fin 2 × Fin 2 => y.2.val) he
    dsimp only [code] at hx hy
    let i := sample ends literal stride link g c
    let j := sample ends literal stride link g d
    have site : (L c.1 a + i.val)/g = (L d.1 b + j.val)/g :=
      (sample_block _ _ _ _ _ c a).trans ((congrArg Prod.snd (ha.trans hb.symm)).trans
        (sample_block _ _ _ _ _ d b).symm)
    have h₁ := field_ordinal_le_succ (a := (a,c.1)) (b := (b,d.1)) fits hg small site
    have h₂ := field_ordinal_le_succ (a := (b,d.1)) (b := (a,c.1)) fits hg small site.symm
    have hv : fieldOrdinal (ends (a,c.1)).2 = fieldOrdinal (ends (b,d.1)).2 := by omega
    have hteam := congrArg Prod.fst (ha.trans hb.symm)
    change (ends (a,c.1)).1 = (ends (b,d.1)).1 at hteam
    have hfield := ends.injective (Prod.ext hteam (ordinal_inj hv))
    rcases c with ⟨f,c,hc⟩
    rcases d with ⟨z,d,hd⟩
    change (a,f) = (b,z) at hfield
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hfield
    have ij := same_block_lt hg site
    have ji := same_block_lt hg site.symm
    change L f a + i.val < L f a + j.val + g at ij
    change L f a + j.val < L f a + i.val + g at ji
    have nr (v w : Fin link) (h : v.val < w.val+g) :
        (L f (!a)+v.val)/g ≤ (L f (!a)+w.val)/g + 1 := by
      rw [← Nat.add_div_right _ hg]
      exact Nat.div_le_div_right (by omega)
    have rem₁ := nr i j (by omega)
    have rem₂ := nr j i (by omega)
    have hi := sample_block ends literal stride link g (⟨f,⟨c,hc⟩⟩ : Pieces L g link) (!a)
    have hj := sample_block ends literal stride link g (⟨f,⟨d,hd⟩⟩ : Pieces L g link) (!a)
    change (L f (!a)+i.val)/g = _ at hi
    change (L f (!a)+j.val)/g = _ at hj
    rw [hi,hj] at rem₁ rem₂
    have hremote : (endBlock ends literal stride link g (⟨f,⟨c,hc⟩⟩ : Pieces L g link) (!a)).2 =
      (endBlock ends literal stride link g (⟨f,⟨d,hd⟩⟩ : Pieces L g link) (!a)).2 := by omega
    have hlocal := congrArg Prod.snd (ha.trans hb.symm)
    have hcd : c = d := by
      cases a
      · exact Prod.ext hlocal hremote
      · exact Prod.ext hremote hlocal
    subst d
    rfl
  simpa [A,Fintype.card_subtype] using Fintype.card_le_of_injective code inj

private theorem ordinal_le_of_raw {a b : Bool × F} {i j : Fin link}
    (fits : R*link ≤ stride)
    (he : endStart ends literal stride link a.2 a.1 + i.val =
      endStart ends literal stride link b.2 b.1 + j.val) :
    fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2 := by
  by_contra! h
  have hz := gap ends literal stride link fits b a 1 (by omega)
  have := j.isLt
  omega

/-- All bits in the incident exterior intervals at one team and block together
fit in its actual `g` raw slots. Distinct intervals cannot claim the same bit. -/
theorem width_per_block [Fintype F] [DecidableEq T] (fits : R*link ≤ stride) (hg : 0 < g) (u : T) (s : ℕ) :
    (∑ x : {x : Bool × Pieces (endStart ends literal stride link) g link //
      endBlock ends literal stride link g x.2 x.1 = (u,s)}, pieceWidth _ _ x.val.2) ≤ g := by
  let L := endStart ends literal stride link
  let A := {x : Bool × Pieces L g link // endBlock ends literal stride link g x.2 x.1 = (u,s)}
  let Bits := Σ x : A, Fin (pieceWidth L g x.val.2)
  let pos (x : Bits) := L x.1.val.2.1 x.1.val.1 + (pieceOffset L g x.1.val.2 x.2).val
  let loc (x : Bits) : Fin g := ⟨pos x % g,Nat.mod_lt _ hg⟩
  have addr (x : Bits) : pos x / g = s := by
    have h := pieceOffset_blocks L g x.1.val.2 x.2
    have he := congrArg Prod.snd x.1.property
    rcases x with ⟨⟨⟨a,c⟩,ha⟩,i⟩
    cases a
    · exact (congrArg Prod.fst h).trans he
    · exact (congrArg Prod.snd h).trans he
  have hi : Function.Injective loc := by
    intro x y h
    have hx := Nat.div_add_mod' (pos x) g
    have hy := Nat.div_add_mod' (pos y) g
    have hm := congrArg Fin.val h
    change pos x % g = pos y % g at hm
    rw [addr x,hm] at hx
    rw [addr y] at hy
    have he := hx.symm.trans hy
    rcases x with ⟨⟨⟨a,⟨f,⟨c,hc⟩⟩⟩,ha⟩,i⟩
    rcases y with ⟨⟨⟨b,⟨z,⟨d,hd⟩⟩⟩,hb⟩,j⟩
    let ci : Pieces L g link := ⟨f,⟨c,hc⟩⟩
    let cj : Pieces L g link := ⟨z,⟨d,hd⟩⟩
    change L f a + (pieceOffset L g ci i).val = L z b + (pieceOffset L g cj j).val at he
    have hv := Nat.le_antisymm (ordinal_le_of_raw (a := (a,f)) (b := (b,z)) fits he)
      (ordinal_le_of_raw (a := (b,z)) (b := (a,f)) fits he.symm)
    have ht := congrArg Prod.fst (ha.trans hb.symm)
    change (ends (a,f)).1 = (ends (b,z)).1 at ht
    have hfield := ends.injective (Prod.ext ht (ordinal_inj hv))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hfield
    have hoff := Fin.ext (Nat.add_left_cancel he)
    have hcd := (pieceOffset_blocks L g ci i).symm.trans
      ((congrArg (blockPair L g f) hoff).trans (pieceOffset_blocks L g cj j))
    change c = d at hcd
    subst d
    have hij := (pieceOffset_strictMono L g ci).injective hoff
    subst j
    rfl
  simpa [Bits,A,Fintype.card_sigma] using Fintype.card_le_of_injective loc hi

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionDataSlabs.lean
section

/-! # Distinct destination bits in the compacted data directory and the cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open CellSlabs Function
open scoped Classical

/-- Candidate numbers retained by the positive-width compacting writer. -/
def Layout.populated (d : Layout) (pp lp : ℕ → ℕ × ℕ) : List ℕ :=
  (List.range d.candidates).filter fun i => 0 < (d.row pp lp i).width

/-- The concrete demand directory preserves the exact increasing order of the
selected candidate numbers. -/
theorem Layout.directory_eq_populated (d : Layout) (pp lp : ℕ → ℕ × ℕ) :
    d.directory pp lp = (d.populated pp lp).map (d.row pp lp) := by
  simp [Layout.directory,Layout.populated,List.filter_map,Function.comp_def]

/-- Candidate number of each actual populated row. Filtering never identifies two
indices, including when two records have the same source or target team. -/
def Layout.populatedIndex (d : Layout) (pp lp : ℕ → ℕ × ℕ) :
    Fin (d.directory pp lp).length ↪ Fin d.candidates where
  toFun i :=
    let h : i.val < (d.populated pp lp).length := by simpa only [d.directory_eq_populated,List.length_map] using i.isLt
    let n := (d.populated pp lp)[i.val]'h
    ⟨n, List.mem_range.mp (List.mem_filter.mp (List.getElem_mem h)).1⟩
  inj' := by
    intro i j e
    have same := congrArg Fin.val e
    have nd : (d.populated pp lp).Nodup := List.nodup_range.filter _
    exact Fin.ext (nd.getElem_inj_iff.mp same)

/-- Reading a compacted input record is the candidate evaluated at its true public number. -/
theorem Layout.populatedRow (d : Layout) (pp lp : ℕ → ℕ × ℕ) (i : Fin (d.directory pp lp).length) :
    (d.directory pp lp)[i.val] = d.row pp lp (d.populatedIndex pp lp i) := by
  simp only [d.directory_eq_populated,List.getElem_map]
  rfl

namespace DataSlabs

variable {A : Type*} [Fintype A] {cells : ℕ}
variable (cell : A → Fin cells) (row : A ↪ ℕ) (width : A → ℕ)

/-- Physical size of the supplied-data portion of a cell bank. -/
noncomputable def size (c : Fin cells) : ℕ := ∑ t, if cell t = c then width t else 0

/-- Within-cell displacement of the first bit of a supplied private description or
live input block. Only the widths of earlier supplied words belonging to this cell
contribute. -/
noncomputable def base (a : A) : ℕ :=
  start row (fun t => if cell t = cell a then width t else 0) a

/-- The slot interval fits into its owning bank even for an empty supplied word. -/
theorem base_end_le (a : A) : base cell row width a + width a ≤ size cell width (cell a) := by
  simpa [base,size] using end_le_capacity row (fun t => if cell t = cell a then width t else 0) a

/-- The fixed-stride absolute address used by the two-word cell-owner directory. -/
noncomputable def address (origin stride : ℕ) (x : (a : A) × Fin (width a)) : ℕ :=
  origin+(cell x.1).val*stride+base cell row width x.1+x.2.val

/-- The absolute addresses distinguish every supplied slot on every cell. Within one
cell this uses the checked row-prefix bijection. Across cells it uses the fitted stride. -/
theorem address_injective (origin stride : ℕ) (room : ∀ c, size cell width c ≤ stride) :
    Injective (address cell row width origin stride) := by
  rintro ⟨a,k⟩ ⟨b,j⟩ eq
  change origin + (cell a).val*stride + base cell row width a + k.val =
    origin + (cell b).val*stride + base cell row width b + j.val at eq
  have ha := (Nat.add_lt_add_left k.isLt _).trans_le ((base_end_le cell row width a).trans (room _))
  have hb := (Nat.add_lt_add_left j.isLt _).trans_le ((base_end_le cell row width b).trans (room _))
  have same : cell a = cell b := by
    apply Fin.ext
    rcases lt_trichotomy (cell a).val (cell b).val with hl | he | hg
    · have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at h; omega
    · exact he
    · have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hg)
      rw [Nat.succ_mul] at h; omega
  let wid := fun t => if cell t = cell a then width t else 0
  let ka : Fin (wid a) := ⟨k.val, by simp [wid]⟩
  let jb : Fin (wid b) := ⟨j.val, by simp [wid,same]⟩
  have val : (ordinal row wid ⟨a,ka⟩).val = (ordinal row wid ⟨b,jb⟩).val := by
    have eb : base cell row width b = start row wid b := by simp [base,wid,same]
    change base cell row width a + k.val = start row wid b + j.val
    rw [← eb]
    rw [same] at eq
    omega
  have hk := (ordinal row wid).injective (Fin.ext val)
  have eab : a = b := congrArg Sigma.fst hk
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext (by omega : k.val = j.val))

end DataSlabs
end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryInverse.lean
section

/-! # Inverting the source-bit address of a populated delivery interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

private theorem quotient {x i block : ℕ} (hb : 0 < block) (lo : i*block ≤ x)
    (hi : x < i*block+block) : x/block = i :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr
    (by simpa only [Nat.succ_mul] using hi))) ((Nat.le_div_iff_mul_le hb).mpr lo)

private theorem inside {start len block k e : ℕ} (h : e < (slice start len block k).2) :
    let x := (slice start len block k).1+e
    start ≤ x ∧ x < start+len ∧ (start/block+k)*block ≤ x ∧ x < (start/block+k)*block+block :=
  (mem_slice_iff ..).mp ⟨Nat.le_add_right ..,Nat.add_lt_add_left h _⟩

/-- Reconstruct the originating candidate and its local bit offset from a physical
processor and a bit of its private literal tail. -/
def Layout.recoverPrivate (d : Layout) (team proc off : ℕ) : ℕ × ℕ :=
  let tail := d.literal/2
  let procNum := team*d.processors+proc
  let x := procNum*tail+off
  let j := x/d.description
  let k := procNum-(j*d.description/tail)
  (privateIndex j k,x-(slice (j*d.description) d.description tail k).1)

/-- Reconstruct the originating candidate and offset from a processor's literal or
additional pinned field. -/
def Layout.recoverLive (d : Layout) (team proc field off : ℕ) : ℕ × ℕ :=
  let start := proc*d.stride+field*(d.literal+(d.teams-1)*d.link)
  let pos := start+off
  let k := pos/d.block-start/d.block
  (d.liveIndex team proc field k,pos-(slice start d.literal d.block k).1)

/-- A private source bit is inside the reserved tail, and determines its row and
intra-row offset uniquely, even at a boundary between processors. -/
theorem Layout.recover_privateRow (d : Layout) (pp : ℕ → ℕ × ℕ) (j k e : ℕ) :
    let row := d.privateRow pp j k
    let off := row.offset+e-(d.literal-d.literal/2)
    e < row.width → off < d.literal/2 ∧
      d.recoverPrivate row.team row.processor off = (privateIndex j k,e) := by
  let start := j*d.description
  let tail := d.literal/2
  let num := start/tail+k
  let sl := slice start d.description tail k
  let off := sl.1-num*tail+e
  let pos := sl.1+e
  have hlow : num*tail ≤ sl.1 := le_max_right ..
  have ho : d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail) = off := by dsimp [off]; omega
  dsimp only
  intro hd
  change e < sl.2 at hd
  obtain ⟨hstart,hend,_,hblock⟩ := inside hd
  change start ≤ pos at hstart
  change pos < start+d.description at hend
  change pos < num*tail+tail at hblock
  have hx : num*tail+off = pos := by dsimp only [off,pos]; omega
  have hdiv : pos/d.description = j := quotient (by omega) hstart hend
  change d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail) < tail ∧
    d.recoverPrivate (num/d.processors) (num%d.processors)
      (d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail)) = _
  rw [ho]
  refine ⟨by omega,?_⟩
  simp only [recoverPrivate,Nat.div_add_mod',show num*(d.literal/2)+off = pos from hx,hdiv]
  have hsub : num-j*d.description/(d.literal/2) = k := by dsimp only [num,start,tail]; omega
  rw [hsub]
  change (_,pos-sl.1) = _
  congr 1
  dsimp only [pos]
  omega

/-- A live delivery address lies within the processor field and determines its original
public row and local offset. -/
theorem Layout.recover_liveRow (d : Layout) (lp : ℕ → ℕ × ℕ) (t p f k e : ℕ)
    (hb : 0 < d.block) :
    let row := d.liveRow lp t p f k
    e < row.width → row.offset+e < d.literal ∧
      d.recoverLive row.team row.processor row.field (row.offset+e) = (d.liveIndex t p f k,e) := by
  let start := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
  let sl := slice start d.literal d.block k
  let pos := sl.1+e
  dsimp only
  intro hd
  change e < sl.2 at hd
  obtain ⟨_,hend,hlo,hhi⟩ := inside hd
  change pos < start+d.literal at hend
  have hleft : start ≤ sl.1 := le_max_left ..
  have hx : start+(sl.1-start+e) = pos := by dsimp only [pos]; omega
  have hdiv : pos/d.block = start/d.block+k := quotient hb hlo hhi
  change sl.1-start+e < d.literal ∧ d.recoverLive t p f (sl.1-start+e) = _
  refine ⟨by omega,?_⟩
  change (d.liveIndex t p f ((start+_)/d.block-start/d.block),
    (start+_)-(slice start d.literal d.block ((start+_)/d.block-start/d.block)).1) = _
  rw [hx,hdiv,Nat.add_sub_cancel_left]
  change (_,pos-sl.1) = _
  congr 1
  dsimp only [pos]
  omega

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryBudget.lean
section

/-! # Source traffic of the executable Section 7.3 delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Bits of the compact directory classified by their original candidate and source team.
Empty intersections have empty fibers, exactly as in the compacting writer. -/
abbrev SourceBits (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ) :=
  (i : Fin d.candidates) × Fin (if (d.row pp lp i).team = team then (d.row pp lp i).width else 0)

/-- Each private-tail bit may be sourced once in addition to its occurrence among the
ordinary literal pins. Additional-field bits occupy their own addresses. -/
abbrev SourceSlots (d : Layout) :=
  (Fin d.processors × Fin (d.literal/2)) ⊕ (Fin d.processors × Fin d.fields × Fin d.literal)

private def decode (d : Layout) (team : ℕ) : SourceSlots d → ℕ × ℕ
  | .inl (p,a) => d.recoverPrivate team p a
  | .inr (p,f,a) => d.recoverLive team p f a

private theorem liveReencode (d : Layout) (i : ℕ) (hi : 2*d.entries ≤ i) :
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let u := j/k
    let a := u/d.fields
    d.liveIndex (a/d.processors) (a%d.processors) (u%d.fields) (j%k) = i := by
  simp only [Layout.liveIndex,Nat.div_add_mod]
  rw [Nat.add_assoc,Nat.div_add_mod,Nat.add_sub_of_le hi]

private theorem reconstruct (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block)
    (b : SourceBits d pp lp team) : ∃ a : SourceSlots d, decode d team a = (b.1.val,b.2.val) := by
  obtain ⟨i,e⟩ := b
  let row := d.row pp lp i
  have he := e.isLt
  change e.val < (if row.team = team then row.width else 0) at he
  by_cases hteam : row.team = team
  · have hwidth : e.val < row.width := he.trans_eq (ite_eq_left hteam)
    by_cases priv : i.val < 2*d.entries
    · let j := i.val/2
      let k := i.val%2
      have er : row = d.privateRow pp j k := by simp only [row,Layout.row,priv,ite_true,j,k]
      have hr : row.processor < d.processors := by
        rw [er]
        exact Nat.mod_lt _ hp
      have hh := d.recover_privateRow pp j k e.val (er ▸ hwidth)
      rw [← er] at hh
      obtain ⟨ht,hback⟩ := hh
      let a : SourceSlots d := .inl (⟨row.processor,hr⟩,⟨row.offset+e-(d.literal-d.literal/2),ht⟩)
      refine ⟨a,?_⟩
      change d.recoverPrivate team row.processor _ = _
      exact ((congrArg (fun t => d.recoverPrivate t row.processor (row.offset+e-(d.literal-d.literal/2))) hteam.symm).trans hback).trans (Prod.ext (Nat.div_add_mod i.val 2) rfl)
    · let j := i.val-2*d.entries
      let k := d.literal/d.block+2
      let u := j/k
      let a := u/d.fields
      let t := a/d.processors
      let p := a%d.processors
      let f := u%d.fields
      let step := j%k
      have er : row = d.liveRow lp t p f step := by simp only [row,Layout.row,priv,ite_false,t,p,f,step,a,u,j,k]
      have hh := d.recover_liveRow lp t p f step e.val hb (er ▸ hwidth)
      rw [← er] at hh
      obtain ⟨ht,hback⟩ := hh
      have hr : row.processor < d.processors := er ▸ Nat.mod_lt _ hp
      have hfield : row.field < d.fields := er ▸ Nat.mod_lt _ hf
      let s : SourceSlots d := .inr (⟨row.processor,hr⟩,⟨row.field,hfield⟩,⟨row.offset+e,ht⟩)
      refine ⟨s,?_⟩
      change d.recoverLive team row.processor row.field (row.offset+e) = _
      exact ((congrArg (fun t => d.recoverLive t row.processor row.field (row.offset+e)) hteam.symm).trans hback).trans (Prod.ext (liveReencode d i.val (by omega)) rfl)
  · exact (Nat.not_lt_zero _ (he.trans_eq (ite_eq_right hteam))).elim

/-- Source bits carried by the actual compact directory inject into the distinct
processor-tail and literal/extra field positions within their source team. -/
theorem Layout.outgoing_bound (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block) :
    (∑ i : Fin d.candidates, if (d.row pp lp i).team = team then (d.row pp lp i).width else 0) ≤
      d.processors*(d.literal/2) + d.processors*(d.fields*d.literal) := by
  classical
  let addr (b : SourceBits d pp lp team) := Classical.choose (reconstruct d pp lp team hp hf hb b)
  have inv (b : SourceBits d pp lp team) : decode d team (addr b) = (b.1.val,b.2.val) :=
    Classical.choose_spec (reconstruct d pp lp team hp hf hb b)
  have hinj : Function.Injective addr := by
    rintro ⟨i,e⟩ ⟨j,f⟩ eq
    have h := (inv ⟨i,e⟩).symm.trans ((congrArg (decode d team) eq).trans (inv ⟨j,f⟩))
    have hij : i = j := Fin.ext (congrArg Prod.fst h)
    subst j
    exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd h))
  simpa only [SourceBits,SourceSlots,Fintype.card_sigma,Fintype.card_fin,Fintype.card_sum,
    Fintype.card_prod] using Fintype.card_le_of_injective addr hinj

/-- The same outgoing bound holds when summed directly over the populated rows read
by the router. This gives at most twice the team's literal width for one source field
and at most three times that width when the additional pinned field is present. -/
theorem Layout.populated_outgoing (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block) :
    ((d.directory pp lp).map fun r => if r.team = team then r.width else 0).sum ≤
      (d.fields+1)*(d.processors*d.literal) := by
  let cost (r : Row) := if r.team = team then r.width else 0
  have del (xs : List Row) :
      ((xs.filter fun r => 0 < r.width).map cost).sum = (xs.map cost).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : 0 < x.width
      · simp [h,ih]
      · have h0 : x.width = 0 := by omega
        simp [ih,cost,h0]
  have eq : ((d.directory pp lp).map cost).sum =
      ∑ i : Fin d.candidates, cost (d.row pp lp i) := by
    rw [directory,del,List.map_map,Finset.sum_fin_eq_sum_range]
    rw [← List.sum_toFinset (cost ∘ d.row pp lp) List.nodup_range, List.toFinset_range]
    exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
  change ((d.directory pp lp).map cost).sum ≤ _
  rw [eq]
  calc
    _ ≤ _ := d.outgoing_bound pp lp team hp hf hb
    _ ≤ d.processors*d.literal+d.processors*(d.fields*d.literal) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_le_self ..)) _
    _ = _ := by ring

end Packing.Directory

end BorderVNP
end Computability
end OAI

end
