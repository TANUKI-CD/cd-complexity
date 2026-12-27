-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.SmallPrime
import OAI.Computability.VPVNP.RAMTapeSortStartup
import OAI.Computability.VPVNP.RAMTapeSortRowBranch
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import OAI.Computability.VPVNP.LinearNormalizationDirection
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import OAI.Computability.VPVNP.LinearNormalizationDimension
import OAI.Computability.VPVNP.LinearNormalizationTower
import Mathlib.Data.Set.PowersetCard
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Hom.PowersetCard
import OAI.Computability.VPVNP.PerronSimplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Finite

-- OAI/Computability/VPVNP/RAMTapeSitePostStartup.lean
section

/-!
# Entering the sorting pass on a completed local record buffer

The site carries the public word and address widths, the unary slot count,
the completed block, the remaining incident suffix, and the two boundary
records. Two new unary counters initialize the sorting scheduler and its
row visits. All other data stay at their actual ports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMBoundary RAMSerialization RAMLayout Boundary

/-- Unary row-width counter holding the ceiling binary logarithm of the slot count. -/
def rowWidthPort : Port := .inl (.inr (.inl (.inr .width)))
/-- Unary count initialized to the sorting row width plus the site address width for the
schedule. -/
def remainingPort : Port := .inl (.inl .remaining)

/-- Connect sorting startup to the retained address width and slot count, its scratch ports,
and the two new scheduler counters. -/
def preparePorts : SortStartup.Port → Port
  | .address => addressWidthPort
  | .slots => slotsPort
  | .copy => .inl (.inl .phase)
  | .tmp => .inl (.inl .tmp)
  | .rowWidth => rowWidthPort
  | .remaining => remainingPort

/-- Initialize the local sorting scheduler and row-width counter on the physical post-pass
bank. -/
def prepare : FiniteRoutine Port := SortStartup.routine.onPorts preparePorts

variable {d h w : ℕ}

/-- Stack bank before initialization, immediately after the record block
has been closed and the two successor fields have been extracted. -/
def prestate (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) : Stacks Port :=
  Function.update (Function.update (initialBank v prev sent x tail) rowWidthPort []) remainingPort []

theorem prepare_runs (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :
    prepare.Runs (SortStartup.cost d (2^h)) (prestate v prev sent x tail) (initialBank v prev sent x tail) := by
  have hlog : Nat.clog 2 (2^h) = h := Nat.clog_pow _ _ (by decide)
  apply FiniteRoutine.runs_onPorts_framed _ (by decide : Function.Injective preparePorts) (SortStartup.runs d (2^h))
  · intro p; cases p <;> rfl
  · intro p; cases p <;> first | rfl | (simp only [SortStartup.bank, Tally.encode, hlog]; rfl)
  · intro p hp
    have hr := Ne.symm (hp .remaining)
    have hw' := Ne.symm (hp .rowWidth)
    change p ≠ remainingPort at hr
    change p ≠ rowWidthPort at hw'
    simp only [prestate, Function.update_of_ne hr, Function.update_of_ne hw']

/-- The actual nonempty ports at the handoff. The initial block and two
boundary records may contain arbitrary raw words. -/
theorem prestate_ports (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :
    let s := prestate v prev sent x tail
    s blockPort = blockBytes (List.ofFn x.1) ∧ s flagPort = x.2 ∧
      s addressPort = BurstRAM.wordBits v ∧ s widthPort = List.replicate w true ∧
      s slotsPort = List.replicate (2^h) true ∧ s incidentPort = tail ∧
      s previousPort = recordBytes prev ∧ s sentPort = recordBytes sent ∧
      s addressWidthPort = List.replicate d true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An untyped view of the call-to-sort handoff, for installing these ports
into the surrounding processor. The other stacks start empty. -/
def rawBank (d w slots : ℕ) (address block tail flags prev sent : List Bool) : Stacks Port
  | .inl (.inr (.inl (.inl (.inl .current)))) => block
  | .inl (.inr (.inl (.inl (.inl .crossReceive)))) => tail
  | .inl (.inr (.inl (.inl (.inl .flags)))) => flags
  | .inl (.inr (.inl (.inl (.inl .width)))) => List.replicate w true
  | .inl (.inr (.inl (.inl (.inr .site)))) => address
  | .inl (.inr (.inr ())) => List.replicate slots true
  | .inr .previous => prev
  | .inr .sent => sent
  | .inr .addressWidth => List.replicate d true
  | _ => []

theorem prestate_eq_raw (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :
    prestate v prev sent x tail = rawBank d w (2^h) (BurstRAM.wordBits v)
      (blockBytes (List.ofFn x.1)) tail x.2 (recordBytes prev) (recordBytes sent) := by
  funext p
  rcases p with (c | (((r|e)|o)|u)) | extra
  · cases c <;> rfl
  · cases r <;> rfl
  · cases e <;> rfl
  · cases o <;> rfl
  · cases u; rfl
  · cases extra <;> rfl

/-- The sorter shares the predecessor and successor record ports with
the terminal scan through the surrounding bank. -/
def prepareSort : FiniteRoutine Port := prepare.followedBy (SortStages.program.onPorts Sum.inl)

theorem prepareSort_run {H : ℕ} (hw : 2 ≤ w) (hslots : 2^h = 4*H)
    (incident : Fin (width d H w) → Bool) (raw : ℕ → Bool) (hraw : ∀ j : Fin (width d H w), raw j.val = incident j)
    (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) :
    ∃ t ≤ SortStartup.cost d (2^h)+SortStages.ticks h d w,
      prepareSort.Runs t (prestate v prev sent x ((List.ofFn incident).drop (16*w)))
        (finalBank v prev sent (SortStages.result raw v x)) := by
  obtain ⟨t, ht, hr⟩ := SortStages.run_incident hw hslots incident raw hraw v x
  have sort : (SortStages.program.onPorts Sum.inl).Runs t
      (initialBank v prev sent x ((List.ofFn incident).drop (16*w)))
      (finalBank v prev sent (SortStages.result raw v x)) := by
    apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hr
    · intro k; rfl
    · intro k; rfl
    · rintro (i|e) he
      · exact (he i rfl).elim
      · rfl
  exact ⟨_, Nat.add_le_add_left ht _, (prepare_runs v prev sent x _).followedBy sort⟩

/-- Use exactly the five-word encodings left by the record emitter. -/
theorem prepareSort_emitted {e : ℕ} (hw : 2 ≤ w) (incident : Fin (width d (2^e) w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ j : Fin (width d (2^e) w), raw j.val = incident j)
    (v : Word d) (prev sent : RawSlot w) (records : List (WordRecord w)) (flags : List Bool) :
    let x : SortReplay.State (2+e) w := (SortReplay.emittedBlock hw e records, flags)
    ∃ t ≤ SortStartup.cost d (4*2^e)+SortStages.ticks (2+e) d w,
      prepareSort.Runs t (prestate v prev sent x ((List.ofFn incident).drop (16*w)))
        (finalBank v prev sent (SortStages.result raw v x)) := by
  intro x
  simpa only [record_width] using prepareSort_run hw (record_width e) incident raw hraw v prev sent x


open RAMSort

/-- Starting at the call-to-sort handoff, execute the scheduler and retain
the two physical boundary records for the final predecessor check. -/
theorem prepareSort_messages {e : ℕ} (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w)
    (b : SendArrays d (2^e) w) (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State (2+e) w)
    (hcanon : SortReplay.CanonicalBlock hw x.1) :
    let incident := fun j => (incidentEquiv d (2^e) w b).val (v, (offset d (2^e) w).symm j)
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let mem := (unpackMessages (parseMessages hw hc b)).memory
    ∃ t ≤ SortStartup.cost d (4*2^e) + SortStages.ticks (2+e) d w, ∃ y : SortReplay.State (2+e) w,
      prepareSort.Runs t (prestate v prev sent x ((List.ofFn incident).drop (16*w))) (finalBank v prev sent y) ∧
      y.2.length ≤ x.2.length + 2*2^(2+e)*(((2+e)+d+1).choose 2) ∧
      (y.2.all id = true ↔ x.2.all id = true ∧ SortCanonical hw hc b v ∧
        RAMSort.checks v ss (physicalFieldsEquiv.{0,0} (2+e) d _ mem.sortSends) (SortReplay.decoded hw x.1)) ∧
      (y.2.all id = true → (fun i => (parsedSlot hw (y.1 i)).record) =
        outputAt mem v (SortReplay.decoded hw x.1)) := by
  intro incident ss mem
  have hraw (k : Fin (width d (2^e) w)) : sortIncident b v k.val = incident k := readIncident_at _ k
  obtain ⟨t, ht, hr⟩ := prepareSort_run hw (record_width e) incident (sortIncident b v) hraw v prev sent x
  rw [record_width] at ht
  exact ⟨t, ht, SortStages.result (sortIncident b v) v x, hr, SortStages.result_flags_length _ _ _,
    SortReplay.fold_messages hw hc b v x hcanon, SortReplay.fold_messages_output hw hc b v x hcanon⟩

end RAMTape.SitePost

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSitePost.lean
section

/-!
# Exact path count for the finite site memory pass

The post-pass starts with the raw padded records, the two successor payloads
and the unread sorting suffix. The one fixed table computes the layout and
executes every sort and predecessor check. Both accepting and rejecting
executions halt within the same budget.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMLayout RAMSort RAMBoundary Boundary

/-- Prepare and run the sorting stages, then check boundary records and all accumulated flags. -/
def complete : FiniteRoutine Port := prepareSort.followedBy terminal

/-- Step budget covering sorting initialization, all sorting stages, flag tests, and the final
boundary scan. -/
def budget (d e w nflags : ℕ) :=
  SortStartup.cost d (4*2^e) + SortStages.ticks (2+e) d w +
  (nflags + 2*2^(2+e)*(((2+e)+d+1).choose 2) + 4*d + 96*(2^(2+e)+1)*(w+1) + 7)

variable {d e w : ℕ}

/-- At every time above the explicit cutoff, every continuation sees the same
closed decision, and every computation path has halted. -/
theorem complete_spec (hw : 2 ≤ w) (hc : 2^d*2^e<2^w) (b : SendArrays d (2^e) w) (v : Word d)
    (x : SortReplay.State (2+e) w) (hcanon : SortReplay.CanonicalBlock hw x.1) (prev sent : RawSlot w) :
    let m := (unpackMessages (parseMessages hw hc b)).memory
    let start := prestate v prev sent x ((List.ofFn (RAMLayout.incidentBits b v)).drop (16*w))
    let accepts := x.2.all id = true ∧ SortCanonical hw hc b v ∧ MemoryAt m v (SortReplay.decoded hw x.1)
    ∀ (_hp : (parsedSlot hw prev).record = RAMBoundary.receive m.lastRecords v)
      (_hs : v.val+1 < 2^d → (parsedSlot hw sent).record = RAMBoundary.outgoing m.lastRecords v)
      (_hz : v.val = 0 → (recordBytes prev).all (!·) = true)
      (_hl : 2^d ≤ v.val+1 → (recordBytes sent).all (!·) = true)
      (t : ℕ), budget d e w x.2.length ≤ t →
      (∀ c, complete.body.count c t start = @ite ℕ accepts (Classical.propDecidable _) 1 0) ∧
        (∀ c, complete.body.AllStops c t start) := by
  classical
  intro m start accepts hp hs hz hl t ht
  obtain ⟨ticks, hTicks, y, run, hflags, hsort, hout⟩ := prepareSort_messages hw hc b v prev sent x hcanon
  change prepareSort.Runs ticks start (finalBank v prev sent y) at run
  let k := SiteTerminal.steps d w (2^(2+e)) v y.2
  have hterm := SiteTerminal.steps_le d w (2^(2+e)) v y.2
  change k ≤ _ at hterm
  have hcost : ticks + k ≤ t := by
    unfold budget at ht
    omega
  let extra := t - (ticks + k)
  have heq : t = (extra+k)+ticks := by dsimp [extra]; omega
  let ok := decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent (List.ofFn y.1) && y.2.all id
  have iff : ok = true ↔ accepts := decision_iff hw hc b v x y prev sent hsort hout hp hs hz hl
  constructor
  · intro c
    change (prepareSort.body.followedBy terminal.body).count c t start = _
    rw [Routine.count_followedBy, heq, run.count_eq]
    exact (terminal_count v prev sent y c extra).trans (by
      change ok.toNat = _
      by_cases h : accepts
      · rw [ite_eq_left h, iff.mpr h]; rfl
      · have hfalse : ok = false := Bool.eq_false_iff.mpr (fun hg => h (iff.mp hg))
        rw [ite_eq_right h, hfalse]; rfl)
  · intro c
    change (prepareSort.body.followedBy terminal.body).AllStops c t start
    rw [Routine.allStops_followedBy, heq, run.allStops_iff]
    exact terminal_total v prev sent y c extra

end RAMTape.SitePost

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSitePostClock.lean
section

/-! # Physical clock for the complete local memory verification -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

theorem budget_le {n d e w : ℕ} (hn : 4000010 ≤ n) (hH : 2^e ≤ 2*n)
    (hd : (2+e)+d ≤ n) (hw : w ≤ n) : budget d e w 0 ≤ n^7 := by
  let B := 2^(2+e)
  have hB : B = 4*2^e := by dsimp [B]; rw [pow_add]; rfl
  have hb : B ≤ 8*n := by rw [hB]; omega
  have hd' : d ≤ n := by omega
  have sort := SortStages.ticks_le hn hb hd hw
  have prep := SortStartup.cost_le d (4*2^e)
  have hprep : SortStartup.cost d (4*2^e) ≤ 388*n := by omega
  have hc : (((2+e)+d+1).choose 2) ≤ (2*n)^2 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hc' := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hc
  have hflag : 2*B*(((2+e)+d+1).choose 2) ≤ 64*n^3 := by
    convert hc' using 1; ring
  have hbound := Nat.mul_le_mul (Nat.mul_le_mul_left 96 (show B+1 ≤ 9*n by omega))
    (show w+1 ≤ 2*n by omega)
  have hterm : 96*(B+1)*(w+1) ≤ 1728*n^2 := by convert hbound using 1; ring
  have hsmall (i : ℕ) (hi : i ≤ 6) : n^i ≤ n^6 := Nat.pow_le_pow_right (by omega) hi
  have h₁ : n ≤ n^6 := by simpa using hsmall 1 (by decide)
  have h₂ := hsmall 2 (by decide)
  have h₃ := hsmall 3 (by decide)
  have h₄ : 2189*n^6 ≤ n^7 := by
    rw [show n^7 = n*n^6 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  change SortStartup.cost d (4*2^e) + SortStages.ticks (2+e) d w +
    (0+2*B*(((2+e)+d+1).choose 2)+4*d+96*(B+1)*(w+1)+7) ≤ n^7
  omega

end RAMTape.SitePost

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/LinearNormalizationLine.lean
section

/-!
# Highest coefficient on an affine line

Substitute `hᵢ + vᵢT` in a polynomial of total degree `d`. The resulting
polynomial in `T` has degree at most `d`, and its coefficient of `Tᵈ` is the
degree-`d` homogeneous component evaluated at the direction `v`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

variable {I E A : Type*} [CommSemiring E] [CommSemiring A] [Algebra E A]

/-- Restriction to the affine line through `h` with direction `v`. -/
noncomputable def line (p : MvPolynomial I E) (h : I → A) (v : I → E) : Polynomial A :=
  MvPolynomial.aeval (fun i => Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X) p

private theorem top_product (s : Finset I) (f : I → Polynomial A) (d : I → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hds, hcs⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hdi := hd i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdi hds),
      (Polynomial.coeff_mul_add_eq_of_natDegree_le hdi hds).trans (congrArg (_ * ·) hcs)⟩

private theorem line_monomial (e : I →₀ ℕ) (r : E) (h : I → A) (v : I → E) :
    (line (MvPolynomial.monomial e r) h v).natDegree ≤ e.degree ∧
    (line (MvPolynomial.monomial e r) h v).coeff e.degree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.monomial e r)) := by
  let f (i : I) := Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X
  have hf (i : I) : (f i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hc (i : I) : (f i).coeff 1 = algebraMap E A (v i) := by simp [f]
  have hfd (i : I) : (f i ^ e i).natDegree ≤ e i := by
    simpa using Polynomial.natDegree_pow_le_of_le (e i) (hf i)
  have hfc (i : I) : (f i ^ e i).coeff (e i) = algebraMap E A (v i) ^ e i := by
    simpa [hc] using Polynomial.coeff_pow_of_natDegree_le (m := e i) (hf i)
  obtain ⟨hdeg, hcoeff⟩ := top_product e.support (fun i => f i ^ e i) e (fun i _ => hfd i)
  simp only [line, MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod,
    Finsupp.degree_apply, MvPolynomial.eval_monomial, map_mul, map_prod, map_pow]
  exact ⟨(Polynomial.natDegree_C_mul_le _ _).trans hdeg,
    by rw [Polynomial.coeff_C_mul, hcoeff]; simp_rw [hfc]⟩

private theorem line_eq_sum (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    line p h v = ∑ e ∈ p.support, line (MvPolynomial.monomial e (p.coeff e)) h v := by
  unfold line
  conv_lhs => rw [p.as_sum, map_sum]

/-- Restriction to an affine line cannot increase the total degree. -/
theorem natDegree_line_le (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).natDegree ≤ p.totalDegree := by
  rw [line_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he =>
    (line_monomial e _ h v).1.trans (MvPolynomial.le_totalDegree he)

/-- Only the top homogeneous component contributes to the coefficient of the
highest possible power of the line parameter. -/
theorem coeff_line_totalDegree (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).coeff p.totalDegree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
  classical
  rw [line_eq_sum, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hd : e.degree = p.totalDegree
  · simpa only [hd, ite_true] using (line_monomial e (p.coeff e) h v).2
  · rw [ite_eq_right hd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((line_monomial e _ h v).1.trans_lt
      (lt_of_le_of_ne (MvPolynomial.le_totalDegree he) hd))

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/LinearNormalizationRoot.lean
section

/-!
# Integrality from a polynomial restricted to a line

A direction where the top homogeneous part is nonzero makes the leading
coefficient of the line polynomial a unit. Rescaling this relation gives
a monic equation for every root in an extension algebra.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

variable {K B A I : Type*} [Field K] [CommRing B] [Nontrivial B] [Algebra K B]
    [CommRing A] [Algebra B A]

theorem isIntegral_of_line_root (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A)
    (ht : MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0)
    (hx : Polynomial.aeval x (line p h v) = 0) : IsIntegral B x := by
  have htop : IsUnit ((line p h v).coeff p.totalDegree) := by
    rw [coeff_line_totalDegree]
    exact ht.isUnit.map (algebraMap K B)
  have hdegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_line_le p h v) htop.ne_zero
  have hu : IsUnit (line p h v).leadingCoeff := by simpa [Polynomial.leadingCoeff, hdegree] using htop
  refine ⟨hu.unit⁻¹.val • line p h v, Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu, ?_⟩
  change Polynomial.aeval x (hu.unit⁻¹.val • line p h v) = 0
  rw [map_smul, hx, smul_zero]

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/LinearNormalizationStep.lean
section

/-!
# A linear shear eliminating one generator

Given a relation on generators `g₀,…,gₙ`, choose a direction where the
highest homogeneous component of the relation is nonzero. Its restriction to
a line through the sheared generators gives an integral equation. Each original
generator is then integral over the algebra of the `n` sheared generators.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

open MvPolynomial

private theorem aeval_line {K B A I : Type*} [CommSemiring K] [CommSemiring B] [CommSemiring A]
    [Algebra K B] [Algebra K A] [Algebra B A] [IsScalarTower K B A]
    (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A) :
    Polynomial.aeval x (line p h v) =
      aeval (fun i => algebraMap B A (h i) + v i • x) p := by
  let f : Polynomial B →ₐ[K] A := (Polynomial.aeval x).restrictScalars K
  change f (aeval _ p) = _
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun z : I → A => aeval z p)
  funext i
  simp [f, Algebra.smul_def, ← IsScalarTower.algebraMap_apply K B A]

/-- A nontrivial polynomial relation permits removing one generator by a linear
change of coordinates, with an integral extension of the resulting algebra. -/
theorem exists_integral_shear {K A : Type*} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {n : ℕ} (g : Fin (n + 1) → A)
    (hg : ¬ Function.Injective (aeval g : MvPolynomial (Fin (n + 1)) K →ₐ[K] A)) :
    ∃ v : Fin n → K, ∀ i : Fin (n + 1),
      IsIntegral (Algebra.adjoin K (Set.range (fun j : Fin n => g j.succ - v j • g 0))) (g i) := by
  classical
  rcases subsingleton_or_nontrivial A with hs | hs
  · refine ⟨0, fun i => ?_⟩
    rw [Subsingleton.elim (g i) 0]
    exact isIntegral_zero
  rw [injective_iff_map_eq_zero] at hg
  push Not at hg
  obtain ⟨p, hp, hne⟩ := hg
  obtain ⟨v, hv, htop⟩ := exists_direction hne
  let w (j : Fin n) := v j.succ * (v 0)⁻¹
  let sh (j : Fin n) := g j.succ - w j • g 0
  let B := Algebra.adjoin K (Set.range sh)
  let h : Fin (n + 1) → B :=
    Fin.cons 0 (fun j => ⟨sh j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  let x := (v 0)⁻¹ • g 0
  have coords (i : Fin (n + 1)) : algebraMap B A (h i) + v i • x = g i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : A) + v 0 • ((v 0)⁻¹ • g 0) = g 0
      simp [smul_smul, hv]
    · change sh j + v j.succ • ((v 0)⁻¹ • g 0) = g j.succ
      simp [sh, w, smul_smul]
  have hroot : Polynomial.aeval x (line p h v) = 0 := by
    rw [aeval_line, funext coords]
    exact hp
  have hx : IsIntegral B x := isIntegral_of_line_root p h v x htop hroot
  refine ⟨w, fun i => ?_⟩
  change IsIntegral B (g i)
  rw [← coords i]
  exact isIntegral_algebraMap.add (hx.smul (v i))

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/LinearNormalization.lean
section

/-!
# Noether normalization by linear combinations of specified generators

Over an infinite field, a dependent tuple admits a linear shear after
which one generator can be removed while preserving integrality. Repeating
this reduction gives an independent tuple in the linear span of the
original one. In a polynomial algebra the length of the tuple is its
number of variables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

open MvPolynomial

variable {K A : Type*} [Field K] [Infinite K] [CommRing A] [Nontrivial A] [Algebra K A]

/-- Linear normalization for a tuple whose generated subalgebra has an integral
extension to the whole ambient algebra. -/
theorem exists_of_integral_adjoin {n : ℕ} (g : Fin n → A)
    (hg : ∀ a : A, IsIntegral (Algebra.adjoin K (Set.range g)) a) :
    ∃ (s : ℕ) (Q : Fin s → A),
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin s) K →ₐ[K] A) ∧
      ∀ a : A, IsIntegral (Algebra.adjoin K (Set.range Q)) a := by
  induction n with
  | zero =>
    refine ⟨0, g, fun j => j.elim0, ?_, hg⟩
    intro p q he
    rw [eq_C_of_isEmpty p, eq_C_of_isEmpty q] at he ⊢
    exact congrArg C ((algebraMap K A).injective (by simpa only [aeval_C] using he))
  | succ n ih =>
    by_cases hi : Function.Injective (aeval g : MvPolynomial (Fin (n + 1)) K →ₐ[K] A)
    · exact ⟨n + 1, g, fun j => Submodule.subset_span ⟨j, rfl⟩, hi, hg⟩
    obtain ⟨v, hv⟩ := exists_integral_shear g hi
    let g' (j : Fin n) := g j.succ - v j • g 0
    obtain ⟨s, Q, hQ, hinj, hint⟩ := ih g' (fun a =>
      integral_over_new_generators (Algebra.adjoin K (Set.range g')) g hv a (hg a))
    refine ⟨s, Q, fun j => ?_, hinj, hint⟩
    have hle : Submodule.span K (Set.range g') ≤ Submodule.span K (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    exact hle (hQ j)

/-- An explicitly generated polynomial algebra in `m` variables has an integral
normalization by exactly `m` linear combinations of the given generators. -/
theorem exists_linear_normalization {m : ℕ} {I : Type*} [Fintype I]
    (g : I → MvPolynomial (Fin m) K) (hg : Algebra.adjoin K (Set.range g) = ⊤) :
    ∃ Q : Fin m → MvPolynomial (Fin m) K,
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K) ∧
      ∀ p : MvPolynomial (Fin m) K, IsIntegral (aeval Q : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K).range p := by
  let g' := g ∘ (Fintype.equivFin I).symm
  have hr : Set.range g' = Set.range g := (Fintype.equivFin I).symm.surjective.range_comp g
  have hgi (p : MvPolynomial (Fin m) K) : IsIntegral (Algebra.adjoin K (Set.range g')) p := by
    let t : Algebra.adjoin K (Set.range g') := ⟨p, by rw [hr, hg]; trivial⟩
    exact isIntegral_algebraMap (x := t)
  obtain ⟨s, Q, hspan, hinj, hint⟩ := exists_of_integral_adjoin g' hgi
  let f : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin m) K := aeval Q
  have h : ∀ p : MvPolynomial (Fin m) K, IsIntegral f.range p := by
    have hrange : Algebra.adjoin K (Set.range Q) = f.range := Algebra.adjoin_range_eq_range_aeval K Q
    exact hrange ▸ hint
  have hsm := numVars_eq_of_integral_injective f hinj ((isIntegral_iff_range f).2 h)
  subst s
  exact ⟨Q, fun j => hr ▸ hspan j, hinj, h⟩

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/GreedyBasis.lean
section

/-!
# The isolated minimum-weight basis in the rank query

Appendix D.2 of *VP and VNP differ over every field* assigns a row or column
its one-based index as a weight. Keeping exactly the vectors that increase the
span on a left-to-right scan gives the unique minimum-weight basis. The proof
uses prefix ranks and applies over every field, also when the rank is zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RankQuery

open scoped BigOperators

private theorem prefix_weight_balance {n : ℕ} (s : Finset (Fin n)) :
    (∑ i ∈ s, (i.val + 1)) + (∑ j : Fin n, (s.filter (· ≤ j)).card) =
      s.card * (n + 1) := by
  classical
  have hcount (i : Fin n) : (∑ j : Fin n, if i ≤ j then 1 else 0) = n - i.val := by
    rw [← Finset.card_filter]
    have h : Finset.univ.filter (fun j : Fin n => i ≤ j) = Finset.Ici i := by ext; simp
    rw [h, Fin.card_Ici]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm (s := Finset.univ) (t := s)]
  simp_rw [hcount]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ s, (n + 1) := Finset.sum_congr rfl fun i _ => by have := i.isLt; omega
    _ = _ := by simp

private theorem eq_of_prefix_counts {n : ℕ} {s t : Finset (Fin n)}
    (h : ∀ j : Fin n, (s.filter (· ≤ j)).card = (t.filter (· ≤ j)).card) :
    s = t := by
  classical
  ext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hlt : s.filter (· < j) = t.filter (· < j) := by
      ext i
      by_cases hi : i < j
      · simp [hi, ih i hi]
      · simp [hi]
    have count (u : Finset (Fin n)) :
        (u.filter (· ≤ j)).card = (u.filter (· < j)).card + if j ∈ u then 1 else 0 := by
      by_cases hj : j ∈ u
      · have hu : u.filter (· ≤ j) = insert j (u.filter (· < j)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert]
          grind
        simp [hu, hj]
      · have hu : u.filter (· ≤ j) = u.filter (· < j) := by
          ext i
          simp only [Finset.mem_filter]
          grind
        simp [hu, hj]
    have he := h j
    rw [count s, count t, hlt] at he
    by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp_all

/-- At fixed cardinality, domination of every prefix count strictly lowers the sum of
one-based indices unless the two sets coincide. -/
theorem weight_lt_of_prefix_dominance {n r : ℕ} {S T : Set.powersetCard (Fin n) r}
    (hdom : ∀ j : Fin n, (T.val.filter (· ≤ j)).card ≤ (S.val.filter (· ≤ j)).card)
    (hne : S ≠ T) : (∑ i ∈ S.val, (i.val + 1)) < ∑ i ∈ T.val, (i.val + 1) := by
  classical
  have hstrict : ∃ j : Fin n, (T.val.filter (· ≤ j)).card < (S.val.filter (· ≤ j)).card := by
    by_contra! he
    exact hne (Subtype.ext (eq_of_prefix_counts (fun j => (he j).antisymm (hdom j))))
  obtain ⟨j, hj⟩ := hstrict
  have hsum : (∑ i : Fin n, (T.val.filter (· ≤ i)).card) <
      ∑ i : Fin n, (S.val.filter (· ≤ i)).card :=
    Finset.sum_lt_sum (fun i _ => hdom i) ⟨j, Finset.mem_univ _, hj⟩
  have hs := prefix_weight_balance S.val
  have ht := prefix_weight_balance T.val
  have hcard : S.val.card = T.val.card := S.property.trans T.property.symm
  rw [hcard] at hs
  omega

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable {n : ℕ} (v : Fin n → V)

/-- Retain a row exactly when it increases the span of its predecessors. -/
noncomputable def greedyIndices : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => v i ∉ Submodule.span K (v '' Set.Iio i))

@[simp] theorem mem_greedyIndices (i : Fin n) :
    i ∈ greedyIndices K v ↔ v i ∉ Submodule.span K (v '' Set.Iio i) := by
  classical
  simp [greedyIndices]

/-- On each prefix the retained rows form an independent spanning family. -/
theorem greedyIndices_prefix (k : ℕ) :
    LinearIndepOn K v ((greedyIndices K v : Set (Fin n)) ∩ {i | i.val < k}) ∧
      Submodule.span K (v '' ((greedyIndices K v : Set (Fin n)) ∩ {i | i.val < k})) =
        Submodule.span K (v '' {i | i.val < k}) := by
  classical
  induction k with
  | zero => simp [linearIndepOn_empty]
  | succ k ih =>
    by_cases hk : k < n
    · let j : Fin n := ⟨k, hk⟩
      have hnext : {i : Fin n | i.val < k + 1} = insert j {i | i.val < k} := by
        ext i
        change i.val < k + 1 ↔ i = j ∨ i.val < k
        simp only [Fin.ext_iff, j]
        omega
      have hprev : Set.Iio j = {i : Fin n | i.val < k} := rfl
      rw [hnext, Set.image_insert_eq]
      by_cases hj : j ∈ (greedyIndices K v : Set (Fin n))
      · have hnew := (mem_greedyIndices K v j).mp hj
        rw [hprev] at hnew
        rw [Set.inter_insert_of_mem hj, Set.image_insert_eq]
        constructor
        · apply (linearIndepOn_insert ?_).mpr
          · exact ⟨ih.1, ih.2 ▸ hnew⟩
          · exact fun h => lt_irrefl k h.2
        · rw [Submodule.span_insert, Submodule.span_insert, ih.2]
      · have hdep : v j ∈ Submodule.span K (v '' {i : Fin n | i.val < k}) := by
          by_contra hn
          exact hj ((mem_greedyIndices K v j).mpr (hprev ▸ hn))
        rw [Set.inter_insert_of_notMem hj, Submodule.span_insert_eq_span hdep]
        exact ih
    · have hsame : {i : Fin n | i.val < k + 1} = {i | i.val < k} := by
        ext i
        have hi := i.isLt
        change i.val < k + 1 ↔ i.val < k
        omega
      rwa [hsame]

theorem greedyIndices_span_prefix (k : ℕ) :
    Submodule.span K (v '' ((greedyIndices K v : Set (Fin n)) ∩ {i | i.val < k})) =
      Submodule.span K (v '' {i | i.val < k}) :=
  (greedyIndices_prefix K v k).2

theorem greedyIndices_linearIndepOn :
    LinearIndepOn K v (greedyIndices K v : Set (Fin n)) := by
  simpa using (greedyIndices_prefix K v n).1

private theorem card_eq_finrank_image (v : Fin n → V) {S : Finset (Fin n)}
    (hind : LinearIndepOn K v (S : Set (Fin n))) :
    S.card = Module.finrank K (Submodule.span K (v '' (S : Set (Fin n)))) := by
  rw [Set.image_eq_range, finrank_span_eq_card hind]
  simp

private theorem card_prefix_le (v : Fin n → V) {S T : Finset (Fin n)}
    (hS : LinearIndepOn K v (S : Set (Fin n))) (hT : LinearIndepOn K v (T : Set (Fin n)))
    (hspan : ∀ k : ℕ, Submodule.span K (v '' ((S : Set (Fin n)) ∩ {i | i.val < k})) =
      Submodule.span K (v '' {i : Fin n | i.val < k})) (j : Fin n) :
    (T.filter (· ≤ j)).card ≤ (S.filter (· ≤ j)).card := by
  let early := {i : Fin n | i.val < j.val + 1}
  have hp (B : Finset (Fin n)) : ((B.filter (· ≤ j) : Finset (Fin n)) : Set (Fin n)) =
      (B : Set (Fin n)) ∩ early := by
    ext i
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, early, Set.mem_ofPred_eq]
    exact and_congr_right' (Nat.lt_succ_iff.symm : i.val ≤ j.val ↔ i.val < j.val + 1)
  rw [card_eq_finrank_image K v (hT.mono (Finset.filter_subset _ _)),
    card_eq_finrank_image K v (hS.mono (Finset.filter_subset _ _)), hp, hp, hspan]
  let := Module.Finite.span_of_finite K ((Set.toFinite early).image v)
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono Set.inter_subset_right))

/-- Among all independent rank-sized subsets, the first basis selected in index order is
uniquely of smallest total weight. Its indices span the entire family. -/
theorem exists_isolatedBasis {r : ℕ}
    (hr : r = Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ S : Set.powersetCard (Fin n) r,
      LinearIndepOn K v (S : Set (Fin n)) ∧
      Submodule.span K (v '' (S : Set (Fin n))) = Submodule.span K (Set.range v) ∧
      ∀ T : Set.powersetCard (Fin n) r, LinearIndepOn K v (T : Set (Fin n)) → S ≠ T →
        (∑ i ∈ S.val, (i.val + 1)) < ∑ i ∈ T.val, (i.val + 1) := by
  have hspan : Submodule.span K (v '' (greedyIndices K v : Set (Fin n))) =
      Submodule.span K (Set.range v) := by simpa using greedyIndices_span_prefix K v n
  have hind := greedyIndices_linearIndepOn K v
  have hcard : (greedyIndices K v).card = r := by rw [card_eq_finrank_image K v hind, hspan, hr]
  let S : Set.powersetCard (Fin n) r := Set.powersetCard.ofCard hcard
  refine ⟨S, hind, hspan, ?_⟩
  intro T hT hne
  exact weight_lt_of_prefix_dominance (card_prefix_le K v hind hT (greedyIndices_span_prefix K v)) hne

end RankQuery

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ShiftedPairing.lean
section

/-!
# The integral pairing for shifted crossing

Appendix B of *VP and VNP differ over every field* gives the coefficient of the
full fermionic contraction as a signed binomial determinant. In each sector of
fixed particle number, Cauchy–Binet expresses this determinant as a Gram matrix
of Pascal minors. A nonzero minor can only lower the energy of the intermediate
index. This proves that the pairing on the entire energy cutoff is unimodular.

Its integral inverse acts on the first operator index in both crossing terms.
The two factorization index sets can have different sizes, and each gives a
flattening rank bound after specialization to an arbitrary field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

section

open Set

variable {R I J K : Type*} [CommRing R] [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- Matrix of the size-`m` minors, with each index set in increasing order. -/
noncomputable def compound (m : ℕ) (A : Matrix I J R) :
    Matrix (powersetCard I m) (powersetCard J m) R :=
  fun s t ↦ (A.submatrix (powersetCard.ofFinEmbEquiv.symm s)
    (powersetCard.ofFinEmbEquiv.symm t)).det

/-- Transposition exchanges the two index sets of every minor. -/
theorem compound_transpose (m : ℕ) (A : Matrix I J R) :
    compound m A.transpose = (compound m A).transpose := by
  ext s t
  exact Matrix.det_transpose _

variable [Fintype I] [Fintype J] [Fintype K]

private theorem compound_eq_toMatrix (m : ℕ) (A : Matrix I J R) :
    compound m A = LinearMap.toMatrix ((Pi.basisFun R J).exteriorPower m)
      ((Pi.basisFun R I).exteriorPower m) (exteriorPower.map m A.mulVecLin) := by
  ext s t
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  simp [Module.Basis.coord_apply, Pi.basisFun_apply]

/-- Cauchy–Binet over an arbitrary commutative ring. -/
theorem compound_mul (m : ℕ) (A : Matrix I J R) (B : Matrix J K R) :
    compound m (A * B) = compound m A * compound m B := by
  rw [compound_eq_toMatrix, compound_eq_toMatrix, compound_eq_toMatrix, Matrix.mulVecLin_mul,
    exteriorPower.map_comp, LinearMap.toMatrix_comp _ ((Pi.basisFun R J).exteriorPower m)]

end

/-- If an integer Pascal minor is nonzero, each selected column index is at
most the corresponding selected row index. -/
theorem pascalMinor_support {m n : ℕ} (r c : Fin m → Fin n)
    (hr : StrictMono r) (hc : StrictMono c)
    (hdet : Matrix.det (Matrix.of fun i j => ((r i).val.choose (c j).val : ℤ)) ≠ 0) :
    ∀ k, c k ≤ r k := by
  classical
  intro k
  by_contra! hbad
  apply hdet
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  simp only [Matrix.of_apply]
  suffices ∃ i, σ i ≤ k ∧ k ≤ i by
    obtain ⟨i, hrow, hcol⟩ := this
    have hlt : r (σ i) < c i :=
      (hr.monotone hrow).trans_lt (hbad.trans_le (hc.monotone hcol))
    have hzero : ((r (σ i)).val.choose (c i).val : ℤ) = 0 := by
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, smul_zero]
  by_contra! hall
  have maps : Set.MapsTo σ.symm (Finset.Iic k : Finset (Fin m)) (Finset.Iio k) := by
    intro j hj
    apply Finset.mem_Iio.mpr
    apply hall (σ.symm j)
    simpa using (Finset.mem_Iic.mp hj)
  have hcard := Finset.card_le_card_of_injOn σ.symm maps σ.symm.injective.injOn
  simp at hcard

/-- Every principal minor of the integer Pascal matrix has determinant one. -/
theorem pascalMinor_diagonal {m n : ℕ} (r : Fin m → Fin n) (hr : StrictMono r) :
    Matrix.det (Matrix.of fun i j => ((r i).val.choose (r j).val : ℤ)) = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    have hij' : (r i).val < (r j).val := hr (show i < j from hij)
    simp [Nat.choose_eq_zero_of_lt hij']

open scoped BigOperators Matrix
open Set.powersetCard

/-- The matrix of binomial coefficients before taking exterior powers. -/
def pascalMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (i.val.choose j.val : ℤ)

/-- The Gram matrix of Pascal's triangle gives the contraction kernel. -/
theorem pascalGram (n : ℕ) (i j : Fin n) :
    (pascalMatrix n * (pascalMatrix n)ᵀ) i j = ((i.val + j.val).choose i.val : ℤ) := by
  change ∑ k : Fin n, (i.val.choose k.val : ℤ) * (j.val.choose k.val : ℤ) = _
  norm_cast
  rw [Fin.sum_univ_eq_sum_range (fun k => i.val.choose k * j.val.choose k), add_comm i.val j.val,
    Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ k ∈ Finset.range (i.val + 1), i.val.choose k * j.val.choose k := by
      refine (Finset.sum_subset (Finset.range_mono i.isLt) ?_).symm
      intro k _ hk
      rw [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hk), zero_mul]
    _ = _ := Finset.sum_congr rfl fun k hk => by
      rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hk), mul_comm]

/-- A sector of Fock states with fixed occupation number and bounded doubled energy. -/
def doubledSectorEnergy {n m : ℕ} (I : Set.powersetCard (Fin n) m) : ℕ :=
  ∑ k : Fin m, (2 * (ofFinEmbEquiv.symm I k).val + 1)

/-- Doubling removes all half-integral mode energies in a fixed occupation sector. -/
theorem doubledSectorEnergy_eq {n m : ℕ} (I : Set.powersetCard (Fin n) m) :
    doubledSectorEnergy I = 2 * ∑ k : Fin m, (ofFinEmbEquiv.symm I k).val + m := by
  simp [doubledSectorEnergy, Finset.sum_add_distrib, Finset.mul_sum]

/-- For a pair of equally large, nonempty blocks the pole degree `L = h + h' - 1`
is an integer. The numerator in its doubled-energy formula is exactly even. -/
theorem sectorPoleDegree_eq {n m : ℕ} (I J : Set.powersetCard (Fin n) (m + 1)) :
    2 * ((doubledSectorEnergy I + doubledSectorEnergy J) / 2 - 1) + 2 =
      doubledSectorEnergy I + doubledSectorEnergy J := by
  rw [doubledSectorEnergy_eq, doubledSectorEnergy_eq]
  omega

/-- The states with exactly `m` occupied modes among the first `n` and doubled energy at most
`bound`. -/
abbrev EnergySector (n m bound : ℕ) :=
  {I : Set.powersetCard (Fin n) m // doubledSectorEnergy I ≤ bound}

private theorem sectorEnergy_le {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (h : ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k) :
    doubledSectorEnergy J ≤ doubledSectorEnergy I :=
  Finset.sum_le_sum fun k _ => by
    have hh : (ofFinEmbEquiv.symm J k).val ≤ (ofFinEmbEquiv.symm I k).val := h k
    omega

private theorem sectorEnergy_lt {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (hne : J ≠ I) (h : ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k) :
    doubledSectorEnergy J < doubledSectorEnergy I := by
  obtain ⟨k, hk⟩ : ∃ k, ofFinEmbEquiv.symm J k < ofFinEmbEquiv.symm I k := by
    by_contra! hall
    apply hne
    apply ofFinEmbEquiv.symm.injective
    ext k
    exact le_antisymm (h k) (hall k)
  apply Finset.sum_lt_sum
  · intro k _
    have hh : (ofFinEmbEquiv.symm J k).val ≤ (ofFinEmbEquiv.symm I k).val := h k
    omega
  · refine ⟨k, Finset.mem_univ _, ?_⟩
    change (ofFinEmbEquiv.symm J k).val < (ofFinEmbEquiv.symm I k).val at hk
    omega

/-- Pascal minors on the energy downset of a fixed occupation number. -/
noncomputable def sectorPascal (n m bound : ℕ) :
    Matrix (EnergySector n m bound) (EnergySector n m bound) ℤ :=
  (compound m (pascalMatrix n)).submatrix Subtype.val Subtype.val

private theorem pascalSupport {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (h : compound m (pascalMatrix n) I J ≠ 0) :
    ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k :=
  pascalMinor_support _ _ (ofFinEmbEquiv.symm I).strictMono (ofFinEmbEquiv.symm J).strictMono h

/-- No intermediate index outside the energy cutoff contributes to Cauchy–Binet. -/
theorem sectorPascal_gram (n m bound : ℕ) :
    (compound m (pascalMatrix n * (pascalMatrix n)ᵀ)).submatrix
        (fun I : EnergySector n m bound => I.val) Subtype.val =
      sectorPascal n m bound * (sectorPascal n m bound)ᵀ := by
  classical
  rw [compound_mul, compound_transpose]
  ext I J
  simp only [sectorPascal, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  let good := fun K : Set.powersetCard (Fin n) m => doubledSectorEnergy K ≤ bound
  rw [← Fintype.sum_subtype_add_sum_subtype good]
  suffices ∑ K : {K // ¬good K},
      compound m (pascalMatrix n) I.val K.val * compound m (pascalMatrix n) J.val K.val = 0 by
    rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro K _
  have hzero : compound m (pascalMatrix n) I.val K.val = 0 := by
    by_contra hn
    exact K.property ((sectorEnergy_le (pascalSupport hn)).trans I.property)
  rw [hzero, zero_mul]

/-- The restricted matrix of Pascal minors has determinant one, including ties in energy. -/
theorem sectorPascal_det (n m bound : ℕ) : (sectorPascal n m bound).det = 1 := by
  classical
  let grade : EnergySector n m bound → ℕᵒᵈ := fun I => doubledSectorEnergy I.val
  have htri : (sectorPascal n m bound).BlockTriangular grade := by
    intro I J hlt
    by_contra hn
    exact (not_lt_of_ge (sectorEnergy_le (pascalSupport hn))) hlt
  have hblocks (k : ℕᵒᵈ) : (sectorPascal n m bound).toSquareBlock grade k = 1 := by
    ext I J
    rw [Matrix.one_apply]
    split_ifs with hIJ
    · subst J
      exact pascalMinor_diagonal _ (ofFinEmbEquiv.symm I.val.val).strictMono
    · by_contra hn
      have hne : J.val.val ≠ I.val.val :=
        fun heq => hIJ (Subtype.ext (Subtype.ext heq.symm))
      have hlt := sectorEnergy_lt hne (pascalSupport hn)
      have heq : doubledSectorEnergy I.val.val = doubledSectorEnergy J.val.val :=
        I.property.trans J.property.symm
      omega
  simp [htri.det, hblocks]

/-- The sign of a full matching in the order of the fermionic fields of Appendix B. -/
def crossingRowSign {n m : ℕ} (I : Set.powersetCard (Fin n) m) : ℤ :=
  (-1) ^ (m.choose 2 + ∑ k : Fin m, (ofFinEmbEquiv.symm I k).val)

/-- The signed determinant of the full-contraction coefficients in equation (B.1),
restricted to an energy sector. -/
noncomputable def sectorPairing (n m bound : ℕ) :
    Matrix (EnergySector n m bound) (EnergySector n m bound) ℤ :=
  fun I J => crossingRowSign I.val *
    (compound m (fun i j : Fin n => ((i.val + j.val).choose i.val : ℤ))) I.val J.val

/-- Equation (B.1)'s integral pairing in each fixed-cardinality sector is unimodular. -/
theorem sectorPairing_isUnit (n m bound : ℕ) : IsUnit (sectorPairing n m bound) := by
  classical
  have hgram : (fun i j : Fin n => ((i.val + j.val).choose i.val : ℤ)) =
      pascalMatrix n * (pascalMatrix n)ᵀ := by
    ext i j
    exact (pascalGram n i j).symm
  have hfactor : sectorPairing n m bound =
      Matrix.diagonal (fun I : EnergySector n m bound => crossingRowSign I.val) *
        (sectorPascal n m bound * (sectorPascal n m bound)ᵀ) := by
    rw [← sectorPascal_gram]
    ext I J
    rw [Matrix.diagonal_mul]
    simp only [sectorPairing, hgram, Matrix.submatrix_apply]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sectorPascal_det,
    Matrix.det_diagonal, one_mul, mul_one]
  exact IsUnit.prod_univ_iff.mpr fun I => isUnit_one.neg.pow _

/-- The pairing on all nonempty states uses the positive particle-number sectors as blocks. -/
noncomputable def crossingPairing (n bound : ℕ) :
    Matrix (Σ m : Fin n, EnergySector n (m.val + 1) bound)
      (Σ m : Fin n, EnergySector n (m.val + 1) bound) ℤ :=
  Matrix.blockDiagonal' fun m => sectorPairing n (m.val + 1) bound

/-- The simultaneous pairing on every nonempty state under the energy cutoff has
an integral inverse. -/
theorem crossingPairing_isUnit (n bound : ℕ) : IsUnit (crossingPairing n bound) :=
  (Pi.isUnit_iff.mpr fun m : Fin n => sectorPairing_isUnit n (m.val + 1) bound).map
    (Matrix.blockDiagonal'RingHom (fun m : Fin n => EnergySector n (m.val + 1) bound) ℤ)

/-- Enumerating the modes in increasing order preserves the total doubled energy. -/
theorem doubledSectorEnergy_eq_sum {n m : ℕ} (I : Set.powersetCard (Fin n) m) :
    doubledSectorEnergy I = ∑ i ∈ I.val, (2 * i.val + 1) := by
  have hc : I.val.card = m := I.prop
  calc
    doubledSectorEnergy I =
        ∑ i ∈ Finset.univ.map (I.val.orderEmbOfFin hc).toEmbedding, (2 * i.val + 1) := by
      rw [Finset.sum_map]
      rfl
    _ = _ := by rw [Finset.map_orderEmbOfFin_univ I.val hc]

/-- A nonvacuum fermionic state in the energy ball of doubled radius `B`. -/
abbrev BoundedState (B : ℕ) :=
  {S : Finset ℕ // S.Nonempty ∧ ∑ i ∈ S, (2 * i + 1) ≤ B}

private def sectorState {B : ℕ} (s : Σ m : Fin B, EnergySector B (m.val + 1) B) :
    BoundedState B := by
  rcases s with ⟨m, I, hI⟩
  refine ⟨I.val.map Fin.valEmbedding, Finset.card_pos.mp ?_, ?_⟩
  · rw [Finset.card_map, I.prop]
    omega
  · rw [Finset.sum_map]
    exact (doubledSectorEnergy_eq_sum I ▸ hI)

private theorem sectorState_injective (B : ℕ) : Function.Injective (@sectorState B) := by
  rintro ⟨m, I, hI⟩ ⟨k, J, hJ⟩ h
  have hval : I.val = J.val := Finset.map_injective Fin.valEmbedding (congrArg Subtype.val h)
  have hmk : m = k := Fin.ext (by simpa [I.prop, J.prop] using congrArg Finset.card hval)
  subst k
  have hIJ : I = J := Subtype.ext hval
  subst J
  rfl

private theorem sectorState_surjective (B : ℕ) : Function.Surjective (@sectorState B) := by
  rintro ⟨S, hS, hEnergy⟩
  have hmode (i : ℕ) (hi : i ∈ S) : i < B := by
    have hle := Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hi
    omega
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  have hcard : S.card ≤ B := by
    simpa using (Finset.card_le_univ (S.attachFin hmode))
  let m : Fin B := ⟨S.card - 1, by omega⟩
  let I : Set.powersetCard (Fin B) (m.val + 1) := ⟨S.attachFin hmode, by
    change (S.attachFin hmode).card = S.card - 1 + 1
    rw [Finset.card_attachFin]
    omega⟩
  have hI : doubledSectorEnergy I ≤ B := by
    rw [doubledSectorEnergy_eq_sum]
    change ∑ i ∈ S.attachFin hmode, (2 * i.val + 1) ≤ B
    have h := Finset.sum_map (S.attachFin hmode) Fin.valEmbedding (fun i : ℕ => 2 * i + 1)
    rw [Finset.map_valEmbedding_attachFin] at h
    exact h ▸ hEnergy
  exact ⟨⟨m, I, hI⟩, Subtype.ext (Finset.map_valEmbedding_attachFin hmode)⟩

/-- Decompose the energy-bounded nonvacuum states into blocks by occupation number. -/
noncomputable def boundedStateEquivSectors (B : ℕ) :
    BoundedState B ≃ (Σ m : Fin B, EnergySector B (m.val + 1) B) :=
  (Equiv.ofBijective sectorState ⟨sectorState_injective B, sectorState_surjective B⟩).symm

@[simp]
theorem boundedStateEquivSectors_symm_val {B : ℕ}
    (s : Σ m : Fin B, EnergySector B (m.val + 1) B) :
    ((boundedStateEquivSectors B).symm s).val = s.2.val.val.map Fin.valEmbedding := by
  cases s with | mk m I => cases I; rfl

theorem boundedStateEquivSectors_modes {B : ℕ} (S : BoundedState B) :
    ((boundedStateEquivSectors B S).2.val.val.map Fin.valEmbedding) = S.val := by
  rw [← boundedStateEquivSectors_symm_val, Equiv.symm_apply_apply]

theorem boundedStateEquivSectors_card {B : ℕ} (S : BoundedState B) :
    (boundedStateEquivSectors B S).1.val + 1 = S.val.card := by
  rw [← boundedStateEquivSectors_modes S, Finset.card_map]
  exact (boundedStateEquivSectors B S).2.val.prop.symm

noncomputable instance (B : ℕ) : Fintype (BoundedState B) :=
  Fintype.ofEquiv _ (boundedStateEquivSectors B).symm

/-- The full integral pairing on the nonempty finite subsets of natural modes of
doubled energy at most `B`. -/
noncomputable def boundedStatePairing (B : ℕ) : Matrix (BoundedState B) (BoundedState B) ℤ :=
  Matrix.reindexRingEquiv ℤ (boundedStateEquivSectors B).symm (crossingPairing B B)

/-- An integral inverse exists for every energy cutoff in the infinite-mode indexing. -/
theorem boundedStatePairing_isUnit (B : ℕ) : IsUnit (boundedStatePairing B) :=
  (crossingPairing_isUnit B B).map (Matrix.reindexRingEquiv ℤ (boundedStateEquivSectors B).symm)

private theorem sectorNaturalModes {B m : ℕ} (I : EnergySector B m B) {S : Finset ℕ}
    (hS : I.val.val.map Fin.valEmbedding = S) (hc : S.card = m) :
    (fun k : Fin m => (ofFinEmbEquiv.symm I.val k).val) = S.orderEmbOfFin hc := by
  refine Finset.orderEmbOfFin_unique hc (fun k => ?_) ?_
  · rw [← hS]
    apply Finset.mem_map.mpr
    refine ⟨ofFinEmbEquiv.symm I.val k, ?_, rfl⟩
    exact (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨k, rfl⟩
  · exact fun a b hab => (ofFinEmbEquiv.symm I.val).strictMono hab

/-- On states with different occupation numbers the full-contraction pairing vanishes. -/
theorem boundedStatePairing_eq_zero_of_card_ne {B : ℕ} (S T : BoundedState B)
    (h : S.val.card ≠ T.val.card) : boundedStatePairing B S T = 0 := by
  have hne : (boundedStateEquivSectors B S).1 ≠ (boundedStateEquivSectors B T).1 := by
    intro heq
    exact h (by rw [← boundedStateEquivSectors_card S, ← boundedStateEquivSectors_card T, heq])
  change crossingPairing B B (boundedStateEquivSectors B S) (boundedStateEquivSectors B T) = 0
  exact Matrix.blockDiagonal'_apply_ne _ _ _ hne

/-- In the natural-mode indexing, the integral pairing is the signed determinant
of the binomial contraction kernel, in increasing order on both lists. -/
theorem boundedStatePairing_eq_det {B m : ℕ} (S T : BoundedState B)
    (hS : S.val.card = m) (hT : T.val.card = m) :
    boundedStatePairing B S T =
      (-1 : ℤ) ^ (m.choose 2 + ∑ i : Fin m, S.val.orderEmbOfFin hS i) *
        Matrix.det (Matrix.of fun i j : Fin m =>
          ((S.val.orderEmbOfFin hS i + T.val.orderEmbOfFin hT j).choose
            (S.val.orderEmbOfFin hS i) : ℤ)) := by
  have hSM := boundedStateEquivSectors_modes S
  have hTM := boundedStateEquivSectors_modes T
  have hSC := (boundedStateEquivSectors_card S).trans hS
  have hTC := (boundedStateEquivSectors_card T).trans hT
  change crossingPairing B B (boundedStateEquivSectors B S) (boundedStateEquivSectors B T) = _
  generalize (boundedStateEquivSectors B S) = u at *
  generalize (boundedStateEquivSectors B T) = v at *
  obtain ⟨a, I⟩ := u
  obtain ⟨b, J⟩ := v
  have hab : a = b := Fin.ext (by simpa using hSC.trans hTC.symm)
  subst b
  change a.val + 1 = m at hSC
  cases hSC
  have hr := sectorNaturalModes I hSM hS
  have hc := sectorNaturalModes J hTM hT
  rw [crossingPairing, Matrix.blockDiagonal'_apply_eq]
  change (-1 : ℤ) ^ ((a.val + 1).choose 2 + ∑ i : Fin (a.val + 1),
      (ofFinEmbEquiv.symm I.val i).val) *
        Matrix.det (Matrix.of fun i j : Fin (a.val + 1) =>
          (((ofFinEmbEquiv.symm I.val i).val + (ofFinEmbEquiv.symm J.val j).val).choose
            (ofFinEmbEquiv.symm I.val i).val : ℤ)) = _
  simp_rw [← hr, ← hc]

private theorem mixFactors {I K : Type*} [Fintype I] [Fintype K]
    (w : I → ℤ) (f : K → I → ℤ) (g : K → ℤ) :
    ∑ k, (∑ i, w i * f k i) * g k = ∑ i, w i * ∑ k, f k i * g k := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Apply the inverse of the integral pairing on the first index in both crossing
families. This preserves the original two index sets of factors. -/
theorem normalizeCrossing {X Y K L : Type*}
    [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype K] [Fintype L]
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (G : Matrix X X ℤ) (hG : IsUnit G)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α
      = G i j * (if α = β then 1 else 0)) :
    ∃ (a' : K → X → Y → ℤ) (c' : L → X → Y → ℤ),
      ∀ i j α β, ∑ k, a' k i α * b k j β + ∑ l, c' l i β * d l j α
        = (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  obtain ⟨u, rfl⟩ := hG
  let H : Matrix X X ℤ := ↑u⁻¹
  refine ⟨fun k i α => ∑ t, H i t * a k t α, fun l i β => ∑ t, H i t * c l t β, ?_⟩
  intro i j α β
  rw [mixFactors (H i) (fun k t => a k t α) (fun k => b k j β),
      mixFactors (H i) (fun l t => c l t β) (fun l => d l j α)]
  simp_rw [← Finset.sum_add_distrib, ← mul_add, h, ← mul_assoc, ← Finset.sum_mul]
  have hHG : H * (u : Matrix X X ℤ) = 1 := Units.inv_mul u
  exact congrArg (fun v : ℤ => v * (if α = β then 1 else 0))
    (by simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hHG i) j)

/-- Integral coefficients of a tensor flattened on one crossing cut. -/
def crossingMatrix {X Y K : Type*} [Fintype K] (a b : K → X → Y → ℤ) :
    Matrix (X × Y) (X × Y) ℤ :=
  Matrix.of fun i j => ∑ k, a k i.1 i.2 * b k j.1 j.2

/-- Reducing the chosen integral flattening to any field preserves its bound
by the number of intermediate coordinates, including in characteristic two. -/
theorem crossingMatrix_rank_cast {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]
    (a b : K → X → Y → ℤ) (F : Type*) [Field F] :
    ((crossingMatrix a b).map (Int.castRingHom F)).rank ≤ Fintype.card K := by
  let A : Matrix (X × Y) K F := Matrix.of fun i k => (a k i.1 i.2 : F)
  let B : Matrix K (X × Y) F := Matrix.of fun k j => (b k j.1 j.2 : F)
  have h : (crossingMatrix a b).map (Int.castRingHom F) = A * B := by
    ext i j
    simp [crossingMatrix, A, B, Matrix.mul_apply]
  exact h ▸ (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

/-- Both flattenings and their two different bounds specialize simultaneously.
The swapped second coordinates display the opposite cut of the second summand. -/
theorem crossingRanks_overField {X Y K L : Type*} [Fintype X] [Fintype Y]
    [Fintype K] [Fintype L] [DecidableEq X] [DecidableEq Y]
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α
      = (if i = j then 1 else 0) * (if α = β then 1 else 0)) (F : Type*) [Field F] :
    let P := (crossingMatrix a b).map (Int.castRingHom F)
    let Q := (crossingMatrix c d).map (Int.castRingHom F)
    (∀ i j α β, P (i, α) (j, β) + Q (i, β) (j, α) =
      (if i = j then 1 else 0) * (if α = β then 1 else 0)) ∧
      P.rank ≤ Fintype.card K ∧ Q.rank ≤ Fintype.card L := by
  refine ⟨?_, crossingMatrix_rank_cast a b F, crossingMatrix_rank_cast c d F⟩
  intro i j α β
  simpa only [crossingMatrix, Matrix.map_apply, Matrix.of_apply, map_add, map_mul,
    apply_ite (Int.castRingHom F), map_one, map_zero] using
    congrArg (Int.castRingHom F) (h i j α β)

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RankMinors.lean
section

/-!
# Support of maximal minors

Appendix D.2 of *VP and VNP differ over every field* uses the fact that the
nonzero minors of order equal to the rank have independently chosen row and
column bases. All minors of larger order vanish.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RankQuery

open Set
open Set.powersetCard
open VPVNP.Crossing

variable {K : Type*} [Field K] {n m q : ℕ}

private theorem det_submatrix_ne_zero_iff (M : Matrix (Fin n) (Fin m) K)
    (hq : M.rank = q) (rows : Fin q → Fin n) (cols : Fin q → Fin m) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    -- The selected rows span the whole row space before restriction to the columns.
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    -- Restricting both equal spaces to the selected columns preserves equality.
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (Fin q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card (Fin q) := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero

/-- At the rank of the matrix, the nonzero minors are precisely the pairs of
independent row and column selections. -/
theorem compound_ne_zero_iff (M : Matrix (Fin n) (Fin m) K) (hq : M.rank = q)
    (I : powersetCard (Fin n) q) (J : powersetCard (Fin m) q) :
    compound q M I J ≠ 0 ↔
      LinearIndependent K (fun i : I.val => M.row i.val) ∧
      LinearIndependent K (fun j : J.val => M.col j.val) := by
  rw [compound, det_submatrix_ne_zero_iff M hq]
  apply and_congr
  · exact linearIndependent_equiv (R := K) (f := fun i : I.val => M.row i.val)
      (orderIsoOfFin I).toEquiv
  · exact linearIndependent_equiv (R := K) (f := fun j : J.val => M.col j.val)
      (orderIsoOfFin J).toEquiv

/-- Every minor of order strictly greater than the matrix rank vanishes. -/
theorem compound_eq_zero_of_rank_lt (M : Matrix (Fin n) (Fin m) K) (hq : M.rank < q)
    (I : powersetCard (Fin n) q) (J : powersetCard (Fin m) q) : compound q M I J = 0 := by
  by_contra h
  let rows := ofFinEmbEquiv.symm I
  let cols := ofFinEmbEquiv.symm J
  have hrank : (M.submatrix rows cols).rank = Fintype.card (Fin q) :=
    (Matrix.linearIndependent_rows_of_det_ne_zero
    (show (M.submatrix rows cols).det ≠ 0 from h)).rank_matrix
  have hle := M.rank_submatrix_le rows cols
  rw [hrank, Fintype.card_fin] at hle
  exact hq.not_ge hle

end RankQuery

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PerronRelation.lean
section

/-!
# Perron's quantitative algebraic-dependence argument

Substitute the given polynomials into a finite family of distinct monomials.
If the coefficient vectors of the images have fewer coordinates than the family
has elements, their linear dependence gives a nonzero polynomial relation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {E : Type*} [Field E]

private theorem relation_of_count {X Y I J : Type*}
    [Fintype X] [Fintype I] [Fintype J] (g : X → MvPolynomial Y E)
    {D b : ℕ} (hg : ∀ i, (g i).totalDegree ≤ D)
    (s : I → X →₀ ℕ) (hinj : Function.Injective s)
    (hdeg : ∀ i, ∑ x, s i x ≤ b) (t : J → Y →₀ ℕ)
    (hcovers : ∀ d : Y →₀ ℕ, d.sum (fun _ n => n) ≤ b * D → ∃ j, t j = d)
    (hcard : Fintype.card J < Fintype.card I) :
    ∃ W : MvPolynomial X E, W ≠ 0 ∧ W.totalDegree ≤ b ∧ aeval g W = 0 := by
  classical
  let image (i : I) : MvPolynomial Y E := ∏ x, g x ^ s i x
  have image_deg (i : I) : (image i).totalDegree ≤ b * D := calc
    _ ≤ ∑ x, (g x ^ s i x).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ x, s i x * D := Finset.sum_le_sum fun x _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg x))
    _ ≤ b * D := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (hdeg i)
  let vectors (i : I) (j : J) := (image i).coeff (t j)
  have hdep : ¬ LinearIndependent E vectors := by
    intro h
    exact hcard.not_ge (by simpa only [Module.finrank_pi] using h.fintype_card_le_finrank)
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let W : MvPolynomial X E := ∑ u, monomial (s u) (a u)
  have nonzero : W ≠ 0 := by
    intro hz
    have h := congrArg (fun p : MvPolynomial X E => p.coeff (s i)) hz
    exact hi (by simpa [W, coeff_sum, coeff_monomial, hinj.eq_iff] using h)
  refine ⟨W, nonzero, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro u _
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hdeg u
  · have him : aeval g W = ∑ u, a u • image u := by
      simp only [W, map_sum, aeval_monomial, smul_eq_C_mul, algebraMap_eq]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finsupp.prod_fintype _ _ (by simp)]
    rw [him]
    let p := ∑ u, a u • image u
    change p = 0
    have hp : p.totalDegree ≤ b * D := totalDegree_finsetSum_le fun u _ =>
      (totalDegree_smul_le (a u) (image u)).trans (image_deg u)
    apply MvPolynomial.ext
    intro d
    by_cases hmem : d ∈ p.support
    · obtain ⟨j, rfl⟩ := hcovers d ((le_totalDegree hmem).trans hp)
      simpa [p, vectors, coeff_sum, coeff_smul, Finset.sum_apply] using congrFun ha j
    · simpa using not_ne_iff.mp (mt mem_support_iff.mpr hmem)

private noncomputable def sourceDegree {m b : ℕ} (u : Fin (b + 1) × Simplex m b) :
    Fin (m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons u.1.val fun i => (u.2.val i).val)

private theorem sourceDegree_injective {m b : ℕ} :
    Function.Injective (sourceDegree (m := m) (b := b)) := by
  intro u v h
  apply Prod.ext
  · exact Fin.ext (DFunLike.congr_fun h 0)
  · apply Subtype.ext
    funext i
    exact Fin.ext (DFunLike.congr_fun h i.succ)

private theorem sum_sourceDegree_le {m b : ℕ} (u : Fin (b + 1) × Simplex m b) :
    ∑ x, sourceDegree u x ≤ 2 * b := by
  rw [Fin.sum_univ_succ, two_mul]
  exact Nat.add_le_add (Nat.le_of_lt_succ u.1.isLt) u.2.property

private noncomputable def targetDegree {m T : ℕ} (v : Simplex m T) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (v.val i).val

private theorem targetDegree_covers {m T : ℕ} (d : Fin m →₀ ℕ)
    (h : d.sum (fun _ n => n) ≤ T) : ∃ v : Simplex m T, targetDegree v = d := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  have hb (i : Fin m) : d i ≤ T :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)).trans h
  refine ⟨⟨fun i => ⟨d i, Nat.lt_succ_of_le (hb i)⟩, h⟩, ?_⟩
  ext i
  rfl

/-- Any `m + 1` polynomials of degree at most `D` in `m` variables satisfy a
nonzero formal polynomial relation of total degree at most `2 * (2 * (D + 1)) ^ m`. -/
theorem perron_relation {m D : ℕ} (g : Fin (m + 1) → MvPolynomial (Fin m) E)
    (hg : ∀ i, (g i).totalDegree ≤ D) :
    ∃ W : MvPolynomial (Fin (m + 1)) E,
      W ≠ 0 ∧ W.totalDegree ≤ perronSimplexBound m D ∧ aeval g W = 0 :=
  relation_of_count g hg (sourceDegree (b := perronRadius m D)) sourceDegree_injective
    sum_sourceDegree_le targetDegree targetDegree_covers (perron_simplex_card_lt m D)

end RadicalCertificate

end VPVNP
end Computability
end OAI

end
