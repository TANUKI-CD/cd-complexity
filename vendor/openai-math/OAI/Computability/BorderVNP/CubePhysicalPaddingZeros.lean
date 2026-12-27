-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.TeamLocalClockPC
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.BorderVNP.BranchCurveDimension
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD
import OAI.Computability.BorderVNP.DiagonalRemainingRequest
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Pi

-- OAI/Computability/BorderVNP/TeamOpcodeSelect.lean
section

/-! # Selecting a private routine by its live register word

The finite routine table has one label per routine. Its selector scans the
logical word in the named register and rejects indices outside that table. The
input register and both scratch stacks are restored before returning a label.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcodeSelect

open VPVNP BurstRAM RAMTape

variable {r k w a : ℕ}

/-- A word names a routine exactly when its unsigned value is in the fixed library. -/
def select (a n : ℕ) : Option (Fin a) := if h : n < a then some ⟨n,h⟩ else none

/-- The selected routine has exactly the register's unsigned index. -/
@[simp] theorem select_some_iff (a n : ℕ) (j : Fin a) : select a n = some j ↔ n = j.val := by
  by_cases h : n < a
  · simp [select,h,Fin.ext_iff]
  · have ne : n ≠ j.val := fun eq => h (eq ▸ j.isLt)
    simp [select,h,ne]

/-- Indices outside the fixed table always return the rejecting continuation. -/
@[simp] theorem select_none_iff (a n : ℕ) : select a n = none ↔ a ≤ n := by
  by_cases h : n < a <;> simp [select,h,not_le.mpr,not_lt.mp]

private def routine : TeamLocalClockPC.Outcome a → Option (Fin a)
  | .live j => some j
  | .accepted | .reject => none

private theorem routine_lookup (a n : ℕ) : routine (TeamLocalClockPC.lookup a n) = select a n := by
  let clipped := select a n
  change routine (match clipped with | none => .reject | some j => .live j) = clipped
  cases clipped <;> rfl

/-- Selector entry, the finite index decoder, and the possibly missing routine label. -/
inductive State (a : ℕ) where
  | enter
  | scan (q : TeamLocalClockPC.State a)
  | done (j : Option (Fin a))
  deriving Fintype

/-- The temporary live-status bit and reversal scratch use separate ISA work
ports. The decoded word is the opcode's designated live RAM register. -/
def ports (idReg : Fin r) : TeamLocalClockPC.Port → ISA.Port r k
  | .tag => .work 14
  | .pc => .reg idReg
  | .tmp => .work 15

theorem ports_injective (idReg : Fin r) : Function.Injective (ports (k := k) idReg) := by
  intro i j h; cases i <;> cases j <;> simp_all [ports, show (14 : Fin 16) ≠ 15 by decide, show (15 : Fin 16) ≠ 14 by decide]

/-- Push a live-status bit, decode the complete word, then pop just that status
bit before continuing. The library size and register label are fixed in the code. -/
def code (a : ℕ) (idReg : Fin r) : StackCode (ISA.Port r k) (State a)
  | .enter => .push (.work 14) false (.scan .status)
  | .scan (.done out) => .pop (.work 14) (fun _ => .done (routine out))
  | .scan q => (TeamLocalClockPC.code a q).rename (ports idReg) State.scan
  | .done j => .halt j.isSome

/-- The real finite selector takes four stack operations per bit and six fixed
operations. An empty library and a zero-width word obey the same bound. The
original contents of the tag scratch and every architectural port are restored. -/
theorem run (a : ℕ) (idReg : Fin r) (bank : Stacks (ISA.Port r k)) (idWord : Word w)
    (register : bank (.reg idReg) = wordBits idWord) (scratch : bank (.work 15) = []) :
    StackRuns (code a idReg) (4*w+6) .enter bank (.done (select a idWord.val)) bank := by
  let s := Function.update bank (.work 14) (false :: bank (.work 14))
  have first : StackRuns (code a idReg) 1 .enter bank (.scan .status) s :=
    .cons (.push rfl) (.nil ..)
  have tag : s (ports idReg .tag) = false :: bank (.work 14) := Function.update_self ..
  have ne : (ISA.Port.work 15 : ISA.Port r k) ≠ .work 14 := fun he =>
    (by decide : (15 : Fin 16) ≠ 14) (ISA.Port.work.inj he)
  have tmp : s (ports idReg .tmp) = [] := (Function.update_of_ne ne ..).trans scratch
  have word : s (ports idReg .pc) = wordBits idWord :=
    (Function.update_of_ne (by simp : (ISA.Port.reg idReg : ISA.Port r k) ≠ .work 14) ..).trans register
  have inner := TeamLocalClockPC.live_run a (s ∘ ports idReg) (bank (.work 14)) tag tmp
  have lifted := inner.lift (ports idReg) (ports_injective idReg) State.scan s (target := code a idReg) (by
    intro q h
    cases q with
    | done out => cases out <;> contradiction
    | _ => rfl)
  rw [installStacks_eq (ports_injective idReg) s (s ∘ ports idReg) (fun _ => rfl)] at lifted
  simp only [Function.comp_apply,word,length_wordBits,TapeWord.value_wordBits] at lifted
  let out := TeamLocalClockPC.lookup a idWord.val
  have endStep := StackStep.pop (k := ISA.Port.work 14) (s := s)
    (f := fun _ => State.done (routine out)) (q := State.scan (.done out)) (code := code a idReg) rfl
  have done : Function.update s (.work 14) (s (.work 14)).tail = bank := by
    change Function.update s (.work 14) (s (ports idReg .tag)).tail = bank
    rw [tag,List.tail_cons,Function.update_idem,Function.update_eq_self]
  rw [done] at endStep
  have last : StackRuns (code a idReg) 1 (.scan (.done out)) s (.done (select a idWord.val)) bank := by
    rw [← routine_lookup]
    exact .cons endStep (.nil ..)
  simpa only [show 1+(4*w+4)+1 = 4*w+6 by omega] using (first.trans lifted).trans last

/-- The selector embedded at arbitrary caller labels returns the dynamic routine
identifier on the original ISA bank. The caller chooses the actions for both
an out-of-range index and a valid routine. -/
theorem run_linked {Z : Type} (a : ℕ) (idReg : Fin r) (bank : Stacks (ISA.Port r k))
    (idWord : Word w) (register : bank (.reg idReg) = wordBits idWord) (scratch : bank (.work 15) = [])
    (target : StackCode (ISA.Port r k) Z) (label : State a → Z)
    (rows : ∀ q, ((code (k := k) a idReg) q).returns = false →
      target (label q) = ((code a idReg) q).rename id label) :
    StackRuns target (4*w+6) (label .enter) bank (label (.done (select a idWord.val))) bank := by
  have h := (run a idReg bank idWord register scratch).lift id Function.injective_id label bank rows
  have eq : installStacks id bank bank = bank := funext (installStacks_at Function.injective_id bank bank)
  simpa only [eq] using h

end TeamOpcodeSelect

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveAffineDimension.lean
section

/-!
# Dimension at the retained point of a deformation

The local dimension at any closed point of an integral affine variety over
a field equals the dimension of the whole variety. This promotes the local
horizontal component in Proposition 9.2 to an affine curve.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

/-- Every closed point of affine space in dimension `n` has height `n`. -/
theorem affineSpace_point_height {K : Type*} [Field K] (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) K)) [m.IsMaximal] : m.height = n := by
  induction n with
  | zero =>
    have h := Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top' (I := m))
    simpa using h
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv K n).toRingEquiv
    let Q := m.map e
    have : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := Q.under (MvPolynomial (Fin n) K)
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    have hm : Q.height = m.height := e.height_map m
    rw [← hm, Polynomial.height_eq_height_add_one p Q, ih p, Nat.cast_succ]

/-- An integral Noether normalization gives both the dimension and the
height of each closed point of the affine domain. -/
theorem dimension_of_normalization {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal]
    (n : ℕ) (g : MvPolynomial (Fin n) K →ₐ[K] A)
    (hinj : Function.Injective g) (hint : g.toRingHom.IsIntegral) :
    (m.height : WithBot ℕ∞) = ringKrullDim A ∧ ringKrullDim A = n := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let R := MvPolynomial (Fin n) K
  let : Algebra R A := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have : IsIntegrallyClosed R := inferInstanceAs (IsIntegrallyClosed (MvPolynomial (Fin n) K))
  let p := m.under R
  have : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal m
  have hheight : (n : ℕ∞) ≤ m.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p m, affineSpace_point_height n p]
    exact le_self_add
  have hdim : ringKrullDim A ≤ ringKrullDim R := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
    intro P Q hPQ
    exact Ideal.IsIntegral.under_lt_under (R := R) (I := P.asIdeal) (J := Q.asIdeal) hPQ
  have hR : ringKrullDim R = n := by simp [R]
  rw [hR] at hdim
  have low : (n : WithBot ℕ∞) ≤ m.height := by exact_mod_cast hheight
  have high : (m.height : WithBot ℕ∞) ≤ ringKrullDim A :=
    Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  exact ⟨le_antisymm high (hdim.trans low), le_antisymm hdim (low.trans high)⟩

/-- Closed points of an affine domain all have the full Krull dimension.
Noether normalization gives a finite polynomial subring; going down lifts
the full chain at the contracted closed point. -/
theorem affineDomain_point_height {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  exact (dimension_of_normalization m n g hinj hint).1

/-- A finite isolated special fiber and the expected local dimension give an
affine curve through the retained point, with a dominant parameter. -/
theorem exists_affine_curve {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (eqns : Finset A) (t : A) (m : Ideal A) [m.IsMaximal]
    (isolated : m ∈ (Ideal.span (eqns : Set A) ⊔ Ideal.span {t}).minimalPrimes)
    (dimension : (eqns.card : ℕ∞) < m.height) :
    ∃ P ∈ (Ideal.span (eqns : Set A)).minimalPrimes, P < m ∧ ringKrullDim (A ⧸ P) = 1 ∧
      Function.Injective (Polynomial.aeval (R := K) (Ideal.Quotient.mk P t)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨P, hP, hPm, htP, hheight⟩ := exists_horizontal_component eqns t m isolated dimension
  have : P.IsPrime := hP.isPrime
  let pt := m.map (Ideal.Quotient.mk P)
  have : pt.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
    Ideal.Quotient.mk_surjective (by simpa using hPm.le)
  refine ⟨P, hP, hPm, ?_, parameter_dominant _ (mt Ideal.Quotient.eq_zero_iff_mem.mp htP)
    pt Ideal.IsPrime.ne_top' ?_⟩
  · rw [← affineDomain_point_height (K := K) pt]
    change (m.map (Ideal.Quotient.mk P)).height = (1 : WithBot ℕ∞)
    rw [hheight, WithBot.coe_one]
  · apply Ideal.mem_map_of_mem
    have le : Ideal.span ({t} : Set A) ≤ m := le_sup_right.trans isolated.le
    exact le (Ideal.subset_span (Set.mem_singleton t))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparse.lean
section

/-!
# Sparse records for the private cell contraction (§§7.3, 8.3 and 11)

Addresses count bits in the cell's assignment bank. Internal wires occupy one slot each
and supplied boundary and delivery bits follow them. A one-copy site box lives in a
directory and can be invoked at many strides without duplicating its description.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- A rectangular bit slice. Copies advance by `copyStride`, lanes by `laneStride`. -/
structure Port where
  /-- Starting assignment-bank position. -/
  base : ℕ
  /-- Distance between corresponding bits of consecutive copies. -/
  copyStride : ℕ
  /-- Distance between consecutive lanes in a copy. -/
  laneStride : ℕ
  deriving DecidableEq

/-- Number of a single bit in a repeated port. -/
def Port.atBit (p : Port) (copy lane : ℕ) : ℕ := p.base + copy * p.copyStride + lane * p.laneStride

/-- A one-copy private factor. A row is addressed in little-endian order by the
listed relative wire indices. A Boolean table passes or rejects the assignment.
A signed table toggles its sign on true rows. A gadget table counts its selected
position even if that position will later evaluate to the field scalar zero. -/
inductive Factor where
  | truth (wires : List ℕ) (rows : List Bool)
  | sign (wires : List ℕ) (negativeRows : List Bool)
  | gadget (wires : List ℕ) (position : List ℕ)
  | unary (wire : ℕ) (reportedUse : Port)
  deriving DecidableEq

/-- Route one term's original input lanes to the compact cable indexed by the
number of strictly earlier occurrences of that term in the selector word. -/
structure Route where
  /-- Term code whose copies use this route. -/
  term : ℕ
  /-- Number of lanes in each occurrence. -/
  lanes : ℕ
  /-- Port addressed by original copy index. -/
  original : Port
  /-- Port addressed by occurrence index within the term. -/
  compact : Port
  deriving DecidableEq

/-- Public descriptors for repeated local constraints. Concatenation is equality
on consecutive ranges. For a box, `id` selects private metadata stored once. -/
inductive Record where
  | zero (copies lanes : ℕ) (p : Port)
  | equal (copies lanes : ℕ) (src dst : Port)
  | box (id base copies stride : ℕ)
  | profile (copies : ℕ) (selector : Port) (selectorWidth : ℕ)
      (histogram : List ℕ) (routes : List Route)
  deriving DecidableEq

/-- A cell input provides a private box directory and the sparse public rows.
Multiplicity bits report the number of selected positions with a given gadget ID. -/
structure Directory where
  /-- Per-site private one-copy factor descriptions. -/
  boxes : List (List Factor)
  /-- Public wiring and profile descriptions. -/
  records : List Record
  /-- Little-endian bit addresses of the proposed count for each gadget ID. -/
  reportedCounts : List (List ℕ)
  deriving DecidableEq

/-- Read a little-endian nonnegative integer at an ordered list of bit addresses. -/
def word (bank : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | a :: xs => (if bank a then 1 else 0) + 2 * word bank xs

/-- The bit addresses occupied by one copy of a contiguous or strided port. -/
def Port.lanes (p : Port) (copy width : ℕ) : List ℕ :=
  (List.range width).map (p.atBit copy)

/-- A profile's selected term at a copy. -/
def label (bank : ℕ → Bool) (selector : Port) (width i : ℕ) : ℕ :=
  word bank (selector.lanes i width)

/-- Number of occurrences strictly before the named copy. -/
def earlier (bank : ℕ → Bool) (selector : Port) (width term i : ℕ) : ℕ :=
  ((List.range i).map (label bank selector width)).count term

/-- All selector codes are in range, the advertised histogram is correct, and
the lanes of each selected term are in occurrence order on its compact cable. -/
def profileValid (bank : ℕ → Bool) (copies : ℕ) (selector : Port) (width : ℕ)
    (histogram : List ℕ) (routes : List Route) : Prop :=
  (∀ i < copies, label bank selector width i < histogram.length) ∧
  (∀ a : Fin histogram.length, earlier bank selector width a copies = histogram[a]) ∧
  ∀ r ∈ routes, r.term < histogram.length ∧ ∀ i < copies, label bank selector width i = r.term →
    ∀ lane < r.lanes, bank (r.original.atBit i lane) =
      bank (r.compact.atBit (earlier bank selector width r.term i) lane)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingCellWord.lean
section

/-! # Little-endian addresses for sparse profile rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem word_sum (bank : ℕ → Bool) {n : ℕ} (addr : Fin n → ℕ) :
    word bank (List.ofFn addr) = ∑ i, (bank (addr i)).toNat * 2^i.val := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [List.ofFn_succ, word, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
    congr 1
    · cases bank (addr 0) <;> rfl
    · apply Finset.sum_congr rfl
      intro i _
      ac_rfl

/-- The sparse reader and the crossing code assign exactly the same
little-endian index, including the empty word. -/
theorem word_ofFn (bank : ℕ → Bool) {n : ℕ} (addr : Fin n → ℕ) :
    word bank (List.ofFn addr) = (finFunctionFinEquiv (fun i => finTwoEquiv.symm (bank (addr i)))).val := by
  rw [word_sum, finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases bank (addr i) <;> rfl

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseSemantics.lean
section

/-! # Semantics of a compact directory at a cell

The cell reads every required Boolean entry and counts the selected gadget positions
before any scalar is evaluated. A missing box or row rejects its assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The two ends of every repeated interval carry the same bit. -/
def equalValid (bank : ℕ → Bool) (copies lanes : ℕ) (src dst : Port) : Prop :=
  ∀ i < copies, ∀ k < lanes, bank (src.atBit i k) = bank (dst.atBit i k)

/-- Unary zero pins give every padding bit one possible assignment. -/
def zeroValid (bank : ℕ → Bool) (copies lanes : ℕ) (p : Port) : Prop :=
  ∀ i < copies, ∀ k < lanes, bank (p.atBit i k) = false

/-- A successful local read may toggle the sign and may count one gadget position.
A false Boolean row, an absent truth-table row, or an incorrectly reported unary use
rejects the entire assignment. -/
def Factor.observe (f : Factor) (bank : ℕ → Bool) (offset copy : ℕ) : Option (Bool × Option ℕ) :=
  match f with
  | .truth wires rows =>
    if rows[word bank (wires.map (offset + ·))]? = some true then some (false, none) else none
  | .sign wires rows => rows[word bank (wires.map (offset + ·))]?.map (fun b => (b, none))
  | .gadget wires rows => rows[word bank (wires.map (offset + ·))]?.map (fun g => (false, some g))
  | .unary wire reportedUse =>
    if bank (offset + wire) = bank (reportedUse.atBit copy 0) then some (false, none) else none

/-- A factor occurrence in a particular copy of a private site description. -/
structure Occurrence where
  /-- The one-copy table whose row is read. -/
  factor : Factor
  /-- The first private bit of this box copy. -/
  offset : ℕ
  /-- Original copy number for the corresponding outer use bits. -/
  copy : ℕ
  deriving DecidableEq

/-- Expand the box metadata privately in record, copy, and factor order. -/
def Directory.occurrences (D : Directory) : List Occurrence :=
  D.records.flatMap fun r => match r with
  | .box id base copies stride => (List.range copies).flatMap fun i =>
      (D.boxes.getD id []).map (fun f => ⟨f, base + i * stride, i⟩)
  | _ => []

/-- Public rows constrain bit slots and certify that private directory references exist. -/
def Record.Valid (boxes : List (List Factor)) (bank : ℕ → Bool) : Record → Prop
  | .equal copies lanes src dst => equalValid bank copies lanes src dst
  | .zero copies lanes p => zeroValid bank copies lanes p
  | .box id _ _ _ => id < boxes.length
  | .profile copies s w hist routes => profileValid bank copies s w hist routes

/-- Read the list of sign and gadget observations, rejecting on the first absent row. -/
def Directory.observations (D : Directory) (bank : ℕ → Bool) : Option (List (Bool × Option ℕ)) :=
  D.occurrences.mapM fun occ => occ.factor.observe bank occ.offset occ.copy

/-- Each gadget position is checked against its proposed count, including positions
whose actual scalar in the finite field is zero. -/
def countsValid (bank : ℕ → Bool) (reported : List (List ℕ)) (obs : List (Bool × Option ℕ)) : Prop :=
  let ids := obs.filterMap Prod.snd
  (∀ a ∈ ids, a < reported.length) ∧
    ∀ a : Fin reported.length, ids.count a.val = word bank reported[a]

/-- Signed weight for one assignment of all ports and private wires. -/
noncomputable def Directory.weight (D : Directory) (bank : ℕ → Bool) : Int := by
  classical
  exact match D.observations bank with
  | none => 0
  | some obs => if (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs then
      if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1 else 0

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellProfileWidths.lean
section

/-! # Selector-width bounds for public profile records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The binary selector has at most one lane per explicitly supplied histogram entry. -/
def Record.ProfileWidthOK : Record → Prop
  | .profile _ _ w hist _ => w ≤ hist.length
  | _ => True

/-- Bound the number of selector-lane descriptors by the stored number of terms. -/
def Record.clipProfile : Record → Record
  | .profile c p w hist rs => .profile c p (min hist.length w) hist rs
  | r => r

/-- Width clipping fixes every admissible source record. -/
theorem Record.clipProfile_eq (r : Record) (hr : r.ProfileWidthOK) : r.clipProfile = r := by
  cases r with
  | profile c p w hist rs => simp [clipProfile, Nat.min_eq_right (show w ≤ hist.length from hr)]
  | zero | equal | box => rfl

/-- All selector widths in the directory can be recovered in unary from its stored histograms. -/
def Directory.ProfileWidths (D : Directory) : Prop := ∀ r ∈ D.records, r.ProfileWidthOK

/-- Directory whose public profile records have their widths clipped to the number of terms. -/
def Directory.clipProfiles (D : Directory) : Directory := {D with records := D.records.map Record.clipProfile}

/-- The complete native emitter produces the original public guard sequence on admissible data. -/
theorem Directory.clipProfiles_eq (D : Directory) (hd : D.ProfileWidths) : D.clipProfiles = D := by
  have hr : D.records.map Record.clipProfile = D.records := by
    simpa using List.map_congr_left (g := id) (fun r h => r.clipProfile_eq (hd r h))
  unfold clipProfiles
  rw [hr]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellDirectorySigns.lean
section

/-! # Signs of true private factor observations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical

/-- Such a factor emits a positive observation on every passing row. -/
def Factor.SignFree : Factor → Prop
  | .sign .. => False
  | _ => True

/-- All tables physically stored in this packet have positive observations. -/
def Directory.SignFree (D : Directory) : Prop := ∀ fs ∈ D.boxes, ∀ f ∈ fs, f.SignFree

theorem Factor.observe_sign {f : Factor} (h : f.SignFree) (bank : ℕ → Bool) (off copy : ℕ)
    {o : Bool × Option ℕ} (ho : f.observe bank off copy = some o) : o.1 = false := by
  cases f with
  | sign => cases h
  | truth ws rs | unary ws rs =>
    simp only [observe] at ho
    split at ho
    · cases ho; rfl
    · cases ho
  | gadget ws rs =>
    simp only [observe] at ho
    cases he : rs[word bank (ws.map (off+·))]? <;> simp only [he,Option.map_none,Option.map_some] at ho
    all_goals cases ho <;> rfl

private theorem occurrence_factor {D : Directory} (h : D.SignFree) {o : Occurrence} (hm : o ∈ D.occurrences) :
    o.factor.SignFree := by
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hm
  cases r with
  | box id base copies stride =>
    change o ∈ (List.range copies).flatMap (fun i => (D.boxes.getD id []).map
      (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))) at hr
    obtain ⟨_,_,hmapped⟩ := List.mem_flatMap.mp hr
    obtain ⟨f,hf,eqo⟩ := List.mem_map.mp hmapped
    subst o
    by_cases hi : id < D.boxes.length
    · rw [List.getD_eq_getElem D.boxes [] hi] at hf
      exact h _ (List.getElem_mem hi) _ hf
    · rw [List.getD_eq_default D.boxes [] (Nat.le_of_not_gt hi)] at hf
      cases hf
  | _ => cases hr

private theorem all_signs (xs : List Occurrence) (h : ∀ a ∈ xs, a.factor.SignFree) (bank : ℕ → Bool)
    {os : List (Bool × Option ℕ)}
    (hm : xs.mapM (fun a => a.factor.observe bank a.offset a.copy) = some os) :
    ∀ o ∈ os, o.1 = false := by
  induction xs generalizing os with
  | nil => simp at hm; subst os; simp
  | cons a xs ih =>
    cases ha : a.factor.observe bank a.offset a.copy with
    | none => simp [List.mapM_cons,ha] at hm
    | some b =>
      cases hs : xs.mapM (fun a => a.factor.observe bank a.offset a.copy) with
      | none => simp [List.mapM_cons,ha,hs] at hm
      | some bs =>
        simp [List.mapM_cons,ha,hs] at hm
        subst os
        intro o ho
        rcases List.mem_cons.mp ho with rfl | ht
        · exact Factor.observe_sign (h _ List.mem_cons_self) bank a.offset a.copy ha
        · exact ih (fun x hx => h _ (.tail _ hx)) hs o ht

theorem Directory.SignFree.signs {D : Directory} (h : D.SignFree) (bank : ℕ → Bool)
    {os : List (Bool × Option ℕ)} (hs : D.observations bank = some os) : ∀ o ∈ os, o.1=false :=
  all_signs D.occurrences (fun _ ha => occurrence_factor h ha) bank hs

private theorem xor_false (xs : List (Bool × Option ℕ)) (h : ∀ x ∈ xs, x.1 = false) :
    (xs.map Prod.fst).foldl Bool.xor false = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.foldl_cons,h a List.mem_cons_self]
    exact ih fun x hx => h x (.tail _ hx)

/-- The local signed sum contributes exactly one on each passing assignment;
this includes every selected zero-valued field coefficient. -/
theorem Directory.SignFree.weight_eq {D : Directory} (h : D.SignFree) (bank : ℕ → Bool) :
    D.weight bank = if ∃ os, D.observations bank = some os ∧ (∀ r ∈ D.records, r.Valid D.boxes bank) ∧
      countsValid bank D.reportedCounts os then 1 else 0 := by
  classical
  unfold Directory.weight
  cases hs : D.observations bank with
  | none => simp
  | some os => simp only [Option.some.injEq,exists_eq_left',xor_false os (h.signs bank hs),Bool.false_eq_true,ite_false]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueAmbientCartier.lean
section

/-!
# Cartier on the Laurent polynomial parameter space

The ambient coefficient extractor of §10.1 is additive and moves a Frobenius power out
of a product. Composing extractions adds their iteration counts. These identities apply
before restriction to the curve and retain the signed exponent of the parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox
open scoped Classical

variable {K σ : Type*} [Field K] (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The ambient `Λ_q` of (10.2) for `q = p^u`. -/
noncomputable def ambientCartier (f : Laurent σ K) : Laurent σ K :=
  extract (p ^ u) (expChar_pow_pos K p u) (iterateFrobeniusEquiv K p u).symm.toRingHom f

/-- The output coefficient is the inverse Frobenius of the coefficient at the shifted index. -/
theorem ambientCartier_coeff (f : Laurent σ K) (d : Exponent σ) :
    (ambientCartier p u f).coeff d =
    (iterateFrobeniusEquiv K p u).symm (f.coeff (sourceIndex (p ^ u) d)) := rfl

/-- Extraction respects addition, including cancellation of Laurent monomials. -/
theorem ambientCartier_add (f g : Laurent σ K) :
    ambientCartier p u (f + g) = ambientCartier p u f + ambientCartier p u g := by
  ext d
  simp only [ambientCartier_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

/-- Extracting from zero returns zero. -/
theorem ambientCartier_zero : ambientCartier p u (0 : Laurent σ K) = 0 := by
  ext d
  simp only [ambientCartier_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero]

/-- Two successive ambient extractions give the extraction at the product of their powers. -/
theorem ambientCartier_comp (v : ℕ) (f : Laurent σ K) :
    ambientCartier p u (ambientCartier p v f) = ambientCartier p (u + v) f := by
  ext d
  simp only [ambientCartier_coeff, iterateFrobeniusEquiv_symm_add_apply]
  congr 3
  funext i
  simp only [sourceIndex, pow_add, Nat.cast_mul]
  ring

private theorem sourceIndex_sub (q : ℕ) (d e : Exponent σ) :
    sourceIndex q (-e + d) = -(q • e) + sourceIndex q d := by
  funext i
  change (q : ℤ) * (-e i + d i) + q - 1 = -(q • e i) + ((q : ℤ) * d i + q - 1)
  rw [nsmul_eq_mul]
  ring

/-- A `q`-th power can be pulled through the ambient Cartier operator. -/
theorem ambientCartier_pow_mul (D f : Laurent σ K) :
    ambientCartier p u (D ^ p ^ u * f) = D * ambientCartier p u f := by
  let : ExpChar (Laurent σ K) p := expChar_of_injective_ringHom
    (f := AddMonoidAlgebra.singleZeroRingHom) (RingHom.injective _) p
  induction D using AddMonoidAlgebra.induction_linear with
  | zero => simp [zero_pow (expChar_pow_pos K p u).ne', ambientCartier_zero]
  | add D G hD hG => rw [add_pow_expChar_pow, add_mul, ambientCartier_add, hD, hG, add_mul]
  | single e b =>
    ext d
    rw [ambientCartier_coeff, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_single_mul_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, ambientCartier_coeff, sourceIndex_sub, map_mul]
    exact congrArg (· * _) ((iterateFrobeniusEquiv K p u).symm_apply_apply b)

/-- On a monomial with exponents between `0` and `q−1`, the extractor reads just the
top corner of the box. -/
theorem ambientCartier_reduced_single (r : Option σ → ℕ) (hr : ∀ i, r i < p ^ u) :
    ambientCartier p u (AddMonoidAlgebra.single (fun i => (r i : ℤ)) (1 : K)) =
      if r = (fun _ => p ^ u - 1) then 1 else 0 := by
  classical
  let q := p ^ u
  have hq := expChar_pow_pos K p u
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hit (d : Exponent σ) :
      (fun i => (r i : ℤ)) = sourceIndex q d ↔ r = (fun _ => q - 1) ∧ d = 0 := by
    constructor
    · intro h
      have hd (i : Option σ) : d i = 0 := by
        have h' := congrFun h i
        change (r i : ℤ) = (q : ℤ) * d i + q - 1 at h'
        have hupper : (r i : ℤ) < q := by exact_mod_cast hr i
        rcases lt_trichotomy (d i) 0 with hh | hh | hh
        · have := mul_le_mul_of_nonneg_left (show d i ≤ -1 by omega) hq'.le
          linarith [Int.natCast_nonneg (r i)]
        · exact hh
        · have := mul_le_mul_of_nonneg_left (show 1 ≤ d i by omega) hq'.le
          linarith
      refine ⟨?_, funext hd⟩
      funext i
      have h' := congrFun h i
      change (r i : ℤ) = (q : ℤ) * d i + q - 1 at h'
      rw [hd, mul_zero, zero_add] at h'
      omega
    · rintro ⟨rfl, rfl⟩
      funext i
      change ((q - 1 : ℕ) : ℤ) = (q : ℤ) * 0 + q - 1
      rw [Nat.cast_sub (by omega), Nat.cast_one, mul_zero, zero_add]
  ext d
  rw [ambientCartier_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  change (iterateFrobeniusEquiv K p u).symm (if _ = sourceIndex q d then 1 else 0) =
    (if r = (fun _ => q - 1) then (1 : Laurent σ K) else 0).coeff d
  rw [hit d]
  by_cases ht : r = (fun _ => q - 1)
  · by_cases hd : d = 0
    · simp [ht, hd]
    · simp [ht, hd, AddMonoidAlgebra.one_def]
  · simp [ht]

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueAmbientJet.lean
section

/-!
# Top coefficients of truncated parameter jets

A linear functional reading the top monomial in a box of truncated variables also
reads the same coefficient after translation of polynomials of degree less than
the truncation order in each coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped BigOperators
open ResidueBox

variable {ι σ K B A : Type*}

/-- Translation by constants preserves the coefficient of the top box monomial on reduced
representatives. The hypothesis describes the values of the coefficient functional on the
monomial basis. -/
theorem jet_top_translate [Fintype ι] [CommRing B] [CommRing A] [Algebra B A]
    (n : ℕ) (top : A →ₗ[B] B) (v : ι → B) (ε : ι → A)
    (hbasis : ∀ b : ι → ℕ, (∀ i, b i ≤ n) →
      top (∏ i, ε i ^ b i) = if b = (fun _ => n) then 1 else 0)
    (r : ι → ℕ) (hr : ∀ i, r i ≤ n) :
    top (∏ i, (algebraMap B A (v i) + ε i) ^ r i) = if r = (fun _ => n) then 1 else 0 := by
  classical
  let s := Fintype.piFinset fun i => Finset.range (r i + 1)
  let c (b : ι → ℕ) := ∏ i, (v i ^ (r i - b i)) * (r i).choose (b i)
  have expand : (∏ i, (algebraMap B A (v i) + ε i) ^ r i) =
      ∑ b ∈ s, algebraMap B A (c b) * ∏ i, ε i ^ b i := by
    simp only [add_comm (algebraMap B A _), add_pow, Finset.prod_univ_sum, s]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [c]
    rw [map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_mul, map_natCast, map_pow]
    ring
  rw [expand, map_sum]
  have term (b : ι → ℕ) (hb : b ∈ s) :
      top (algebraMap B A (c b) * ∏ i, ε i ^ b i) =
        c b * (if b = (fun _ => n) then 1 else 0) := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, hbasis]
    intro i
    have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hb i)
    exact Nat.le_trans (by omega) (hr i)
  by_cases h : r = (fun _ => n)
  · subst r
    rw [ite_eq_left rfl, Finset.sum_eq_single_of_mem (fun _ : ι => n)
      (Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (Nat.lt_succ_self _)))]
    · rw [term _ (Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (Nat.lt_succ_self _)))]
      simp [c]
    · intro b hb hn
      simp [term b hb, hn]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≠ (fun _ => n) := by
      intro he
      apply h
      funext i
      have hi := Finset.mem_range.mp (Fintype.mem_piFinset.mp hb i)
      rw [congrFun he i] at hi
      exact le_antisymm (hr i) (by omega)
    simp [term b hb, hbn]

/-- The chart algebra polynomial in the parameter variables and Laurent in the base parameter. -/
abbrev Mixed (σ K : Type*) [CommSemiring K] := AddMonoidAlgebra K ((σ → ℕ) × ℤ)

/-- The exponent embedding distinguishes the invertible parameter from the polynomial variables. -/
def mixedIndex : ((σ → ℕ) × ℤ) →+ Exponent σ where
  toFun e := fun i => i.elim e.2 (fun k => (e.1 k : ℤ))
  map_zero' := by funext i; cases i <;> simp
  map_add' x y := by funext i; cases i <;> simp

/-- Embedding of the mixed chart algebra in the full algebra of signed exponent vectors. -/
noncomputable def mixedToLaurent [CommSemiring K] : Mixed σ K →+* Laurent σ K :=
  AddMonoidAlgebra.mapDomainRingHom K mixedIndex

/-- Distinct mixed Laurent polynomials remain distinct in the full Laurent algebra. -/
theorem mixedToLaurent_injective [CommSemiring K] :
    Function.Injective (mixedToLaurent (K := K) (σ := σ)) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro x y h
  apply Prod.ext
  · funext i
    exact Int.ofNat_inj.mp (congrFun h (some i))
  · exact congrFun h none

/-- The embedding preserves individual chart monomials and coefficients. -/
theorem mixedToLaurent_single [CommSemiring K] (e : (σ → ℕ) × ℤ) (c : K) :
    mixedToLaurent (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single (mixedIndex e) c :=
  AddMonoidAlgebra.mapDomain_single

/-- The value of a monomial, with integer powers at the unit parameter. -/
def mixedMonomial [Fintype σ] [CommRing B] (v : σ → B) (t : Bˣ) :
    Multiplicative ((σ → ℕ) × ℤ) →* B where
  toFun e := (↑(t ^ e.toAdd.2) : B) * ∏ i, v i ^ e.toAdd.1 i
  map_one' := by simp
  map_mul' e d := by
    change (↑(t ^ (e.toAdd.2 + d.toAdd.2)) : B) * ∏ i, v i ^ (e.toAdd.1 i + d.toAdd.1 i) = _
    simp only [zpow_add, Units.val_mul, pow_add, Finset.prod_mul_distrib]
    ring

/-- Evaluation on the affine chart, permitting the polynomial variables to vanish. -/
noncomputable def mixedEval [Fintype σ] [CommRing K] [CommRing B]
    (φ : K →+* B) (v : σ → B) (t : Bˣ) : Mixed σ K →+* B :=
  AddMonoidAlgebra.liftNCRingHom φ (mixedMonomial v t) (fun _ _ => Commute.all _ _)

/-- Formula for evaluation on a single chart monomial. -/
theorem mixedEval_single [Fintype σ] [CommRing K] [CommRing B] (φ : K →+* B)
    (v : σ → B) (t : Bˣ) (e : (σ → ℕ) × ℤ) (c : K) :
    mixedEval φ v t (AddMonoidAlgebra.single e c) = φ c * ((↑(t ^ e.2) : B) * ∏ i, v i ^ e.1 i) :=
  AddMonoidAlgebra.liftNCRingHom_single ..

/-- Evaluation commutes with a homomorphism of the target rings, including on negative
powers of the base parameter. -/
theorem mixedEval_map [Fintype σ] [CommRing K] [CommRing B] [CommRing A]
    (φ : K →+* B) (ψ : B →+* A) (v : σ → B) (t : Bˣ) (f : Mixed σ K) :
    ψ (mixedEval φ v t f) =
      mixedEval (ψ.comp φ) (fun i => ψ (v i)) (Units.map ψ.toMonoidHom t) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single e c =>
    rw [mixedEval_single, mixedEval_single, map_mul, map_mul, map_prod]
    simp only [map_pow, RingHom.comp_apply]
    have ht := congrArg Units.val (map_zpow (Units.map ψ.toMonoidHom) t e.2)
    rw [← ht]
    rfl

private theorem mixedEval_jet_pow [Fintype σ] [Field K] [CommRing B] [CommRing A] [Algebra B A]
    (p u : ℕ) [ExpChar A p] (φ : K →+* B) (v : σ → B) (t : Bˣ) (τ : Aˣ)
    (ε : Option σ → A) (hτ : (τ : A) = algebraMap B A (t : B) + ε none)
    (hε : ∀ i, ε i ^ p ^ u = 0) (f : Mixed σ K) :
    (mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ f) ^ p ^ u =
      algebraMap B A ((mixedEval φ v t f) ^ p ^ u) := by
  let T := iterateFrobenius A p u
  rw [map_pow (algebraMap B A)]
  change T (mixedEval _ _ _ _) = T (algebraMap B A (mixedEval φ v t f))
  rw [mixedEval_map, mixedEval_map φ (algebraMap B A), mixedEval_map]
  congr 2
  · funext i
    change (algebraMap B A (v i) + ε (some i)) ^ p ^ u = (algebraMap B A (v i)) ^ p ^ u
    rw [add_pow_expChar_pow, hε, add_zero]
  · apply Units.ext
    change (τ : A) ^ p ^ u = (algebraMap B A (t : B)) ^ p ^ u
    rw [hτ, add_pow_expChar_pow, hε, add_zero]

/-- The ambient top coefficient after jet evaluation is the Frobenius power of the
point evaluation of `Λ_q f`. The ordinary chart coordinates may vanish, and the base
parameter may have negative exponents. The nilpotents and the functional can belong
to any truncated algebra satisfying the monomial basis identities. -/
theorem ambient_top_jet [Fintype σ] [Field K] [CommRing B] [CommRing A] [Algebra B A]
    (p u : ℕ) [ExpChar K p] [PerfectRing K p] [ExpChar B p] [ExpChar A p]
    (φ : K →+* B) (v : σ → B) (t : Bˣ) (τ : Aˣ) (ε : Option σ → A)
    (hτ : (τ : A) = algebraMap B A (t : B) + ε none) (hε : ∀ i, ε i ^ p ^ u = 0)
    (top : A →ₗ[B] B) (hbasis : ∀ b : Option σ → ℕ, (∀ i, b i ≤ p ^ u - 1) →
      top (∏ i, ε i ^ b i) = if b = (fun _ => p ^ u - 1) then 1 else 0) (f : Mixed σ K) :
    ∃ g : Mixed σ K, mixedToLaurent g = ambientCartier p u (mixedToLaurent f) ∧
      top (mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ f) =
        (mixedEval φ v t g) ^ p ^ u := by
  classical
  let q := p ^ u
  have hq : 0 < q := expChar_pow_pos K p u
  let jet := mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ
  let point := mixedEval φ v t
  change ∃ g : Mixed σ K, _ ∧ top (jet f) = (point g) ^ q
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp [ambientCartier_zero], by simp [zero_pow hq.ne']⟩
  | add f h hf hh =>
    obtain ⟨g, hg, ht⟩ := hf
    obtain ⟨k, hk, hu⟩ := hh
    exact ⟨g + k, by rw [map_add, map_add, ambientCartier_add, hg, hk],
      by rw [map_add, map_add, ht, hu, map_add, add_pow_expChar_pow (p := p)]⟩
  | single e c =>
    let d : (σ → ℕ) × ℤ := (fun i => e.1 i / q, e.2 / q)
    let r : Option σ → ℕ := fun i => i.elim (e.2 % q).toNat (fun k => e.1 k % q)
    let m : (σ → ℕ) × ℤ := (fun i => r (some i), r none)
    let D : Mixed σ K := AddMonoidAlgebra.single d ((iterateFrobeniusEquiv K p u).symm c)
    let M : Mixed σ K := AddMonoidAlgebra.single m 1
    have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
    have hrt : (r none : ℤ) = e.2 % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
    have hr (i : Option σ) : r i < q := by
      cases i with
      | none =>
        exact_mod_cast hrt.trans_lt (Int.emod_lt_of_pos _ hq')
      | some k => exact Nat.mod_lt _ hq
    have hfact : D ^ q * M = AddMonoidAlgebra.single e c := by
      rw [show D = AddMonoidAlgebra.single d _ by rfl, AddMonoidAlgebra.single_pow,
        show M = AddMonoidAlgebra.single m _ by rfl, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      · apply Prod.ext
        · funext i
          change q • (e.1 i / q) + e.1 i % q = e.1 i
          rw [nsmul_eq_mul, add_comm]
          exact Nat.mod_add_div (e.1 i) q
        · change q • (e.2 / (q : ℤ)) + (r none : ℤ) = e.2
          rw [nsmul_eq_mul, hrt, Int.mul_ediv_add_emod]
      · exact (iterateFrobeniusEquiv K p u).apply_symm_apply _
    have hindex : mixedIndex m = fun i => (r i : ℤ) := by funext i; cases i <;> rfl
    have hM : ambientCartier p u (mixedToLaurent M) =
        if r = (fun _ => q - 1) then 1 else 0 := by
      change ambientCartier p u (mixedToLaurent (AddMonoidAlgebra.single m 1)) = _
      rw [mixedToLaurent_single, hindex]
      rw [ambientCartier_reduced_single p u r hr]
      dsimp only [q]
      split_ifs <;> rfl
    have htop : top (jet M) = if r = (fun _ => q - 1) then 1 else 0 := by
      have heval : jet M =
          ∏ i : Option σ, (algebraMap B A (i.elim (t : B) v) + ε i) ^ r i := by
        rw [Fintype.prod_option, show jet M = _ from mixedEval_single _ _ _ m (1 : K)]
        simp only [map_one, one_mul]
        change (↑(τ ^ (r none : ℤ)) : A) * _ = (algebraMap B A (t : B) + ε none) ^ r none * _
        rw [zpow_natCast, Units.val_pow_eq_pow_val, hτ]
        rfl
      rw [heval, jet_top_translate _ top _ ε hbasis r (fun i => Nat.le_sub_one_of_lt (hr i))]
    rw [← hfact, map_mul, map_pow, ambientCartier_pow_mul, hM, map_mul, map_pow,
      mixedEval_jet_pow p u φ v t τ ε hτ hε D, ← Algebra.smul_def, map_smul, htop, smul_eq_mul]
    by_cases h : r = (fun _ => q - 1)
    · exact ⟨D, by simp [h], by simp [h, point, q]⟩
    · exact ⟨0, by simp [h], by simp [h, zero_pow hq.ne']⟩

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResiduePinsEval.lean
section

/-!
# Branch evaluation of the finite test space

The coordinate functions may vanish on the branch. Only the parameter has an inverse.
Restriction from the full Laurent exponent array to the mixed chart therefore discards
terms with a negative polynomial-coordinate exponent. Every Laurent array used in the
pins lies in the chart, where evaluation is multiplicative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox
open scoped BigOperators Classical

variable {σ E A : Type*} [CommSemiring E]

/-- The Laurent coefficient array is polynomial in all the non-parameter coordinates. -/
def chartSupported (f : Laurent σ E) : Prop := ∀ d ∈ f.coeff.support, ∀ i, 0 ≤ d (some i)

private theorem mixedIndex_injective : Function.Injective (mixedIndex (σ := σ)) := by
  intro e d h
  apply Prod.ext
  · funext i
    exact Int.ofNat_inj.mp (congrFun h (some i))
  · exact congrFun h none

/-- Retain exactly the coefficients indexed by the mixed chart monomials. -/
noncomputable def restrictChart : Laurent σ E →+ Mixed σ E :=
  AddMonoidAlgebra.comapDomainAddMonoidHom mixedIndex mixedIndex_injective

/-- Restriction is a left inverse to the embedding of the mixed chart. -/
theorem restrictChart_embed (f : Mixed σ E) : restrictChart (mixedToLaurent f) = f := by
  apply AddMonoidAlgebra.coeff_injective
  exact Finsupp.comapDomain_mapDomain mixedIndex mixedIndex_injective f.coeff

/-- Reembedding a chart-supported coefficient array recovers all of it. -/
theorem embed_restrictChart (f : Laurent σ E) (hf : chartSupported f) :
    mixedToLaurent (restrictChart f) = f := by
  apply AddMonoidAlgebra.mapDomain_comapDomain (hf := mixedIndex_injective)
  intro d hd
  refine ⟨(fun i => (d (some i)).toNat, d none), ?_⟩
  funext i
  cases i with
  | none => rfl
  | some i => exact Int.toNat_of_nonneg (hf d hd i)

/-- A single monomial with nonnegative polynomial coordinates belongs to the chart. -/
theorem chartSupported_single (d : Exponent σ) (a : E) (hd : ∀ i, 0 ≤ d (some i)) :
    chartSupported (AddMonoidAlgebra.single d a) := by
  intro e he
  have : e = d := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
  rwa [this]

/-- The embedded chart has no negative exponents in its polynomial coordinates. -/
theorem chartSupported_embed (f : Mixed σ E) : chartSupported (mixedToLaurent f) := by
  intro d hd
  change d ∈ (f.coeff.mapDomain mixedIndex).support at hd
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hd)
  exact fun i => Int.natCast_nonneg (e.1 i)

variable [Fintype σ]

/-- The additive extension of mixed-chart evaluation to signed exponent arrays. -/
noncomputable def evaluate {F : Type*} [CommRing F] [CommRing A]
    (φ : F →+* A) (x : σ → A) (t : Aˣ) : Laurent σ F →+ A :=
  (mixedEval φ x t).toAddMonoidHom.comp restrictChart

/-- Evaluation of an embedded chart polynomial is its ordinary mixed evaluation. -/
theorem evaluate_embed {F : Type*} [CommRing F] [CommRing A] (φ : F →+* A)
    (x : σ → A) (t : Aˣ) (f : Mixed σ F) :
    evaluate φ x t (mixedToLaurent f) = mixedEval φ x t f := by
  change mixedEval φ x t (restrictChart (mixedToLaurent f)) = _
  rw [restrictChart_embed]

/-- The monomial value of the basis test, allowing a negative time exponent. -/
theorem evaluate_test {k F β : Type*} [Field k] [Field F] [Algebra k F] [CommRing A]
    (φ : F →+* A) (x : σ → A) (t : Aˣ) (B : Module.Basis β k F)
    {H : ℕ} (i : Index β σ H) :
    evaluate φ x t (test B i) = φ (B i.1) *
      ((↑(t ^ i.2.val none) : A) * ∏ s, x s ^ (i.2.val (some s)).toNat) := by
  let d : (σ → ℕ) × ℤ := (fun s => (i.2.val (some s)).toNat, i.2.val none)
  have hd : mixedIndex d = i.2.val := by
    funext j
    cases j with
    | none => rfl
    | some s => exact Int.toNat_of_nonneg (i.2.property.2 s).1
  change evaluate φ x t (AddMonoidAlgebra.single i.2.val (B i.1)) = _
  rw [← hd, ← mixedToLaurent_single, evaluate_embed, mixedEval_single]
  rfl

/-- The extended evaluation is multiplicative on the actual chart. -/
theorem evaluate_mul {F : Type*} [CommRing F] [CommRing A] (φ : F →+* A)
    (x : σ → A) (t : Aˣ) (f g : Laurent σ F) (hf : chartSupported f) (hg : chartSupported g) :
    evaluate φ x t (f * g) = evaluate φ x t f * evaluate φ x t g := by
  conv_lhs => rw [← embed_restrictChart f hf, ← embed_restrictChart g hg, ← map_mul]
  rw [evaluate_embed, map_mul]
  rfl

omit [Fintype σ] in
/-- The output of the box test extraction has nonnegative polynomial coordinates. -/
theorem chartSupported_extracted_test {ι F : Type*} [Fintype ι] [CommSemiring F]
    (L q : ℕ) (hq : 2 ≤ q) (g : ι → MvPolynomial (Option σ) F) (root : F →+* F)
    (b : F) (e : Exponent σ) (he : InBox (radius L (∑ i, (g i).totalDegree)) e) :
    chartSupported (extract q (by omega) root (AddMonoidAlgebra.single e b * equationProduct q g)) := by
  intro d hd i
  have hrow : d ∈ (rowPolynomial q (by omega) g root 1 b e 0).coeff.support := by
    change d ∈ ((1 : Laurent σ F) * extract q (by omega) root
      (AddMonoidAlgebra.single e b * equationProduct q g)).coeff.support
    simpa only [one_mul] using hd
  exact ((row_supported hq g root 1 b e 0 he rfl (fun _ => ⟨le_rfl, Int.natCast_nonneg _⟩)
    hrow).2 i).1

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDeckMeanMath.lean
section

/-! # Integer numerators for the pack means

A fixed finite rational candidate distribution admits integer weights with
one positive denominator. Uniform deck posttranslation makes its mean
independent of the destination tile. Consequently the running mean
numerator needs only one weighted sum of the candidate bin totals per pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

variable {J B G : Type*} [Fintype J]

/-- Common natural numerators for a finite rational probability distribution,
including candidates of probability zero. Their sum is the denominator. -/
theorem common_probability_denominator (prob : J → ℚ) (hn : ∀ c, 0 ≤ prob c)
    (hs : ∑ c, prob c = 1) :
    ∃ (P : ℕ) (pnum : J → ℕ), 0 < P ∧ ∑ c, pnum c = P ∧
      (∀ c, prob c = (pnum c : ℚ)/P) ∧ ∀ c, pnum c ≤ P := by
  let P := ∏ c, (prob c).den
  let pnum (c : J) := (prob c).num.natAbs * (P / (prob c).den)
  have hp : 0 < P := Finset.prod_pos (fun c _ => (prob c).den_pos)
  have hcast (c : J) : (pnum c : ℚ) = P * prob c := by
    have hdiv : (prob c).den ∣ P :=
      Finset.dvd_prod_of_mem (fun j : J => (prob j).den) (Finset.mem_univ c)
    have habs : ((prob c).num.natAbs : ℚ) = ((prob c).num : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℚ))
        (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hn c)))
    dsimp only [pnum]
    rw [Nat.cast_mul,Nat.cast_div_charZero hdiv,habs]
    calc
      _ = (P : ℚ) * (((prob c).num : ℚ) / (prob c).den) := by ring
      _ = _ := by rw [Rat.num_div_den]
  have hsum : ∑ c, pnum c = P := by
    have he : (∑ c, (pnum c : ℚ)) = P := by simp_rw [hcast]; rw [← Finset.mul_sum,hs,mul_one]
    exact_mod_cast he
  refine ⟨P,pnum,hp,hsum,?_,?_⟩
  · intro c
    apply (eq_div_iff (Nat.cast_ne_zero.mpr hp.ne')).mpr
    rw [hcast,mul_comm]
  · intro c
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (pnum j)) (Finset.mem_univ c)).trans_eq hsum

variable [Fintype G]

/-- The integer weighted bin total over all candidate motions and deck tiles. -/
def weighted (pnum : J → ℕ) (counts : J → B → G → ℕ) (b : B) : ℕ :=
  ∑ c, pnum c * ∑ g, counts c b g

/-- The weighted total is bounded by the common bin bound times the mass of
the integer candidate weights. -/
theorem weighted_le (pnum : J → ℕ) (counts : J → B → G → ℕ) (b : B) {R : ℕ}
    (h : ∀ c, ∑ g, counts c b g ≤ R) : weighted pnum counts b ≤ (∑ c, pnum c) * R := by
  simpa only [weighted,Finset.sum_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun c _ => Nat.mul_le_mul_left (pnum c) (h c))

variable [Group G]

/-- Expectation at tile `x` of an independently uniform deck translation of
the candidate chosen with rational probability `prob`. -/
def mean (prob : J → ℚ) (counts : J → B → G → ℕ) (b : B) (x : G) : ℚ :=
  ∑ c, prob c * ((∑ h, (counts c b (h*x) : ℚ)) / Fintype.card G)

/-- Deck averaging removes the dependence on the destination tile. -/
theorem mean_eq (prob : J → ℚ) (counts : J → B → G → ℕ) (b : B) (x : G) :
    mean prob counts b x = ∑ c, prob c * ((∑ g, (counts c b g : ℚ)) / Fintype.card G) := by
  apply Finset.sum_congr rfl
  intro c _
  have he : (∑ h, (counts c b (h*x) : ℚ)) = ∑ g, (counts c b g : ℚ) :=
    Equiv.sum_comp (Equiv.mulRight x) (fun g => (counts c b g : ℚ))
  rw [he]

/-- Multiplication by the candidate denominator times the deck order clears
the exact mean to its weighted natural numerator. -/
theorem scaled_mean {P : ℕ} (hp : 0 < P) {prob : J → ℚ} {pnum : J → ℕ}
    (hprob : ∀ c, prob c = (pnum c : ℚ)/P) (counts : J → B → G → ℕ) (b : B) (x : G) :
    ((P * Fintype.card G : ℕ) : ℚ) * mean prob counts b x = (weighted pnum counts b : ℚ) := by
  have hP : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hG : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [mean_eq,weighted,Nat.cast_mul,Nat.cast_sum,Finset.mul_sum,hprob]
  apply Finset.sum_congr rfl
  intro c _
  field_simp
  exact Finset.mul_sum ..

/-- Updating the prior numerator by one weighted table computes exactly the
scaled sum of the previous mean and the new pack mean. -/
theorem scaled_update {P : ℕ} (hp : 0 < P) {prob : J → ℚ} {pnum : J → ℕ}
    (hprob : ∀ c, prob c = (pnum c : ℚ)/P) (counts : J → B → G → ℕ)
    (old : B → ℕ) (base : B → ℚ)
    (hbase : ∀ b, ((P * Fintype.card G : ℕ) : ℚ) * base b = old b) (b : B) (x : G) :
    ((P * Fintype.card G : ℕ) : ℚ) * (base b + mean prob counts b x) =
      ((old b + weighted pnum counts b : ℕ) : ℚ) := by
  rw [mul_add,hbase,scaled_mean hp hprob,Nat.cast_add]

/-- Summing the weighted numerators of any prefix of packs gives the exact
scaled accumulated mean, even for different candidate weights sharing a denominator. -/
theorem scaled_prefix {A : Type*} (s : Finset A) {P : ℕ} (hp : 0 < P)
    {prob : A → J → ℚ} {pnum : A → J → ℕ}
    (hprob : ∀ a c, prob a c = (pnum a c : ℚ)/P) (counts : A → J → B → G → ℕ) (b : B) (x : G) :
    ((P * Fintype.card G : ℕ) : ℚ) * (∑ a ∈ s, mean (prob a) (counts a) b x) =
      ((∑ a ∈ s, weighted (pnum a) (counts a) b : ℕ) : ℚ) := by
  rw [Finset.mul_sum,Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ => scaled_mean hp (hprob a) (counts a) b x

end PackedDeckMean

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalPaddingRank.lean
section

/-! # Consecutive public cable intervals within each ordered label pair

Cables are numbered in their public order. A cable starts after the sum of
all earlier widths in its bin. The occupied positions are exactly the initial
interval of length equal to the bin's total width, including zero-width bins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {P : Type*} [DecidableEq P] {m : ℕ}

/-- Width contributed by a cable to a specified bin. -/
def binWidth (pair : Fin m → P) (width : Fin m → ℕ) (u : P) (e : Fin m) : ℕ :=
  if pair e = u then width e else 0

/-- Total live bit width in one ordered-label bin. -/
def load (pair : Fin m → P) (width : Fin m → ℕ) (u : P) : ℕ :=
  ∑ e, binWidth pair width u e

/-- Start of a cable's interval, summed in the original cable order. -/
def intervalStart (pair : Fin m → P) (width : Fin m → ℕ) (e : Fin m) : ℕ :=
  ∑ i : Fin e.val, binWidth pair width (pair e) (Fin.castLE e.isLt.le i)

private theorem has_bin (pair : Fin m → P) (width : Fin m → ℕ) (u : P) (e : Fin m)
    (j : Fin (binWidth pair width u e)) : pair e = u := by
  by_contra h
  have hj := j.isLt
  simp [binWidth,h] at hj

private def binEquiv (pair : Fin m → P) (width : Fin m → ℕ) :
    ((e : Fin m) × Fin (width e)) ≃ ((u : P) × (e : Fin m) × Fin (binWidth pair width u e)) where
  toFun x := ⟨pair x.1, x.1, ⟨x.2.val, by simp [binWidth]⟩⟩
  invFun x := ⟨x.2.1, ⟨x.2.2.val, by
    have he := has_bin pair width x.1 x.2.1 x.2.2
    simpa [binWidth, he] using x.2.2.isLt⟩⟩
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨u,e,j⟩
    obtain rfl := has_bin pair width u e j
    rfl

/-- Assign a live bit its bin and within-bin ordinal, bijectively. -/
def liveOrdinal (pair : Fin m → P) (width : Fin m → ℕ) :
    ((e : Fin m) × Fin (width e)) ≃ ((u : P) × Fin (load pair width u)) :=
  (binEquiv pair width).trans (Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv)

/-- Embed the occupied prefix of each bin into its padded physical interval. -/
def slotEmbedding (pair : Fin m → P) (width : Fin m → ℕ) (blocks bc : ℕ)
    (hload : ∀ u, load pair width u ≤ blocks*bc) :
    ((e : Fin m) × Fin (width e)) ↪ P × Fin (blocks*bc) where
  toFun x := let y := liveOrdinal pair width x
             (y.1, Fin.castLE (hload y.1) y.2)
  inj' := by
    intro x y eqn
    apply (liveOrdinal pair width).injective
    rcases hx : liveOrdinal pair width x with ⟨a,i⟩
    rcases hy : liveOrdinal pair width y with ⟨b,j⟩
    dsimp only at eqn
    rw [hx,hy] at eqn
    obtain rfl : a = b := congrArg Prod.fst eqn
    have hij : i = j := Fin.ext (congrArg (fun q => q.2.val) eqn)
    subst j
    rfl

/-- The cable interval begins at the public width prefix; its bits are consecutive. -/
theorem slotEmbedding_address (pair : Fin m → P) (width : Fin m → ℕ) (blocks bc : ℕ)
    (hload : ∀ u, load pair width u ≤ blocks*bc) (e : Fin m) (j : Fin (width e)) :
    let z := slotEmbedding pair width blocks bc hload ⟨e,j⟩
    z.1 = pair e ∧ z.2.val = intervalStart pair width e + j.val := by
  refine ⟨rfl, ?_⟩
  apply finSigmaFinEquiv_apply (n := binWidth pair width (pair e))

/-- Occupancy in every bin is exactly the initial segment of its padded slots. -/
theorem mem_range_slotEmbedding_iff (pair : Fin m → P) (width : Fin m → ℕ) (blocks bc : ℕ)
    (hload : ∀ u, load pair width u ≤ blocks*bc) (u : P) (j : Fin (blocks*bc)) :
    (u,j) ∈ Set.range (slotEmbedding pair width blocks bc hload) ↔ j.val < load pair width u := by
  constructor
  · rintro ⟨x, eqn⟩
    have hf : (liveOrdinal pair width x).1 = u := congrArg Prod.fst eqn
    have hj : (liveOrdinal pair width x).2.val = j.val := congrArg (fun y => y.2.val) eqn
    rw [← hj, ← hf]
    exact (liveOrdinal pair width x).2.isLt
  · intro h
    let y : (v : P) × Fin (load pair width v) := ⟨u, ⟨j.val,h⟩⟩
    refine ⟨(liveOrdinal pair width).symm y, ?_⟩
    apply Prod.ext
    · change (liveOrdinal pair width ((liveOrdinal pair width).symm y)).1 = u
      rw [Equiv.apply_symm_apply]
    · apply Fin.ext
      change (liveOrdinal pair width ((liveOrdinal pair width).symm y)).2.val = j.val
      rw [Equiv.apply_symm_apply]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalPaddingZeros.lean
section

/-! # Zero pins on padded packet slots

The live wire positions form an arbitrary embedded subset of the padded slots.
Restriction and extension by zero identify assignments on the live wires with
exactly the assignments satisfying the pins. For two independently summed ends,
the equality factors and the pins leave one common assignment per live word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open scoped BigOperators Classical

variable {A B R : Type*}

/-- Insert the live bits at their selected slots and put zero in every unused slot. -/
noncomputable def zeroExtend (e : A ↪ B) (w : A → Bool) : B → Bool :=
  Function.extend e w (fun _ => false)

/-- The extended assignment agrees with the original bit in each live slot. -/
@[simp] theorem zeroExtend_image (e : A ↪ B) (w : A → Bool) (a : A) :
    zeroExtend e w (e a) = w a := e.injective.extend_apply w _ a

/-- An unused position receives the pinned bit zero. -/
theorem zeroExtend_unused (e : A ↪ B) (w : A → Bool) {b : B} (h : b ∉ Set.range e) :
    zeroExtend e w b = false := Function.extend_apply' w _ b h

/-- Restricting the zero extension to live positions gives back the entire assignment. -/
@[simp] theorem zeroExtend_restrict (e : A ↪ B) (w : A → Bool) : zeroExtend e w ∘ e = w :=
  funext (zeroExtend_image e w)

/-- A padded assignment that satisfies all unused pins is reconstructed by restriction. -/
theorem zeroExtend_of_pinned (e : A ↪ B) (w : B → Bool)
    (h : ∀ b ∉ Set.range e, w b = false) : zeroExtend e (w ∘ e) = w := by
  funext b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    exact zeroExtend_image e _ a
  · exact (zeroExtend_unused e _ hb).trans (h b hb).symm

/-- Boolean words on live wires are in bijection with all pinned padded words. -/
noncomputable def zeroPinnedEquiv (e : A ↪ B) :
    (A → Bool) ≃ {w : B → Bool // ∀ b ∉ Set.range e, w b = false} where
  toFun w := ⟨zeroExtend e w, fun _ h => zeroExtend_unused e w h⟩
  invFun w := w.val ∘ e
  left_inv := zeroExtend_restrict e
  right_inv w := Subtype.ext (zeroExtend_of_pinned e w.val w.property)

/-- Summing over the padded words with all unused bits pinned to zero retains
exactly one copy of each original word's weight. -/
theorem sum_pinned [Fintype A] [Fintype B] [AddCommMonoid R]
    (e : A ↪ B) (weight : (A → Bool) → R) :
    (∑ a : B → Bool, if (∀ s ∉ Set.range e, a s = false) then weight (a ∘ e) else 0) =
      ∑ y : A → Bool, weight y := by
  symm
  apply Fintype.sum_of_injective (zeroExtend e)
  · intro u v h
    simpa only [zeroExtend_restrict] using congrArg (fun w : B → Bool => w ∘ e) h
  · intro w hw
    apply ite_eq_right
    intro hp
    exact hw ⟨w ∘ e, zeroExtend_of_pinned e w hp⟩
  · intro y
    rw [ite_eq_left (fun _ h => zeroExtend_unused e y h), zeroExtend_restrict]

private theorem product_of_tests [Fintype B] [CommSemiring R] (P : B → Prop) [DecidablePred P] :
    (∏ b : B, if P b then (1 : R) else 0) = if ∀ b, P b then 1 else 0 := by
  by_cases h : ∀ b, P b
  · simp [h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨b, hb⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)

private theorem pins_iff (e : A ↪ B) (w : B → Bool) :
    (∀ s, s ∈ Set.range e ∨ w s = false) ↔ ∀ s ∉ Set.range e, w s = false := by
  constructor
  · intro h s hs
    exact (h s).resolve_left hs
  · intro h s
    by_cases hs : s ∈ Set.range e
    · exact Or.inl hs
    · exact Or.inr (h s hs)

/-- Independent source and destination words with an equality wire in each
slot and zero pins at both unused ends give the original single-wire sum.
The weight can depend arbitrarily on both full padded assignments. -/
theorem sum_padded_ends [Fintype A] [Fintype B] [CommSemiring R]
    (e : A ↪ B) (weight : (B → Bool) → (B → Bool) → R) :
    (∑ x : B → Bool, ∑ y : B → Bool,
      weight x y * (∏ s : B, if x s = y s then 1 else 0) *
      (∏ s : B, if s ∈ Set.range e ∨ x s = false then 1 else 0) *
      (∏ s : B, if s ∈ Set.range e ∨ y s = false then 1 else 0)) =
      ∑ w : A → Bool, weight (zeroExtend e w) (zeroExtend e w) := by
  rw [← sum_pinned e (fun w => weight (zeroExtend e w) (zeroExtend e w))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single x]
  · rw [product_of_tests (R := R) (fun s => x s = x s), ite_eq_left (fun _ => rfl), mul_one,
      product_of_tests (R := R) (fun s => s ∈ Set.range e ∨ x s = false)]
    by_cases hx : ∀ s ∉ Set.range e, x s = false
    · rw [ite_eq_left ((pins_iff e x).mpr hx), ite_eq_left hx, mul_one, mul_one, zeroExtend_of_pinned e x hx]
    · rw [ite_eq_right (mt (pins_iff e x).mp hx), ite_eq_right hx, mul_zero]
  · intro y _ hy
    have he : ¬∀ s, x s = y s := fun h => hy (funext h).symm
    rw [product_of_tests (R := R) (fun s => x s = y s), ite_eq_right he, mul_zero, zero_mul, zero_mul]
  · simp

end Cube.Physical

end BorderVNP
end Computability
end OAI

end
