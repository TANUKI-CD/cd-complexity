-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.VPVNP.ProjectionDegree
import OAI.Computability.VPVNP.SlotGraph
import OAI.Computability.VPVNP.LinearNormalizationDimension
import OAI.Computability.VPVNP.PerronSimplex
import OAI.Computability.BorderVNP.ParseBatchScalarExtension

-- OAI/Computability/BorderVNP/CrossingSplitSpecialization.lean
section

/-!
# The one-hot specialization of the signed universal polynomial

Section 4.3 fixes the program, data, and padding bits. Each of the remaining
bits belongs to a row and represents one possible value of that row's index.
Specializing the zero-bit variables to one and the one-bit variables to their
index variables recovers the full set-multilinear form of the signed table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial VPVNP
open scoped Classical

variable {n : ℕ} {P I J : Type*}

/-- Physical input with the prescribed fixed bits and exactly the chosen bit in each row. -/
noncomputable def oneHotWord (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool)
    (a : I → J) (v : Fin n) : Bool :=
  (layout v).elim pins (fun ij => decide (a ij.1 = ij.2))

/-- One literal projection of the paired bit variables. All fixed bits use the indicator
of their prescribed value. The free alternatives use `1` and `X (i,j)`. -/
def oneHotProjection {R : Type*} [Zero R] [One R]
    (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) :
    Projection R (Fin n × Bool) (I × J) := fun (v, b) =>
  (layout v).elim (fun u => .inr (if b = pins u then 1 else 0))
    (fun ij => if b then .inl ij else .inr 1)

private theorem oneHotWord_injective (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) :
    Function.Injective (oneHotWord layout pins) := by
  intro a b hab
  funext i
  simpa [oneHotWord] using congrFun hab (layout.symm (.inr (i, b i)))

private theorem exists_oneHotWord (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool)
    (x : Fin n → Bool) (fixed : ∀ u, x (layout.symm (.inl u)) = pins u)
    (rows : ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true) :
    ∃ a : I → J, oneHotWord layout pins a = x := by
  choose a htrue huniq using rows
  refine ⟨a, funext fun v => ?_⟩
  obtain ⟨w, rfl⟩ := layout.symm.surjective v
  rcases w with u | ⟨i,j⟩
  · simpa [oneHotWord] using (fixed u).symm
  · apply Bool.eq_iff_iff.mpr
    simp only [oneHotWord, Equiv.apply_symm_apply, Sum.elim_inr, decide_eq_true_eq]
    exact ⟨fun h => h ▸ htrue i, fun h => (huniq i j h).symm⟩

/-- The formal set-multilinear polynomial of a tensor with one index per row. -/
noncomputable def sidePolynomial {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) : MvPolynomial (I × J) R :=
  ∑ a : I → J, C (A a) * ∏ i, X (i, a i)

private theorem sidePolynomial_monomials {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) : sidePolynomial A =
      ∑ a, monomial (partyExponent Finset.univ a) (A a) := by
  simp only [sidePolynomial, partyExponent, monomial_sum_index, X]

/-- Every monomial in the support has one factor per group. -/
theorem sidePolynomial_isHomogeneous {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) : (sidePolynomial A).IsHomogeneous (Fintype.card I) := by
  rw [sidePolynomial_monomials]
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_monomial _ (by simp)

/-- Reading the coefficient of the monomial selected by all parties recovers the tensor entry. -/
theorem coeff_sidePolynomial {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) (a : I → J) :
    (sidePolynomial A).coeff (partyExponent Finset.univ a) = A a := by
  classical
  have evalExponent (b : I → J) (i : I) (j : J) :
      partyExponent Finset.univ b (i,j) = if b i = j then 1 else 0 := by
    rw [partyExponent, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp [Finsupp.single_apply]
    · intro i' _ hi
      simp [hi]
    · simp
  have inj : Function.Injective (partyExponent (Finset.univ : Finset I) (J := J)) := by
    intro b c h
    funext i
    simpa [evalExponent] using DFunLike.congr_fun h (i, c i)
  simp [sidePolynomial_monomials, coeff_monomial, inj.eq_iff]

/-- The signed path program's one-hot tests and signed output imply the exact
specialization of equation (2.1) claimed in §4.3, over every coefficient ring. -/
theorem oneHotProjection_Pstar (R : Type*) [CommRing R] [Fintype P] [Fintype I] [Fintype J]
    (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) (A : (I → J) → ℤ)
    (correct : ∀ a, signedCount (oneHotWord layout pins a) = A a)
    (reject : ∀ x : Fin n → Bool, (∀ u, x (layout.symm (.inl u)) = pins u) →
      (¬ ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true) → signedCount x = 0) :
    (oneHotProjection (R := R) layout pins).hom (map (Int.castRingHom R) (Pstar n)) =
      sidePolynomial (fun a => (A a : R)) := by
  classical
  let factor (x : Fin n → Bool) (v : Fin n) : MvPolynomial (I × J) R :=
    (oneHotProjection (R := R) layout pins (v, x v)).elim X C
  have product (a : I → J) :
      (∏ v, factor (oneHotWord layout pins a) v) = ∏ i, X (i, a i) := by
    rw [← layout.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp [factor, oneHotProjection, oneHotWord, apply_ite]
  rw [map_Pstar]
  simp only [Projection.hom, pairedPolynomial, map_sum, map_mul, eval₂Hom_C, map_prod,
    eval₂Hom_X']
  change (∑ x, C (signedCount x : R) * ∏ v, factor x v) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (oneHotWord layout pins))),
    Finset.sum_image (oneHotWord_injective layout pins).injOn, sidePolynomial]
  · exact Finset.sum_congr rfl fun a _ => by rw [correct, product]
  · intro x _ hx
    by_cases fixed : ∀ u, x (layout.symm (.inl u)) = pins u
    · have bad : ¬ ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true := by
        intro good
        obtain ⟨a, ha⟩ := exists_oneHotWord layout pins x fixed good
        exact hx (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
      simp [reject x fixed bad]
    · obtain ⟨u, hu⟩ := not_forall.mp fixed
      rw [Finset.prod_eq_zero (Finset.mem_univ (layout.symm (.inl u))) (by
        simp [factor, oneHotProjection, hu]), mul_zero]

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingSplitQuery.lean
section

/-!
# Signed universal projections of weighted Boolean query programs

The CNF interpreter leaves the work tape untouched, hence all its accepting
paths have sign plus one. Its literal table fits the shorter signed clock
at every length large enough to hold the prefix and the assignment bits.
Negative path weights can be supplied by projecting a transcript bit to `-1`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP MvPolynomial
open VPVNP.UniversalMachine
open VPVNP.TableCompiler

private theorem quietBranch {Q : Type*} [Fintype Q] (start : Q) (f : Q → Symbol → Step Q)
    (c : Config (Fintype.card Q)) (h : 2 ≤ c.state.val) :
    ∃ a, branches (compile start f) c = .one a ∧ a.secondSymbol = c.secondTape.head ∧
      a.secondMove = 0 := by
  let j := (c.state.val - 2) * 9 + c.firstTape.head.val * 3 + c.secondTape.head.val
  have hj : j < Fintype.card Q * 9 := by
    have := c.state.isLt
    have := c.firstTape.head.isLt
    have := c.secondTape.head.isLt
    dsimp [j]; omega
  have hj3 : j % 3 = c.secondTape.head.val := by
    have := c.secondTape.head.isLt
    dsimp [j]; omega
  unfold branches compile
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hj)]
  simp only [List.getElem_ofFn, Option.getD_some]
  refine ⟨_, rfl, ?_⟩
  generalize f _ _ = action
  cases action <;> exact ⟨Fin.ext hj3, rfl⟩

/-- A read-only compiled query control has the same signed and unsigned path counts
whenever its work head is clear of the negative-output marker. -/
theorem signedPaths_compile {Q : Type*} [Fintype Q] (start : Q) (f : Q → Symbol → Step Q)
    (fuel : ℕ) (c : Config (Fintype.card Q)) (hw : c.secondTape.head ≠ 2) :
    signedPaths (compile start f) fuel c = (paths (compile start f) fuel c : ℤ) := by
  induction fuel generalizing c with
  | zero =>
    by_cases ha : c.state.val = 1 <;> simp [signedPaths, haltOutput, paths, ha, hw]
  | succ fuel ih =>
    by_cases ha : c.state.val = 1
    · simp [signedPaths, paths, ha, haltOutput, hw]
    by_cases hr : c.state.val = 0
    · simp [signedPaths, paths, hr]
    obtain ⟨instr, hrow, hsymbol, hmove⟩ := quietBranch start f c (by omega)
    simp only [signedPaths, paths, ha, hr, ite_false, hrow]
    exact ih (advance c instr) (by simpa [advance, updateTape, hsymbol, hmove] using hw)

private theorem querySteps_le_signedClock {t k ℓ : ℕ} (ht : t + 2 ≤ ℓ) :
    t * (ℓ + k + k + 1) + 1 ≤ (ℓ + k) ^ 100 := by
  let n := ℓ + k
  have h2 : 2 ≤ n := by dsimp [n]; omega
  change t * (n + k + 1) + 1 ≤ n ^ 100
  calc
    _ ≤ (t + 1) * (n + k + 1) := by rw [Nat.succ_mul]; omega
    _ ≤ n * (2 * n) := Nat.mul_le_mul (by dsimp [n]; omega) (by dsimp [n]; omega)
    _ ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
    _ = n ^ 3 := by simp [pow_succ, Nat.mul_assoc]
    _ ≤ n ^ 100 := Nat.pow_le_pow_right (by omega) (by decide)

/-- At any length holding the table and its payload, one literal projection from
the signed universal family gives the weighted formal polynomial of a query program. -/
theorem weightedQuery_projection_at_length {R V Q : Type*} [CommRing R] [Fintype Q]
    {k : ℕ} (p : QueryProgram k Q) (t : ℕ) (weight : Projection R (Fin k) V)
    (n : ℕ) (hsize : (programPrefix (QueryMachine.machine p t)).length + k ≤ n) :
    ∃ φ : Projection R (Fin n × Bool) V,
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        weightedPredicate (fun x => p.eval x t p.start) weight := by
  let q := QueryMachine.machine p t
  let pre := programPrefix q
  let padded := pre ++ List.replicate (n - (pre.length + k)) false
  have hn : n = padded.length + k := by
    have hs : pre.length + k ≤ n := hsize
    simp [padded]
    omega
  have hstates : t + 1 ≤ q.extra := by
    have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨p.start⟩
    change t + 1 ≤ Fintype.card (QueryMachine.Control t k Q)
    simp only [QueryMachine.Control, Fintype.card_prod, Fintype.card_fin, ← Nat.mul_assoc]
    exact (Nat.le_mul_of_pos_right _ hQ).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hpre : t + 2 ≤ padded.length := by
    have h := queryPrefix_lower hstates
    simpa only [padded, List.length_append] using h.trans (Nat.le_add_right _ _)
  have hp : (pinVariables (R := R) padded.get (Equiv.refl (Fin k))).hom
      (MvPolynomial.map (Int.castRingHom R) (Pstar (padded.length+k))) =
      booleanPolynomial fun x => ((p.eval x t p.start).toNat : R) := by
    rw [map_Pstar]
    apply pairedPolynomial_pin
    intro x
    have hd : decode (padded ++ List.ofFn x) = some q := by
      simp [padded, pre, List.append_assoc, decode_programPrefix]
    change (signedCount (Fin.append padded.get x) : R) = _
    simp only [signedCount, List.ofFn_fin_append, List.ofFn_get, hd]
    let ticks := (padded.length + k) ^ 100
    let initialConfig := initial q (padded ++ List.ofFn x)
    have hs : signedPaths q ticks initialConfig = (paths q ticks initialConfig : ℤ) :=
      signedPaths_compile (QueryMachine.start p t) (QueryMachine.command p t) ticks initialConfig
        (by change (0 : Symbol) ≠ 2; decide)
    have hu : paths q ticks initialConfig = (p.eval x t p.start).toNat :=
      QueryMachine.correct p t padded x _ (querySteps_le_signedClock hpre)
    change ((signedPaths q ticks initialConfig : ℤ) : R) = _
    rw [hs, hu]
    simp

  rw [hn]
  refine ⟨weight.comp (pinVariables padded.get (Equiv.refl (Fin k))), ?_⟩
  rw [Projection.hom_comp, RingHom.comp_apply, hp, weightedPredicate_eq_projection]

/-- Specializing the weighted query theorem to the CNF interpreter realizes a weighted
sum over satisfying assignments. The source length is bounded in the literal count and
the number of transcript bits. -/
theorem weightedCNF_projection_at_length {R V : Type*} [CommRing R] {k : ℕ}
    (c : HardnessCNF.CNF k) (weight : Projection R (Fin k) V) (n : ℕ)
    (hn : 1000 * ((HardnessCNF.literalCount c + 1) * (2 + HardnessCNF.literalCount c) *
      (k + 1) + 1) ^ 2 + k ≤ n) :
    ∃ φ : Projection R (Fin n × Bool) V,
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        HardnessCNF.weightedCNF c (fun i => (weight i).elim X C) := by
  rw [HardnessCNF.weightedCNF_eq_query]
  apply weightedQuery_projection_at_length
  refine le_trans (Nat.add_le_add_right (programPrefix_length_le _) k) ?_
  have hstates : HardnessCNF.stateCount c = 2 + HardnessCNF.literalCount c := by
    simpa only [HardnessCNF.State, Fintype.card_fin] using HardnessCNF.card_state c
  simpa only [QueryMachine.machine, TableCompiler.compile, QueryMachine.Control, Fintype.card_prod,
    Fintype.card_fin, hstates, Nat.mul_assoc] using hn

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/UnsignedTranscript.lean
section

/-! # Clause constraints for the signed path transcript

The unsigned tabular verifier reads a proposed transcript. Each gate contributes
at most seven literals. The two constant slots are pinned to their Boolean values
by the caller. Thus the proof applies even when a gate references a constant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TranscriptCNF

open VPVNP VPVNP.BooleanTranscript VPVNP.HardnessCNF

variable {k g : ℕ} {σ : Type*}

/-- The payload slot supplying a constant, input, or earlier gate. -/
def address (constant : Bool → Fin k) (input : σ → Fin k) (wire : Fin g → Fin k) :
    Ref Bool σ g → Fin k
  | .const b => constant b
  | .var i => input i
  | .gate j => wire j

/-- Reading the slot agrees with reading the reference after the constants have been pinned. -/
theorem address_read (constant : Bool → Fin k) (input : σ → Fin k) (wire : Fin g → Fin k)
    (x : Fin k → Bool) (hc : ∀ b, x (constant b) = b) (r : Ref Bool σ g) :
    x (address constant input wire r) = r.read id (x ∘ input) (x ∘ wire) := by
  cases r with
  | const b => exact hc b
  | var | gate => rfl

private noncomputable def gateClauses (a : Ref Bool σ g → Fin k) (o : Fin k) : Gate σ g → CNF k
  | .and u v => matchClauses o (fun b : Bool => if b then a v else a u) (fun _ => true)
  | .not u => matchClauses o (fun _ : Unit => a u) (fun _ => false)

private theorem gateClauses_correct (c : Bool → Fin k) (i : σ → Fin k) (w : Fin g → Fin k)
    (o : Fin k) (h : Gate σ g) (x : Fin k → Bool) (hc : ∀ b, x (c b) = b) :
    Satisfies (gateClauses (address c i w) o h) x ↔ x o = h.eval (x ∘ i) (x ∘ w) := by
  cases h with
  | and a b =>
    rw [gateClauses, satisfies_matchClauses]
    rw [Bool.eq_iff_iff (a := x o) (b := (Gate.and a b).eval (x ∘ i) (x ∘ w))]
    simp [Gate.eval, address_read _ _ _ _ hc]
  | not a =>
    rw [gateClauses, satisfies_matchClauses]
    rw [Bool.eq_iff_iff (a := x o) (b := (Gate.not a).eval (x ∘ i) (x ∘ w))]
    simp [Gate.eval, address_read _ _ _ _ hc]

/-- Clause conjunction has additive literal count. -/
theorem literalCount_append (a b : CNF k) : literalCount (a ++ b) = literalCount a + literalCount b := by
  simp [literalCount]

/-- Conjunction of the gate clauses splits at a list concatenation. -/
theorem satisfies_append (a b : CNF k) (x : Fin k → Bool) :
    Satisfies (a ++ b) x ↔ Satisfies a x ∧ Satisfies b x := by
  exact List.forall_mem_append

/-- The local truth-table clauses of a shared Boolean program. -/
noncomputable def programClauses (constant : Bool → Fin k) (input : σ → Fin k) :
    {g : ℕ} → Program σ g → (Fin g → Fin k) → CNF k
  | _, .nil, _ => []
  | j+1, .snoc p h, w =>
    programClauses constant input p (w ∘ Fin.castSucc) ++
      gateClauses (address constant input (w ∘ Fin.castSucc)) (w (Fin.last j)) h

/-- The only satisfying assignment to the gate slots is the computed transcript. -/
theorem satisfies_programClauses (constant : Bool → Fin k) (input : σ → Fin k)
    (p : Program σ g) (wire : Fin g → Fin k) (x : Fin k → Bool) (hc : ∀ b, x (constant b) = b) :
    Satisfies (programClauses constant input p wire) x ↔ x ∘ wire = p.run (x ∘ input) := by
  induction p with
  | nil => simpa [programClauses, Satisfies] using (Subsingleton.elim (x ∘ wire) (Program.nil.run (x ∘ input)))
  | @snoc j p h ih =>
    rw [programClauses, satisfies_append, ih, gateClauses_correct _ _ _ _ _ _ hc]
    change (Fin.init (x ∘ wire) = p.run (x ∘ input) ∧
      x (wire (Fin.last j)) = h.eval (x ∘ input) (Fin.init (x ∘ wire))) ↔
      x ∘ wire = Fin.snoc (p.run (x ∘ input)) (h.eval (x ∘ input) (p.run (x ∘ input)))
    constructor
    · rintro ⟨hw,hl⟩
      rw [← hw, ← hl]
      exact (Fin.snoc_init_self (x ∘ wire)).symm
    · intro e
      have hw := congrArg Fin.init e
      have hl := congrFun e (Fin.last j)
      simp only [Fin.init_snoc] at hw
      exact ⟨hw, by simpa only [hw, Fin.snoc_last, Function.comp_apply] using hl⟩

/-- The conjunction uses at most seven literal occurrences per gate. -/
theorem literalCount_programClauses_le (constant : Bool → Fin k) (input : σ → Fin k)
    (p : Program σ g) (wire : Fin g → Fin k) :
    literalCount (programClauses constant input p wire) ≤ 7 * g := by
  induction p with
  | nil => simp [programClauses, literalCount]
  | @snoc j p h ih =>
    rw [programClauses, literalCount_append, Nat.mul_succ]
    apply Nat.add_le_add (ih _)
    cases h <;> simp [gateClauses, literalCount_matchClauses]

end TranscriptCNF

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamNativeNonzeroCongr.lean
section

/-! # Native signed values after adding zero-returning timeouts

A zero private result kills the weight of the entire chronological path.
Instructions may differ on such paths while the actual mutable-memory
execution, every choice block, and every nonzero path weight agree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamRAM

open VPVNP.BurstRAM
open scoped Classical

variable {w : ℕ} {S : Type*}

/-- Agreement of the real external actions and of every nonzero return on the
same probed old words and the same choice string. -/
structure Instr.NonzeroAgreement (a b : Instr w S) : Prop where
  /-- The two tables finish a successful computation in the same states. -/
  accepts : a = .accept ↔ b = .accept
  /-- The memory address, write and burst length coincide before the call. -/
  action : a.action = b.action
  /-- Positive and negative local returns have exactly the same successors. -/
  advance : ∀ bits vs next sign, sign ≠ .zero →
    (a.advance bits vs = some (next,sign) ↔ b.advance bits vs = some (next,sign))

/-- Interchange two tables in a nonzero agreement. -/
theorem Instr.NonzeroAgreement.symm {a b : Instr w S} (h : a.NonzeroAgreement b) :
    b.NonzeroAgreement a :=
  ⟨h.accepts.symm,h.action.symm,fun bits vs next sg hz => (h.advance bits vs next sg hz).symm⟩

private theorem transfer_execution {P R : S → Instr w S} (agree : ∀ s, (P s).NonzeroAgreement (R s))
    (s : S) (mem : Memory w) (tape : List (List Bool)) (es : List (Event w))
    (hn : ∀ e ∈ es, e.sign ≠ .zero) (run : execute P s mem tape = some es) :
    execute R s mem tape = some es := by
  induction tape generalizing s mem es with
  | nil =>
    have ha : P s = .accept ∧ es = [] := by
      cases h : P s <;> simp_all [execute]
    simp [execute,(agree s).accepts.mp ha.1,ha.2]
  | cons bits tail ih =>
    rw [execute] at run
    cases hact : (P s).action with
    | none => simp [hact] at run
    | some act =>
      cases hstep : (P s).advance bits (previous mem act) with
      | none => simp [hact,hstep] at run
      | some z =>
        rcases z with ⟨next,sg⟩
        simp only [hact,hstep,Option.map_eq_some_iff] at run
        obtain ⟨rest,hr,rfl⟩ := run
        have hsg : sg ≠ .zero := hn _ (List.mem_cons_self)
        have hr' := ih next (afterAction mem act) rest (fun e he => hn e (List.mem_cons_of_mem _ he)) hr
        have hs' := (agree s).advance bits (previous mem act) next sg hsg
        simp [execute,← (agree s).action,hact,hs'.mp hstep,hr']

/-- Agreement on nonzero instructions extends to the complete real-memory
execution with its entire ordered event list and every original choice bit. -/
theorem execute_nonzero_iff {P R : S → Instr w S} (agree : ∀ s, (P s).NonzeroAgreement (R s))
    (s : S) (mem : Memory w) (bits : List (List Bool)) (es : List (Event w))
    (h : ∀ e ∈ es, e.sign ≠ .zero) :
    execute P s mem bits = some es ↔ execute R s mem bits = some es :=
  ⟨transfer_execution agree s mem bits es h,transfer_execution (fun s => (agree s).symm) s mem bits es h⟩

end TeamRAM

namespace TeamContraction

open VPVNP TeamRAM
open scoped BigOperators Classical

variable {w : ℕ} {S : Type*}

private theorem signs_nonzero {es : List (Event w)} (h : pathWeight es ≠ 0) :
    ∀ e ∈ es, e.sign ≠ .zero := by
  induction es with
  | nil => simp
  | cons x xs ih =>
    have h' : x.sign.value * pathWeight xs ≠ 0 := h
    have hx : x.sign ≠ .zero := by intro hz; apply h'; simp [hz,Sign.value]
    have ht : pathWeight xs ≠ 0 := by intro hz; apply h'; simp [hz]
    intro e he
    obtain rfl | he := List.mem_cons.mp he
    · exact hx
    · exact ih ht e he

private theorem sum_support {X : Type*} [Fintype X] (f : X → ℤ) :
    ∑ x, f x = ∑ x : {x : X // f x ≠ 0}, f x.val := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun x : X => f x ≠ 0) f
  have hz : ∑ x : {x : X // ¬ f x ≠ 0}, f x.val = 0 :=
    Finset.sum_eq_zero fun x _ => not_not.mp x.property
  rw [hz,add_zero] at h
  exact h.symm

/-- A private timeout can add zero-weight accepting histories. The same real
positive and negative path lists give the same signed value under all three
bounds on ticks, burst length and private choices. -/
theorem nativeValue_congr_nonzero (M N : MachineInput w S) (start : M.start = N.start)
    (size : M.inputSize = N.inputSize) (header : M.header = N.header)
    (agree : ∀ s, (M.program s).NonzeroAgreement (N.program s)) (ticks burst privateClock : ℕ) :
    nativeValue M ticks burst privateClock = nativeValue N ticks burst privateClock := by
  let A := NativePath M ticks burst privateClock
  let B := NativePath N ticks burst privateClock
  let : Fintype A := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  have ok (es : List (Event w)) (nz : pathWeight es ≠ 0) :
      (execute M.program M.start (RAMMemory.initialMemory M.inputSize M.header) (es.map Event.choices) = some es) ↔
      (execute N.program N.start (RAMMemory.initialMemory N.inputSize N.header) (es.map Event.choices) = some es) := by
    rw [start,size,header]
    exact execute_nonzero_iff agree _ _ _ _ (signs_nonzero nz)
  let e : {a : A // pathWeight a.val ≠ 0} ≃ {b : B // pathWeight b.val ≠ 0} :=
    { toFun := fun a => ⟨⟨a.val.val,(ok _ a.property).mp a.val.property.1,a.val.property.2⟩,a.property⟩
      invFun := fun b => ⟨⟨b.val.val,(ok _ b.property).mpr b.val.property.1,b.val.property.2⟩,b.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  change (∑ a : A, pathWeight a.val) = ∑ b : B, pathWeight b.val
  rw [sum_support (fun a : A => pathWeight a.val),sum_support (fun b : B => pathWeight b.val)]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end TeamContraction

end BorderVNP
end Computability
end OAI

end
