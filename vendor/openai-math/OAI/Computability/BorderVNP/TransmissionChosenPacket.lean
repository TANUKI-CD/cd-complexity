-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CrossingFusionProjection
import OAI.Computability.BorderVNP.CrossingStageChecker
import OAI.Computability.BorderVNP.CrossingFromApproximation
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import OAI.Computability.BorderVNP.ResidueGeometricBranch
import OAI.Computability.BorderVNP.CellSparseExteriorNative
import OAI.Computability.BorderVNP.DiagonalResidueRAM
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.ResidueEntryReaderExtension

-- OAI/Computability/BorderVNP/CrossingFusionAtLength.lean
section

/-!
# The all-length signed side projections in Section 4.3

Use one polynomial in `q = 2^m` for the source length needed to check all the paths and
output variables of an oriented side. Choosing `m = ⌊c₁ log₂ n⌋` with a single absolute
`c₁ > 0` makes that length available at every sufficiently large `n`. The two extra bridge
ports accommodate rounding each binary field separately. All the chosen states, layouts
and Boolean checkers are independent of the coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

universe u

open Filter VPVNP
open FusionStage

private noncomputable def localCheckers {m D : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (left : Bool) (o : Fin D → Bool) : Checkers w left o := fun i =>
  checker w (i.val*leastEnergy m) (!(o i.rev)) (if o i.rev then left else !left)

/-- Every orientation of either side is a variable-or-scalar specialization over any
coefficient ring once the source has room for the weighted Boolean verifier. -/
theorem side_projection_at_sourceCap {n m D p : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit D (2*leastEnergy m) (stateCountAt (D*leastEnergy m)) ↪ Fin p × Fin m)
    (left : Bool) (o : Fin D → Bool) (hD : D ≤ m) (hp : p ≤ 2^m) (hH : 2*leastEnergy m ≤ 2^m)
    (hn : sourceCap (2^m) ≤ n) (R : Type u) [CommRing R] :
    ∃ φ : Projection R (Fin n × Bool) ((Fin D ⊕ Fin p) × Fin (2^m)),
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        sidePolynomial (binarySideTensor R w addr left o) := by
  let B := checkerCap (2^m)
  let f := localCheckers w left o
  obtain ⟨F⟩ := exists_fullFrame f addr
  have hlocal (i : Fin D) : (f i).guesses ≤ B ∧ (f i).frame.size ≤ B :=
    checker_stage_budget w (i.val*leastEnergy m) _ _ hD Nat.lt_two_pow_self.le hH
      (Nat.mul_le_mul_right _ i.isLt.le)
  obtain ⟨hr, ht', hs⟩ := side_resources f addr hD hp hH hlocal F.size_le
  have ht : Fintype.card (Labels D p m) ≤ fullCap B := by
    simpa only [Labels, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Nat.add_comm ((D+p)*2^m) D] using ht'
  exact projection_at_length R f addr F (fullCap B) n hr ht hs hn

/-- Concrete signed side projections at a fixed length, including the complete Boolean
frame, the weighted-CNF projection and all gate, label and certificate budgets. -/
theorem binarySideProjections_at_sourceCap {n m D : ℕ} (hm : 0 < m) (hD : D ≤ m)
    (hp : bridgePorts m D + 2 ≤ 2^m) (hH : 2*leastEnergy m ≤ 2^m)
    (hn : sourceCap (2^m) ≤ n) (K : Type u) [Field K] : HasBinarySideProjections K n m D := by
  obtain ⟨w⟩ := exists_wireStates (leastEnergy m) (2^m) (leastEnergy_spec m).1 (leastEnergy_spec m).2
  let addr := cutBitAddress (binary_capacity hm hD)
  exact ⟨w, addr, fun o => side_projection_at_sourceCap w addr true o hD hp hH hn K⟩

/-- One absolute choice of the logarithmic bit width works for every fixed direction
constant, every sufficiently large source length and all fields. -/
theorem exists_width_binarySideProjections :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ c₀ : ℝ, 0 < c₀ → ∀ᶠ n : ℕ in atTop,
      ∀ (K : Type u) [Field K], HasBinarySideProjections K n (width c₁ n) (directions c₀ (width c₁ n)) := by
  obtain ⟨c₁, hc₁, hc₁', hfit⟩ := fits_source_length_of_polynomial
    (bits := fun m => sourceCap (2^m)) sourceCap_polynomial (Filter.Eventually.of_forall fun _ => le_rfl)
  refine ⟨c₁, hc₁, hc₁', ?_⟩
  intro c₀ hc₀
  filter_upwards [hfit, (tendsto_width hc₁).eventually eventually_initial_table_le,
    eventual_layout_dimensions hc₀ hc₁ hc₁'] with n hn hH hd
  let m := width c₁ n
  let D := directions c₀ m
  let p := bridgePorts m D + 2
  obtain ⟨hm, hlarge, hD, hp, _, _, _⟩ := hd
  change 441 ≤ D at hlarge
  change (p : ℝ) ≤ 21/20 * Real.sqrt D at hp
  have hroot : 21 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hlarge)
  have hpd : p ≤ D := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ 21/20 * Real.sqrt D := hp
      _ ≤ Real.sqrt D * Real.sqrt D := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)
  intro K _
  exact binarySideProjections_at_sourceCap hm hD ((hpd.trans hD).trans Nat.lt_two_pow_self.le) hH.2 hn K

/-- An approximation at the common length now produces the paid antipodal identity without
any assumption of side-program availability. -/
theorem exists_width_paidIdentity_of_small_approximation :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ c₀ : ℝ, 0 < c₀ → 6*c₀^2 < 1/500 → ∀ᶠ n : ℕ in atTop,
      let m := width c₁ n
      let D := directions c₀ m
      ∀ (K : Type u) [Field K] (s : ℕ), (s : ℝ) ≤ (2:ℝ)^(1/100 * (m * Real.sqrt D)) →
        geometricApprox n s (MvPolynomial.map (Int.castRingHom K) (Pstar n)) →
        2 ≤ D ∧ ∃ t : ℕ, 0 < t*m ∧ Nonempty (PaidIdentity K D (t*m)) := by
  obtain ⟨c₁, h₁, h₁', hproj⟩ := exists_width_binarySideProjections.{u}
  refine ⟨c₁, h₁, h₁', ?_⟩
  intro c₀ h₀ hsmall
  filter_upwards [hproj c₀ h₀, eventually_paidIdentity_of_small_approximation.{u} h₀ h₁ h₁' hsmall]
    with n hp h
  dsimp only at h ⊢
  intro K inst s hs ha
  exact h K (hp K) s hs ha

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RateCrossing.lean
section

/-! # The actual shortening argument at the quantitative rate

The signed coefficient queries and the paid crossing come from the gate and
projection constructions in §4. For each ground characteristic only the
stretch implication of Theorem 3.2 is needed in the deduction below. Its
exponent is allowed to depend on the individual identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Rate

open Filter BorderVNP.Crossing MvPolynomial
universe u

/-- The border stretch assertion of §3 for the algebraic closure of a prime field.
The wire configuration, widths and tables are all part of the paid identity. -/
def PrimeFieldStretch (K : Type) [Field K] : Prop :=
  ∀ D ≥ 2, ∀ m > 0, Nonempty (PaidIdentity (AlgebraicClosure K) D m) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
      borderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n))

/-- A single absolute rate constant works for all characteristics satisfying §3.2.
Every exceptional length is tested using the actual degree-projected image closure
and yields the concrete signed-table shortening of §4. -/
theorem absolute_ground_rate :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K], PrimeFieldStretch K →
      ∀ᶠ n : ℕ in atTop, rate c n ≤ borderSize n (map (Int.castRingHom K) (Pstar n)) := by
  obtain ⟨c₁, hc₁, _, hcross⟩ := exists_width_paidIdentity_of_small_approximation.{0}
  let c₀ : ℝ := 1/100
  let c₂ : ℝ := 1/100
  let c := crossingConstant c₀ c₁ c₂
  have h₀ : 0 < c₀ := by norm_num [c₀]
  have h₂ : 0 < c₂ := by norm_num [c₂]
  have hall := hcross c₀ h₀ (by norm_num [c₀])
  have perField (K : Type) [Field K] (hK : PrimeFieldStretch K) :
      ∀ᶠ n : ℕ in atTop, rate c n ≤ borderSize n (map (Int.castRingHom K) (Pstar n)) := by
    let s (n : ℕ) := borderSize n (map (Int.castRingHom K) (Pstar n))
    apply eventual_rate_of_single_shortening h₀ hc₁ h₂ s (HasProfileShortening (AlgebraicClosure K))
    · filter_upwards [hall] with n hsmall
      intro hn
      have ha := borderSize_spec n (map (Int.castRingHom K) (Pstar n))
      have he : (algebraMap K (AlgebraicClosure K)).comp (Int.castRingHom K) =
        Int.castRingHom (AlgebraicClosure K) := Subsingleton.elim ..
      simp only [BorderApprox, MvPolynomial.map_map, he] at ha
      obtain ⟨hd,t,ht,hpaid⟩ := hsmall (AlgebraicClosure K) (s n) hn ha
      exact (hasProfileShortening_iff_paid _).mpr ⟨_,hd,_,ht,hpaid⟩
    · intro hs
      obtain ⟨D,hD,m,hm,hi⟩ := (hasProfileShortening_iff_paid _).mp hs
      obtain ⟨ε,hε,hbound⟩ := hK D hD m hm hi
      refine ⟨ε,hε,?_⟩
      filter_upwards [hbound] with n hn
      have he : (algebraMap K (AlgebraicClosure K)).comp (Int.castRingHom K) =
        Int.castRingHom (AlgebraicClosure K) := Subsingleton.elim ..
      have eq := borderSize_map (E := AlgebraicClosure K) n (map (Int.castRingHom K) (Pstar n))
      rw [MvPolynomial.map_map, he] at eq
      exact hn.trans_eq (congrArg Nat.cast eq)
  exact ⟨c,crossingConstant_pos h₀ hc₁ h₂,perField⟩

/-- The uniform field conclusion specializes the same absolute coefficient to the
rational prime field and to each positive-characteristic prime field. -/
theorem uniform_rate_of_border_stretch
    (hzero : PrimeFieldStretch ℚ)
    (hpos : ∀ q : ℕ, ∀ hq : q.Prime, letI : Fact q.Prime := ⟨hq⟩; PrimeFieldStretch (ZMod q)) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Type u) [Field F] [CharP F q],
      rate c n ≤ borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  obtain ⟨c,hc,perField⟩ := absolute_ground_rate
  refine ⟨c,hc,uniform_of_prime_fields Pstar id c (perField ℚ hzero) ?_⟩
  intro q hq
  let : Fact q.Prime := ⟨hq⟩
  exact perField (ZMod q) (hpos q hq)

end Rate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalUniformResources.lean
section

/-! # Simultaneous asymptotic room for the native reader

The polynomial ceiling is chosen before the ground field, length and circuit.
Every fixed polynomial in this ceiling fits inside one stretched-exponential
batch, including the serialized pin, fixed program, row advice and entry ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP Filter
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

theorem ReaderInputs.mono {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}
    {chart : AdvisedBranch R} {teams r bits T U : ℕ}
    (h : ReaderInputs chart teams r bits T) (htu : T ≤ U) : ReaderInputs chart teams r bits U :=
  ⟨h.parameters.trans htu, h.degrees.trans htu, h.monomials.trans htu,
    h.fieldBits.trans htu, h.gates.trans htu, h.labels.trans htu, h.multiplicities.trans htu⟩

/-- A polynomial in the entire Section 9 advice parameter fits below the
batch count with the exact roundings, even when the candidate size varies. -/
theorem polynomial_at_adviceScale_lt_batch {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∀ᶠ n : ℕ in atTop, f (adviceScale σ ρ n) < stretch ρ n := by
  obtain ⟨A,C,bound⟩ := hf.exists_global_bound
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (A*2^C) C, eventually_ge_atTop 1]
    with n hr hn
  let M := adviceScale σ ρ n
  have hM : 1 ≤ M := by dsimp [M,adviceScale]; omega
  calc
    f M ≤ A*(M+1)^C := bound M
    _ ≤ A*(2*M)^C := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) _)
    _ = A*2^C*M^C := by rw [mul_pow]; ring
    _ < _ := hr

/-- Select one polynomial ceiling that covers the number of physical teams,
the word and tally widths, and all numerical inputs of the actual reader.
These choices precede the field, finite chart and distinguished pin. -/
theorem eventually_reader_inputs (q : ℕ) [CharP K q] (G : PaidIdentity K D m) (aux : ι → K)
    {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (physical : ℕ → ℕ) {W e : ℕ}
    (hphysical : ∀ᶠ n : ℕ in atTop, physical n ≤ W*(adviceScale σ ρ n+1)^e) :
    ∃ ceiling : ℕ → ℕ, PolynomiallyBounded ceiling ∧
      (∀ A C : ℕ, ∀ᶠ n : ℕ in atTop, A*(ceiling (adviceScale σ ρ n)+1)^C < stretch ρ n) ∧
      ∀ᶠ n : ℕ in atTop, let T := ceiling (adviceScale σ ρ n)
        physical n ≤ T ∧ ∀ k, k+1 = n → ∀ s ≤ stretch σ n, ∀ teams ≤ physical n,
        ∀ multBits ≤ physical n,
        ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
          BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
          ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
            ReaderInputs chart teams (stretch ρ n) multBits T := by
  obtain ⟨A,C,chooseData⟩ := common_reader_inputs.{u,v} q G aux
  let room (M : ℕ) := 3*(M+1) + W*(M+1)^e
  let ceiling (M : ℕ) := A*(room M+1)^C + room M
  have h1 := PolynomiallyBounded.id.add (.const 1)
  have hroom : PolynomiallyBounded room := ((PolynomiallyBounded.const 3).mul h1).add
    ((PolynomiallyBounded.const W).mul (h1.pow e))
  have hc : PolynomiallyBounded ceiling :=
    ((PolynomiallyBounded.const A).mul ((hroom.add (.const 1)).pow C)).add hroom
  refine ⟨ceiling,hc,fun A' C' => polynomial_at_adviceScale_lt_batch hσ hσρ
    ((PolynomiallyBounded.const A').mul ((hc.add (.const 1)).pow C')),?_⟩
  filter_upwards [hphysical] with n hphys
  let M := adviceScale σ ρ n
  have hr : physical n ≤ room M := hphys.trans (Nat.le_add_left _ _)
  have ht : room M ≤ ceiling M := Nat.le_add_left _ _
  refine ⟨hr.trans ht,?_⟩
  intro k hk s hs teams hteams mb hmb ord F _ _ hp
  have hm : 2*(k+1)+s+1 ≤ room M := by dsimp [room,M,adviceScale]; omega
  have hlog : Nat.clog 2 (stretch ρ n+1) ≤ room M := by dsimp [room,M,adviceScale]; omega
  obtain ⟨R,chart,hchart⟩ := chooseData k s teams (stretch ρ n) mb (room M)
    hm (hteams.trans hr) hlog (hmb.trans hr) ord F hp
  exact ⟨R,chart,hchart.mono (Nat.le_add_right _ _)⟩

/-- Ruling out the floored candidate circuit at every sufficiently large
length gives the stretch theorem's real-valued inequality for those lengths. -/
theorem stretch_bound_of_exclusion (F : Type*) [Field F] (σ : ℝ)
    (excluded : ∀ᶠ n : ℕ in atTop,
      ¬ BorderApprox n (stretch σ n) (map (Int.castRingHom F) (Pstar n))) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^σ) ≤ borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  filter_upwards [excluded] with n h
  by_contra! hsmall
  exact h (borderSize_le_iff.mp (Nat.le_floor hsmall.le))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalStretchAssembly.lean
section

/-! # The final scale and quantifier inference of the border stretch theorem

The remaining program obligation has two concrete outputs on the same wired
signed machine. They are the exact polynomial expansion and the native live
column. The arithmetic branch independently rules out that pair of outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP Filter
open scoped Classical BigOperators

/-- Public physical sizes chosen for the stretch proof before the later field
and matrix pin. A team count is positive by construction. -/
structure StretchSchedule where
  /-- Exponent in the candidate gate count. -/
  σ : ℝ
  /-- Exponent in the number of processors per team. -/
  ρ : ℝ
  positive : 0 < σ
  separated : σ < ρ
  /-- One less than the number of teams. -/
  teamsPred : ℕ → ℕ
  /-- Bits on each direct exterior link per processor. -/
  link : ℕ → ℕ
  /-- Binary width of each table-entry occurrence count. -/
  multBits : ℕ → ℕ
  /-- Width of the transmitted global subtotals. -/
  tally : ℕ → ℕ
  /-- Word width of the physical RAM. -/
  word : ℕ → ℕ
  /-- Interior wire names of a single team of processors. -/
  Edge : ℕ → Type
  [finiteEdge : ∀ n, Fintype (Edge n)]
  resources : ∃ W e : ℕ, ∀ᶠ n : ℕ in atTop,
    teamsPred n + 1 + multBits n + tally n + word n ≤ W*(adviceScale σ ρ n+1)^e

attribute [instance] StretchSchedule.finiteEdge

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- Native target for a fixed shortening and cube. For every sufficiently
large length, the actual packed layout, local programs and transmitted data
must produce a finite signed-path certificate. The chart and entry circuit
have a shared, length-independent polynomial resource estimate. -/
def NativeColumns (q : ℕ) (G : PaidIdentity K D m) (aux : ι → K) (S : StretchSchedule) : Prop :=
  ∀ f : ℕ → ℕ, PolynomiallyBounded f → ∀ A C : ℕ, ∀ᶠ n : ℕ in atTop,
    let r := stretch S.ρ n
    let s := stretch S.σ n
    let T := f (adviceScale S.σ S.ρ n)
    ∀ k, k+1 = n → ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      ReaderInputs chart (S.teamsPred n+1) r (S.multBits n) T →
      S.tally n ≤ T → S.word n ≤ T →
      ∀ reader : ChosenReader chart (S.teamsPred n+1) r (S.multBits n) (S.tally n) (S.word n) (T+6),
        reader.charge ≤ A*(T+1)^C →
        ∃ t inner, Nonempty (reader.Realization t (S.link n) inner (S.Edge n))

/-- Once the native construction supplies its physical column, the same
`σ` works for all fields of the given characteristic. -/
theorem stretch_of_native_columns (q : ℕ) [CharP K q] (G : PaidIdentity K D m)
    (aux : ι → K) (S : StretchSchedule) (run : NativeColumns q G aux S)
    (F : Type*) [Field F] [CharP F q] :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^S.σ) ≤ borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  obtain ⟨W,e,hphysical⟩ := S.resources
  let physical n := S.teamsPred n+1+S.multBits n+S.tally n+S.word n
  obtain ⟨f,hf,_,supply⟩ := eventually_reader_inputs q G aux S.positive S.separated physical hphysical
  obtain ⟨A,C,chooseReader⟩ := exists_chosen_reader G aux
  apply stretch_bound_of_exclusion
  filter_upwards [supply,run f hf A C,eventually_ge_atTop 1] with n provide execute hn
  intro small
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)) := (Fintype.equivFin _).trans
    (finCongr (by simp [Nat.mul_comm]))
  let n := k+1
  let r := stretch S.ρ n
  let s := stretch S.σ n
  let T := f (adviceScale S.σ S.ρ n)
  obtain ⟨room,charts⟩ := provide
  have ht : S.tally n ≤ T := (show S.tally n ≤ physical n by dsimp [physical]; omega).trans room
  have hw : S.word n ≤ T := (show S.word n ≤ physical n by dsimp [physical]; omega).trans room
  obtain ⟨R,chart,inputs⟩ := charts k rfl s le_rfl (S.teamsPred n+1) (by dsimp [physical,n]; omega)
    (S.multBits n) (by dsimp [physical,n]; omega) ord F small
  let : Fact R.p.Prime := ⟨R.prime⟩
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  obtain ⟨reader,cost,excluded⟩ := chooseReader chart (S.teamsPred n) r (S.multBits n)
    (S.tally n) (S.word n) T (S.link n) (S.Edge n) inputs ht hw
  obtain ⟨t,inner,col⟩ := execute k rfl ord R chart inputs ht hw reader cost
  exact (excluded t inner).false col.some

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalScheduledSizes.lean
section

/-! # Physical sizes of the fixed diagonal processor program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction
open scoped Classical

/-- The actual §7 RAM address logarithm is controlled by the branch advice
scale even when the batch size is stretched exponential. -/
theorem logWidth_le_adviceScale (σ ρ : ℝ) (n : ℕ) :
    logWidth (stretch ρ n) n ≤ adviceScale σ ρ n + 1 := by
  let r := stretch ρ n
  have hlog : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  change logWidth r n ≤ _
  rw [hlog]
  refine (Nat.clog_le_of_le_pow (show 2*n*r ≤ 2^(1+n+Nat.clog 2 (r+1)) from ?_)).trans ?_
  · rw [pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le)
      ((Nat.le_succ r).trans (Nat.le_pow_clog (by decide) _))
  · unfold adviceScale
    dsimp [r]
    omega

/-- A concrete schedule uses the source team count and exterior width,
logarithmic-power counter words, and the actual sorter and state-frame
wire names. Register count and all powers are fixed by the program. -/
noncomputable def physicalSchedule {σ ρ α τ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    (K : ℕ) (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hg : τ * Real.logb 2 K ≤ α)
    (hα : 2*α ≤ 1) (reg wordDegree tallyDegree multDegree : ℕ) : StretchSchedule where
  σ := σ
  ρ := ρ
  positive := hσ
  separated := hσρ
  teamsPred n := teams α τ K n - 1
  link n := TeamScales.link (τ/5) (teams α τ K n) n
  word n := logWidth (stretch ρ n) n ^ wordDegree
  tally n := logWidth (stretch ρ n) n ^ tallyDegree
  multBits n := logWidth (stretch ρ n) n ^ multDegree
  Edge n := let r := stretch ρ n
            let w := logWidth r n ^ wordDegree
            Wires.Edge r reg w (Wires.sortExponent (block (τ/5) n)) (w+1)
  resources := by
    let d := max 1 (max wordDegree (max tallyDegree multDegree))
    refine ⟨4,d,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    let M := adviceScale σ ρ n + 1
    have hM : 0 < M := Nat.succ_pos _
    have hlength : n < M := by dsimp [M,adviceScale]; omega
    have hnreal : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have htReal : (teams α τ K n : ℝ) ≤ n := (teams_le hK hn hτ hg).trans
      ((Real.rpow_le_rpow_of_exponent_le hnreal hα).trans_eq (Real.rpow_one _))
    have ht : teams α τ K n ≤ n := by exact_mod_cast htReal
    have hp (j : ℕ) (hj : j ≤ d) : logWidth (stretch ρ n) n ^ j ≤ M ^ d :=
      (Nat.pow_le_pow_left (logWidth_le_adviceScale σ ρ n) _).trans (Nat.pow_le_pow_right hM hj)
    have hw := hp wordDegree (by dsimp [d]; omega)
    have hcount := hp multDegree (by dsimp [d]; omega)
    have htot := hp tallyDegree (by dsimp [d]; omega)
    have hMp : M ≤ M^d := Nat.le_self_pow (by dsimp [d]; omega) _
    change teams α τ K n - 1 + 1 + _ + _ + _ ≤ 4*M^d
    omega

/-- On every positive length, the public schedule has exactly the stated
number of teams, including the floor in the initial copy multiplicity. -/
theorem physicalSchedule_teams {σ ρ α τ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    (K : ℕ) (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hg : τ * Real.logb 2 K ≤ α)
    (ha : 0 ≤ α) (hα : 2*α ≤ 1) (reg wordDegree tallyDegree multDegree : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (physicalSchedule hσ hσρ K hK hτ hg hα reg wordDegree tallyDegree multDegree).teamsPred n + 1 =
      teams α τ K n := by
  apply Nat.sub_add_cancel
  apply Nat.one_le_iff_ne_zero.mpr
  unfold teams
  have hw : 1 ≤ width n α := by
    apply Nat.le_floor
    simpa using Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) ha
  exact Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionChosenPacket.lean
section

/-! # Deploying the chosen curve's reader and distinguished index in the actual literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM TeamContraction.ProcessorSlots Filter
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
variable [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E] {teams r multBits tally W pin : ℕ}

local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

/-- The concrete row pin, live pin and subtotal address operands of the chosen board.
The literal contains the actual board program and the padding-safe binary encoding
of the distinguished index on the same curve and finite ground field. -/
noncomputable def ChosenReader.nativePacket (reader : ChosenReader chart teams r multBits tally W pin)
    (base entry row col totals : ℕ) (extension : Fin 81 → Word W) : ReferencePacket W ((h+2)*pin) :=
  ReferencePacket.ofCircuit base entry (typedCircuit query (guess reader) reader.circuit)
    (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) extension
    ((boxPinCodec h reader.rankFits reader.boxFits).encode reader.star)

/-- The full advised reference index in the literal is independent of the live pin. -/
theorem ChosenReader.nativePacket_reference (reader : ChosenReader chart teams r multBits tally W pin)
    (base entry row col totals : ℕ) (extension : Fin 81 → Word W) :
    (reader.nativePacket base entry row col totals extension).reference =
      (boxPinCodec h reader.rankFits reader.boxFits).encode reader.star := rfl

/-- The scalar entry region is exactly the payload required by the chosen reader's
physical execution theorem, at the actual row, column and tally source addresses. -/
theorem ChosenReader.nativePacket_entry (reader : ChosenReader chart teams r multBits tally W pin)
    (base entry row col totals : ℕ) (extension : Fin 81 → Word W) :
    (reader.nativePacket base entry row col totals extension).entry =
      payload W base entry (typedCircuit query (guess reader) reader.circuit)
        (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) := rfl

private theorem circuitBudget {g pubbits v : ℕ} (x : ReaderSizes) (hpub : pubbits = x.publicBits)
    (teams base entry : ℕ) (c : BooleanTranscript.Circuit (Fin pubbits ⊕ Fin v) g)
    (src : Fin pubbits → ℕ) (extension : Fin 81 → Word x.word) (star : Fin ((x.h+2)*x.pin) → Bool) :
    let p := ReferencePacket.ofCircuit base entry c src extension star
    p.bits.length+jointBudget p.bits.length x.word+x.stagedCharge g+subtotalPrefix teams x ≤
      10000*(teams+1)*(x.stagedCharge g+1)^2 := by
  subst pubbits
  exact ReferencePacket.staged_budget teams x base entry c src extension star

/-- The charge covers precisely the selected program, complete reference packet,
native startup, and the augmented common-prefix claim bits. -/
theorem ChosenReader.nativePacket_budget (reader : ChosenReader chart teams r multBits tally W pin)
    (base entry row col totals : ℕ) (extension : Fin 81 → Word W) :
    let p := reader.nativePacket base entry row col totals extension
    p.bits.length+jointBudget p.bits.length W+reader.charge+1+teams*((h+Fintype.card (G.Entry ⊕ ι))*tally) ≤
      10000*(teams+1)*(reader.charge+1)^2 := by
  let pow := R.p^reader.power
  let x : ReaderSizes := ⟨h,adviceGateBudget (2*(k+1)) k s,Fintype.card (G.Entry ⊕ ι),
    multBits,pin,tally,Module.finrank (ZMod R.p) chart.E,reader.gridRank,W,R.p,pow,
    chart.pinRadius teams r,(pow-1)*chart.degreeSum,reader.gridCard⟩
  have hpub : Fintype.card query = x.publicBits := by simp [Board.Physical,ReaderSizes.publicBits,x]
  have ht := circuitBudget x hpub teams base entry (typedCircuit query (guess reader) reader.circuit)
    (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) extension
    ((boxPinCodec h reader.rankFits reader.boxFits).encode reader.star)
  intro p
  change p.bits.length+jointBudget p.bits.length W+reader.charge+
    (1+teams*((h+Fintype.card (G.Entry ⊕ ι))*tally)) ≤ 10000*(teams+1)*(reader.charge+1)^2 at ht
  omega

/-- The exact uniform quantifier order of the stretch schedule: for each fixed
polynomial chart bound and stage constants there is one threshold before the choice
of chart, field, selected reader, scalar operands, or extension values. -/
theorem StretchSchedule.eventually_nativePackets (S : StretchSchedule) (f : ℕ → ℕ)
    (hf : PolynomiallyBounded f) (A C factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, let batch := stretch S.ρ n
      let T := f (adviceScale S.σ S.ρ n)
      ∀ {k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
        {R : CommonField G aux q k s ord} (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
        (reader : ChosenReader chart (S.teamsPred n+1) batch (S.multBits n) (S.tally n) (S.word n) (T+6)),
        reader.charge ≤ A*(T+1)^C → ∀ (base entry row col totals : ℕ) (extension : Fin 81 → Word (S.word n)),
        let packet := reader.nativePacket base entry row col totals extension
        factor*(packet.bits.length+jointBudget packet.bits.length (S.word n)+reader.charge+1+
          (S.teamsPred n+1)*((pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*(S.tally n))) < batch := by
  obtain ⟨a,b,teamsFit⟩ := S.resources
  let H (M : ℕ) := a*(M+1)^b
  let J (M : ℕ) := A*(f M+1)^C
  let cost (M : ℕ) := factor*(10000*(H M+1)*(J M+1)^2)
  have hh : PolynomiallyBounded H := (PolynomiallyBounded.const a).mul ((PolynomiallyBounded.id.add (.const 1)).pow b)
  have hj : PolynomiallyBounded J := (PolynomiallyBounded.const A).mul ((hf.add (.const 1)).pow C)
  have hcost : PolynomiallyBounded cost := (PolynomiallyBounded.const factor).mul
    (((PolynomiallyBounded.const 10000).mul (hh.add (.const 1))).mul ((hj.add (.const 1)).pow 2))
  obtain ⟨L,e,glob⟩ := hcost.exists_global_bound
  filter_upwards [teamsFit,advice_polynomial_lt_batch S.positive S.separated (L*2^e) e,eventually_ge_atTop 1] with n teamBound room hn
  intro batch T k s ord R chart _ _ reader charge base entry row col totals extension packet
  let M := adviceScale S.σ S.ρ n
  have hM : 1 ≤ M := by dsimp only [M,adviceScale]; omega
  have hTeam : S.teamsPred n+1 ≤ H M := by dsimp only [H,M]; omega
  have hCharge : reader.charge ≤ J M := charge
  have bound := reader.nativePacket_budget base entry row col totals extension
  calc
    _ ≤ factor*(10000*(S.teamsPred n+1+1)*(reader.charge+1)^2) := Nat.mul_le_mul_left _ bound
    _ ≤ cost M := by dsimp only [cost]; gcongr
    _ ≤ L*(M+1)^e := glob M
    _ ≤ L*(2*M)^e := by gcongr; omega
    _ = (L*2^e)*M^e := by rw [mul_pow,Nat.mul_assoc]
    _ < _ := room

end Diagonal

end BorderVNP
end Computability
end OAI

end
