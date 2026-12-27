-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalCommonBranch
import OAI.Computability.BorderVNP.DiagonalCubeNetwork
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.ModelExtension
import OAI.Computability.BorderVNP.BranchChartIndependent
import OAI.Computability.BorderVNP.CrossingJunctionCost
import OAI.Computability.BorderVNP.ShortenEpochLocality
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Find
import Mathlib.Tactic
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange

-- OAI/Computability/BorderVNP/DiagonalCommonAdvice.lean
section

/-! # Joint finite table, chart and advice bounds before the live pin choice -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial Branch VPVNP
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- Scalar storage for the fixed tables and the advised chart rows, including
the output offset of each weighted row. One extra bit per field word allows a
positive word width. The chart index and its pinned-coordinate mask are counted
in the final summand. -/
noncomputable def chartBitBudget (u h fieldBits primeBits : ℕ) : ℕ :=
  primeBits + (u + h*(h+3)+1)*(fieldBits+1) + 2*(h+1)

private theorem field_clog_of_card {p B f : ℕ} (hf : f ≤ p^B) :
    Nat.clog 2 f ≤ Nat.clog 2 p * B := by
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact hf.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) B)

/-- For all lengths and every field of a fixed characteristic, a small border
circuit yields one common finite scalar field, one nonsingular arithmetic
branch and a polynomial bound for the scalar data, before any pin is selected. -/
theorem joint_advice_of_borderApprox (q : ℕ) [CharP K q]
    (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (F : Type u) [Field F] [CharP F q],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
          chartBitBudget (Fintype.card (G.Entry ⊕ ι)) (pairedTableParameters (k+1) s)
            (Nat.clog 2 (Nat.card chart.E)) (Nat.clog 2 R.p) ≤ A*(2*(k+1)+s+2)^C := by
  obtain ⟨B,A,C,select⟩ := commonField_of_borderApprox.{u,v} q G aux
  obtain ⟨a,c,choice⟩ := uniform_paired_choice_bits
  let u := Fintype.card (G.Entry ⊕ ι)
  let prime (M : ℕ) := A*M^C
  let field (M : ℕ) := prime M * B + a*(M+1)^c
  let h (M : ℕ) := M*M + M^2*M^3
  let bound (M : ℕ) := chartBitBudget u (h M) (field M) (prime M)
  have hi := PolynomiallyBounded.id
  have hp : PolynomiallyBounded prime := (PolynomiallyBounded.const A).mul (hi.pow C)
  have hf : PolynomiallyBounded field :=
    (hp.mul (PolynomiallyBounded.const B)).add ((PolynomiallyBounded.const a).mul ((hi.add (PolynomiallyBounded.const 1)).pow c))
  have hh : PolynomiallyBounded h := (hi.mul hi).add ((hi.pow 2).mul (hi.pow 3))
  have hb : PolynomiallyBounded bound :=
    (hp.add ((((PolynomiallyBounded.const u).add (hh.mul (hh.add (PolynomiallyBounded.const 3)))).add (PolynomiallyBounded.const 1)).mul
      (hf.add (PolynomiallyBounded.const 1)))).add ((PolynomiallyBounded.const 2).mul (hh.add (PolynomiallyBounded.const 1)))
  obtain ⟨a',c',upper⟩ := hb.exists_global_bound
  refine ⟨a',c',?_⟩
  intro k s ord F _ _ hp'
  obtain ⟨R,hbase,hprime⟩ := select k s ord F hp'
  obtain ⟨chart,he⟩ := R.exists_advisedBranch
  let M := 2*(k+1)+s+1
  have h₁ : pairedTableParameters (k+1) s ≤ h M := by
    refine (pairedTableParameters_le ..).trans ?_
    have hn : k+1 ≤ M := by dsimp [M]; omega
    have h2 : 2*(k+1) ≤ M := by dsimp [M]; omega
    change M*(2*(k+1)) + (k+1)^2*M^3 ≤ M*M + M^2*M^3
    gcongr
  have h₂ : Nat.clog 2 (Nat.card chart.E) ≤ field M := by
    refine he.trans (Nat.add_le_add ?_ (choice M (k+1) s (by dsimp [M]; omega) (by dsimp [M]; omega)))
    exact (field_clog_of_card hbase).trans (Nat.mul_le_mul_right _ hprime)
  refine ⟨R,chart,?_⟩
  calc
    _ ≤ bound M := by
      dsimp only [bound, chartBitBudget, u]
      gcongr
    _ ≤ _ := upper M

variable {a b h copies width : ℕ}

/-- The common finite chart field also realizes the fixed cube table identity,
at the exact same scalar addresses used in the diagonal tally. -/
theorem AdvisedBranch.cube_tables {G : PaidIdentity K D m}
    {x : Cube.TableEntry a b h copies width → K} (hx : Cube.ValidTables x)
    {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G x q k s ord}
    (chart : AdvisedBranch R) :
    Cube.ValidTables (fun j => algebraMap R.E₀ chart.E (R.entry (Sum.inr j))) :=
  hx.specializeWith G (algebraMap R.E₀ chart.E ∘ R.entry) chart.preserves_tables

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBranchScale.lean
section

/-! # The selected arithmetic data fit the signed diagonal at the paper's scales -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch MvPolynomial
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- At every sufficiently large length a small circuit yields an advised branch
whose entire chart and fixed scalar data fit in an arbitrarily small fixed
fraction of one batch. This choice precedes all pin and routing choices. -/
theorem eventually_advised_branches (q : ℕ) [CharP K q] (G : PaidIdentity K D m) (aux : ι → K)
    {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k, k+1 = n → ∀ s ≤ stretch σ n,
      ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
        BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
          ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
            factor * chartBitBudget (Fintype.card (G.Entry ⊕ ι)) (pairedTableParameters (k+1) s)
              (Nat.clog 2 (Nat.card chart.E)) (Nat.clog 2 R.p) < stretch ρ n := by
  obtain ⟨A,C,select⟩ := joint_advice_of_borderApprox.{u,v} q G aux
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (factor*A*5^C) C] with n hbudget
  intro k hk s hs ord F _ _ hp
  obtain ⟨R,chart,hc⟩ := select k s ord F hp
  refine ⟨R,chart,?_⟩
  have hm : 2*(k+1)+s+2 ≤ 5*adviceScale σ ρ n := by
    unfold adviceScale
    omega
  calc
    _ ≤ factor*(A*(2*(k+1)+s+2)^C) := Nat.mul_le_mul_left factor hc
    _ ≤ factor*(A*(5*adviceScale σ ρ n)^C) := by gcongr
    _ = factor*A*5^C*adviceScale σ ρ n^C := by rw [mul_pow]; ring
    _ < _ := hbudget

/-- Every monomial from the chosen unary powers, including unrestricted choices,
fits this Section 11 degree bound. -/
def batchDegree (teams h r k : ℕ) : ℕ :=
  teams * h * (2 ^ Nat.clog 2 (r*(2*k+1)+1) - 1)

/-- This covers the full substituted row at every choice of external pins. -/
theorem processors_fit_degree (teams h r k : ℕ) (hh : 1 ≤ h) :
    Fintype.card (Fin teams × Fin r) * (2*k+1) ≤ batchDegree teams h r k := by
  have cap := Nat.le_pow_clog (by decide : 1 < 2) (r*(2*k+1)+1)
  have hbits : r*(2*k+1) ≤ 2^Nat.clog 2 (r*(2*k+1)+1)-1 := by omega
  simp only [Fintype.card_prod, Fintype.card_fin, batchDegree]
  rw [Nat.mul_assoc teams r]
  exact (Nat.mul_le_mul_left teams hbits).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hh))

/-- Binary length of the full degree bound depends logarithmically on both
replication counts, the number of parameters, and the parse degree. -/
theorem batchDegree_bits (teams h r k : ℕ) :
    Nat.clog 2 (batchDegree teams h r k + 1) ≤
      Nat.clog 2 (teams+1) + Nat.clog 2 (h+1) + Nat.clog 2 (r+1) + Nat.clog 2 (2*k+2) := by
  let b := Nat.clog 2 (r*(2*k+1)+1)
  have z : r*(2*k+1)+1 ≤ (r+1)*(2*k+2) := by nlinarith
  have w : b ≤ Nat.clog 2 (r+1) + Nat.clog 2 (2*k+2) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact z.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  apply Nat.clog_le_of_le_pow
  rw [Nat.add_assoc (Nat.clog 2 (teams+1) + _) _ _, pow_add, pow_add]
  have hb : 1 ≤ 2^b := Nat.one_le_two_pow
  calc
    batchDegree teams h r k + 1 ≤ (teams+1)*(h+1)*2^b := by
      change teams*h*(2^b-1)+1 ≤ _
      have hl := Nat.sub_le (2^b) 1
      nlinarith only [Nat.mul_le_mul_left (teams*h) hl, hb, Nat.zero_le (teams*2^b), Nat.zero_le (h*2^b)]
    _ ≤ _ := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
      (Nat.pow_le_pow_right (by decide) w)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReaderInputs.lean
section

/-! # A common numerical bound for the inputs to the residue reader

The count of terms in a batch may be stretched-exponential. The reader
works with its binary length and with the polynomial-size table parameters.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord}

/-- Sum of the degrees of the actual chosen deformation equations. -/
noncomputable def AdvisedBranch.degreeSum (chart : AdvisedBranch R) : ℕ :=
  ∑ i, (signedEquations chart.E k s ord chart.advice i).totalDegree

theorem AdvisedBranch.degreeSum_le (chart : AdvisedBranch R) :
    chart.degreeSum ≤ pairedTableParameters (k+1) s * (2*k+3) := by
  apply (Finset.sum_le_sum (fun i _ => chart.degree i)).trans_eq
  simp

private theorem clog_two_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- A ceiling for each input of the uniform finite-field matrix reader. -/
structure ReaderInputs [Fintype ι] (chart : AdvisedBranch R) (teams r multBits T : ℕ) : Prop where
  parameters : pairedTableParameters (k+1) s ≤ T
  degrees : Nat.clog 2 (chart.degreeSum + 1) ≤ T
  monomials : Nat.clog 2 (batchDegree teams (pairedTableParameters (k+1) s) r k + 1) ≤ T
  fieldBits : Nat.clog 2 (Nat.card chart.E) ≤ T
  gates : adviceGateBudget (2*(k+1)) k s ≤ T
  labels : Fintype.card (G.Entry ⊕ ι) ≤ T
  multiplicities : multBits ≤ T

/-- All seven reader inputs are bounded by one polynomial. The ceiling on the
batch count is logarithmic. The number of teams and the binary width of each
expanded multiplicity are separate parameters of the physical construction. -/
theorem common_reader_inputs [Fintype ι] (q : ℕ) [CharP K q] (G : PaidIdentity K D m)
    (aux : ι → K) :
    ∃ A C : ℕ, ∀ (k s teams r multBits M : ℕ), 2*(k+1)+s+1 ≤ M → teams ≤ M →
      Nat.clog 2 (r+1) ≤ M → multBits ≤ M →
      ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
          ReaderInputs chart teams r multBits (A*(M+1)^C) := by
  obtain ⟨A,C,chooseChart⟩ := joint_advice_of_borderApprox.{u,v} q G aux
  let u := Fintype.card (G.Entry ⊕ ι)
  let h (M : ℕ) := M*M + M^2*M^3
  let budget (M : ℕ) := h M + (h M*(M+3)+1) + (3*M+h M+4) + A*(M+1)^C + 64*(M+1)^5 + u + M
  have hi := PolynomiallyBounded.id
  have hh : PolynomiallyBounded h := (hi.mul hi).add ((hi.pow 2).mul (hi.pow 3))
  have degreeCost := (hh.mul (hi.add (.const 3))).add (.const 1)
  have bitCost := (((PolynomiallyBounded.const 3).mul hi).add hh).add (.const 4)
  have adviceCost := (PolynomiallyBounded.const A).mul ((hi.add (.const 1)).pow C)
  have gateCost := (PolynomiallyBounded.const 64).mul ((hi.add (.const 1)).pow 5)
  have hbudget : PolynomiallyBounded budget :=
    ((((((hh.add degreeCost).add bitCost).add adviceCost).add gateCost).add (.const u)).add hi)
  obtain ⟨A',C',uniform⟩ := hbudget.exists_global_bound
  refine ⟨A',C',?_⟩
  intro k s teams r mb M hM hteams hr hmb ord F _ _ hp
  obtain ⟨R,chart,hdata⟩ := chooseChart k s ord F hp
  have hn : k+1 ≤ M := by omega
  have hv : 2*(k+1) ≤ M := by omega
  let count := pairedTableParameters (k+1) s
  have hcount : count ≤ h M := by
    refine (pairedTableParameters_le ..).trans ?_
    change (2*(k+1)+s+1)*(2*(k+1)) + (k+1)^2*(2*(k+1)+s+1)^3 ≤ M*M+M^2*M^3
    gcongr
  have hsum := (clog_two_le (chart.degreeSum+1)).trans
    (Nat.succ_le_succ (chart.degreeSum_le.trans (Nat.mul_le_mul hcount (show 2*k+3 ≤ M+3 by omega))))
  have hdeg := batchDegree_bits teams count r k
  have hmono : Nat.clog 2 (batchDegree teams count r k + 1) ≤ 3*M+h M+4 := by
    have ht := clog_two_le (teams+1)
    have hh := clog_two_le (count+1)
    have hk := clog_two_le (2*k+2)
    omega
  let f := Nat.clog 2 (Nat.card chart.E)
  have hfield : f ≤ A*(M+1)^C := by
    have hf : f ≤ chartBitBudget u count f (Nat.clog 2 R.p) := by
      unfold chartBitBudget
      nlinarith [Nat.zero_le ((u+count*(count+3))*f)]
    exact (hf.trans hdata).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) _))
  have hg := adviceGateBudget_le hv (show k ≤ M by omega) (show s ≤ M by omega)
  have hu := uniform M
  dsimp only [budget] at hu
  refine ⟨R,chart,⟨hcount.trans ?_,hsum.trans ?_,hmono.trans ?_,hfield.trans ?_,hg.trans ?_,?_,?_⟩⟩
  all_goals omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFixedCube.lean
section

/-! # A prime-field cube selected before any possible small border circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Cube Cube.Physical VPVNP MvPolynomial

/-- The one fixed cube used in every length of the stretch argument. Its table
positions, packet widths, selection cost and budget for every product alphabet
are all chosen over the original prime field. -/
structure FixedCube (K : Type*) [Field K] where
  /-- Logarithm of the fixed cube dimension. -/
  power : ℕ
  /-- Predecessor of the cube dimension, used to index its antipodal pairs. -/
  pred : ℕ
  dimension : pred+1 = 2^power
  /-- Selector fraction allowed in the physical cut budget. -/
  tolerance : ℝ
  positive : 0 < tolerance
  scale : 100*(2*((2 : ℝ)^power)^(-1/2 : ℝ)+tolerance) < 1/10^6
  /-- Number of target bits per wire in one copy. -/
  b : ℕ
  /-- Number of selected profiles per block. -/
  h : ℕ
  /-- Multiplicity of the ordinary tensor sum. -/
  copies : ℕ
  /-- Width assigned to one selected oriented edge. -/
  width : ℕ
  block_pos : 0 < h*b
  copies_pos : 1 ≤ copies
  /-- Scalar at each local matrix position of the fixed cube. -/
  table : TableEntry pred b h copies width → K
  valid : ValidTables table
  cost : ∀ d blocks : ℕ, 0 < d → ∀ select : Packet pred d blocks → Selector pred copies h,
    (cutWidth b width select (chosen b width select) : ℝ) +
      ∑ _p : Packet pred d blocks, (MotifWidths.selectorBits copies (Fintype.card (Edge (pred+1))) h : ℝ) ≤
      padded pred d blocks (h*b) * (2/Real.sqrt (pred+1) + (pred+1)/d + tolerance)

/-- The cube can be selected at any prescribed minimum width. -/
theorem exists_fixedCube (K : Type*) [Field K] (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b := by
  obtain ⟨power,η,hη,hscale⟩ := TeamScales.exists_cube_dimension
  let pred := 2^power-1
  have hd : pred+1 = 2^power := Nat.sub_add_cancel Nat.one_le_two_pow
  obtain ⟨b,h,copies,width,hmin,hpos,hcopies,table,valid,cost⟩ :=
    exists_physical_tables K pred minimum η hη
  exact ⟨⟨power,pred,hd,η,hη,hscale,b,h,copies,width,hpos,hcopies,table,valid,cost⟩,hmin⟩

/-- Scalar extension to the field containing the fixed shortening preserves the
same tuple of actual cube matrices. -/
theorem FixedCube.extend_valid {K F : Type*} [Field K] [Field F] (cube : FixedCube K) (f : K →+* F) :
    ValidTables (f ∘ cube.table) := by
  apply cube.valid.specialize
  intro z hz
  have h := congrArg f hz
  rw [map_zero] at h
  have hf : f.comp (Int.castRingHom K) = Int.castRingHom F := Subsingleton.elim _ _
  simpa only [map_eval₂Hom, hf, Function.comp_def] using h

/-- In the finite branch field both the fixed shortening and every actual cube
entry have the jointly specialized values, independently of the later layout. -/
theorem FixedCube.chart_valid {K F : Type*} [Field K] [Field F] (cube : FixedCube K) (f : K →+* F)
    {D m q k s : ℕ} {G : Crossing.PaidIdentity F D m}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G (f ∘ cube.table) q k s ord} (chart : AdvisedBranch R) :
    ValidTables (fun i => algebraMap R.E₀ chart.E (R.entry (Sum.inr i))) :=
  chart.cube_tables (cube.extend_valid f)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCubePlan.lean
section

/-! # The fixed field cube and the deterministically balanced host labels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing Cube Cube.Physical Diagonal
open scoped Classical

variable {D m d : ℕ} {P : Type*} {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) [DecidableEq N.Edge] (cell : N.Site → Cell)
  (recv : A → Cell) (dataWidth : A → ℕ)
  (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (hcs : cs.toFinset = Finset.univ)
  (cube : FixedCube F) (hd : 0 < d) {W : ℝ} {M : ℕ}
  (budget : PackedLabelBudget N cell recv dataWidth W M (d^(cube.pred+1)))

/-- Build the actual plan from the finite-field cube, incoming operand loads
and the public search for balanced product labels. -/
noncomputable def publicPlan : FieldPacketPlan N F where
  Cell := Cell
  finiteCell := inferInstance
  decEqCell := inferInstance
  cell := cell
  dimension := cube.pred
  alphabet := d
  blocks := blocksFor W (cube.h*cube.b) (d^(cube.pred+1))
  bitWidth := cube.b
  copies := cube.h
  alternatives := cube.copies
  supply := cube.width
  count := m
  order := ord
  label := publicPackedLabel N cell recv dataWidth cs cube.pred d hd
  capacity := load_le_blocks ord (crossSrc N cell) (crossDst N cell) (crossWidth N cell) _
    (fun e => e.property) ((Nat.cast_nonneg _).trans budget.dataVolume) cube.block_pos
    (pow_pos hd _) (publicPackedLoads N cell recv dataWidth cs hcs cube.pred d hd budget).1
  table := fun _ => cube.table
  valid := fun _ => cube.valid

/-- Each bit is read at the same deterministic address as the real public
slot embedding in the packet geometry. -/
theorem publicPlan_slot :
    (publicPlan N cell recv dataWidth ord cs hcs cube hd budget).slot =
      publicPackedEmbedding N cell recv dataWidth ord cs hcs cube.pred d hd cube.block_pos budget := rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingNormalization.lean
section

/-!
# Normalizing the existence of a shortening

Definition 3.1 provides one finite exact identity, a uniform positive saving and
one placed network for every ordered histogram sum. Even if the latter networks
are arbitrary, their number at multiplicity `j` is polynomial in `j`. One sufficiently
large `j` pays for a fresh selector on every terminal. At the new width, the explicit
profile construction realizes the additional fixed-configuration and wiring
requirements of Definition 3.1. In particular, testing existence by a paid identity
is exact in both branches of the dichotomy in §§14–15.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

variable {K : Type*} [Field K] {D m : ℕ}

/-- The finite one-copy identity and all of its uniformly shorter histogram contractions.
The witnesses here can choose any placed realization of each histogram. The normalization
theorem produces witnesses using the explicit fixed wiring in `PaidIdentity.profile`. -/
structure ProfileShortening (K : Type*) [Field K] (D m : ℕ) where
  /-- Number of terms of the starting identity. -/
  count : ℕ
  /-- One-copy summands. -/
  term : Fin count → Network D (Fin D × Bool) (fun _ => m)
  /-- Field entries at the sites of a one-copy summand. -/
  table : ∀ a, (term a).Tables K
  placed : ∀ a, (term a).PlacedAt antipodalPosition
  identity : ∀ x, antipodalTensor K D m x = ∑ a, (term a).value (table a) x
  /-- Uniform fractional saving. -/
  saving : ℝ
  saving_pos : 0 < saving
  /-- Realization of each attainable histogram on the original terminal positions. -/
  realization : ∀ j, 0 < j → ∀ p ∈ Profile.profiles count j,
    ∃ N : Network D (Fin D × Bool) (fun _ => j*m), ∃ T : N.Tables K,
      N.PlacedAt antipodalPosition ∧ N.cost ≤ (1-saving) * (2*D*m*j) ∧
      ∀ x, N.value T x = ∑ w : Fin j → Fin count with Profile.histogram w = p,
        ∏ i, (term (w i)).value (table (w i)) (Profile.externalBlock x i)

/-- The existential shortening condition, including the positive width and the lower
bound of two on the number of directions. -/
def HasProfileShortening (K : Type*) [Field K] : Prop :=
  ∃ D ≥ 2, ∃ m > 0, Nonempty (ProfileShortening K D m)

/-- The canonical histogram construction gives all the witnesses of Definition 3.1. -/
theorem PaidIdentity.profileShortening (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    Nonempty (ProfileShortening K D m) := by
  obtain ⟨ν, hν, hcost⟩ := e.profile_uniform_saving hD hm
  let first : Fin D × Bool := (⟨0,hD⟩,false)
  refine ⟨⟨e.count, e.net, e.table, e.placed, e.identity, ν, hν, ?_⟩⟩
  intro j _ p hp
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp
  have hs : ∑ a, Profile.histogram w a = j := by
    simpa using (Profile.cableWidth w rfl (fun _ => 1)).symm
  exact ⟨e.profile j _, e.profileTables j _ first, e.profile_placedAt j _, hcost j _ hs,
    e.profile_value j _ first⟩

/-- A polynomial number of exact terms with the stated per-copy saving produces a
paid identity at a positive multiple of the width. This uses the rounded binary
selector cost even for terms realized by unrelated configurations. -/
theorem paidIdentity_of_polynomial_sums {A : ℕ} {ν : ℝ} (hD : 0 < D) (hm : 0 < m) (hν : 0 < ν)
    (powers : ∀ j > 0, ∃ B ≤ (j+1)^A,
      ∃ N : Fin B → Network D (Fin D × Bool) (fun _ => j*m), ∃ T : ∀ a, (N a).Tables K,
      (∀ a, (N a).PlacedAt antipodalPosition) ∧
      (∀ a, (N a).cost ≤ (1-ν)*(2*D*m*j)) ∧
      ∀ x, antipodalTensor K D (j*m) x = ∑ a, (N a).value (T a) x) :
    ∃ j > 0, Nonempty (PaidIdentity K D (j*m)) := by
  let w : ℝ := (1-ν)*(2*D*m)
  have hsave : w + 2*D*Real.logb 2 1 < 2*D*m := by
    have hpos : 0 < 2 * (D : ℝ) * m := by positivity
    simp only [Real.logb_one, mul_zero, add_zero, w]
    nlinarith only [mul_pos hν hpos]
  obtain ⟨j,hj,hsel⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (eventually_selector_strict_saving D m 1 A w (by decide) (by simpa using hsave))).exists
  obtain ⟨B,hB,N,T,hp,hc,he⟩ := powers j hj
  refine ⟨j,hj,⟨⟨B,N,T,hp,he,j*w,?_,?_⟩⟩⟩
  · intro a
    exact (hc a).trans_eq (by dsimp [w]; ring)
  · have h := hsel B (by simpa only [one_pow, mul_one] using hB)
    push_cast
    linarith only [h]

/-- The ordered histogram identities sum to a polynomial-size exact network sum.
Reindexing these profiles by a finite ordinal introduces no extra summands. -/
theorem ProfileShortening.paidAtMultiple (s : ProfileShortening K D m) (hD : 0 < D) (hm : 0 < m) :
    ∃ j > 0, Nonempty (PaidIdentity K D (j*m)) := by
  classical
  apply paidIdentity_of_polynomial_sums (A := s.count) hD hm s.saving_pos
  intro j hj
  let P := Profile.profiles s.count j
  choose N T hp hc hv using fun p : ↥P => s.realization j hj p.val p.property
  let e := (Fintype.equivFin ↥P).symm
  refine ⟨Fintype.card ↥P, ?_, N ∘ e, fun i => T (e i), fun i => hp (e i), fun i => hc (e i), ?_⟩
  · simpa only [P, Fintype.card_coe] using Profile.profile_count s.count j
  · intro x
    change antipodalTensor K D (j*m) x = ∑ i, (N (e i)).value (T (e i)) x
    rw [e.sum_comp (fun p => (N p).value (T p) x)]
    simp_rw [hv]
    rw [Finset.sum_coe_sort P (fun p => ∑ w : Fin j → Fin s.count with Profile.histogram w = p,
      ∏ i, (s.term (w i)).value (s.table (w i)) (Profile.externalBlock x i))]
    change _ = ∑ p ∈ Finset.univ.image (@Profile.histogram s.count j),
      ∑ w : Fin j → Fin s.count with Profile.histogram w = p,
        ∏ i, (s.term (w i)).value (s.table (w i)) (Profile.externalBlock x i)
    rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi),
      antipodalTensor_bundle]
    simp_rw [s.identity, Fintype.prod_sum]
    rfl

/-- Existence is unchanged on replacing an arbitrary histogram shortening by a paid
identity and its canonical fixed wiring, with a possible positive rescaling of width. -/
theorem hasProfileShortening_iff_paid (K : Type*) [Field K] :
    HasProfileShortening K ↔ ∃ D ≥ 2, ∃ m > 0, Nonempty (PaidIdentity K D m) := by
  constructor
  · rintro ⟨D,hD,m,hm,⟨s⟩⟩
    obtain ⟨j,hj,h⟩ := s.paidAtMultiple (by omega) hm
    exact ⟨D,hD,j*m,Nat.mul_pos hj hm,h⟩
  · rintro ⟨D,hD,m,hm,⟨e⟩⟩
    exact ⟨D,hD,m,hm,e.profileShortening (by omega) hm⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingBalancedLayouts.lean
section

/-!
# The finite collection of layouts for the border identity

An index specifies an orientation of the antipodal pairs and a balanced
group cut. The geometry is chosen once for each index and is independent
of the table entries at the approximating points.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

/-- Group cuts for which both sides contain between one third and two thirds of the groups. -/
def balancedCuts (D p : ℕ) : Finset (Finset (Fin D ⊕ Fin p)) :=
  Finset.univ.filter fun I ↦ D + p ≤ 3 * I.card ∧ 3 * I.card ≤ 2 * (D + p)

/-- Number of layouts after choosing the crossing orientations and balanced cut. -/
abbrev LayoutIndex (D p : ℕ) := (Fin D → Bool) × ↥(balancedCuts D p)

/-- There are at most `2^(D+ℓ)` networks in the sum, where `ℓ=D+p`. -/
theorem card_layoutIndex_le (D p : ℕ) : Fintype.card (LayoutIndex D p) ≤ 2 ^ (D + (D + p)) := by
  have h : (balancedCuts D p).card ≤ 2 ^ (D + p) := by
    simpa [Fintype.card_sum] using (balancedCuts D p).card_le_univ
  simp only [LayoutIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_coe, pow_add 2 D (D + p)]
  exact Nat.mul_le_mul_left _ h

/-- When there are at least two groups a cut of half their number is balanced. -/
theorem card_layoutIndex_pos (h : 2 ≤ D + p) : 0 < Fintype.card (LayoutIndex D p) := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin D ⊕ Fin p))) (n := (D + p)/2)
    (by simp [Fintype.card_sum]; omega)
  have hs : S ∈ balancedCuts D p := by simp [balancedCuts, hS]; omega
  exact Fintype.card_pos_iff.mpr ⟨(fun _ ↦ false, ⟨S, hs⟩)⟩

/-- Geometry data for each network of a fixed fused crossing. -/
structure BalancedPlacements (D p : ℕ) where
  /-- Which of the two cut factors is displaced. -/
  moved : LayoutIndex D p → Bool
  /-- Junction positions in the same Euclidean coordinate system as the external ports. -/
  point : LayoutIndex D p → EuclideanSpace ℝ (Fin D)
  in_ball : ∀ i, ‖point i‖ ≤ 1

/-- Assemble the previously chosen network at an index. -/
noncomputable def BalancedPlacements.net (g : BalancedPlacements D p) (m R : ℕ)
    (i : LayoutIndex D p) : Network D (Fin D × Bool) (fun _ ↦ m) :=
  junctionNetwork m R i.1 i.2.val (g.moved i) (g.point i) (g.in_ball i)

/-- Geometry exists simultaneously for all terms, using the same width bound. -/
theorem exists_balancedPlacements {m R : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D) (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D)) :
    ∃ g : BalancedPlacements D p, ∀ i, (g.net m R i).cost ≤ 2 * D * m - m/500 := by
  have h (i : LayoutIndex D p) := exists_junctionNetwork_saving i.1 i.2.val hD hp
    (Finset.mem_filter.mp i.2.property).2.1 (Finset.mem_filter.mp i.2.property).2.2 hlarge hrank
  choose moved z hz hc using h
  exact ⟨⟨moved, z, hz⟩, hc⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransferRate.lean
section

/-!
# Quantitative transfer through projections and padding

Section 12 selects a source length fitting into every sufficiently large matrix order.
Both the reduction dimension and the cost of degree extraction are polynomial. The
lemma below absorbs these losses into a smaller absolute constant in the exponent.
It also allows polynomial dependence on the candidate size, as needed for
determinantal complexity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

/-- The quantitative lower bound of Theorem 1.1, with base-two logarithms. -/
noncomputable def rate (c : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (c * (Real.logb 2 n) ^ (5 / 4 : ℝ))

/-- Every fixed positive rate eventually strictly dominates every fixed polynomial power. -/
theorem eventually_pow_lt_rate {c : ℝ} (hc : 0 < c) (d : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N → (n : ℝ) ^ d < rate c n := by
  have grows : Filter.Tendsto (fun n : ℕ => (Real.logb 2 n) ^ (1 / 4 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (grows.eventually (Filter.eventually_gt_atTop ((d : ℝ) / c)))
  refine ⟨max M 2, ?_⟩
  intro n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2)
    ((le_max_right M 2).trans hn))
  have hx := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hn'
  have hroot := (div_lt_iff₀ hc).mp (hM n ((le_max_left M 2).trans hn))
  have exp_lt : (d : ℝ) * Real.logb 2 n < c * (Real.logb 2 n) ^ (5 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add_one hx.ne']
    linarith only [mul_lt_mul_of_pos_right hroot hx]
  calc
    (n : ℝ) ^ d = (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 n) := by
      rw [mul_comm, Real.rpow_mul_natCast (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    _ < rate c n := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) exp_lt

private theorem one_le_rate {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ rate c n := by
  have hx := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  exact Real.one_le_rpow (by norm_num) (mul_nonneg hc (Real.rpow_nonneg hx _))

private theorem rate_add (a b : ℝ) (n : ℕ) : rate (a + b) n = rate a n * rate b n := by
  simp only [rate, add_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

private theorem rate_pow {c : ℝ} {n : ℕ} (f : ℕ) : rate c n ^ f = rate (c * f) n := by
  unfold rate
  rw [← Real.rpow_mul_natCast (by norm_num)]
  ring_nf

private theorem rate_mono_coeff {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    rate a n ≤ rate b n := by
  have hx := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg hx _))

/-- For any polynomial reindexing bound, all sufficiently large target orders admit a
fitting source order, with the target order also polynomially bounded in the source. -/
theorem exists_fitting_order (A b n₀ : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, ∃ n ≥ max n₀ 2, A * (n + 1) ^ b ≤ N ∧ N ≤ n ^ (2 * (b + 1) + 1) := by
  let length (n : ℕ) := (A + 1) * (n + 1) ^ (b + 1)
  have growth (n : ℕ) : n < length n := by
    refine (Nat.lt_succ_self n).trans_le ?_
    exact (Nat.le_self_pow (Nat.succ_ne_zero b) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos A))
  let H := max (max n₀ 2) (A + 1)
  refine ⟨length H, ?_⟩
  intro N hN
  have hHN := (growth H).le.trans hN
  let n := Nat.findGreatest (fun j => length j ≤ N) N
  have hn : H ≤ n := Nat.le_findGreatest hHN hN
  have fits : length n ≤ N := Nat.findGreatest_spec (P := fun j => length j ≤ N) hHN hN
  have succ_large : N < length (n + 1) :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun j => length j ≤ N)
      (Nat.lt_succ_self n) ((growth n).trans_le fits))
  have hn2 : max n₀ 2 ≤ n := (le_max_left _ _).trans hn
  have ha : A + 1 ≤ n := (le_max_right _ _).trans hn
  refine ⟨n, hn2, ?_, ?_⟩
  · exact (Nat.mul_le_mul (Nat.le_succ A)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ b))).trans fits
  · have htwo : 2 ≤ n := (le_max_right n₀ 2).trans hn2
    have hsq : n + 1 + 1 ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul htwo htwo]
    calc
      N ≤ length (n + 1) := succ_large.le
      _ ≤ n * (n ^ 2) ^ (b + 1) := Nat.mul_le_mul ha (Nat.pow_le_pow_left hsq _)
      _ = n ^ (2 * (b + 1) + 1) := by rw [pow_succ n (2 * (b + 1)), pow_mul, mul_comm]

/-- Reindexing through a fixed power rescales the coefficient by its exact five-fourths power. -/
theorem rate_reindex {c : ℝ} (hc : 0 ≤ c) {n N k : ℕ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) (hk : 0 < k) (h : N ≤ n ^ k) :
    rate (c / (k : ℝ) ^ (5 / 4 : ℝ)) N ≤ rate c n := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hx := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  have hy := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hlog : Real.logb 2 N ≤ (k : ℝ) * Real.logb 2 n := by
    rw [← Real.logb_pow]
    apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast Nat.zero_lt_of_lt hN)
    exact_mod_cast h
  have hp := Real.rpow_le_rpow hx hlog (by norm_num : (0 : ℝ) ≤ 5 / 4)
  rw [Real.mul_rpow hkr.le hy] at hp
  have hd := Real.rpow_pos_of_pos hkr (5 / 4 : ℝ)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    c / (k : ℝ) ^ (5 / 4 : ℝ) * (Real.logb 2 N) ^ (5 / 4 : ℝ)
        ≤ c / (k : ℝ) ^ (5 / 4 : ℝ) * ((k : ℝ) ^ (5 / 4 : ℝ) * (Real.logb 2 n) ^ (5 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hp (div_nonneg hc hd.le)
    _ = _ := by field_simp

/-- A polynomial overhead in dimension and candidate size preserves a positive
rate coefficient. This form applies to the simulation of affine determinants. -/
theorem absorb_polynomial_cost {a : ℝ} (ha : 0 < a) (f : ℕ) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ D e : ℕ, ∃ M : ℕ, ∀ N ≥ M, ∀ s : ℕ,
      rate a N ≤ (D * (N + 1) ^ e * (s + 1) ^ f : ℕ) → rate c' N ≤ s := by
  let c' := (a / 2) / (f + 1 : ℝ)
  have hc' : 0 < c' := div_pos (by linarith) (by positivity)
  refine ⟨c', hc', ?_⟩
  intro D e
  obtain ⟨M, hM⟩ := eventually_pow_lt_rate (show 0 < a / 2 by linarith) (1 + 2 * e + f)
  refine ⟨max M (max D 2), ?_⟩
  intro N hN s hs
  have hM' := (le_max_left M (max D 2)).trans hN
  have hD := ((le_max_left D 2).trans (le_max_right M (max D 2))).trans hN
  have htwo := ((le_max_right D 2).trans (le_max_right M (max D 2))).trans hN
  by_contra! small
  have hrate := one_le_rate hc'.le (show 1 ≤ N by omega)
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast htwo
  have hDreal : (D : ℝ) ≤ N := by exact_mod_cast hD
  have hsize : (s : ℝ) + 1 ≤ (N : ℝ) * rate c' N := by nlinarith
  have hsquare : (N : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by nlinarith
  have hf : c' * f ≤ a / 2 := by
    have hpos : (0 : ℝ) < f + 1 := by positivity
    dsimp only [c']
    calc
      (a / 2) / (f + 1) * f ≤ (a / 2) / (f + 1) * (f + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hc'.le
      _ = a / 2 := div_mul_cancel₀ _ hpos.ne'
  have hf' : rate c' N ^ f ≤ rate (a / 2) N := by
    rw [rate_pow]
    exact rate_mono_coeff hf (by omega)
  have bound := hs
  push_cast at bound
  have cost :
      (D : ℝ) * ((N : ℝ) + 1) ^ e * ((s : ℝ) + 1) ^ f
        ≤ (N : ℝ) ^ (1 + 2 * e + f) * rate c' N ^ f := by
    calc
      _ ≤ (N : ℝ) * ((N : ℝ) ^ 2) ^ e * ((N : ℝ) * rate c' N) ^ f := by
        gcongr
      _ = _ := by rw [pow_add, pow_add, pow_one, pow_mul, mul_pow]; ring
  have final_lt := mul_lt_mul_of_pos_right (hM N hM') (show 0 < rate c' N ^ f by positivity)
  have : rate a N < rate a N := calc
    rate a N ≤ _ := bound.trans cost
    _ < _ := final_lt
    _ ≤ rate (a / 2) N * rate (a / 2) N := by
      apply mul_le_mul_of_nonneg_left hf'
      exact (one_le_rate (by linarith : 0 ≤ a / 2) (show 1 ≤ N by omega)).trans' (by norm_num)
    _ = rate a N := by rw [← rate_add]; congr 1; ring
  exact (lt_irrefl _ this)
/-- A polynomial reindexing and polynomial costs in both the target dimension and its
candidate size preserve the paper's quantitative lower bound. The new positive constant
is fixed before the input threshold, so it is uniform across characteristics whenever
the reduction bounds and the original constant are uniform. -/
theorem quantitative_all_orders {c : ℝ} (hc : 0 < c) (A b D e f : ℕ) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ n₀ : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ n ≥ max n₀ 2,
      A * (n + 1) ^ b ≤ N ∧ ∀ s : ℕ,
        rate c n ≤ (D * (N + 1) ^ e * (s + 1) ^ f : ℕ) → rate c' N ≤ s := by
  let k := 2 * (b + 1) + 1
  let a := c / (k : ℝ) ^ (5 / 4 : ℝ)
  have hk : 0 < k := Nat.succ_pos _
  have ha : 0 < a := div_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  obtain ⟨c', hc', hcost⟩ := absorb_polynomial_cost ha f
  refine ⟨c', hc', ?_⟩
  intro n₀
  obtain ⟨L, hL⟩ := exists_fitting_order A b n₀
  obtain ⟨M, hM⟩ := hcost D e
  refine ⟨max L (max M 1), ?_⟩
  intro N hN
  have hL' := (le_max_left L (max M 1)).trans hN
  have hM' := ((le_max_left M 1).trans (le_max_right L (max M 1))).trans hN
  have hN' := ((le_max_right M 1).trans (le_max_right L (max M 1))).trans hN
  obtain ⟨n, hn, fits, hdim⟩ := hL N hL'
  have hcomp : rate a N ≤ rate c n := rate_reindex hc.le (by omega) hN' hk hdim
  exact ⟨n, hn, fits, fun s hs => hM N hM' s (hcomp.trans hs)⟩

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedVertexModel.lean
section

/-! # Numbering exactly the packet vertices incident at one group

For one packet and one of its two grouping symbols, the selected cube bit
is fixed. Insert this bit into the little-endian rank of the remaining
coordinates. Division and remainder recover the local rank and all physical
vertex numbers in that group occur exactly once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.VertexIndex

variable {n d blocks : ℕ}

/-- Little-endian index of the binary cube vertex. -/
def number {a : ℕ} : Vertex a ≃ Fin (2^a) := finFunctionFinEquiv

/-- Bit read from a product-alphabet label's little-endian word. -/
theorem digit_number {a b : ℕ} (u : Label a b) (i : Fin a) :
    (finFunctionFinEquiv u).val / b^i.val % b = (u i).val :=
  congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply u) i)

/-- Insert one digit at the binary place `scale`, preserving the other digits. -/
def insertBit (scale bit k : ℕ) := scale*(2*(k/scale)+bit) + k%scale

/-- Delete the binary digit at the given place. -/
def removeBit (scale k : ℕ) := scale*(k/scale/2) + k%scale

/-- The upper or lower alphabet symbol at the chosen grouping coordinate. -/
def groupSymbol (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) : Fin d :=
  if high then (p.1.1 i).val.2 else (p.1.1 i).val.1

/-- Reversing a packet flips just the first coordinate's grouping bit. -/
def ownerBit (i : Fin (n+1)) (orientation high : Bool) : Bool :=
  if i = 0 then xor high orientation else high

private theorem vertex_iff (p : Packet n d blocks) (v : Vertex (n+1)) (i : Fin (n+1)) (high : Bool) :
    vertexLabel p v i = groupSymbol p i high ↔ finTwoEquiv (v i) = ownerBit i p.1.2 high := by
  have h := (p.1.1 i).property.ne
  by_cases hi : i = 0
  · subst i
    cases high <;> cases hor : p.1.2 <;> cases hv : finTwoEquiv (v 0) <;>
      simp [vertexLabel, cornerBits, groupSymbol, ownerBit, hor, hv, h, h.symm]
  · cases high <;> cases hor : p.1.2 <;> cases hv : finTwoEquiv (v i) <;>
      simp [vertexLabel, cornerBits, groupSymbol, ownerBit, hi, hv, h, h.symm]

private theorem bool_injective : Function.Injective Bool.toNat := by decide

private theorem bit_toNat (v : Fin 2) : (finTwoEquiv v).toNat = v.val := by fin_cases v <;> rfl

private theorem mixed_lt {scale high low top : ℕ} (hl : low < scale) (hh : high < top) :
    scale*high + low < scale*top := by
  calc
    _ < scale*high+scale := Nat.add_lt_add_left hl _
    _ = scale*(high+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

private theorem high_count (i : Fin (n+1)) : 2^i.val * 2^(n-i.val) = 2^n := by
  rw [← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ n)]

/-- Inserting one bit preserves the full-vertex index bound. -/
theorem insert_lt (i : Fin (n+1)) (bit : Bool) (k : Fin (2^n)) :
    insertBit (2^i.val) bit.toNat k.val < 2^(n+1) := by
  have hs : 0 < 2^i.val := pow_pos (by decide) _
  have hk : k.val / 2^i.val < 2^(n-i.val) := (Nat.div_lt_iff_lt_mul hs).mpr (by
    simpa only [mul_comm (2^(n-i.val)), high_count i] using k.isLt)
  have hh : 2*(k.val/2^i.val)+bit.toNat < 2*(2^(n-i.val)) := by have := bit.toNat_le; omega
  calc
    _ < 2^i.val * (2 * (2^(n-i.val))) := mixed_lt (Nat.mod_lt _ hs) hh
    _ = _ := by rw [mul_left_comm, high_count, pow_succ']

private theorem remove_lt (i : Fin (n+1)) (v : Fin (2^(n+1))) : removeBit (2^i.val) v.val < 2^n := by
  have hs : 0 < 2^i.val := pow_pos (by decide) _
  have hh : v.val / 2^i.val < 2*(2^(n-i.val)) := (Nat.div_lt_iff_lt_mul hs).mpr (by
    rw [mul_assoc, mul_comm (2^(n-i.val)), high_count, ← pow_succ']; exact v.isLt)
  exact (mixed_lt (Nat.mod_lt v.val hs) (show v.val / 2^i.val / 2 < 2^(n-i.val) by omega)).trans_eq
    (high_count i)

private theorem insert_digit {s : ℕ} (hs : 0 < s) (b : Bool) (k : ℕ) :
    insertBit s b.toNat k / s % 2 = b.toNat := by
  simp only [insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs), add_zero, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by have := b.toNat_le; omega)

private theorem remove_insert {s : ℕ} (hs : 0 < s) (b : Bool) (k : ℕ) :
    removeBit s (insertBit s b.toNat k) = k := by
  simp only [removeBit, insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs), add_zero,
    Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt (show b.toNat < 2 by have := b.toNat_le; omega),
    Nat.mul_add_mod, Nat.mod_mod, Nat.div_add_mod]

private theorem insert_remove {s v : ℕ} (hs : 0 < s) {b : ℕ} (h : v/s % 2 = b) :
    insertBit s b (removeBit s v) = v := by
  simp only [← h, removeBit, insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs),
    add_zero, Nat.div_add_mod, Nat.mul_add_mod, Nat.mod_mod]

/-- The native integer loop index enumerates precisely the vertices of the
packet incident at one specified symbol of the grouping coordinate. -/
def owned (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) :
    Fin (2^n) ≃ {v : Vertex (n+1) // vertexLabel p v i = groupSymbol p i high} where
  toFun k :=
    let b := ownerBit i p.1.2 high
    let x : Fin (2^(n+1)) := ⟨insertBit (2^i.val) b.toNat k.val, insert_lt i b k⟩
    ⟨number.symm x, (vertex_iff p _ i high).mpr (by
      apply bool_injective
      rw [bit_toNat (number.symm x i), ← digit_number (b := 2) (number.symm x) i, show finFunctionFinEquiv (number.symm x) = x from number.apply_symm_apply x]
      exact insert_digit (pow_pos (by decide) _) _ _)⟩
  invFun v := ⟨removeBit (2^i.val) (number v.val).val, remove_lt i _⟩
  left_inv k := Fin.ext (by
    dsimp only
    rw [number.apply_symm_apply]
    exact remove_insert (pow_pos (by decide) _) _ _)
  right_inv v := by
    apply Subtype.ext
    apply number.injective
    simp only [number.apply_symm_apply]
    apply Fin.ext
    apply insert_remove (pow_pos (by decide) _)
    rw [show number v.val = finFunctionFinEquiv v.val from rfl, digit_number (b := 2) v.val i, ← bit_toNat (v.val i),
      (vertex_iff ..).mp v.property]

/-- The inserted index is the actual table ordinal of the owned vertex. -/
theorem number_owned (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) (k : Fin (2^n)) :
    (number ((owned p i high k).val)).val = insertBit (2^i.val) (ownerBit i p.1.2 high).toNat k.val :=
  congrArg Fin.val (number.apply_symm_apply _)

end Cube.Physical.VertexIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupChargeRoom.lean
section

/-! # Room for group communication at the rounded team scales

Rounding the packet capacity costs at most one block per ordered label pair.
The alphabet absorbs the fixed per-packet expansion and the number of teams,
while the exterior width absorbs the private description and the two possible literal fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Filter TeamScales

/-- One processor on one team already supplies half the real exterior scale. -/
theorem eventually_exterior_volume_lower {ξ : ℝ} (hξ : 0 < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R →
      (k : ℝ) ^ (1 - ξ) / 2 ≤ (exterior ξ r k * R : ℕ) := by
  filter_upwards [eventually_rpow_gap hξ 2] with k hk
  rw [Real.rpow_zero, mul_one] at hk
  have hfloor := Nat.lt_floor_add_one ((k : ℝ) ^ (1 - ξ))
  change _ < (width k (1 - ξ) : ℝ) + 1 at hfloor
  intro r R hr hR
  have hwidth : width k (1 - ξ) ≤ exterior ξ r k * R :=
    (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_mul_of_pos_right _ hR)
  exact le_trans (by linarith only [hk, hfloor] : (k : ℝ) ^ (1 - ξ) / 2 ≤ width k (1 - ξ))
    (by exact_mod_cast hwidth)

/-- The sum of the rounded physical capacities is at most five volume budgets. -/
theorem eventually_padded_charge {α ξ : ℝ} (hα : 0 < α) (a bc : ℕ) (hbc : 0 < bc)
    (hgap : 8 * α * a < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ W : ℝ, (k : ℝ) ^ (1 - ξ) / 2 ≤ W →
      let Z := (alphabet α k) ^ a
      ((blocksFor W bc Z * bc * Z ^ 2 : ℕ) : ℝ) ≤ 5 * W := by
  filter_upwards [eventually_labelCount_power hα a 2,
    eventually_rpow_gap hgap (2 * bc), eventually_ge_atTop 1] with k hZ hgapk hk
  intro W hW Z
  have hpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < alphabet α k := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hpos _)
  have hZpos : 0 < Z := pow_pos hd a
  have hWpos : 0 ≤ W := (by positivity : 0 ≤ (k : ℝ) ^ (1 - ξ) / 2).trans hW
  have hZ' : (Z : ℝ) ^ 2 ≤ (k : ℝ) ^ (8 * α * a) := by
    have he : 4 * α * a * (2 : ℕ) = 8 * α * a := by push_cast; ring
    rw [he] at hZ
    exact hZ
  have hround : (bc : ℝ) * Z ^ 2 ≤ W := by
    have h := (mul_le_mul_of_nonneg_left hZ' (by positivity : 0 ≤ 2 * (bc : ℝ))).trans hgapk
    linarith only [h, hW]
  have hp := (pairWidth_bounds hWpos hbc hZpos).2
  rw [pairWidth, Nat.mul_comm bc] at hp
  change ((blocksFor W bc Z * bc : ℕ) : ℝ) * Z ^ 2 < _ at hp
  rw [Nat.cast_mul, Nat.cast_pow]
  linarith only [hp, hround]

/-- Uniform thresholds for the coordinate fraction, single-group load, padded
volume and incoming data of a physical team schedule. -/
theorem eventually_group_charge_room {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α / 3)
    (a bc M : ℕ) (hbc : 0 < bc) (hgap : 8 * α * a < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R → (R : ℝ) ≤ (k : ℝ) ^ (2 * α) →
      let d := alphabet α k
      let W := exterior ξ r k * R
      (a : ℝ) / d ≤ 1 / 10 ^ 6 ∧ 1024 * (10 * (M + 1) + 4) * R ≤ d ∧
        blocksFor W bc (d ^ a) * bc * (d ^ a) ^ 2 ≤ 5 * W ∧
        ∀ width : ℕ, width ≤ 3 * R * r * literal α k → 4096 * width ≤ W := by
  have hext : 0 < 1 - ξ := lt_of_le_of_lt (by positivity) hgap
  let C : ℕ := 1024 * (10 * (M + 1) + 4)
  filter_upwards [eventually_rpow_gap (show 0 < 3 * α by positivity) (10 ^ 6 * (a : ℝ)),
    eventually_rpow_gap (show 2 * α < 3 * α by linarith) C,
    eventually_padded_charge hα a bc hbc hgap, eventually_exterior_volume_lower hext,
    eventually_literals_le hξ 12288, eventually_ge_atTop 1] with k ha hC hpad hW hdata hk
  intro r R hr hR hRmax d W
  have hceil : (k : ℝ) ^ (3 * α) ≤ d := Nat.le_ceil _
  have hd : 0 < (d : ℝ) := (Real.rpow_pos_of_pos (by exact_mod_cast hk) _).trans_le hceil
  rw [Real.rpow_zero, mul_one] at ha
  refine ⟨(div_le_iff₀ hd).mpr (by linarith only [ha, hceil]), ?_, ?_, ?_⟩
  · have h := (mul_le_mul_of_nonneg_left hRmax (Nat.cast_nonneg C)).trans (hC.trans hceil)
    exact_mod_cast h
  · exact_mod_cast hpad W (hW r R hr hR)
  · intro width hwidth
    calc
      4096 * width ≤ 4096 * (3 * R * r * literal α k) := Nat.mul_le_mul_left _ hwidth
      _ = (12288 * r * literal α k) * R := by ring
      _ ≤ W := Nat.mul_le_mul_right R (hdata r)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeCommonVolume.lean
section

/-! # One physical packet reservation for every terminal history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Finset Filter TeamScales

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [DecidableEq Cell]
    {A : Type*} [Fintype A] {N : Network D P bits} {cell : N.Site → Cell}
    {recv : A → Cell} {dataWidth : A → ℕ} {M Z : ℕ}

/-- Once the balancing inequality holds at a positive volume, it also holds
at a larger volume. Incidence at each actual cell stays bounded by the same M. -/
theorem PackedLabelBudget.enlarge {W X : ℝ} (budget : PackedLabelBudget N cell recv dataWidth W M Z)
    (positive : 0 < W) (room : W ≤ X) : PackedLabelBudget N cell recv dataWidth X M Z := by
  let t := X/W
  have ht : 1 ≤ t := (one_le_div positive).mpr room
  have nonneg : 0 ≤ t := zero_le_one.trans ht
  have eq : t*W = X := div_mul_cancel₀ X positive.ne'
  refine ⟨budget.cableVolume.trans (by gcongr),budget.dataVolume.trans room,
    budget.cableIncidence,budget.dataIncidence,?_⟩
  calc
    _ = t*((Z:ℝ)^2*(4*W*M) + Z*(W*M)) := by rw [← eq]; ring
    _ ≤ t*(W/(Z:ℝ)^2)^2 := mul_le_mul_of_nonneg_left budget.variance nonneg
    _ ≤ t^2*(W/(Z:ℝ)^2)^2 := mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg nonneg (sub_nonneg.mpr ht)]) (sq_nonneg _)
    _ = _ := by rw [← eq,mul_div_assoc,mul_pow]

/-- A common threshold gives the same reservation to every network and every
history at a fixed processor length. The genuine volume and incidence bounds
can come from a smaller initial budget, including an empty network. -/
theorem eventually_common_label_budget {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (gap : 24*α*a + 1/4 < 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R : ℕ), 1 ≤ r → 1 ≤ R →
      let X := (R*exterior ξ r n : ℕ)
      ∀ {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [DecidableEq Cell]
        {A : Type*} [Fintype A] {N : Network D P bits} {cell : N.Site → Cell}
        {recv : A → Cell} {width : A → ℕ} {M : ℕ} {W : ℝ},
        PackedLabelBudget N cell recv width W M (labelCount α a n) →
        W ≤ X → (M:ℝ) ≤ (n:ℝ)^(1/4:ℝ) →
        PackedLabelBudget N cell recv width X M (labelCount α a n) := by
  have pos : 0 < 1-ξ := (by positivity : 0 < 24*α*a+1/4).trans gap
  filter_upwards [eventually_balancing_slack hα a gap,eventually_exterior_volume_lower pos] with n slack volume
  intro r R hr hR X D P bits Cell eqCell A finiteA N cell recv width M W budget small incidence
  have lower : (n:ℝ)^(1-ξ)/2 ≤ X := by simpa only [X,Nat.mul_comm R] using volume r R hr hR
  exact ⟨budget.cableVolume.trans (by gcongr),budget.dataVolume.trans small,budget.cableIncidence,
    budget.dataIncidence,slack X M lower (Nat.cast_nonneg _) incidence⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupPacketFormat.lean
section

/-! # Fixed packet identities for group assignment over a field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open VPVNP VPVNP.MotifBase

universe u

/-- One admissible cube packet format, chosen before the processor length. -/
structure PacketFormat (F : Type u) [Field F] (n : ℕ) (η : ℝ) where
  /-- Width of a base antipodal word. -/
  b : ℕ
  /-- Number of supply-edge choices. -/
  h : ℕ
  /-- Number of copies of the packet tables. -/
  K : ℕ
  /-- Width of each selected supply edge. -/
  s : ℕ
  /-- The repeated block contains wires. -/
  blockPositive : 0 < h*b
  /-- There is a legal choice of the table copy. -/
  copiesPositive : 1 ≤ K
  /-- The packet implements the ordinary antipodal-wire identity over this field. -/
  identity : BaseIdentity F (@start n) (@stop n) Prod.fst head (fun _ => b) (onEdge s) K h
  /-- Fixed-width selector words fit the prescribed tolerance. -/
  selector : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ)
  /-- Each selected summand meets the cube-edge width estimate. -/
  width : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
    2*2^n*Real.sqrt (n+1)*(h*b : ℕ)

/-- The fixed shared-to-raw expansion bound used in the group histogram. -/
def PacketFormat.expansion {F : Type u} [Field F] {n : ℕ} {η : ℝ} (p : PacketFormat F n η) :=
  p.h*p.s+MotifWidths.selectorBits p.K (Fintype.card (Edge (n+1))) p.h+1

/-- The local expansion constant pays for every selected bit and its complete selector. -/
theorem PacketFormat.expansion_le {F : Type u} [Field F] {n : ℕ} {η : ℝ} (p : PacketFormat F n η) :
    p.h*p.s+MotifWidths.selectorBits p.K (Fintype.card (Edge (n+1))) p.h ≤
      p.expansion*(2^n*(p.h*p.b)) :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (by decide) _) p.blockPositive))

/-- A single power-of-two dimension and positive tolerance suffice for all
fields. Within each field, an admissible packet block can be chosen arbitrarily
large before specifying the native processor length. -/
theorem exists_packet_format :
    ∃ n k : ℕ, ∃ η : ℝ, n+1 = 2^k ∧ 0 < η ∧ 100*(2/Real.sqrt (n+1)+η) < 1/10^6 ∧
      ∀ (F : Type u) [Field F] (B : ℕ), ∃ p : PacketFormat F n η, B ≤ p.h*p.b := by
  obtain ⟨k,η,hη,rate⟩ := TeamScales.exists_cube_dimension
  let n := 2^k-1
  have dim : n+1 = 2^k := by have h := pow_pos (by decide : 0 < 2) k; dsimp only [n]; omega
  have dimR : (n : ℝ)+1 = (2 : ℝ)^k := by exact_mod_cast dim
  refine ⟨n,k,η,dim,hη,?_,?_⟩
  · rw [dimR,Real.sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg (by positivity),
      show -(1/(2:ℝ)) = -1/2 by ring]
    exact rate
  · intro F inst B
    obtain ⟨b,h,K,s,hB,hpos,hK,identity,selector,width⟩ := antipodal_wire_identity F n B η hη
    exact ⟨⟨b,h,K,s,hpos,hK,identity,selector,width⟩,hB⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewRow.lean
section

/-! # Four arithmetic candidates for a low-team exterior cable record

A candidate inspects the first or last position of a public site block. Its
other selector chooses the first or next block at the partner. All offsets
are computed from the two field starts and block endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

/-- Numerical fields for one position in the fixed four-slot exterior directory. -/
structure Row where
  /-- Only live candidates represent a shared cable. -/
  live : Bool
  /-- Processor owning both field ends. -/
  proc : ℕ
  /-- Rank of the other team in the low team's exterior field list. -/
  rank : ℕ
  /-- High team at the opposite end. -/
  partner : ℕ
  /-- Public site block at the high-team end. -/
  remote : ℕ
  /-- First bit in the shared field. -/
  first : ℕ
  /-- Length of the shared interval. -/
  width : ℕ
  deriving DecidableEq

/-- Field-relative bounds of the intersection of the two site blocks. -/
def bounds (A B g link site remote : ℕ) : ℕ × ℕ :=
  (max (site*g-A) (remote*g-B),min link (min (site*g+g-A) (remote*g+g-B)))

/-- Produce one sparse candidate without visiting any individual field bits
or enumerating the set of live cables. A repeated first/last field is emitted
only by the first probe. -/
def row (R r literal stride link g team site : ℕ) (right next : Bool) : Row :=
  let base := site*g
  let pos := base + if right then g-1 else 0
  let proc := pos/stride
  let col := pos%stride
  let rank := (col-literal)/link
  let A := proc*stride + literal + rank*link
  let B := proc*stride + literal + team*link
  let remote := (B+(base-A))/g + next.toNat
  let cut := bounds A B g link site remote
  let live := proc<r ∧ literal≤col ∧ rank<R ∧ team≤rank ∧
    (right=false ∨ ¬(A≤base ∧ base<A+link)) ∧ cut.1<cut.2
  ⟨decide live,proc,rank,rank+1,remote,cut.1,cut.2-cut.1⟩

/-- Closed expression for an actual cable's clipped endpoints. -/
theorem bounds_piece {F : Type} {start : F → Bool → ℕ} {g link : ℕ} (c : Pieces start g link) :
    bounds (start c.1 false) (start c.1 true) g link c.2.val.1 c.2.val.2 = pieceBounds start g c := rfl

/-- A block containing a field bit meets the field at one of its two probe positions. -/
theorem probe_mem {A g link site i : ℕ} (hg : 0 < g) (small : g ≤ link) (hi : i < link)
    (hit : (A+i)/g = site) :
    let base := site*g
    let right := decide (¬ (A≤base ∧ base<A+link))
    let x := base + if right then g-1 else 0
    A ≤ x ∧ x < A+link := by
  have h := (Nat.div_eq_iff hg).mp hit
  dsimp only
  split <;> rename_i hside
  · simp only [decide_eq_true_eq] at hside
    omega
  · simp only [decide_eq_true_eq,not_not] at hside
    omega

/-- Decoding the processor and exterior partner rank at a probe in its true
field returns the original ordinals. -/
theorem decode_probe {R r literal stride link : ℕ} (p : Fin r) (k : Fin R) (x : ℕ)
    (positive : 0 < link) (fit : literal+R*link ≤ stride)
    (mem : p.val*stride+literal+k.val*link ≤ x ∧ x < p.val*stride+literal+k.val*link+link) :
    x/stride = p.val ∧ literal ≤ x%stride ∧ (x%stride-literal)/link = k.val := by
  have hk := Nat.mul_le_mul_right link (Nat.succ_le_of_lt k.isLt)
  rw [Nat.succ_mul] at hk
  have hs : 0 < stride := by omega
  have hp : x/stride = p.val := (Nat.div_eq_iff hs).mpr (by omega)
  have hx := Nat.div_add_mod' x stride
  rw [hp] at hx
  refine ⟨hp,by omega,(Nat.div_eq_iff positive).mpr ?_⟩
  omega

/-- At a clipped local field the partner block is either the first or the next. -/
theorem remote_eq {A B g site i : ℕ} (hg : 0 < g) (hit : (A+i)/g = site) :
    (B+i)/g = (B+(site*g-A))/g ∨ (B+i)/g = (B+(site*g-A))/g+1 := by
  have ha := (Nat.div_eq_iff hg).mp hit
  let lo := site*g-A
  have low : lo ≤ i := by dsimp [lo]; omega
  have high : i < lo+g := by dsimp [lo]; omega
  have hd : i-lo < g := by omega
  have h := Packing.interval_two_blocks (B+lo) g g le_rfl ⟨i-lo,hd⟩
  dsimp only at h
  rwa [show B+lo+(i-lo) = B+i by omega] at h

/-- A raw slot whose intra-processor position lies at or after the literal
belongs to the link-sized field decoded by division. -/
theorem mem_decoded {literal stride link x : ℕ} (positive : 0 < link) (h : literal ≤ x%stride) :
    let A := (x/stride)*stride + literal + ((x%stride-literal)/link)*link
    A ≤ x ∧ x < A+link := by
  have hp := Nat.div_add_mod' x stride
  have hk := Nat.div_add_mod' (x%stride-literal) link
  have hm := Nat.mod_lt (x%stride-literal) positive
  omega

/-- The live interval test can be performed on an arbitrary candidate before
constructing its proof of occupancy. -/
theorem mem_bounds_iff {A B g link s t i : ℕ} (hg : 0 < g) (hi : i < link) :
    (bounds A B g link s t).1 ≤ i ∧ i < (bounds A B g link s t).2 ↔
      (A+i)/g = s ∧ (B+i)/g = t := by
  simp only [bounds,max_le_iff,lt_min_iff,Nat.div_eq_iff hg]
  omega

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometrySiteOrder.lean
section

/-! # Stable site order of padded public geometry records

The native sorting key consists of the physical site and the original row
ordinal. Consequently it keeps all records of one site in their original
order, even when several records carry identical payloads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteOrder

open scoped Classical

private def score {s M : ℕ} (tag : Fin M → Fin s) (i : Fin M) :=
  (tag i).val*(2*M) + i.val

private def bucket {s M : ℕ} (tag : Fin M → Fin s) (site : Fin s) :=
  (List.finRange M).filter fun i => decide (tag i = site)

private theorem higher_score {s M : ℕ} {tag : Fin M → Fin s} {i j : Fin M} (h : tag i < tag j) :
    score tag i < score tag j := by
  have hi := i.isLt
  calc
    score tag i < ((tag i).val+1)*(2*M) := by unfold score; rw [Nat.add_mul]; omega
    _ ≤ (tag j).val*(2*M) := Nat.mul_le_mul_right _ h
    _ ≤ score tag j := Nat.le_add_right _ _

private theorem score_injective {s M : ℕ} (tag : Fin M → Fin s) : Function.Injective (score tag) := by
  intro i j he
  have hi : i.val < 2*M := by have := i.isLt; omega
  have hj : j.val < 2*M := by have := j.isLt; omega
  apply Fin.ext
  simpa [score,Nat.add_mod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg (· % (2*M)) he

private theorem bucket_sorted {s M : ℕ} (tag : Fin M → Fin s) :
    ((List.finRange s).flatMap (bucket tag)).Pairwise (fun i j => score tag i < score tag j) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro site _
    apply ((List.pairwise_lt_finRange M).filter _).imp_of_mem
    intro i j hi hj h
    have hi' : tag i = site := by simpa [bucket] using (List.mem_filter.mp hi).2
    have hj' : tag j = site := by simpa [bucket] using (List.mem_filter.mp hj).2
    simp only [score,hi',hj',Nat.add_lt_add_iff_left]
    exact h
  · apply (List.pairwise_lt_finRange s).imp
    intro a b hab i hi j hj
    have hi' : tag i = a := by simpa [bucket] using (List.mem_filter.mp hi).2
    have hj' : tag j = b := by simpa [bucket] using (List.mem_filter.mp hj).2
    exact higher_score (hi' ▸ hj' ▸ hab)

/-- A genuine sorting permutation with the physical radix key enumerates
the same row IDs as the site-by-site stable grouping. -/
theorem sorted_ordinals {s M : ℕ} (tag : Fin M → Fin s) (π : Equiv.Perm (Fin M))
    (sorted : Monotone fun i => 2*(tag (π i)).val*M+(π i).val) :
    List.ofFn π = (List.finRange s).flatMap (fun t => (List.finRange M).filter fun i => decide (tag i = t)) := by
  let out := (List.finRange s).flatMap (bucket tag)
  have hstrict := bucket_sorted tag
  have hp : (List.ofFn π).Perm out := by
    apply (List.perm_ext_iff_of_nodup ?_ ?_).mpr
    · intro i
      have hin : i ∈ List.ofFn π := List.mem_ofFn.mpr ⟨π.symm i,π.apply_symm_apply i⟩
      have hout : i ∈ out := List.mem_flatMap.mpr ⟨tag i,List.mem_finRange _,by simp [bucket]⟩
      exact iff_of_true hin hout
    · rw [List.ofFn_eq_map]
      exact (List.nodup_finRange _).map π.injective
    · exact hstrict.imp (fun h he => by subst he; exact (lt_irrefl _ h))
  apply hp.eq_of_pairwise (le := fun i j => score tag i ≤ score tag j)
  · intro i j _ _ h₁ h₂
    exact score_injective tag (le_antisymm h₁ h₂)
  · apply List.pairwise_ofFn.mpr
    intro i j h
    simpa only [score,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using sorted h.le
  · exact hstrict.imp le_of_lt

/-- Carry any payload through the stable index sort, without needing it to be
comparable or injective. -/
theorem sorted_payloads {X : Type*} {s M : ℕ} (site : X → Fin s) (data : Fin M → X)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*(site (data (π i))).val*M+(π i).val) :
    List.ofFn (fun i => data (π i)) =
      (List.finRange s).flatMap fun t => (List.ofFn data).filter fun x => decide (site x = t) := by
  have h := congrArg (List.map data) (sorted_ordinals (fun i => site (data i)) π sorted)
  simpa only [List.map_ofFn,List.map_flatMap,List.ofFn_eq_map,List.filter_map,List.map_map,Function.comp_def] using h

end CellPacketGeometry.SiteOrder

end BorderVNP
end Computability
end OAI

end
