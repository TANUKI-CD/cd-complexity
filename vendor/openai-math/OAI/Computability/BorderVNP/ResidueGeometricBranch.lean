-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ResiduePinsQuantitative
import OAI.Computability.BorderVNP.CrossingCellBox
import OAI.Computability.BorderVNP.CubeLabelISAPassImage
import OAI.Computability.BorderVNP.CrossingSplitRate
import OAI.Computability.VPVNP.ParseIncidenceDefs
import OAI.Computability.BorderVNP.CubeFirstMinimum
import OAI.Computability.BorderVNP.CubeISAOwnedDigits
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import OAI.Computability.BorderVNP.BranchArithmetic
import OAI.Computability.BorderVNP.GeneratorNormalization
import OAI.Computability.BorderVNP.ResiduePinsBranch
import OAI.Computability.BorderVNP.PackedDeckEnergyRun

-- OAI/Computability/BorderVNP/ResidueSignedBranch.lean
section

/-!
# The boundary row for the signed family at a nonsingular arithmetic place

The power and nonzero pin are chosen at the branch before the physical
layouts, literals, and input pins. A place above the prescribed full table
coefficients supplies the Laurent specialization of every row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResidueBox ResiduePins Residue.JetRing Branch Module MvPolynomial IsLocalRing
open scoped Classical BigOperators

variable {Pin Wire Proc β E K : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] [Field K] [Algebra E K] [Algebra (Polynomial E) K]
  [IsScalarTower E (Polynomial E) K] [Algebra (FractionRing (Polynomial E)) K]
  [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) K]
  (V : ValuationSubring K) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
  [CharP V p] [CharP (ResidueField V) p] [Finite (ResidueField V)]
  [CharP E p] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Prime-field scalar action used to read the finite residue field. -/
noncomputable local instance residueScalars : Algebra (ZMod p) (ResidueField V) := ZMod.algebra _ _

/-- Quantitative residue action on the signed physical contraction, using the actual
finite-field chart equations and the original regularity/nonunit conditions at the place. -/
theorem signed_branch_rows (π : V) (hπ : Irreducible π) (t : Kˣ)
    (ht : (t : K) = algebraMap (Polynomial E) K Polynomial.X) (h0 : (t : K) ∈ V.nonunits)
    (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (x : Fin (parameterCount (2*(k+1)) k s) → K)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (hg : ∀ i, eval₂Hom (algebraMap E K) (fun j => j.elim (t : K) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det ≠ 0)
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L)
    (hy : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) ∈ V)
    (hc : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) -
      algebraMap (ZMod p) K (coeffVector (k+1)
        (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1)))) a) ∈ V.nonunits) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    ∃ u > 0, p^u ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧
      ∃ Ω : Index β (Fin h) H → ZMod p, (∃ j, Ω j ≠ 0) ∧
        ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) (i : Index β (Fin h) H),
        ∑ j, pinEntry (entryWeight p B H (p^u) (pow_pos (Fact.out : p.Prime).pos u) g)
          i j (numberedSubstituted E k s e layout pins) * Ω j =
          (signedContraction layout pins : ZMod p) * Ω i := by
  intro h S H
  let ρ := branchLaurentExpansion p π hπ K
  let φ := ρ.comp (algebraMap E K)
  let v := ρ ∘ x
  let c := coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1))))
  have hout (a) : 0 ≤ (eval₂Hom φ v (numberedTable E _ k s a)).order ∧
      (eval₂Hom φ v (numberedTable E _ k s a)).coeff 0 = algebraMap (ZMod p) (ResidueField V) (c a) := by
    have ha := completed_prime_output V p π hπ (c a) (hy a) (hc a)
    have hm := map_eval₂Hom (algebraMap E K) x ρ (numberedTable E _ k s a)
    change 0 ≤ (ρ (eval₂Hom (algebraMap E K) x _)).order ∧
      (ρ (eval₂Hom (algebraMap E K) x _)).coeff 0 = _ at ha
    rw [hm] at ha
    exact ha
  obtain ⟨_, u, hu, _, hbound, hfix, hΩ, ha⟩ := quantitative_residue_pins V p π hπ t ht h0 x hgen g hg hJ B L
  refine ⟨u, hu, hbound, hfix, _, hΩ, ?_⟩
  intro layout pins i
  exact numbered_signed_pinRow p k s e φ v B H L (p^u) (pow_pos (Fact.out : p.Prime).pos u)
    g _ ha layout pins hL (fun a => (hout a).1) (fun a => (hout a).2) i

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueBranchDiagonal.lean
section

/-!
# Contradiction at the completed arithmetic branch

The fixed Frobenius power and distinguished nonzero pin are selected before
the choice of any processor program or input layout. At least one live column
then differs from the assignment evaluator with its extra unit branch. This
is the algebraic contradiction at the end of §11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResiduePins ResidueBox Residue.JetRing Branch Module Matrix MvPolynomial IsLocalRing
open scoped BigOperators Matrix Classical

universe u

variable {Pin Wire Proc β E K : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] [Field K] [Algebra E K] [Algebra (Polynomial E) K]
  [IsScalarTower E (Polynomial E) K] [Algebra (FractionRing (Polynomial E)) K]
  [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) K]
  (V : ValuationSubring K) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
  [CharP V p] [CharP (ResidueField V) p] [Finite (ResidueField V)]
  [CharP E p] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Every layout and term expansion, chosen after the distinguished pin, is
incompatible with the proposed column identity (11.3) for all live pins. -/
theorem branch_excludes_unit_evaluator (π : V) (hπ : Irreducible π) (t : Kˣ)
    (ht : (t : K) = algebraMap (Polynomial E) K Polynomial.X) (h0 : (t : K) ∈ V.nonunits)
    (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (x : Fin (parameterCount (2*(k+1)) k s) → K)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (hg : ∀ i, eval₂Hom (algebraMap E K) (fun j => j.elim (t : K) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det ≠ 0)
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L)
    (hy : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) ∈ V)
    (hc : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) -
      algebraMap (ZMod p) K (coeffVector (k+1)
        (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1)))) a) ∈ V.nonunits) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index β (Fin h) H
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  intro h S H I
  obtain ⟨r, hr, hbound, hfix, Ω, ⟨star, hstar⟩, hrow⟩ :=
    signed_branch_rows (Pin := Pin) (Wire := Wire) V p π hπ t ht h0 k s e x hgen g hg hJ B L hL hy hc
  refine ⟨r, hr, hbound, hfix, Ω, star, hstar, ?_⟩
  intro layout encode Path _ μ a hex
  by_contra! hcol
  exact incompatible_assignment_evaluator
    (entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g)
    star Ω (fun j => (signedContraction layout (encode j) : ZMod p)) hstar
    (fun i => numberedSubstituted E k s e layout (encode i)) μ a hex
    (fun i => hrow layout (encode i) i) hcol

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFusionRate.lean
section

/-!
# The width of the fused cut

The ceiling in the number of base-`2^m` ports accounts for the entire cut,
including the sequence of mode labels and the occupation state at energy
`D H`. The proof bounds the mode overhead while allowing the number of
directions to grow with the wire width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter
open scoped Topology

/-- Number of base-`2^m` ports used for the padded cut index on PDF page 12. -/
noncomputable def bridgePorts (m d : ℕ) : ℕ :=
  ⌈((d : ℝ) * Real.logb 2 (2 * (leastEnergy m : ℝ)) +
    Real.logb 2 (stateCountAt (d * leastEnergy m))) / m⌉₊

private theorem mode_overhead :
    Tendsto (fun m : ℕ => Real.logb 2 (2 * (leastEnergy m:ℝ)) / Real.sqrt m) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (leastEnergy m:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).mpr leastEnergy_atTop
  have hp := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp ht
  have hpl := hp.div_const (Real.log 2)
  rw [zero_div] at hpl
  have hroot (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (Real.sqrt x) = x^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    norm_num
  have hu : Tendsto (fun m : ℕ => 1 / Real.sqrt (Real.sqrt (leastEnergy m))) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp ht))
  have hv := leastEnergy_sqrt_rate.sqrt
  have hz := (hu.add hpl).mul hv
  simp only [zero_add, zero_mul] at hz
  apply hz.congr fun m => ?_
  have hH : (0:ℝ) < leastEnergy m := by exact_mod_cast (leastEnergy_spec m).1
  have hhs : Real.sqrt (Real.sqrt (leastEnergy m:ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hH)).ne'
  simp only [Function.comp_apply, Real.sqrt_div (Real.sqrt_nonneg _),
    Real.logb, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hH.ne']
  rw [← hroot _ hH.le]
  field_simp

/-- The encoded cut has asymptotically one square root of the direction
count in ports. This also allows any diverging number of directions
eventually bounded by the bit width. -/
theorem bridgePorts_limit {D : ℕ → ℕ} (hD : Tendsto D atTop atTop)
    (hsub : ∀ᶠ m : ℕ in atTop, D m ≤ m) :
    Tendsto (fun m : ℕ => (bridgePorts m (D m) : ℝ) / Real.sqrt (D m)) atTop (𝓝 1) := by
  have hprod := hD.atTop_mul_atTop leastEnergy_atTop
  have hcount := (stateCountAt_limit.comp hprod).mul leastEnergy_sqrt_rate
  rw [mul_inv_cancel₀ countExponent_pos.ne'] at hcount
  have hstate : Tendsto (fun m : ℕ =>
      Real.logb 2 (stateCountAt (D m * leastEnergy m)) / m / Real.sqrt (D m)) atTop (𝓝 1) := by
    apply hcount.congr'
    filter_upwards [hD.eventually_gt_atTop 0] with m hd
    have hH : (0:ℝ) < leastEnergy m := by exact_mod_cast (leastEnergy_spec m).1
    have hs := (Real.sqrt_pos.mpr hH).ne'
    simp only [Function.comp_apply, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp
  have hmode : Tendsto (fun m : ℕ =>
      D m * Real.logb 2 (2 * (leastEnergy m:ℝ)) / m / Real.sqrt (D m)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ mode_overhead
    · filter_upwards with m
      have h1 : 1 ≤ 2 * (leastEnergy m : ℝ) := by exact_mod_cast
        (show 1 ≤ 2 * leastEnergy m by have := (leastEnergy_spec m).1; omega)
      positivity [Real.logb_nonneg (by norm_num : (1:ℝ) < 2) h1]
    · filter_upwards [hsub, hD.eventually_gt_atTop 0] with m hm hd
      have hd' : 0 < (D m : ℝ) := by exact_mod_cast hd
      have hm' : 0 < (m:ℝ) := by exact_mod_cast (hd.trans_le hm)
      have hle := Real.sqrt_le_sqrt (show (D m:ℝ) ≤ m by exact_mod_cast hm)
      have h1 : 1 ≤ 2 * (leastEnergy m : ℝ) := by exact_mod_cast
        (show 1 ≤ 2 * leastEnergy m by have := (leastEnergy_spec m).1; omega)
      have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) h1
      have hs := Real.sqrt_pos.mpr hd'
      have hmpos := Real.sqrt_pos.mpr hm'
      rw [div_le_div_iff₀ hs hmpos, div_mul_eq_mul_div, div_le_iff₀ hm']
      have h := mul_le_mul_of_nonneg_right hle (mul_nonneg (mul_nonneg hs.le hmpos.le) hl)
      nlinarith only [h,
        Real.sq_sqrt hd'.le, Real.sq_sqrt hm'.le,
        congrArg (fun x => x * Real.logb 2 (2*(leastEnergy m:ℝ)) * Real.sqrt m)
          (Real.sq_sqrt hd'.le),
        congrArg (fun x => x * Real.logb 2 (2*(leastEnergy m:ℝ)) * Real.sqrt (D m))
          (Real.sq_sqrt hm'.le)]
  let raw (m : ℕ) := (D m * Real.logb 2 (2 * (leastEnergy m:ℝ)) +
    Real.logb 2 (stateCountAt (D m * leastEnergy m))) / m
  have hraw : Tendsto (fun m => raw m / Real.sqrt (D m)) atTop (𝓝 1) := by
    simpa only [raw, add_div, zero_add] using hmode.add hstate
  have hinv : Tendsto (fun m : ℕ => 1 / Real.sqrt (D m)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hD))
  have hupper := hraw.add hinv
  rw [add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hraw hupper
  · filter_upwards with m
    exact div_le_div_of_nonneg_right (Nat.le_ceil (raw m)) (Real.sqrt_nonneg _)
  · filter_upwards [hraw.eventually_const_lt (by norm_num : (0:ℝ) < 1)] with m hm
    change _ ≤ raw m / _ + 1 / _
    rw [← add_div]
    have hp : 0 ≤ raw m := by
      by_contra! h
      exact hm.not_ge (div_nonpos_of_nonpos_of_nonneg h.le (Real.sqrt_nonneg _))
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hp).le (Real.sqrt_nonneg _)

/-- The fused cut at `D = ⌊c₀ √m⌋` meets the numerical hypothesis used to
move a junction in §4.4. -/
theorem bridgePorts_eventual {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ m : ℕ in atTop, (bridgePorts m (directions c₀ m):ℝ) ≤
      21/20 * Real.sqrt (directions c₀ m) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (directions c₀) atTop atTop := tendsto_nat_floor_atTop.comp (hs.const_mul_atTop hc)
  have hm : ∀ᶠ m : ℕ in atTop, directions c₀ m ≤ m := by
    filter_upwards [hs.eventually_ge_atTop c₀] with m h
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      (directions c₀ m:ℝ) ≤ c₀ * Real.sqrt m := Nat.floor_le (mul_nonneg hc.le (Real.sqrt_nonneg _))
      _ ≤ _ := by simpa only [Function.comp_apply, Real.mul_self_sqrt (Nat.cast_nonneg m)] using
        mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (m:ℝ))
  filter_upwards [(bridgePorts_limit hd hm).eventually_lt_const (by norm_num : (1:ℝ) < 21/20),
    hd.eventually_gt_atTop 0] with m h hpos
  exact ((div_lt_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hpos))).mp h).le

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingInputFit.lean
section

/-!
# Fitting signed crossing programs into the universal clocked input

The query interpreter accepts a literal program prefix, fixed padding and payload at
every length above its resource estimate. A polynomial bound in the alphabet
cardinality `q=2^m` therefore permits one positive constant `c₁` in `m=⌊c₁ log₂ n⌋`,
uniformly over the choice of side and its coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

/-- The bit width grows without bound along the selected input lengths. -/
theorem tendsto_width {c : ℝ} (hc : 0 < c) : Tendsto (width c) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp (((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hc)

/-- The full table of initial wire labels can be stored using only polynomially
many entries in the fresh wire alphabet. Final occupation states use the rank circuit
instead, since their energy is the much larger `D H`. -/
theorem eventually_initial_table_le :
    ∀ᶠ m : ℕ in atTop, stateCountAt (leastEnergy m) ≤ (2^m)^2 ∧ 2 * leastEnergy m ≤ 2^m := by
  have hlim := (stateCountAt_limit.comp leastEnergy_atTop).mul leastEnergy_sqrt_rate
  rw [mul_inv_cancel₀ countExponent_pos.ne'] at hlim
  filter_upwards [hlim.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
    eventually_gt_atTop (0 : ℕ)] with m h hm
  have hs : Real.sqrt (leastEnergy m) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast (leastEnergy_spec m).1)).ne'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have he : Real.logb 2 (stateCountAt (leastEnergy m)) / m < 2 := by
    simpa only [Function.comp_apply, div_mul_div_cancel₀ hs] using h
  have hq : (0 : ℝ) < stateCountAt (leastEnergy m) := by exact_mod_cast VPVNP.Crossing.cutoffCount_pos _
  have hl := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hq).mp
    ((div_lt_iff₀ hm').mp he).le
  have hb : stateCountAt (leastEnergy m) ≤ (2^m)^2 := by
    rw [mul_comm (2 : ℝ), ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast,
      pow_mul] at hl
    exact_mod_cast hl
  refine ⟨hb, ?_⟩
  have hc := (leastEnergy_spec m).2.trans_le hb
  rw [pow_two] at hc
  exact le_of_lt (Nat.lt_of_mul_lt_mul_right hc)

/-- An eventual exponential bound on input bits as a function of the width can be
paid at the single source length `n`, with a constant fixed before `n`. -/
theorem fits_source_length {bits : ℕ → ℕ} {a : ℕ}
    (hbits : ∀ᶠ m : ℕ in atTop, bits m ≤ 2^(a*m)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, bits (width c n) ≤ n := by
  let c : ℝ := 1 / (a+1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) a]
  refine ⟨c, hc, hc1, ?_⟩
  filter_upwards [(tendsto_width hc).eventually hbits, eventually_ge_atTop (1 : ℕ)] with n h hn
  apply h.trans
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let x := Real.logb 2 n
  have hx : 0 ≤ x := Real.logb_nonneg (by norm_num) hn'
  have hm : (width c n : ℝ) ≤ c*x := Nat.floor_le (mul_nonneg hc.le hx)
  have ha : (a : ℝ) * c ≤ 1 := by
    dsimp [c]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hcap : (a : ℝ) * width c n ≤ x := by
    calc
      _ ≤ a * (c*x) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg a)
      _ ≤ 1*x := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha hx
      _ = _ := one_mul _
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hcap
  change (2 : ℝ)^((a : ℝ) * width c n) ≤ 2^(Real.logb 2 n) at hpow
  rw [Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hn'),
    ← Nat.cast_mul, Real.rpow_natCast] at hpow
  exact_mod_cast hpow

/-- A polynomial bound on the prefix and free bits in `q` gives the uniform choice of
`c₁` required on PDF page 12. This applies to any uniform upper bound for the side programs. -/
theorem fits_source_length_of_polynomial {f bits : ℕ → ℕ}
    (hf : VPVNP.PolynomiallyBounded f) (hbits : ∀ᶠ m : ℕ in atTop, bits m ≤ f (2^m)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, bits (width c n) ≤ n := by
  obtain ⟨A,d,N,h⟩ := hf
  apply fits_source_length (a := d+1)
  filter_upwards [hbits, eventually_ge_atTop (max A N)] with m hm hmax
  have hpower : m ≤ 2^m := (Nat.lt_two_pow_self).le
  have hA : A ≤ 2^m := ((le_max_left ..).trans hmax).trans hpower
  have hN : N ≤ 2^m := ((le_max_right ..).trans hmax).trans hpower
  calc
    _ ≤ A * (2^m)^d := hm.trans (h _ hN)
    _ ≤ 2^m * (2^m)^d := Nat.mul_le_mul_right _ hA
    _ = _ := by rw [← pow_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm d m, pow_add, Nat.mul_comm]

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/Rate.lean
section

/-!
# The rate and characteristic quantifiers in Theorem 1.1

The absolute coefficient comes from the two rounded scales in §4. A single
small circuit at a sufficiently large length supplies a fixed shortening, to
which the stretch lemma can then be applied at *all* sufficiently large lengths.
The field extension argument in §2.1 subsequently transfers a single threshold
to every field in the chosen characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Rate
universe u

open Filter
open BorderVNP.Crossing

/-- The exponent coefficient after allowing for both floors in the §4 construction. -/
noncomputable def crossingConstant (c₀ c₁ c₂ : ℝ) : ℝ :=
  c₂ * (Real.sqrt (c₀ / 2) * (c₁ / 2) ^ (5 / 4 : ℝ))

/-- The rate coefficient depends only on the absolute constants chosen for §4. -/
theorem crossingConstant_pos {c₀ c₁ c₂ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    0 < crossingConstant c₀ c₁ c₂ := by
  unfold crossingConstant
  positivity

/-- The last paragraph of §4.4. The stretch exponent may depend on the shortening
selected at one exceptional length. The final coefficient depends only on the
parameters of the crossing, even if the threshold depends on the characteristic. -/
theorem eventual_rate_of_single_shortening {c₀ c₁ c₂ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁)
    (h₂ : 0 < c₂) (s : ℕ → ℕ) (shortening : Prop)
    (small : ∀ᶠ n : ℕ in atTop,
      (s n : ℝ) ≤ (2 : ℝ) ^ (c₂ * (width c₁ n * Real.sqrt (directions c₀ (width c₁ n)))) →
        shortening)
    (stretch : shortening → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ s n) :
    ∀ᶠ n : ℕ in atTop, rate (crossingConstant c₀ c₁ c₂) n ≤ s n := by
  apply eventually_large_of_stretch
  intro hbad
  apply stretch
  obtain ⟨n, hn, hc, hw⟩ := (hbad.and_eventually (small.and (width_sqrt_directions h₀ h₁))).exists
  apply hc
  apply hn.le.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [crossingConstant, mul_assoc]
  exact mul_le_mul_of_nonneg_left hw.1 h₂.le

/-- A positive coefficient in the logarithmic rate beats every fixed polynomial
exponent. In particular it also excludes polynomial size with an arbitrary
multiplicative constant and length cutoff. -/
theorem superpolynomial_of_rate {c : ℝ} (hc : 0 < c) {s : ℕ → ℕ}
    (h : ∀ᶠ n : ℕ in atTop, rate c n ≤ s n) : VPVNP.EventuallySuperpolynomial s := by
  intro C _
  apply eventually_atTop.1
  filter_upwards [eventually_atTop.2 (eventually_pow_lt_rate hc C), h] with n hp hs
  exact_mod_cast hp.trans_le hs

/-- An explicit VNP family with the component rate separates VNP from the usual
full-coefficient border VP class on the same variable types. -/
theorem vnp_not_subset_of_rate {F : Type*} [Field F] {X : ℕ → Type} [∀ n, Fintype (X n)]
    (p : VPVNP.Family F X) (d : ℕ → ℕ) (hp : VPVNP.IsVNP p) {c : ℝ} (hc : 0 < c)
    (hsize : ∀ᶠ n : ℕ in atTop, rate c n ≤ borderSize (d n) (p n)) :
    ¬ {g : VPVNP.Family F X | VPVNP.IsVNP g} ⊆ {g | IsBorderVP g} := by
  intro incl
  exact not_isBorderVP_of_eventual_size (superpolynomial_of_rate hc hsize) (incl hp)

/-- Scalar extension gives a threshold for each characteristic before the field
is quantified. Ground estimates suffice over the rationals and the prime fields. -/
theorem uniform_of_prime_fields {σ : ℕ → Type*} (f : ∀ n, MvPolynomial (σ n) ℤ)
    (d : ℕ → ℕ) (c : ℝ)
    (zero : ∀ᶠ n : ℕ in atTop,
      rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom ℚ) (f n)))
    (prime : ∀ q : ℕ, ∀ hq : q.Prime, letI : Fact q.Prime := ⟨hq⟩
      ∀ᶠ n : ℕ in atTop,
        rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom (ZMod q)) (f n))) :
    ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Type u) [Field F] [CharP F q],
      rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom F) (f n)) := by
  intro q
  have lift (K : Type) [Field K] [CharP K q]
      (h : ∀ᶠ n : ℕ in atTop,
        rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom K) (f n))) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Type u) [Field F] [CharP F q],
        rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom F) (f n)) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine ⟨N, fun n hn F _ _ => ?_⟩
    rw [← borderSize_intCast_eq (K := K) (F := F) q (d n) (f n)]
    exact hN n hn
  by_cases hz : q = 0
  · subst q
    exact lift ℚ zero
  by_cases hp : q.Prime
  · let : Fact q.Prime := ⟨hp⟩
    exact lift (ZMod q) (prime q hp)
  · refine ⟨0, fun _ _ F _ _ => ?_⟩
    exact ((CharP.char_is_prime_or_zero F q).elim hp hz).elim

end Rate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveEvaluation.lean
section

/-!
# The affine equations on the constructed function field

The same parameter in the base field and in the evaluated affine coordinates
gives the original polynomial equations and their Jacobian on the branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Residue.JetRing

variable {K L σ : Type*} [Field K] [Field L]

/-- The generic row is the coefficient embedding of the equation with its
distinguished variable transferred to the univariate coefficient ring. -/
theorem genericRow_parameter (p : MvPolynomial (Option σ) K) :
    genericRow p = map (algebraMap (Polynomial K) (DeformationField K)) (optionEquivRight K σ p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [genericRow, eval₂Hom_C, RingHom.comp_apply, optionEquivRight_C, map_C]
    exact congrArg C (IsScalarTower.algebraMap_apply K (Polynomial K) (DeformationField K) c)
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, hp, map_mul, map_mul]
    cases j <;> simp only [genericRow, eval₂Hom_X', optionEquivRight_X_none,
      optionEquivRight_X_some, Option.elim_some, Option.elim_none, map_X, map_C]

/-- Evaluating a generic row in any extension of the rational parameter field
agrees with ordinary evaluation of the full affine equation. -/
theorem genericRow_eval [Algebra (DeformationField K) L] (x : σ → L) (p : MvPolynomial (Option σ) K) :
    let φ := (algebraMap (DeformationField K) L).comp (algebraMap (Polynomial K) (DeformationField K))
    aeval x (genericRow p) = eval₂Hom (φ.comp Polynomial.C) (fun i => i.elim (φ Polynomial.X) x) p := by
  intro φ
  rw [genericRow_parameter, aeval_def, eval₂_map]
  exact eval_parameter_coefficients φ x p

/-- The chart parameter and original affine parameters satisfy the equations
with invertible Jacobian in the function field of the constructed branch. -/
theorem branch_affine_equations {h : ℕ} {I : Type*} {Y : I → MvPolynomial (Fin h) K}
    {c : I → K} {g : Fin h → MvPolynomial (Option (Fin h)) K}
    (B : GeometricBranch Y c (fun i => genericRow (g i))) :
    let φ := (algebraMap (DeformationField K) B.L).comp (algebraMap (Polynomial K) (DeformationField K))
    let v := eval₂Hom (φ.comp Polynomial.C) (fun i : Option (Fin h) => i.elim (φ Polynomial.X) B.x)
    (∀ i, v (g i) = 0) ∧ v (boxJacobian g) ≠ 0 := by
  intro φ v
  have ev (p : MvPolynomial (Option (Fin h)) K) : aeval B.x (genericRow p) = v p :=
    genericRow_eval B.x p
  refine ⟨fun i => (ev _).symm.trans (B.root i), ?_⟩
  change eval₂Hom _ _ (boxJacobian g) ≠ 0
  rw [eval_boxJacobian]
  have mat : chartJacobian (φ.comp Polynomial.C) (fun i : Option (Fin h) => i.elim (φ Polynomial.X) B.x) g =
      Matrix.of fun i j => aeval B.x (pderiv j (genericRow (g i))) := by
    ext i j
    change v (pderiv (some j) (g i)) = aeval B.x (pderiv j (genericRow (g i)))
    rw [← ev, genericRow_parameter, genericRow_parameter, pderiv_map, parameter_pderiv]
  rw [mat]
  exact B.jacobian

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueGeometricBranch.lean
section

/-!
# Applying the residue diagonal to the geometric branch of Proposition 9.2

The affine time coordinate and Jacobian are recovered from the generic
equations over `E(t)`. The discrete place provides its own uniformizer
and preserves the original prime-field boundary values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Residue ResidueBox ResiduePins Residue.JetRing Module Matrix MvPolynomial IsLocalRing
open scoped BigOperators Matrix Classical

universe u

variable {Pin Wire Proc β E : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]

/-- The genuine arithmetic branch constructed for the entire signed table yields
a uniformly bounded Frobenius power and a nonzero pin acting on every signed row. These are
chosen before every subsequent layout, input encoding, and term expansion. -/
theorem geometric_branch_rows (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (g i)))
    [Finite (ResidueField branch.place)]
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index β (Fin h) H
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ Ω : I → ZMod p, (∃ j, Ω j ≠ 0) ∧
        ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) (i : I),
        ∑ j, pinEntry (entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g)
          i j (numberedSubstituted E k s e layout pins) * Ω j =
          (signedContraction layout pins : ZMod p) * Ω i := by
  let F := DeformationField E
  let K := branch.L
  let V := branch.place
  let ψ := (algebraMap F K).comp (algebraMap (Polynomial E) F)
  let : Algebra (Polynomial E) K := ψ.toAlgebra
  let : IsScalarTower (Polynomial E) F K := .of_algebraMap_eq fun _ => rfl
  have he : ψ.comp Polynomial.C = algebraMap E K := by
    apply RingHom.ext
    intro a
    change algebraMap F K (algebraMap (Polynomial E) F (algebraMap E (Polynomial E) a)) = _
    rw [← IsScalarTower.algebraMap_apply E (Polynomial E) F, ← IsScalarTower.algebraMap_apply E F K]
  let : IsScalarTower E (Polynomial E) K := .of_algebraMap_eq fun a => (RingHom.congr_fun he a).symm
  let : CharP K p := charP_of_injective_ringHom (algebraMap E K).injective p
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  let : IsDiscreteValuationRing V := branch.discrete
  let coeff : E →+* V := (algebraMap E K).codRestrict V.toSubring
    (finite_constants_regular (algebraMap E K) V)
  let : CharP V p := charP_of_injective_ringHom coeff.injective p
  let : CharP (ResidueField V) p := charP_of_injective_ringHom ((residue V).comp coeff).injective p
  let : Finite (ResidueField V) := inferInstanceAs (Finite (ResidueField branch.place))
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hψ : Function.Injective ψ := (algebraMap F K).injective.comp (IsFractionRing.injective _ _)
  let t : Kˣ := Units.mk0 (ψ Polynomial.X) ((map_ne_zero_iff ψ hψ).mpr Polynomial.X_ne_zero)
  obtain ⟨hg,hJ⟩ := branch_affine_equations branch
  change ∀ i, eval₂Hom (ψ.comp Polynomial.C) (fun j => j.elim (t : K) branch.x) (g i) = 0 at hg
  change eval₂Hom (ψ.comp Polynomial.C) (fun j => j.elim (t : K) branch.x) (boxJacobian g) ≠ 0 at hJ
  rw [he] at hg hJ
  rw [eval_boxJacobian] at hJ
  apply signed_branch_rows V p π hπ t rfl branch.parameter_zero k s e
    branch.x branch.generates g hg hJ B L hL
  · exact fun i => (branch.outputs i).1
  · intro i
    have hc := (branch.outputs i).2
    change eval₂ (algebraMap E K) branch.x (numberedTable E _ k s i) -
      algebraMap E K ((Int.castRingHom E) ((rename e (Pstar (k+1))).coeff i.val)) ∈ V.nonunits at hc
    have hh (z : ℤ) : algebraMap E K (Int.castRingHom E z) =
        algebraMap (ZMod p) K (Int.castRingHom (ZMod p) z) := RingHom.congr_fun
      (Subsingleton.elim ((algebraMap E K).comp (Int.castRingHom E))
        ((algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)))) z
    simpa only [coeffVector, coeff_map, hh] using hc

/-- The genuine arithmetic branch constructed for the entire signed table yields
a uniformly bounded Frobenius power and a distinguished nonzero pin. These are
chosen before every subsequent layout, input encoding, and term expansion. -/
theorem geometric_branch_excludes_unit_evaluator (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (g i)))
    [Finite (ResidueField branch.place)]
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index β (Fin h) H
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  intro h S H I
  obtain ⟨r, hr, hbound, hfix, Ω, ⟨star, hstar⟩, hrow⟩ :=
    geometric_branch_rows (Pin := Pin) (Wire := Wire) p k s e g branch B L hL
  refine ⟨r, hr, hbound, hfix, Ω, star, hstar, ?_⟩
  intro layout encode Path _ μ a hex
  by_contra! hcol
  exact incompatible_assignment_evaluator
    (entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g)
    star Ω (fun j => (signedContraction layout (encode j) : ZMod p)) hstar
    (fun i => numberedSubstituted E k s e layout (encode i)) μ a hex
    (fun i => hrow layout (encode i) i) hcol

end Diagonal

end BorderVNP
end Computability
end OAI

end
