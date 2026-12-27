-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.NonTreePlane
import OAI.LinearAlgebra.SpectralBooks.IndependentSetPadding
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementNewWeightPadding
import OAI.LinearAlgebra.SpectralBooks.PlanarBookConstruction
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramActionBits

-- OAI/LinearAlgebra/SpectralBooks/PlaneGridContradiction.lean
section

/-!
# The circuit contradiction on independent-set grids

The Tree lower bound is on degree-component border circuit size. The network
upper bound is on exact circuits for the same grid polynomial. We use the
actual straight-line program and Zariski-closure definitions to pass between
them, and iterate a single-step table compression to obtain the upper bound.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Filter MvPolynomial

noncomputable section

/-- An exact program bounds the degree-component border size over an infinite
field, in particular over the algebraic closure of its prime field. -/
theorem degreeBorderSize_le_program {F σ : Type*} [Field F] [Infinite F]
    (d : ℕ) {r : ℕ} (p : Program F σ r) (o : Fin r) :
    degreeBorderSize d (registerPolynomial p o) ≤ p.cost := by
  apply (degreeBorderSize_le_iff ..).mpr
  apply (circuitClosure_map_iff (K := F) (L := AlgebraicClosure F) d p.cost _).mpr
  exact zeroLocus_vanishingIdeal_le _ ⟨r, p, o, le_rfl, rfl⟩

/-- The remaining local input to the planar upper bound. The cost function
bounds the scalar network contraction after pinning local entries. A step
computes the next collection of tables, whose entries can be reused. -/
structure GridTableCompression (a : ℕ) where
  cost : ℕ → ℕ → ℝ
  pinConstant : ℝ
  gateConstant : ℝ
  widthConstant : ℝ
  pin_nonneg : 0 ≤ pinConstant
  gate_nonneg : 0 ≤ gateConstant
  width_nonneg : 0 ≤ widthConstant
  finalCost : ∀ w : ℕ, 0 < w → cost 1 w ≤ (2:ℝ)^(gateConstant * (w + Real.log 2))
  step : ∀ n w : ℕ, 1 < n → 0 < w → ∃ w' : ℕ, 0 < w' ∧
    (w':ℝ) ≤ 10*w + widthConstant * Real.log (2*n) ∧
    cost n w ≤ (2:ℝ)^(gateConstant * (w + Real.log (2*n))) + cost (max 1 (n/a)) w'

/-- In the Tree phase, compression of the pinned grids and the stretched
exponential border lower bound on their graph polynomials are incompatible.
The two external inputs are the local table compression with circuits on the
grids, and the border lower bound from the circuit dichotomy. -/
theorem independentSetGrid_contradiction {F : Type*} [Field F] [Infinite F]
    (m k : ℕ → ℕ) (E : (n : ℕ) → Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in atTop, m n + k n = n)
    (compress : ∀ a : ℕ, 2 ≤ a → ∃ b : GridTableCompression a,
      ∀ᶠ n : ℕ in atTop, ∃ W : ℕ, 0 < W ∧
        (W:ℝ) ≤ b.widthConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ)) ∧
        ∃ (r : ℕ) (p : Program F ((Fin (m n) ⊕ Fin (k n)) × Bool) r) (o : Fin r),
          registerPolynomial p o = IndependentSetGrid.contraction (E n)
            (fun i s => X (Sum.inl i,s)) (fun _ _ => 1)
            (fun j s => X (Sum.inr j,s)) (fun _ _ => 1) ∧
          (p.cost : ℝ) ≤ (2:ℝ)^(b.pinConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ))) +
            b.cost (m n * k n + 2*n) W)
    {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^δ))
      (IndependentSetGrid.polynomial (R := F) (E n))) : False := by
  let N (n : ℕ) := m n * k n + 2*n
  let size (n : ℕ) := degreeBorderSize n (IndependentSetGrid.polynomial (R := F) (E n))
  apply grid_circuit_size_bounds_incompatible N size size _ (Eventually.of_forall fun _ => le_rfl) _ hδ lower
  · filter_upwards [order, eventually_ge_atTop 1] with n h hn
    exact ⟨by dsimp [N]; positivity, bipartite_grid_size_le h⟩
  · intro a ha
    obtain ⟨b, hgrid⟩ := compress a ha
    let C := 10 / Real.log 2 + b.gateConstant * (20*b.widthConstant + 1)
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hC : 0 < C := add_pos_of_pos_of_nonneg (div_pos (by norm_num) hlog)
      (mul_nonneg b.gate_nonneg (by linarith [b.width_nonneg]))
    refine ⟨C + b.pinConstant + (Real.log 2)⁻¹,
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hC b.pin_nonneg) (inv_nonneg.mpr hlog.le), ?_⟩
    filter_upwards [hgrid, eventually_ge_atTop 1] with n hg hn
    obtain ⟨W, hWpos, hW, r, p, o, hp, hc⟩ := hg
    rw [IndependentSetGrid.contraction_eq_polynomial] at hp
    have hz : (size n:ℝ) ≤ p.cost := by
      change (degreeBorderSize n _ : ℝ) ≤ p.cost
      rw [← hp]
      exact_mod_cast degreeBorderSize_le_program n p o
    have hN : 1 ≤ N n := by dsimp [N]; omega
    let ℓ := Real.log (2 * N n)
    let P := ((N n : ℝ)^Real.logb a 10) * ℓ
    have hℓ : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by
      have : (1:ℝ) ≤ N n := by exact_mod_cast hN
      linarith)
    have hP : ℓ ≤ P := le_mul_of_one_le_left (hlog.le.trans hℓ)
      (Real.one_le_rpow (by exact_mod_cast hN) (Real.logb_nonneg (by exact_mod_cast (show 1 < a from ha)) (by norm_num)))
    have ne : 0 ≤ P := (hlog.le.trans hℓ).trans hP
    have hbnd : b.cost (N n) W ≤ (2:ℝ)^(C*P) :=
      planar_size_of_compression_step ha hN hWpos b.gate_nonneg b.width_nonneg b.cost hW b.finalCost b.step
    have hpin : b.pinConstant * ℓ ≤ (C + b.pinConstant)*P := by
      linarith only [mul_le_mul_of_nonneg_left hP b.pin_nonneg, mul_nonneg hC.le ne]
    have htab : C*P ≤ (C+b.pinConstant)*P := by linarith only [mul_nonneg b.pin_nonneg ne]
    have h1 : 1 ≤ (Real.log 2)⁻¹ * P := by
      rw [← div_eq_inv_mul, le_div_iff₀ hlog, one_mul]
      exact hℓ.trans hP
    calc
      (size n : ℝ) ≤ (2:ℝ)^(b.pinConstant*ℓ) + b.cost (N n) W := hz.trans hc
      _ ≤ 2 ^ ((C + b.pinConstant)*P) + 2 ^ ((C + b.pinConstant)*P) := add_le_add
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpin)
        (hbnd.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) htab))
      _ = 2 ^ ((C + b.pinConstant)*P + 1) := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
        ring
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [mul_assoc]
        change _ ≤ (C + b.pinConstant + (Real.log 2)⁻¹)*P
        linarith only [h1]

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridRecurrence.lean
section

/-! # Composing planar map table circuits

The cost at `(N,w)` is the minimum size of a straight-line program for the
universal map polynomial in independent width-`w` table entries. Substitution
places a previously computed table entry in one register, shared by every
subsequent occurrence. This gives addition of costs when the map identity is
iterated.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
open scoped Classical

variable {F I J : Type*} [Field F]

/-- The actual least (division-free) straight-line program cost of a polynomial. -/
def polynomialProgramCost (f : MvPolynomial I F) : ℕ :=
  Nat.find (show ∃ s, ∃ (r : ℕ) (p : Program F I r) (o : Fin r),
      registerPolynomial p o = f ∧ p.cost = s from by
    obtain ⟨r,p,o,h⟩ := exists_registerPolynomial f
    exact ⟨p.cost,r,p,o,h,rfl⟩)

theorem exists_program_of_cost (f : MvPolynomial I F) :
    ∃ (r : ℕ) (p : Program F I r) (o : Fin r),
      registerPolynomial p o = f ∧ p.cost = polynomialProgramCost f := by
  unfold polynomialProgramCost
  exact Nat.find_spec (p := fun s => ∃ (r : ℕ) (p : Program F I r) (o : Fin r),
    registerPolynomial p o = f ∧ p.cost = s) _

theorem polynomialProgramCost_le {r : ℕ} (p : Program F I r) (o : Fin r) :
    polynomialProgramCost (registerPolynomial p o) ≤ p.cost :=
  Nat.find_min' (p := fun s => ∃ (r : ℕ) (q : Program F I r) (j : Fin r),
    registerPolynomial q j = registerPolynomial p o ∧ q.cost = s) _ ⟨_, p, o, rfl, rfl⟩

/-- Compute the table entries once and feed their registers into the circuit
for the smaller universal map polynomial. -/
theorem polynomialProgramCost_bind_le (p : Family F I J) (f : MvPolynomial J F) :
    polynomialProgramCost (bind₁ (familyPolynomial p) f) ≤ p.cost + polynomialProgramCost f := by
  obtain ⟨r, q, o, hq, hc⟩ := exists_program_of_cost f
  let Q : Family F J Unit := ⟨r, q, fun _ => o⟩
  have he := familyPolynomial_compose p Q ()
  change familyPolynomial (p.compose Q) () = bind₁ (familyPolynomial p) (registerPolynomial q o) at he
  rw [hq] at he
  rw [← he]
  exact (polynomialProgramCost_le (p.compose Q).program _).trans_eq
    ((Family.cost_compose p Q).trans (congrArg (p.cost + ·) hc))

/-- A fixed multiple of `log(2N)` bounds the number of bits needed for `2N` symbols. -/
theorem clog_two_mul_le {n : ℕ} (hn : 0 < n) :
    (Nat.clog 2 (2*n) : ℝ) ≤ (2 / Real.log 2) * Real.log (2*n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log (2 * n) :=
    Real.log_le_log (by norm_num) (by linarith)
  have htwo : (1:ℝ) ≤ (2 * n : ℕ) := by simp only [Nat.cast_mul, Nat.cast_ofNat]; linarith
  have h := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) htwo)
  rw [← Real.natCeil_logb_natCast 2 (2*n)]
  simp only [Nat.cast_ofNat, Nat.cast_mul] at h ⊢
  unfold Real.logb at h
  have ht := (lt_div_iff₀ hl).mp (show (⌈Real.log (2 * n) / Real.log 2⌉₊ : ℝ) - 1 <
    Real.log (2*n) / Real.log 2 by linarith)
  unfold Real.logb
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  linarith

/-- Concrete polynomial programs and exact formal map identities give the
one-round cost recurrence used in the independent-set contradiction. The
integer `C` is uniform over the vertex bound and the old table width. -/
def gridTableCompressionOfCircuits
    {Addr : ℕ → Type*} (Z : (n w : ℕ) → MvPolynomial (Addr w) F)
    (a C : ℕ)
    (base : ∀ w : ℕ, 0 < w → polynomialProgramCost (Z 1 w) ≤ 2^(C*(w+1)))
    (round : ∀ n w : ℕ, 1 < n → 0 < w → ∃ w' : ℕ, 0 < w' ∧
      w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧ ∃ p : Family F (Addr w) (Addr w'),
      p.cost ≤ 2^(C*(w + Nat.clog 2 (2*n))) ∧
      Z n w = bind₁ (familyPolynomial p) (Z (max 1 (n/a)) w')) :
    GridTableCompression a where
  cost n w := polynomialProgramCost (Z n w)
  pinConstant := C * max 1 (2 / Real.log 2)
  gateConstant := C * max 1 (2 / Real.log 2)
  widthConstant := C * max 1 (2 / Real.log 2)
  pin_nonneg := by positivity
  gate_nonneg := by positivity
  width_nonneg := by positivity
  finalCost w hw := by
    have h : 1 ≤ (2 / Real.log 2) * Real.log 2 := by
      rw [div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2)))]; norm_num
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hbit := le_trans h (mul_le_mul_of_nonneg_right (le_max_right 1 _) hl)
    have hb := (Nat.cast_le (α := ℝ)).mpr (base w hw)
    rw [Nat.cast_pow, ← Real.rpow_natCast] at hb
    push_cast at hb
    apply hb.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)) hbit
  step n w hn hw := by
    obtain ⟨w', hw', hsize, p, hcost, he⟩ := round n w hn hw
    let m := max 1 (n/a)
    let L := Real.log (2*n)
    let k : ℝ := max 1 (2 / Real.log 2)
    have hL : 0 ≤ L := Real.log_nonneg (by
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn.le
      linarith)
    have hbits : (Nat.clog 2 (2*n) : ℝ) ≤ k*L :=
      (clog_two_mul_le (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)
    refine ⟨w', hw', ?_, ?_⟩
    · have h := (Nat.cast_le (α := ℝ)).mpr hsize
      push_cast at h
      apply h.trans
      rw [mul_assoc]
      gcongr
    · have hc : (p.cost : ℝ) ≤ (2:ℝ)^((C:ℝ)*k*(w+L)) := calc
        (p.cost : ℝ) ≤ ((2^(C*(w + Nat.clog 2 (2*n))) : ℕ) : ℝ) := by exact_mod_cast hcost
        _ = (2:ℝ)^((C:ℝ)*((w:ℝ)+Nat.clog 2 (2*n))) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast]; push_cast; rfl
        _ ≤ _ := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [mul_add]
          exact add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)) hbits
      rw [he]
      have h := (Nat.cast_le (α := ℝ)).mpr (polynomialProgramCost_bind_le p (Z m w'))
      rw [Nat.cast_add] at h
      exact h.trans (add_le_add_left hc _)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetGrid/GridPinEdgeless.lean
section

/-! # The edgeless case in the independent-set grid lower bound

For an edgeless graph all occupancy bits are independent. Its polynomial
therefore has a linear-size exact formula. A family satisfying the Tree border
lower bound eventually has an edge, so both classes of its grid are nonempty.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped BigOperators Classical
namespace IndependentSetGrid

open PlanarPatch MvPolynomial Filter

variable {m n : ℕ}

/-- For an edgeless bipartite graph the polynomial is a product of linear forms,
one factor for every vertex, including isolated vertices. -/
theorem polynomial_edgeless {R : Type*} [CommSemiring R] {E : Fin m → Fin n → Prop}
    (h : ∀ i j, ¬E i j) :
    polynomial (R := R) E = ∏ v : Fin m ⊕ Fin n, (X (v,false) + X (v,true)) := by
  have hi (b : Bits m n) : Independent E b := fun i j he => (h i j he).elim
  rw [polynomial, generatingSum, Fintype.prod_sum_type]
  simp only [hi, ite_true, Fintype.sum_prod_type]
  calc
    _ = (∑ b : Fin m → Bool, ∏ i, X (R := R) (Sum.inl i,b i)) *
        ∑ b : Fin n → Bool, ∏ j, X (R := R) (Sum.inr j,b j) :=
      (Fintype.sum_mul_sum _ _).symm
    _ = _ := by
      rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) => X (R := R) (Sum.inl (β := Fin n) i,b)),
        ← Fintype.prod_sum (fun (j : Fin n) (b : Bool) => X (R := R) (Sum.inr (α := Fin m) j,b))]
      simp [add_comm]

variable {F : Type*} [Field F]

private theorem pairProduct_formula {I : Type*} (r : ℕ) (v : Fin r → I) :
    HasFormula (2*r+1)
      (∏ i, (X (R := F) (v i,false) + X (v i,true))) := by
  induction r with
  | zero => simpa using HasFormula.const (I := I × Bool) (1 : F)
  | succ r ih =>
    rw [Fin.prod_univ_succ]
    exact (((HasFormula.input (F := F) (v 0,false)).add
      (HasFormula.input (v 0,true))).mul (ih (fun i => v i.succ))).mono (by omega)

/-- One addition and at most one multiplication per graph vertex suffice. -/
theorem programCost_edgeless {E : Fin m → Fin n → Prop} (h : ∀ i j, ¬E i j) :
    polynomialProgramCost (polynomial (R := F) E) ≤ 2*(m+n) := by
  rw [polynomial_edgeless h]
  let L := Fin m ⊕ Fin n
  let e := (Fintype.equivFin L).symm
  have hprod := pairProduct_formula (F := F) (Fintype.card L) e
  rw [Equiv.prod_comp e (fun v => X (R := F) (v,false) + X (v,true))] at hprod
  obtain ⟨P,hP,hC⟩ := hprod
  have bound := polynomialProgramCost_le P.compile.program P.compile.output
  rw [registerPolynomial_compile, hP, P.compile.cost_eq] at bound
  have hc : Fintype.card L = m+n := by simp [L]
  rw [hc] at hC
  exact bound.trans (by omega)

/-- A stretched-exponential degree-component border lower bound forces an edge
for all sufficiently large graph orders. -/
theorem eventually_exists_edge [Infinite F] (m k : ℕ → ℕ)
    (E : (n : ℕ) → Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n in atTop, m n + k n = n)
    {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ᶠ n in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^δ))
      (polynomial (R := F) (E n))) :
    ∀ᶠ n in atTop, ∃ i j, E n i j := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have gap := eventually_grid_exponent_lt (N := id) (p := 0) (δ := δ) (by norm_num) (by simpa using hδ)
    (inv_pos.mpr hlog) (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      change 0 < n ∧ (n:ℝ) ≤ (n:ℝ)^2/4 + 2*n
      exact ⟨hn, by nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]⟩)
  filter_upwards [gap, order, lower, eventually_gt_atTop (0 : ℕ)] with n hgap hn hl hpos
  by_contra! hedges
  obtain ⟨r,P,o,hP,hC⟩ := exists_program_of_cost (polynomial (R := F) (E n))
  have hc := programCost_edgeless (F := F) hedges
  rw [hn, ← hC] at hc
  have hborder := (degreeBorderSize_le_program n P o).trans hc
  rw [hP] at hborder
  have hlower : (2:ℝ)^((n:ℝ)^δ) ≤ 2*n := by
    change _ ≤ (degreeBorderSize n _ : ℝ) at hl
    exact hl.trans (by exact_mod_cast hborder)
  have hlogb : Real.logb 2 (2*(n:ℝ)) < (n:ℝ)^δ := by
    simpa [Real.logb, div_eq_inv_mul, id] using hgap
  exact ((Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mp hlogb).not_ge hlower

/-- Both dimensions of the rectangular grid are eventually positive. -/
theorem eventually_positive_classes [Infinite F] (m k : ℕ → ℕ)
    (E : (n : ℕ) → Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n in atTop, m n + k n = n)
    {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ᶠ n in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^δ))
      (polynomial (R := F) (E n))) :
    ∀ᶠ n in atTop, 0 < m n ∧ 0 < k n := by
  filter_upwards [eventually_exists_edge m k E order hδ lower] with n ⟨i,j,_⟩
  exact ⟨Nat.zero_lt_of_lt i.isLt, Nat.zero_lt_of_lt j.isLt⟩

end IndependentSetGrid

end

end SpectralBooks
end LinearAlgebra
end OAI

end
