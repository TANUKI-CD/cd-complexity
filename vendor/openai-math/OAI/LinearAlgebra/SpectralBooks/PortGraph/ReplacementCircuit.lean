-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementAcceptedRep
import OAI.LinearAlgebra.SpectralBooks.IndependentSetGrid.GridPinEdgeless
import OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinCost
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentNamedNetwork
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementOldRoot

-- OAI/LinearAlgebra/SpectralBooks/UniformDecorations/GridUniversalPolynomial.lean
section

/-! # Universal map polynomials and the last compression round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace UniformDecorations

open MvPolynomial PortGraph PlanarPatch Arithmetic Arithmetic.RecursiveBlock
open scoped BigOperators Classical

variable {F : Type*} [Field F]

/-- One independent scalar input for each address in the shared tables. -/
def Zpoly (N w : ℕ) : MvPolynomial (Address w) F := Z N w (fun θ x => X ⟨θ,x⟩)

/-- Substitution of the table entries commutes with the sum over map classes,
over all edge assignments and with every local product. -/
@[simp] theorem bind₁_Zpoly {I : Type*} {w : ℕ} (U : Address w → MvPolynomial I F) (N : ℕ) :
    bind₁ U (Zpoly N w) = Z N w (fun θ x => U ⟨θ,x⟩) := by
  simp only [Zpoly, Z, map_sum, classEval_out, eval, contraction, map_prod,
    View.localize, bind₁_X_right]

private theorem sum_formula {I L : Type*} [Fintype L] {W : ℕ} (hW : 1 ≤ W)
    (p : L → MvPolynomial I F) (hp : ∀ j, HasFormula W (p j)) :
    HasFormula ((Fintype.card L+1)*W) (∑ j, p j) := by
  let e := (Fintype.equivFin L).symm
  rw [← Equiv.sum_comp e p]
  exact HasFormula.finSum hW (fun j => hp (e j))

private theorem prod_formula {I : Type*} {n W : ℕ} (hW : 1 ≤ W)
    (p : Fin n → MvPolynomial I F) (hp : ∀ j, HasFormula W (p j)) :
    HasFormula ((n+1)*W) (∏ j, p j) := by
  induction n with
  | zero => simpa using (HasFormula.const (I := I) (1 : F)).mono hW
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    exact ((hp 0).mul (ih _ (fun i => hp i.succ))).mono (by nlinarith)

private theorem classEval_one_formula (w : ℕ) (M : MapClass 1) :
    HasFormula (2 * (2^(2*w) + 1))
      (classEval M (fun θ (x : Fin θ.degree.val → Bits w) => X (R := F) (⟨θ,x⟩ : Address w))) := by
  let r := M.out
  have hv : r.vertexCount.val ≤ 1 := Nat.le_of_lt_succ r.vertexCount.isLt
  have he : r.edgeCount.val ≤ 2 := Nat.le_of_lt_succ r.edgeCount.isLt
  let : DecidableEq (Fin r.edgeCount.val) := Classical.decEq _
  rw [classEval_out]
  unfold eval contraction
  apply (sum_formula (W := 2) (by decide) _ (fun x => ?_)).mono
  · change (Fintype.card (Fin r.edgeCount.val → Bits w) + 1) * 2 ≤ _
    simp only [Bits, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    have hle : 2 ^ (w * r.edgeCount.val) ≤ 2 ^ (2 * w) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.mul_le_mul_left w he])
    omega
  · exact (prod_formula (W := 1) (by decide) _ (fun _ => HasFormula.input _)).mono (by omega)

/-- There are only constantly many one-vertex maps. A map with `N=1` has
at most two edges, including loops, so direct contraction has exponential
cost in the final table width. -/
theorem Zpoly_one_cost (w : ℕ) :
    polynomialProgramCost (Zpoly (F := F) 1 w) ≤
      2 ^ ((Fintype.card (MapClass 1) + 4) * (w+1)) := by
  obtain ⟨e, he, hc⟩ := sum_formula (F := F) (W := 2*(2^(2*w)+1)) (by exact Nat.mul_pos (by decide) (Nat.succ_pos _)) _ (classEval_one_formula w)
  let q := Family.expressions (fun _ : Unit => e)
  have hh := familyPolynomial_expressions (fun _ : Unit => e) ()
  change registerPolynomial q.program (q.output ()) = _ at hh
  have bound : polynomialProgramCost (Zpoly (F := F) 1 w) ≤ e.cost := by
    have h : registerPolynomial q.program (q.output ()) = Zpoly 1 w := hh.trans he
    have hh := polynomialProgramCost_le q.program (q.output ())
    rw [h] at hh
    change polynomialProgramCost _ ≤ q.cost at hh
    simpa [q, Family.cost_expressions] using hh
  apply (bound.trans ((Nat.le_succ _).trans hc)).trans
  let H := Fintype.card (MapClass 1)
  have h₁ : H+1 ≤ 2^H := Nat.lt_two_pow_self
  have h₂ : 2^(2*w)+1 ≤ 2^(2*w+1) := by rw [pow_succ]; have := Nat.two_pow_pos (2*w); omega
  calc
    (H+1)*(2*(2^(2*w)+1)) ≤ 2^H*(2*2^(2*w+1)) := by gcongr
    _ = 2^(H + (1 + (2*w+1))) := by simp only [pow_add, pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [H]; nlinarith)

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridPin/GridPinInitial.lean
section

/-! # Initializing the map sum with a bipartite independent-set grid -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace GridPin

open UniformDecorations Arithmetic.RecursiveBlock

variable {K : Type*} [Field K]

/-- A single family of shared, type-indexed tables realizes a prescribed
spherical map. Its input tables may contain both variables and constants. -/
theorem pinCircuit {V D I : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (H : PortGraph.RootedMap V D) {N : ℕ} (hc : Fintype.card V ≤ N) (hs : H.Spherical)
    (T : (v : V) → (H.graph.Port v → Bits 1) → MvPolynomial I K)
    (hT : ∀ v x, PlanarPatch.HasFormula 1 (T v x)) :
    ∃ W, 0 < W ∧ W ≤ pinConstant * Nat.clog 2 (2*N) ∧
      ∃ p : Family K I (Address W),
        p.cost ≤ 2^(pinConstant * Nat.clog 2 (2*N)) ∧
        H.graph.contraction (A:=fun _ => Bits 1) T =
          MvPolynomial.bind₁ (familyPolynomial p) (Zpoly N W) := by
  let h := Nat.clog 2 (Fintype.card V)
  let S := pinSpec H T
  have hN : 0 < N := (Fintype.card_pos_iff.mpr ⟨H.root⟩).trans_le hc
  have hh : h ≤ Nat.clog 2 (2*N) := Nat.clog_mono_right _ (hc.trans (by omega))
  obtain ⟨hwpos, hw, hcost⟩ := pinBounds hN hh
  obtain ⟨p, heval, hp⟩ := S.compile_family (W:=1) le_rfl
    (pinSpec_tensor_hasFormula H T le_rfl hT)
  refine ⟨width 1 h, hwpos, hw, p, ?_, ?_⟩
  · exact (by simpa only [mul_one] using hp : p.cost ≤ Fintype.card (Address (width 1 h)) * (2^h+1)).trans hcost
  · calc
      H.graph.contraction (A:=fun _ => Bits 1) T = Z N (width 1 h) S.compiled := (Z_pinSpec H T hc hs).symm
      _ = Z N (width 1 h) (fun θ a => familyPolynomial p ⟨θ,a⟩) := by
        apply congrArg (Z N (width 1 h))
        funext θ a
        exact (heval ⟨θ,a⟩).symm
      _ = _ := (bind₁_Zpoly (familyPolynomial p) N).symm

/-- For nonempty vertex classes one type-keyed table family pins the precise
independent-set polynomial in the map sum. The wire width is logarithmic in
the size of the grid and all entries are formed with polynomially many gates. -/
theorem initialPin {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (E : Fin m → Fin n → Prop) :
    let N := m*n + 2*(m+n)
    ∃ W, 0 < W ∧ W ≤ pinConstant * Nat.clog 2 (2*N) ∧
      ∃ p : Family K (Vars m n) (Address W),
        p.cost ≤ 2^(pinConstant * Nat.clog 2 (2*N)) ∧
        IndependentSetGrid.polynomial (R := K) E =
          MvPolynomial.bind₁ (familyPolynomial p) (Zpoly N W) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨W, hpos, hw, p, hc, he⟩ := pinCircuit (rooted m n) (vertex_count _ _).le
    (spherical m n) (bitTable (K := K) E) (bitTable_hasFormula E)
  exact ⟨W, hpos, hw, p, hc, (contraction_bitTable E).symm.trans he⟩

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/UniformDecorations/GridRoundCircuit.lean
section

/-! # Gate and width accounting for the uniform planar compression round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace UniformDecorations

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial PlanarPatch
open scoped BigOperators Classical NNReal

noncomputable section
variable {F : Type*} [Field F]

/-- The complete uniform table family, with its width and gate count after
edge decorations are packed. The original polynomial is an identity in the
table indeterminates at the old width. -/
theorem build_compression_round {n m w s h A B : ℕ} (hn : 0 < n) (hw : 0 < w)
    (S : Spec (MvPolynomial (Address w) F) s h) (hs : s ≤ 8*w)
    (hh : h ≤ w + A * Nat.clog 2 (2*n))
    (hform : ∀ θ d x, HasFormula (2^(B*(w+1))) (S.tensor θ d x))
    (heq : Zpoly n w = Z m (width s h) S.compiled) :
    let D := 2*A + 16
    let C := 49 + 4*D + A + B
    ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'),
        p.cost ≤ 2^(C*(w + Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly m w') := by
  let L := Nat.clog 2 (2*n)
  let D := 2*A+16
  let C := 49+4*D+A+B
  have hL : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have hwidth : width s h ≤ 10*w + D*L := by
    rw [width_eq]
    change h ≤ w + A*L at hh
    dsimp [D]
    nlinarith
  obtain ⟨p, hp, hcost⟩ := S.compile_family (W := 2^(B*(w+1))) (Nat.one_le_pow _ _ (by decide)) hform
  refine ⟨width s h, by rw [width_eq]; omega, ?_, p, ?_, ?_⟩
  · have hDC : D ≤ C := by dsimp [C]; omega
    exact hwidth.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hDC) _)
  · have hcard := card_address_le (width s h)
    rw [card_mapType] at hcard
    have hc₁ : 62 ≤ (2:ℕ)^6 := by decide
    have hbit : 2^h+1 ≤ 2^(h+1) := by rw [pow_succ]; have := Nat.two_pow_pos h; omega
    have htotal := Nat.mul_le_mul (hcard.trans (Nat.mul_le_mul_right _ hc₁))
      (Nat.mul_le_mul_right (2^(B*(w+1))) hbit)
    apply hcost.trans (htotal.trans ?_)
    simp only [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change h ≤ w + A*L at hh
    change _ ≤ C*(w+L)
    dsimp [C]
    nlinarith only [hwidth, hh, Nat.mul_le_mul_left B hL, hL, hw,
      Nat.zero_le (D*w), Nat.zero_le (A*w), Nat.zero_le (49*L)]
  · rw [heq, bind₁_Zpoly]
    apply congrArg (Z m (width s h))
    funext θ x
    exact (hp ⟨θ,x⟩).symm

/-- A compression round for the universal map polynomial at every scale
contradicts the Tree-case border lower bound on bipartite independent sets.
The base case and pinning circuits are included in this specialization. -/
theorem grid_contradiction_of_rounds [Infinite F]
    (rounds : ∀ a : ℕ, 2 ≤ a → ∃ C : ℕ, ∀ n w : ℕ, 1 < n → 0 < w →
      ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(C*(w+Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w'))
    (m k : ℕ → ℕ) (E : ∀ n, Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in Filter.atTop, m n + k n = n)
    {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ᶠ n : ℕ in Filter.atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^δ))
      (IndependentSetGrid.polynomial (R := F) (E n))) : False := by
  apply independentSetGrid_contradiction m k E order _ hδ lower
  intro a ha
  obtain ⟨C,hr⟩ := rounds a ha
  let D := max C (max GridPin.pinConstant (Fintype.card (PortGraph.MapClass 1)+4))
  have hCD : C ≤ D := le_max_left ..
  have hpD : GridPin.pinConstant ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hbaseD : Fintype.card (PortGraph.MapClass 1)+4 ≤ D := (le_max_right ..).trans (le_max_right ..)
  let b := gridTableCompressionOfCircuits (Zpoly (F := F)) a D
    (fun w _ => (Zpoly_one_cost (F := F) w).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hbaseD)))
    (fun n w hn hw => by
      obtain ⟨w',hpos,hsize,p,hcost,hpoly⟩ := hr n w hn hw
      exact ⟨w', hpos, hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hCD) _),
        p, hcost.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hCD)), hpoly⟩)
  refine ⟨b, ?_⟩
  filter_upwards [order, IndependentSetGrid.eventually_positive_classes m k E order hδ lower] with n ho hmk
  let N := m n*k n + 2*n
  have hN : 0 < N := by dsimp [N]; omega
  obtain ⟨W,hW,hs,p,hcost,heq⟩ := GridPin.initialPin (K := F) hmk.1 hmk.2 (E n)
  rw [ho] at hs hcost heq
  have hl : (Nat.clog 2 (2*N) : ℝ) ≤ max 1 (2 / Real.log 2) * Real.log (2*N) :=
    (clog_two_mul_le hN).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.log_nonneg
      (by
        have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
        linarith)))
  have hbit : ((GridPin.pinConstant * Nat.clog 2 (2*N) : ℕ) : ℝ) ≤
      D*max 1 (2 / Real.log 2)*Real.log (2*N) := by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul (by exact_mod_cast hpD) hl (by positivity) (by positivity)
  obtain ⟨r,q,o,hq,hqcost⟩ := exists_program_of_cost (IndependentSetGrid.polynomial (R := F) (E n))
  refine ⟨W,hW,((Nat.cast_le (α := ℝ)).mpr hs).trans hbit,r,q,o,
    hq.trans (IndependentSetGrid.contraction_eq_polynomial (E n)).symm, ?_⟩
  rw [hqcost, heq]
  have h := (Nat.cast_le (α := ℝ)).mpr (polynomialProgramCost_bind_le p (Zpoly N W))
  rw [Nat.cast_add] at h
  apply h.trans (add_le_add_left ?_ _)
  have hp := (Nat.cast_le (α := ℝ)).mpr hcost
  rw [Nat.cast_pow, ← Real.rpow_natCast] at hp
  exact hp.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hbit)

end
end UniformDecorations

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/UniformDecorations/GridAllFamilies.lean
section

/-! # Planar compression and pinning for every bipartite graph family

A grid with two nonempty vertex classes uses the pinned map polynomial. When a
class is empty its exact product of linear forms satisfies the same gate budget.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace UniformDecorations

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial Filter
open scoped Classical

variable {F : Type*} [Field F]

private theorem grid_pin_cost {m k : ℕ} (E : Fin m → Fin k → Prop) (hsize : 0 < m+k) :
    let N := m*k + 2*(m+k)
    let bits := GridPin.pinConstant * Nat.clog 2 (2*N)
    ∃ W : ℕ, 0 < W ∧ W ≤ bits ∧
      polynomialProgramCost (IndependentSetGrid.polynomial (R := F) E) ≤
        2^bits + polynomialProgramCost (Zpoly (F := F) N W) := by
  let N := m*k + 2*(m+k)
  by_cases h : 0 < m ∧ 0 < k
  · obtain ⟨W,pos,width,p,cost,identity⟩ := GridPin.initialPin (K := F) h.1 h.2 E
    refine ⟨W,pos,width,?_⟩
    rw [identity]
    exact (polynomialProgramCost_bind_le p _).trans (Nat.add_le_add_right cost _)
  · have he (i : Fin m) (j : Fin k) : ¬ E i j :=
      (h ⟨Nat.zero_lt_of_lt i.isLt, Nat.zero_lt_of_lt j.isLt⟩).elim
    have hN : 0 < N := by dsimp [N]; omega
    have hlog : 0 < Nat.clog 2 (2*N) := Nat.clog_pos (by decide) (by omega)
    have hc : 0 < GridPin.pinConstant := by unfold GridPin.pinConstant; omega
    have hbits : Nat.clog 2 (2*N) ≤ GridPin.pinConstant * Nat.clog 2 (2*N) :=
      Nat.le_mul_of_pos_left _ hc
    refine ⟨1,by decide,hlog.trans_le hbits,?_⟩
    apply (IndependentSetGrid.programCost_edgeless (F := F) he).trans
    calc
      2*(m+k) ≤ 2*N := by dsimp [N]; omega
      _ ≤ 2^(Nat.clog 2 (2*N)) := Nat.le_pow_clog (by decide) _
      _ ≤ 2^(GridPin.pinConstant * Nat.clog 2 (2*N)) := Nat.pow_le_pow_right (by decide) hbits
      _ ≤ _ := Nat.le_add_right _ _

/-- A typed compression circuit at every scale supplies the compression and
pinning premise of `independentSetGrid_contradiction` for any graph family. -/
theorem grid_compress_of_rounds
    (rounds : ∀ a : ℕ, 2 ≤ a → ∃ C : ℕ, ∀ n w : ℕ, 1 < n → 0 < w →
      ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(C*(w+Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w'))
    (m k : ℕ → ℕ) (E : ∀ n, Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in atTop, m n + k n = n) :
    ∀ a : ℕ, 2 ≤ a → ∃ b : GridTableCompression a,
      ∀ᶠ n : ℕ in atTop, ∃ W : ℕ, 0 < W ∧
        (W:ℝ) ≤ b.widthConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ)) ∧
        ∃ (r : ℕ) (p : Program F ((Fin (m n) ⊕ Fin (k n)) × Bool) r) (o : Fin r),
          registerPolynomial p o = IndependentSetGrid.contraction (E n)
            (fun i s => X (Sum.inl i,s)) (fun _ _ => 1)
            (fun j s => X (Sum.inr j,s)) (fun _ _ => 1) ∧
          (p.cost : ℝ) ≤ (2:ℝ)^(b.pinConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ))) +
            b.cost (m n * k n + 2*n) W := by
  intro a ha
  obtain ⟨C,hr⟩ := rounds a ha
  let D := max C (max GridPin.pinConstant (Fintype.card (PortGraph.MapClass 1)+4))
  have hCD : C ≤ D := le_max_left ..
  have hpD : GridPin.pinConstant ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hbaseD : Fintype.card (PortGraph.MapClass 1)+4 ≤ D := (le_max_right ..).trans (le_max_right ..)
  let b := gridTableCompressionOfCircuits (Zpoly (F := F)) a D
    (fun w _ => (Zpoly_one_cost (F := F) w).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hbaseD)))
    (fun n w hn hw => by
      obtain ⟨w',hpos,hsize,p,hcost,hpoly⟩ := hr n w hn hw
      exact ⟨w', hpos, hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hCD) _),
        p, hcost.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hCD)), hpoly⟩)
  refine ⟨b, ?_⟩
  filter_upwards [order,eventually_gt_atTop 0] with n ho hn
  let N := m n*k n + 2*n
  have hN : 0 < N := by dsimp [N]; omega
  obtain ⟨W,hW,hs,hcost⟩ := grid_pin_cost (F := F) (E n) (by omega)
  rw [ho] at hs hcost
  have hl : (Nat.clog 2 (2*N) : ℝ) ≤ max 1 (2 / Real.log 2) * Real.log (2*N) :=
    (clog_two_mul_le hN).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.log_nonneg
      (by have : (1:ℝ) ≤ N := by exact_mod_cast hN
          linarith)))
  have hbit : ((GridPin.pinConstant * Nat.clog 2 (2*N) : ℕ) : ℝ) ≤
      D*max 1 (2 / Real.log 2)*Real.log (2*N) := by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul (by exact_mod_cast hpD) hl (by positivity) (by positivity)
  obtain ⟨r,q,o,hq,hqc⟩ := exists_program_of_cost (IndependentSetGrid.polynomial (R := F) (E n))
  refine ⟨W,hW,((Nat.cast_le (α := ℝ)).mpr hs).trans hbit,r,q,o,
    hq.trans (IndependentSetGrid.contraction_eq_polynomial (E n)).symm, ?_⟩
  rw [hqc]
  have hc := (Nat.cast_le (α := ℝ)).mpr hcost
  rw [Nat.cast_add, Nat.cast_pow, ← Real.rpow_natCast] at hc
  exact hc.trans (add_le_add_left (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hbit) _)

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementCircuit.lean
section

/-! # One arithmetic circuit for every output of a replacement round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices

open UniformDecorations ReplacementTemplate PlanarPatch Arithmetic.RecursiveBlock MvPolynomial
open scoped Classical

/-- A uniform positive cutoff exists, also for the one-patch case where the
only compressed vertex is an isolated root. -/
theorem exists_positive_systems (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 0 < n → System n K ε := by
  obtain ⟨K, h⟩ := exists_systems ε hε
  let M := GridPin.rooted 0 0
  have hsize : Fintype.card (GridPin.Vertex 1 1) ≤ 5 := by rw [GridPin.vertex_count]
  obtain ⟨z, hz, _⟩ := (h 5 (by decide)).unique M hsize (GridPin.spherical 0 0)
  have hbound := ((h 5 (by decide)).partition_checks M z hz).2.1 M.root
  have hm : M.root ∈ RootedMap.patchFiber (fun x => MapLabels.patchName (z x)) M.root := by
    simp [RootedMap.patchFiber]
  exact ⟨K, (Finset.card_pos.mpr ⟨_,hm⟩).trans_le hbound.2, h⟩

/-- The constants used in the one-round gate/width bound depend only on
the patch cutoff, the straightening list overhead, the number of roles per
term, and the exponent bounding local table expressions. -/
def roundConstant (K c b B : ℕ) :=
  let A := recordExponent K+c+b
  49 + 4*(2*A+16) + A + B

/-- Compile the reconstructed map's local formulas once. The identity in
the hypothesis is the weighted sum over accepted decorated map classes.
It is converted into an exact polynomial identity after substituting the
compiled registers into the next universal polynomial. -/
theorem circuit_of_role_classes {F : Type*} [Field F] {K a n w c b B : ℕ} {ε : ℝ}
    (hn : 0 < n) (hw : 0 < w)
    (L : Checked n K ε → ℕ) (hL : ∀ r, L r ≤ 2^(w+c))
    (T : ((r : Checked n K ε) × Fin (L r)) → ReplacementTemplate.{0,0,0})
    [∀ j, Fintype (T j).Role] (hr : ∀ j, Fintype.card (T j).Role ≤ b)
    (R : LocalRules (I := ℕ) T)
    (value : (v : RoleLabel T) → (RolePort T v → Bits (8*w)) → MvPolynomial (Address w) F)
    (hform : ∀ v x, HasFormula (2^(B*(w+1))) (value v x))
    (identity : let code := roleCode T (checked_role_card hn L hL T hr)
      Zpoly n w = ∑ x : (R.acceptedFamily code value (max 1 (n/a))).Class,
        R.acceptedWeight code value x) :
    ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + roundConstant K c b B * Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(roundConstant K c b B*(w + Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w') := by
  let A := recordExponent K + c + b
  let code := roleCode T (checked_role_card hn L hL T hr)
  have heq := R.Z_eq_role_classes code value (max 1 (n/a))
  exact build_compression_round (A := A) (B := B) hn hw (R.spec code value) le_rfl le_rfl
    (R.tensor_hasFormula code (Nat.one_le_pow _ _ (by decide)) value hform) (identity.trans heq.symm)

end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI

end
