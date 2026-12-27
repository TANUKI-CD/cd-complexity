-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetIncidence
import OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap
import OAI.LinearAlgebra.SpectralBooks.IndependentSetPadding
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTreeTables
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionGenerator
import OAI.LinearAlgebra.SpectralBooks.PortWiring
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedFrameCircuit
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarCertificateCounts
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementNewWeightPadding
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementEncoder
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementAcceptedRep
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentNamedNetwork
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTriangleTable
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramActionBits
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CompleteMapLabelsPatchTransport

-- OAI/LinearAlgebra/SpectralBooks/ChordGraph/NoPlaneChordPacket.lean
section

/-! # Uncrossing graph tensors over a field with no spectral plane -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace ChordGraph

open SiteTensor
open scoped BigOperators

variable {k : ℕ} (K : Type*) [Field K] [Nonempty (Fin k)] {a b c d : Fin k}

/-- Absence of a spectral plane supplies a graph uncrossing packet with
arbitrarily small overhead per bit. -/
theorem exists_chord_packet_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))))
    (hab : a < b) (hbc : b < c) (hcd : c < d) {σ : ℝ} (hσ : 0 < σ) :
    ∃ m : ℕ, 0 < m ∧ ∃ L : ℕ, (L : ℝ) ≤ (2 : ℝ) ^ (σ * m) ∧
      ∃ u v : Fin L → ℕ, (∀ l, u l + v l = m) ∧
        graphClass K (m • crossing hab hbc hcd) ≤
          ∑ l, graphClass K (u l • parallel hab hbc hcd + v l • nested hab hbc hcd) :=
  chord_packet_of_wire_packet K hab hbc hcd (exists_wire_packet_of_no_plane noPlane a b c d hσ)

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ChordGraph/ChordStraightening.lean
section

/-!
# Straightening a graph of wires in cyclic order

Choose a packet width for each of the finitely many alternating quadruples.
While two crossing chords carry a packet, straighten it. The sum of the two
cyclic arc lengths' products, weighted by the bit widths, drops by at least
the packet width in each branch. Expanding the bounded-width remainder
costs a constant depending only on the number of sites and the tolerance.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
noncomputable section

namespace ChordGraph

open SiteTensor

variable {k : ℕ} {K : Type*} [Field K] [Nonempty (Fin k)]

/-- Four distinct polygon vertices listed in cyclic order. -/
abbrev Quad (k : ℕ) :=
  {p : Fin k × Fin k × Fin k × Fin k // p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2}

/-- The direct-sum class comparison for an arbitrary integer-width wiring.
The exponent has the specified slope for *every* graph, with an additive
constant independent of its widths. -/
theorem straighten_classes (hpacket : ∀ (q : Quad k) (σ : ℝ), 0 < σ →
      HasWirePacket K q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 σ)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, ∀ g : Widths k, ∃ (L : ℕ) (terms : Fin L → Widths k),
      (L:ℝ) ≤ (2:ℝ)^(η * total g + C) ∧
      (∀ l, Noncrossing (terms l) ∧ ∀ i, load i (terms l) ≤ load i g) ∧
      graphClass K g ≤ ∑ l, graphClass K (terms l) := by
  classical
  let M : ℕ := k*k+1
  let σ := η / M
  have hM : (0:ℝ) < (M:ℝ) := by dsimp [M]; positivity
  have hσ : 0 < σ := div_pos hη hM
  choose m hm L hL u v huv hcomp using fun q : Quad k =>
    chord_packet_of_wire_packet K q.property.1 q.property.2.1 q.property.2.2 (hpacket q σ hσ)
  let B := ∑ q, m q
  let C := Fintype.card (Chord k) * B
  refine ⟨C, fun g => ?_⟩
  let bounded (y x : Widths k) := ∀ i, load i y ≤ load i x
  have expand (x : Widths k) :
      (∃ (L : ℕ) (t : Fin L → Widths k), (L:ℝ) ≤ (2:ℝ)^(C:ℝ) ∧
        (∀ j, Noncrossing (t j) ∧ bounded (t j) x) ∧ graphClass K x ≤ ∑ i, graphClass K (t i)) ∨
      (∃ d : ℕ, 0 < d ∧ ∃ (L : ℕ) (t : Fin L → Widths k), (L:ℝ) ≤ (2:ℝ)^(σ*d) ∧
        (∀ j, potential (t j) + d ≤ potential x ∧ bounded (t j) x) ∧
        graphClass K x ≤ ∑ i, graphClass K (t i)) := by
    by_cases done : ∀ {a b c d : Fin k} (hab : a < b) (hbc : b < c) (hcd : c < d),
        ¬(B ≤ x (edge a c (hab.trans hbc)) ∧ B ≤ x (edge b d (hbc.trans hcd)))
    · left
      obtain ⟨s,b,hx,hsmall,hgood,hload⟩ := split_of_no_large_crossing x B done
      refine ⟨2^total s, fun _ => b, ?_, fun _ => ⟨hgood, hload⟩, ?_⟩
      · rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        exact pow_le_pow_right₀ (by norm_num) hsmall
      · rw [hx, graphClass_add]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        apply mul_mono _ le_rfl
        simpa using graphClass_le K s
    · right
      push Not at done
      obtain ⟨a,b,c,d,hab,hbc,hcd,hac,hbd⟩ := done
      let q : Quad k := ⟨(a,b,c,d),hab,hbc,hcd⟩
      have hwidth : m q ≤ B := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ q)
      obtain ⟨r, hr⟩ := exists_peel_crossing x hab hbc hcd (m q)
        (hwidth.trans hac) (hwidth.trans hbd)
      let child (j : Fin (L q)) := r + (u q j • parallel hab hbc hcd + v q j • nested hab hbc hcd)
      refine ⟨m q, hm q, L q, child, hL q, fun j => ⟨?_, ?_⟩, ?_⟩
      · have hu := Nat.mul_le_mul_left (u q j) (potential_parallel_lt_crossing hab hbc hcd)
        have hv := Nat.mul_le_mul_left (v q j) (potential_nested_lt_crossing hab hbc hcd)
        rw [hr]
        simp only [child, map_add, map_nsmul, nsmul_eq_mul]
        rw [← huv q j]
        nlinarith only [hu,hv]
      · intro i
        rw [hr]
        simp only [child, map_add, map_nsmul, nsmul_eq_mul, load_parallel_eq_crossing,
          load_nested_eq_crossing, ← huv q j]
        simp [add_mul]
      · rw [hr, graphClass_add]
        calc
          _ ≤ graphClass K r * ∑ j, graphClass K
              (u q j • parallel hab hbc hcd + v q j • nested hab hbc hcd) :=
            mul_mono le_rfl (hcomp q)
          _ = _ := by simp [Finset.mul_sum, child]
  obtain ⟨n, terms, hn, hgood, hc⟩ := straightening_count_of_steps (graphClass K) potential
    Noncrossing bounded (fun h g i => (h i).trans (g i)) hσ.le expand g
  refine ⟨n, terms, hn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_), hgood, hc⟩
  apply add_le_add_left
  calc
    σ * (potential g : ℝ) ≤ σ * ((M:ℝ) * (total g:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hσ.le
      exact_mod_cast (potential_le_total g).trans (Nat.mul_le_mul_right (total g) (by dsimp [M]; omega))
    _ = _ := by dsimp [σ]; field_simp

/-- Apply the local restricting maps to obtain the actual ordinary coefficient
sum in any given representative. No local coordinate outside the polygon
may be changed jointly with another site. -/
theorem straighten_in_format (hpacket : ∀ (q : Quad k) (σ : ℝ), 0 < σ →
      HasWirePacket K q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 σ)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, ∀ (g : Widths k) (R : Raw.{0} (Fin k) K), ofRaw R = graphClass K g →
      ∃ (L : ℕ) (terms : Fin L → Widths k) (z : Fin L → (∀ i, R.Leg i) → K),
        (L:ℝ) ≤ (2:ℝ)^(η * total g + C) ∧ R.coeff = ∑ l, z l ∧
        ∀ l, Noncrossing (terms l) ∧ (∀ i, load i (terms l) ≤ load i g) ∧
          ofRaw {R with coeff := z l} ≤ graphClass K (terms l) := by
  obtain ⟨C, hC⟩ := straighten_classes hpacket hη
  refine ⟨C, fun g R hR => ?_⟩
  obtain ⟨L, terms, hL, hterms, hsum⟩ := hC g
  obtain ⟨z, hz, hle⟩ := images_of_le_sum R _ (hR.le.trans hsum)
  exact ⟨L, terms, z, hL, hz, fun l => ⟨(hterms l).1, (hterms l).2, hle l⟩⟩

/-- Tree-side straightening over the ground field, stated with the actual
ordinary sum in the chosen local coordinate spaces. -/
theorem straighten_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)))) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, ∀ (g : Widths k) (R : Raw.{0} (Fin k) K), ofRaw R = graphClass K g →
      ∃ (L : ℕ) (terms : Fin L → Widths k) (z : Fin L → (∀ i, R.Leg i) → K),
        (L:ℝ) ≤ (2:ℝ)^(η * total g + C) ∧ R.coeff = ∑ l, z l ∧
        ∀ l, Noncrossing (terms l) ∧ (∀ i, load i (terms l) ≤ load i g) ∧
          ofRaw {R with coeff := z l} ≤ graphClass K (terms l) :=
  straighten_in_format (fun q _ hσ =>
    exists_wire_packet_of_no_plane noPlane q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 hσ) hη

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BoundedPatchReplacementMaps.lean
section

/-! # Uniform straightening maps for a bounded patch

The field matrices in a straightening identity are chosen before the entries of the
patch are supplied. Transposing a matrix into a corner table preserves its physical
label. The entries after transposition are linear formulas in the original entries.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

section

open SiteTensor

/-- Apply given local matrices by transposition at the table pairing. -/
theorem tablePairing_transpose {V F R : Type*} [Fintype V] [CommSemiring F] [CommSemiring R]
    (h : F →+* R) {A B : V → Type*} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)]
    (Y : (∀ v, B v) → F) (X : (∀ v, A v) → F) (M : ∀ v, B v → A v → F)
    (hM : ∀ x, Y x = ∑ a, X a * ∏ i, M i (x i) (a i)) (U : ∀ v, B v → R) :
    tablePairing h Y U = tablePairing h X (fun v a => ∑ b, h (M v b a) * U v b) := by
  simp only [tablePairing, hM, map_sum, map_mul, map_prod, Finset.sum_mul, Fintype.prod_sum,
    Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem tablePairing_sum {V T F R : Type*} [Fintype V] [Fintype T] [CommSemiring F] [CommSemiring R]
    (h : F →+* R) {A : V → Type*} [∀ v, Fintype (A v)] (z : T → (∀ v, A v) → F)
    (U : ∀ v, A v → R) : tablePairing h (∑ t, z t) U = ∑ t, tablePairing h (z t) U := by
  simp only [tablePairing, Finset.sum_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

namespace ChordGraph

/-- A common choice of maps for every specialization of the corner tables. The constant
in the term count is uniform over all polygon sizes up to `5*K`. -/
theorem bounded_patch_maps {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ (n : ℕ), n+1 ≤ 5*K → ∀ (w : ℕ) (g : Widths (n+1)), total g ≤ 4*K*w →
      ∀ (R : Raw.{0} (Fin (n+1)) F), ofRaw R = graphClass F g →
      ∀ S : Widths (n+1) → Raw.{0} (Fin (n+1)) F, (∀ a, ofRaw (S a) = graphClass F a) →
      ∃ (L : ℕ) (t : Fin L → Widths (n+1))
        (M : ∀ j i, R.Leg i → (S (t j)).Leg i → F),
        L ≤ 2^(w+c) ∧ (∀ j, Noncrossing (t j) ∧ ∀ i, load i (t j) ≤ load i g) ∧
        ∀ x, R.coeff x = ∑ j, ∑ a, (S (t j)).coeff a * ∏ i, M j i (x i) (a i) := by
  let η := 1 / (4 * (K : ℝ))
  have hη : 0 < η := by dsimp [η]; positivity
  choose C hC using fun n : ℕ => straighten_of_no_plane (k := n+1) noPlane hη
  let c := ∑ n ∈ Finset.range (5*K), C n
  refine ⟨c, fun n hn w g hg R hR S hS => ?_⟩
  obtain ⟨L,t,z,hL,hz,ht⟩ := hC n g R hR
  have hres (j : Fin L) : Crossing.IsRestriction (z j) (S (t j)).coeff := by
    apply (ofRaw_le_iff (X := {R with coeff := z j}) (Y := S (t j))).mp
    rw [hS]
    exact (ht j).2.2
  choose M hM using hres
  refine ⟨L,t,M,?_,fun j => ⟨(ht j).1,(ht j).2.1⟩,fun x => ?_⟩
  · have hC' : C n ≤ c := Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have hwidth : η * total g ≤ w := by
      dsimp only [η]
      rw [one_div, inv_mul_eq_div]
      apply (div_le_iff₀ (by positivity)).2
      have h : (total g : ℝ) ≤ 4 * (K : ℝ) * w := by exact_mod_cast hg
      linarith
    have bound := hL.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (add_le_add hwidth (by exact_mod_cast hC' : (C n : ℝ) ≤ c)))
    rw [← Nat.cast_add, Real.rpow_natCast] at bound
    exact_mod_cast bound
  · rw [hz, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact (hM j x).trans (Finset.sum_congr (by ext; simp) (fun _ _ => rfl))

end ChordGraph

namespace PlanarPatch

open MvPolynomial

theorem HasFormula.fintypeSum {F I A : Type*} [Field F] [Fintype A] {C : ℕ}
    {p : A → MvPolynomial I F} (hC : 1 ≤ C) (hp : ∀ a, HasFormula C (p a)) :
    HasFormula ((Fintype.card A + 1) * C) (∑ a, p a) := by
  let e := (Fintype.equivFin A).symm
  rw [← e.sum_comp p]
  exact HasFormula.finSum hC (fun i => hp (e i))

namespace CornerTable

/-- Apply the transpose of a local restriction while retaining a corner's free leg. -/
def transpose {R A B V : Type*} [CommSemiring R] [Fintype A] {d : V → ℕ}
    (U : CornerTable R d A) (M : A → B → R) : CornerTable R d B :=
  match U with
  | .scalar u => .scalar (fun b => ∑ a, M a b * u a)
  | .stub v u => .stub v (fun b r => ∑ a, M a b * u a r)

@[simp] theorem label_transpose {R A B V : Type*} [CommSemiring R] [Fintype A] {d : V → ℕ}
    (U : CornerTable R d A) (M : A → B → R) : (U.transpose M).label = U.label := by
  cases U <;> rfl

@[simp] theorem value_transpose {R A B V : Type*} [CommSemiring R] [Fintype A] {d : V → ℕ}
    (U : CornerTable R d A) (M : A → B → R) (x : ∀ v, Fin (d v)) (b : B) :
    (U.transpose M).value x b = ∑ a, M a b * U.value x a := by
  cases U <;> rfl

theorem transpose_formulaBound {F I A B V : Type*} [Field F] [Fintype A] {d : V → ℕ}
    (U : CornerTable (MvPolynomial I F) d A) (M : A → B → F) {W : ℕ} (hU : U.FormulaBound W) :
    (U.transpose (fun a b => C (M a b))).FormulaBound ((Fintype.card A + 1) * (1 + W)) := by
  cases U with
  | scalar u => exact fun _ => HasFormula.fintypeSum (by omega) (fun a => (HasFormula.const _).mul (hU a))
  | stub v u => exact fun _ c => HasFormula.fintypeSum (by omega) (fun a => (HasFormula.const _).mul (hU a c))

end CornerTable
end PlanarPatch
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BoundedPatchReplacementSmall.lean
section

/-! # Direct replacement of a bounded patch with at most three stubs

The open tensor itself is a single vertex table with the prescribed boundary
ports and no internal wires. A single arithmetic program computes its whole table.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

section

open PlanarPatch Arithmetic

private theorem prod_inputs {F I V : Type*} [Field F] [Fintype V]
    (p : V → MvPolynomial I F) (hp : ∀ v, HasFormula 1 (p v)) :
    HasFormula (Fintype.card V + 1) (∏ v, p v) := by
  have h (s : Finset V) : HasFormula (s.card + 1) (∏ v ∈ s, p v) := by
    induction s using Finset.induction_on with
    | empty => simpa using HasFormula.const (I := I) (1 : F)
    | insert a s ha ih =>
      simpa [ha, Nat.add_comm, Nat.add_left_comm] using (hp a).mul ih
  simpa using h Finset.univ

/-- Formula weight for a single entry of the direct contraction. -/
theorem PortGraph.small_stub_formula {V E B F I : Type*} [Fintype V] [Fintype E] [Field F]
    (G : PortGraph V E) (attach : B → V) (q : ℕ)
    (U : G.StubTable attach (Fin q) (MvPolynomial I F)) (hU : ∀ v a s, HasFormula 1 (U v a s))
    (x : B → Fin q) :
    HasFormula ((Fintype.card (E → Fin q) + 1) * (Fintype.card V + 1)) (G.openValue attach U x) :=
  HasFormula.fintypeSum (by omega) (fun y => prod_inputs _ (fun v => hU v _ _))

/-- When there are at most three stubs, the single table produced by direct contraction
is a tree of maximum degree three. The program takes the original entries as inputs. -/
theorem PortGraph.small_stub_program {V E B F I : Type*} [Fintype V] [Fintype E] [Fintype B]
    [Field F] (G : PortGraph V E) (attach : B → V) {K w : ℕ} (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4)
    (hsmall : Fintype.card B ≤ 3)
    (U : G.StubTable attach (Fin (2^w)) (MvPolynomial I F)) (hU : ∀ v a s, HasFormula 1 (U v a s)) :
    ∃ (r : ℕ) (p : Program F I r) (out : (B → Fin (2^w)) → Fin r),
      (∀ x, registerPolynomial p (out x) = G.openValue attach U x) ∧
      p.cost ≤ 2^((5*K+5)*(w+1)) := by
  have he : Fintype.card E ≤ 4*K := by
    have h := (G.closed_size_bounds attach hK hdeg).2
    rw [Fintype.card_sum] at h
    omega
  have hf (x : B → Fin (2^w)) : HasFormula
      ((Fintype.card (E → Fin (2^w)) + 1) * (Fintype.card V + 1)) (G.openValue attach U x) := by
    exact G.small_stub_formula attach _ U hU x
  choose e hval hcost using hf
  let p := Expression.compileFamily e
  refine ⟨p.registers, p.program, p.output, fun x => (registerPolynomial_compileFamily e x).trans
    (hval x),?_⟩
  rw [p.cost_eq]
  calc
    _ ≤ ∑ _ : B → Fin (2^w), (Fintype.card (E → Fin (2^w)) + 1) * (Fintype.card V + 1) :=
      Finset.sum_le_sum (fun x _ => (Nat.le_succ _).trans (hcost x))
    _ = (2^w)^Fintype.card B * (((2^w)^Fintype.card E + 1) * (Fintype.card V+1)) := by simp
    _ ≤ (2^w)^3 * (((2^w)^(4*K) + 1) * (K+1)) := by gcongr
    _ ≤ 2^(w*3) * (2^(w*(4*K)+1) * 2^(K+1)) := by
      rw [← pow_mul, ← pow_mul, pow_succ 2 (w*(4*K))]
      gcongr
      · have := Nat.one_le_pow (w*(4*K)) 2 (by decide); omega
      · exact Nat.lt_two_pow_self.le
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementSmall.lean
section

/-! # The one-role patch coefficient and its circuit

The coefficient of the unique role is the entire old patch evaluated at the
named boundary tuple. The common word width can exceed the old stub width.
Out-of-range tuples read a zero entry from the same batch circuit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph.ReplacementTemplate

open PlanarPatch Arithmetic

variable {B : Type} (direction : B → Bool) {q D : ℕ} {R : Type*}

/-- A boundary tuple in the common wire alphabet selects an old entry exactly
when all its coordinates lie in the old alphabet. -/
def padStubs [Zero R] (U : (B → Fin q) → R) (x : B → Fin D) : R :=
  if h : ∀ b, (x b).val < q then U (fun b => ⟨(x b).val,h b⟩) else 0

@[simp] theorem padStubs_castLE [Zero R] (hq : q ≤ D) (U : (B → Fin q) → R)
    (x : B → Fin q) : padStubs U (fun b => (x b).castLE hq) = U x := by
  exact dite_eq_left (fun b => (x b).isLt)

/-- The coefficient on the numbered ports at the single role. -/
def singleCoefficient [Zero R] (U : (B → Fin q) → R) (v : Unit)
    (a : LocalPort (singleRole direction) v → Fin D) : R :=
  padStubs U (fun b => a ((singlePortEquiv direction v).symm b))

/-- The same coefficient with separate arguments for internal and boundary ports,
as required by open contraction. -/
def singleTable [Zero R] (U : (B → Fin q) → R) :
    (singleRole direction).graph.StubTable (singleRole direction).attach (Fin D) R :=
  fun v a s => singleCoefficient direction U v (Sum.elim a s)

/-- Summing over the empty internal wiring and multiplying over the single
role evaluates its table at the given stub tuple. -/
theorem single_openValue [CommSemiring R] (U : (B → Fin q) → R) (x : B → Fin D) :
    (singleRole direction).graph.openValue (singleRole direction).attach
      (singleTable direction U) x = padStubs U x := by
  change (∑ _y : Empty → Fin D, ∏ _v : Unit, padStubs U x) = padStubs U x
  simp

/-- At embedded boundary indices, replacing the old patch by the one-role
template preserves its open contraction over any commutative semiring. -/
theorem single_openValue_old {V E : Type*} [Fintype V] [Fintype E] [CommSemiring R]
    (G : PortGraph V E) (attach : B → V) (U : G.StubTable attach (Fin q) R)
    (hq : q ≤ D) (x : B → Fin q) :
    (singleRole direction).graph.openValue (singleRole direction).attach
      (singleTable direction (G.openValue attach U)) (fun b => (x b).castLE hq) =
      G.openValue attach U x :=
  (single_openValue direction (G.openValue attach U) (fun b => (x b).castLE hq)).trans
    (padStubs_castLE hq _ x)

variable {V E F I : Type*} [Fintype V] [Fintype E] [Field F]
  (G : PortGraph V E) (attach : B → V)

/-- Every padded coefficient comes from the direct open-tensor formula or
from the constant zero formula. -/
theorem singleCoefficient_hasFormula (U : G.StubTable attach (Fin q) (MvPolynomial I F))
    (hU : ∀ v a s, HasFormula 1 (U v a s)) (v : Unit)
    (a : LocalPort (singleRole direction) v → Fin D) :
    HasFormula ((Fintype.card (E → Fin q) + 1) * (Fintype.card V + 1))
      (singleCoefficient direction (G.openValue attach U) v a) := by
  unfold singleCoefficient padStubs
  split
  · exact G.small_stub_formula attach q U hU _
  · exact (show HasFormula 1 (0 : MvPolynomial I F) by simpa using HasFormula.const (I := I) (0 : F)).mono
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

/-- A common exponential bound on every role coefficient for patches of at
most `K` vertices and degree at most four. -/
theorem singleCoefficient_hasFormula_bound [Fintype B] {K w : ℕ}
    (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4)
    (U : G.StubTable attach (Fin (2^w)) (MvPolynomial I F))
    (hU : ∀ v a s, HasFormula 1 (U v a s)) (v : Unit)
    (a : LocalPort (singleRole direction) v → Fin D) :
    HasFormula (2^((5*K+5)*(w+1))) (singleCoefficient direction (G.openValue attach U) v a) := by
  apply (singleCoefficient_hasFormula direction G attach U hU v a).mono
  have he : Fintype.card E ≤ 4*K := by
    have h := (G.closed_size_bounds attach hK hdeg).2
    rw [Fintype.card_sum] at h
    omega
  have hr : 2^(w*(4*K))+1 ≤ 2^(w*(4*K)+1) := by
    rw [pow_succ]; have := Nat.two_pow_pos (w*(4*K)); omega
  calc
    _ = (2^(w*Fintype.card E)+1) * (Fintype.card V+1) := by simp [pow_mul]
    _ ≤ 2^(w*(4*K)+1) * 2^(K+1) := Nat.mul_le_mul
      ((Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w he)) 1).trans hr)
      ((Nat.succ_le_succ hK).trans Nat.lt_two_pow_self.le)
    _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); nlinarith

/-- One program computes the role coefficient at every padded input. Reusing
the old batch circuit requires only a constant register for illegal tuples. -/
theorem singleCoefficient_program [Fintype B] {K w : ℕ} (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4)
    (hsmall : Fintype.card B ≤ 3)
    (U : G.StubTable attach (Fin (2^w)) (MvPolynomial I F))
    (hU : ∀ v a s, HasFormula 1 (U v a s)) :
    ∃ (r : ℕ) (P : Program F I r)
      (out : (v : Unit) → (LocalPort (singleRole direction) v → Fin D) → Fin r),
      (∀ v a, registerPolynomial P (out v a) =
        singleCoefficient direction (G.openValue attach U) v a) ∧
      P.cost ≤ 2^((5*K+5)*(w+1)) := by
  obtain ⟨r,P,o,hp,hc⟩ := G.small_stub_program attach hK hdeg hsmall U hU
  let x (v : Unit) (a : LocalPort (singleRole direction) v → Fin D) (b : B) :=
    a ((singlePortEquiv direction v).symm b)
  let out (v : Unit) (a : LocalPort (singleRole direction) v → Fin D) : Fin (r+1) :=
    if h : ∀ b, (x v a b).val < 2^w then (o (fun b => ⟨_,h b⟩)).succ else 0
  refine ⟨r+1,P.step (.constant 0),out,?_,?_⟩
  · intro v a
    change registerPolynomial _ (out v a) = padStubs _ (x v a)
    unfold out padStubs
    split
    · exact hp _
    · simp [gatePolynomial]
  · simpa [Program.cost_step, Gate.cost] using hc

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementNewWeight.lean
section

/-! # Factoring the accepted forward replacement weight along its paired stubs -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.ReplacementTemplate

open UniformDecorations

variable {O J I A : Type} {T : J → ReplacementTemplate.{0,0,0}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] {s : ℕ}

/-- The single role table, reading internal and exterior incidences separately. -/
def roleTable (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A) (j : J) :
    (T j).graph.StubTable (T j).attach (Bits s) A :=
  fun v y b => C ⟨j,v⟩ (Sum.elim y b ∘ localPortEquiv T ⟨j,v⟩)

/-- Lift local internal/stub tables to the uniform tagged-port address used
by the smaller tensor table. -/
def roleCoefficient (U : (j : J) → (T j).graph.StubTable (T j).attach (Bits s) A) :
    (a : RoleLabel T) → (RolePort T a → Bits s) → A :=
  fun a x => U a.1 a.2 (fun p => x ((localPortEquiv T a).symm (.inl p)))
    (fun b => x ((localPortEquiv T a).symm (.inr b)))

omit [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] in
@[simp] theorem roleTable_roleCoefficient
    (U : (j : J) → (T j).graph.StubTable (T j).attach (Bits s) A) (j : J) :
    roleTable (roleCoefficient U) j = U j := by
  funext v y b
  simp only [roleTable, roleCoefficient, Function.comp_apply, Equiv.apply_symm_apply,
    Sum.elim_inl, Sum.elim_inr]

namespace Forward

variable (tag : O ↪ J) (P : StubPairing (fun i => (T (tag i)).Stub))
local notation "G" => graph tag P
local notation "L" => label (T := T) tag

private def insidePort (i : O) {v : (T (tag i)).Role} (p : (T (tag i)).graph.Port v) :
    (G).Port ⟨i,v⟩ :=
  ⟨(.inr ⟨i,p.1.1⟩,p.1.2), (P.vertex_internal (pieces (T := T) tag) i p.1.1 p.1.2).trans
    (congrArg (Sigma.mk i) p.2)⟩

private def outsidePort (i : O) {v : (T (tag i)).Role} (b : {s // (T (tag i)).attach s = v}) :
    (G).Port ⟨i,v⟩ :=
  let d := P.ends.symm ⟨i,b.1⟩
  ⟨(.inl d.1,d.2), by
    rw [StubPairing.vertex_exterior]
    unfold StubPairing.outside
    change (fun s : Σ j, (T (tag j)).Stub => (⟨s.1,(T (tag s.1)).attach s.2⟩ :
      StubPairing.Vertex (pieces (T := T) tag))) (P.ends (P.ends.symm ⟨i,b.1⟩)) = _
    rw [Equiv.apply_symm_apply]
    exact congrArg (Sigma.mk i) b.2⟩

private theorem read_outsidePort (i : O) {v : (T (tag i)).Role} (b : {s // (T (tag i)).attach s = v}) :
    portRole tag P ⟨i,v⟩ (outsidePort tag P i b) = tagPort T (tag i) v (.inr b) := by
  apply Subtype.ext
  change Sum.inr (liftTag tag (fun j => (T j).Stub) (P.ends (P.ends.symm ⟨i,b.1⟩))) = _
  rw [Equiv.apply_symm_apply]
  rfl

private def splitWireValues (D : Type) :
    (P.Edge (pieces (T := T) tag) → D) ≃ ((P.Wire → D) × ((i : O) → (T (tag i)).Wire → D)) :=
  (Equiv.sumArrowEquivProdArrow _ _ D).trans
    ((Equiv.refl _).prodCongr (Equiv.piCurry (fun _ _ => D)))

/-- The exact product of open weights on a forward assembly. An entry of an
exterior wire is shared by the two saved stub endpoints. -/
theorem contraction_eq_openValues [Fintype O] [CommSemiring A]
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (read : (v : StubPairing.Vertex (pieces (T := T) tag)) → (G).Port v ≃ RolePort T (L v))
    (hread : ∀ v p, read v p = portRole tag P v p) :
    (G).contraction (A := fun _ => Bits s) (fun v a => C (L v) (a ∘ (read v).symm)) =
      ∑ x : P.Wire → Bits s, ∏ i : O, (T (tag i)).graph.openValue (T (tag i)).attach
        (roleTable C (tag i)) (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  unfold contraction openValue
  simp_rw [Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  let eqv := splitWireValues tag P (Bits s)
  refine Finset.sum_nbij' eqv eqv.symm (fun _ _ => by simp) (fun _ _ => by simp)
    (fun a _ => eqv.symm_apply_apply a) (fun x _ => eqv.apply_symm_apply x) ?_
  intro a _
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (C ⟨tag i,v⟩)
  funext p
  obtain ⟨p,rfl⟩ := (localPortEquiv T ⟨tag i,v⟩).symm.surjective p
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  cases p with
  | inl d =>
    have he : (read ⟨i,v⟩).symm (tagPort T (tag i) v (.inl d)) = insidePort tag P i d :=
      (read ⟨i,v⟩).symm_apply_eq.mpr (hread ⟨i,v⟩ (insidePort tag P i d)).symm
    exact congrArg ((G).atVertex a ⟨i,v⟩) he
  | inr b =>
    have he : (read ⟨i,v⟩).symm (tagPort T (tag i) v (.inr b)) = outsidePort tag P i b :=
      (read ⟨i,v⟩).symm_apply_eq.mpr
        ((hread ⟨i,v⟩ _).trans (read_outsidePort tag P i b)).symm
    exact congrArg ((G).atVertex a ⟨i,v⟩) he

variable [Fintype O] [DecidableEq (StubPairing.Vertex (pieces (T := T) tag))]

/-- Read the accepted uniform-table weight on the actual rooted map assembled
from these pieces. The sole condition on its port order says that its numbering
is the one transported from the catalogue templates. -/
theorem roleContraction_eq_openValues [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (root : StubPairing.Vertex (pieces (T := T) tag)) (num : (G).Numbering)
    (degree : ∀ v, Fintype.card ((G).Port v) ≤ 4) (connected : (G).ConnectedFrom root)
    (slot : ∀ v p, (num v p).val = (R.slot _ (portRole tag P v p)).val) :
    let M : RootedMap _ _ := ⟨G,root,num,degree,connected⟩
    ∀ hz : R.Accepts M L, R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Bits s, ∏ i : O, (T (tag i)).graph.openValue (T (tag i)).attach
        (roleTable C (tag i)) (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  intro M hz
  let hv := hz.2.2.choose
  apply contraction_eq_openValues tag P C (fun v => Equiv.ofBijective _ (readPort_bijective hv v))
  intro v p
  apply (R.slot (L v)).injective
  exact (readPort_spec hv p).1.trans (Fin.ext (slot v p))

omit [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] in
private theorem slot_eq_endNumber (slot : Numbering T) {a : RoleLabel T} (p : RolePort T a) :
    slot a p = endNumber slot p.val := by rcases p with ⟨p,rfl⟩; rfl

/-- In terms of a named representative, its incidence and the recorded numbers
of the paired ends are sufficient to identify the open-factor expansion. -/
theorem mapWeight_eq_openValues [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (P.Edge (pieces (T := T) tag)))
    (src : M.graph = G)
    (ports : ∀ e b, M.portNumber e b = (endNumber R.slot (namedEnd tag P (e,b))).val)
    (hz : R.Accepts M L) : R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Bits s, ∏ i : O, (T (tag i)).graph.openValue (T (tag i)).attach
        (roleTable C (tag i)) (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  obtain ⟨g,root,num,degree,connected⟩ := M
  change g = G at src
  subst g
  refine roleContraction_eq_openValues tag P R C root num degree connected ?_ hz
  rintro _ ⟨⟨e,b⟩,rfl⟩
  rw [slot_eq_endNumber]
  exact ports e b

/-- The same weight over the original alphabet, using the actual zero support
and the actual open tensors computed by the selected tree terms. -/
theorem mapWeight_eq_oldWidthValues [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (P.Edge (pieces (T := T) tag)))
    (src : M.graph = G)
    (ports : ∀ e b, M.portNumber e b = (endNumber R.slot (namedEnd tag P (e,b))).val)
    (hz : R.Accepts M L) {q : ℕ} (hq : q ≤ 2^s)
    (term : (i : O) → ((T (tag i)).Stub → Fin q) → A)
    (hzero : ∀ i y b, q ≤ (y b).val → (T (tag i)).graph.openValue (T (tag i)).attach
      (roleTable C (tag i)) y = 0)
    (hlegal : ∀ i x, (T (tag i)).graph.openValue (T (tag i)).attach (roleTable C (tag i))
      (fun b => (x b).castLE hq) = term i x) :
    R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Fin q, ∏ i, term i (fun b => x (P.ends.symm ⟨i,b⟩).1) :=
  (mapWeight_eq_openValues tag P R C M src ports hz).trans
    (P.sum_boundary_eq_original hq _ term hzero hlegal)

/-- Apply the padding identity supplied by every record term's
`openValue_all`. The result is indexed by the old exterior wire states. -/
theorem mapWeight_of_paddedTerms [CommSemiring A] (R : LocalRules (I := I) T)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)
    (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (P.Edge (pieces (T := T) tag)))
    (src : M.graph = G)
    (ports : ∀ e b, M.portNumber e b = (endNumber R.slot (namedEnd tag P (e,b))).val)
    (hz : R.Accepts M L) {q : ℕ} (hq : q ≤ 2^s)
    (term : (i : O) → ((T (tag i)).Stub → Fin q) → A)
    (hpad : ∀ i y, (T (tag i)).graph.openValue (T (tag i)).attach (roleTable C (tag i)) y =
      padStubs (term i) y) :
    R.roleContraction M C ⟨L,hz⟩ =
      ∑ x : P.Wire → Fin q, ∏ i, term i (fun b => x (P.ends.symm ⟨i,b⟩).1) := by
  apply mapWeight_eq_oldWidthValues tag P R C M src ports hz hq term
  · intro i y b hb
    rw [hpad]
    exact dite_eq_right (fun h => (h b).not_ge hb)
  · intro i x
    rw [hpad, padStubs_castLE]

end Forward
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementCoefficient.lean
section

/-! # Padded local tables on the tree selected by a patch record -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.PatchShape.RecordTerm

open PlanarPatch UniformDecorations ReplacementTemplate

variable {K w : ℕ} {F : Type} [Field F] {R : PatchShape K} {hc : R.InternallyConnected}
  (u : R.RecordTerm hc w F)

/-- The same old address has the same formal variable in every record. -/
abbrev worldTable (F : Type) [Field F] (w : ℕ) : Tables (MvPolynomial (Address w) F) w :=
  fun θ a => MvPolynomial.X ⟨θ,a⟩

/-- Actual ternary coefficients, or the direct patch table, with all indices
in the new common alphabet. Each stub still uses the original width. -/
def localTable : u.piece.graph.StubTable u.piece.attach (Bits (8*w)) (MvPolynomial (Address w) F) :=
  match u with
  | .direct _ => singleTable (fun s : R.Stub => s.val.side) (R.oldValue (worldTable F w))
  | .pruned total large t hl _ _ _ => t.namedTable (rootMem total large t hl)
      (2^(8*w)) (2^w) (stubEquiv total t hl)

/-- This bound holds separately at each numbered role and each padded tuple. -/
theorem localTable_hasFormula (v a s) : HasFormula (2^(entryExponent K*(w+1))) (u.localTable v a s) := by
  cases u with
  | direct small =>
    apply (singleCoefficient_hasFormula_bound _ R.toPiece.graph R.toPiece.attach
      (K:=K) (w:=w) (by
        change Fintype.card (Fin R.size.val) ≤ K
        simpa only [Fintype.card_fin] using Nat.le_of_lt_succ R.size.isLt)
      R.total_degree_le (R.oldTable (worldTable F w)) (fun _ _ _ => HasFormula.input _) _ _).mono
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_max_left ..))
  | pruned total large t hl _ _ cost =>
    exact t.hasFormula_namedTable _ _ _ _ (Nat.one_le_pow _ _ (by decide)) cost v a s

/-- Every entry with an out-of-range original stub vanishes. -/
theorem localTable_stub_lt {v a s} (hn : u.localTable v a s ≠ 0) (p) : (s p).val < 2^w := by
  cases u with
  | direct small =>
    rcases v with ⟨⟩
    change padStubs _ _ ≠ 0 at hn
    by_contra! h
    apply hn
    apply dite_eq_right
    intro all
    exact (all p.val).not_ge h
  | pruned total large t hl _ _ _ => exact t.namedTable_stub_lt _ _ _ _ hn p

/-- The open contraction of this numbered template at a legal old boundary
tuple is precisely its selected summand of the straightening identity. -/
theorem openValue_cast (x : R.Stub → Bits w) :
    u.piece.graph.openValue u.piece.attach u.localTable
      (fun s => (x s).castLE (Nat.pow_le_pow_right (by decide) (by omega : w ≤ 8*w))) =
      u.value x := by
  cases u with
  | direct small =>
    exact single_openValue_old _ R.toPiece.graph R.toPiece.attach (R.oldTable (worldTable F w)) _ x
  | pruned total large t hl hb _ _ =>
    exact TrivalentTree.openValue_namedTable _ t _ _ hb _
      (stubNames_complete total t hl).1 (stubNames_complete total t hl).2 x _

/-- The equality of open tensors includes padded tuples that the old network
does not sum. A single illegal boundary value kills that summand. -/
theorem openValue_all (x : R.Stub → Bits (8*w)) :
    u.piece.graph.openValue u.piece.attach u.localTable x = padStubs u.value x := by
  by_cases good : ∀ s, (x s).val < 2^w
  · let y (s : R.Stub) : Bits w := ⟨(x s).val,good s⟩
    rw [padStubs, dite_eq_left good]
    exact u.openValue_cast y
  · rw [padStubs, dite_eq_right good]
    obtain ⟨s,hs⟩ := Classical.not_forall.mp good
    unfold openValue
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.prod_eq_zero (Finset.mem_univ (u.piece.attach s))
    by_contra hne
    exact hs (u.localTable_stub_lt hne ⟨s,rfl⟩)

end PortGraph.PatchShape.RecordTerm

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BoundedPatchReplacementTerm.lean
section

/-! # An ordered tensor tree for a noncrossing wiring

The triangulation sums the states at the ends of its separators. Only the
positive-width wires need an edge in the triangulation. The last corner supplies
the distinguished root stub and the other stubs appear in polygon order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical BigOperators

section

open PlanarPatch

namespace CornerReplacement

private def site (n i : ℕ) : Fin (n+1) := ⟨min i n, by omega⟩

private theorem site_val {n : ℕ} (i : Fin (n+1)) : site n i.val = i := by
  apply Fin.ext
  exact Nat.min_eq_left (by omega)

private theorem site_last (n : ℕ) : site n n = Fin.last n := site_val (Fin.last n)

/-- Read the distinguished boundary table as the single output of the root. -/
private theorem exists_rootTable {A V F I : Type*} [Field F] {d : V → ℕ} {v : V} {C : ℕ}
    (U : CornerTable (MvPolynomial I F) d A) (h : U.label = some v) (hc : U.FormulaBound C) :
    ∃ f : Fin (d v) → A → MvPolynomial I F, (∀ c a, HasFormula C (f c a)) ∧
      ∀ x, f (x v) = U.value x := by
  cases U with
  | scalar _ => cases h
  | stub v' u =>
    cases h
    exact ⟨fun c a => u a c, fun c a => hc a c, fun _ => rfl⟩

private theorem corner_cast {V B R : Type*} {d : V → ℕ} [CommSemiring R] {A : B → Type*}
    (U : ∀ i, CornerTable R d (A i)) (x : ∀ v, Fin (d v)) {i j : B} (h : i = j) (a : A i) :
    (U i).value x a = (U j).value x ((Equiv.cast (congrArg A h)) a) := by cases h; rfl

private theorem finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

/-- A port graph whose nontrivial wires lie on a polygon triangulation is computed
by a single ordered tree, uniformly in the boundary indices. -/
theorem exists_tree {F I E V : Type*} [Field F] [Fintype E] {n D C M : ℕ}
    (G : PortGraph (Fin (n+1)) E) (A : E → Type*) [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)]
    [stateFinite : ∀ i, Fintype (G.State A i)]
    {d : V → ℕ} (U : ∀ i, CornerTable (MvPolynomial I F) d (G.State A i))
    (v : V) (hroot : (U (Fin.last n)).label = some v) (hn : 0 < n)
    (T : PlanarPatch.Triangulation 0 n)
    (hT : ∀ e, ¬ Subsingleton (A e) → G.sortedEnds e ∈ T.edges)
    (hstate : ∀ i, Fintype.card (G.State A i) ≤ M) (hpair : M * M ≤ D)
    (hlabel : ∀ i u, (U i).label = some u → d u ≤ D) (hformula : ∀ i, (U i).FormulaBound C) :
    ∃ t : OrderedTensorTree (MvPolynomial I F) d (d v),
      t.labels = (List.finRange n).filterMap (fun i => (U i.castSucc).label) ∧
      t.Bounded D ∧ t.height ≤ n ∧ t.FormulaBound (C+1) ∧
      ∀ x, t.eval x (x v) = tablePairing MvPolynomial.C (G.wiring (K := F) A)
        (fun i => (U i).value x) := by
  let S := fun i : ℕ => G.State A (site n i)
  let U' := fun i : ℕ => U (site n i)
  let read (i : Fin (n+1)) : S i.val ≃ G.State A i :=
    Equiv.cast (congrArg (G.State A) (site_val i))
  let edge := G.edgeFactor (K := MvPolynomial I F) A S (fun i => read i)
  have hroot' : (U' n).label = some v := by
    change (U (site n n)).label = some v
    rw [site_last]
    exact hroot
  obtain ⟨out, hcost, hout⟩ := exists_rootTable (U' n) hroot' (hformula _)
  let t := T.rootedTree S U' edge out
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
  · change (T.orderedTree S U' edge).labels = _
    rw [T.orderedTree_labels, Nat.sub_zero, ← List.range_eq_range', ← finRange_vals,
      List.filterMap_map]
    congr 1
    funext i
    change (U (site n i.castSucc.val)).label = _
    rw [site_val]
  · refine ⟨hlabel _ _ hroot, T.orderedTree_bounded S U' edge ?_ ?_⟩
    · intro i j _
      rw [Fintype.card_prod]
      exact (Nat.mul_le_mul (hstate _) (hstate _)).trans hpair
    · exact fun _ u _ _ h => hlabel _ u h
  · simpa using T.rootedTree_height_le S U' edge out
  · apply T.rootedTree_formulaBound S U' edge out (fun _ _ _ => hformula _) _ hcost
    intro i j _ a b
    unfold edge PortGraph.edgeFactor
    split
    · simpa using HasFormula.const (I := I) (1 : F)
    · simpa using HasFormula.const (I := I) (0 : F)
  · intro x
    rw [show t.eval x (x v) = _ from T.rootedTree_eval_partition hn S U' edge out x (x v)
      (fun j => (U' j).value x) (fun _ _ => rfl) (hout x)]
    unfold tablePairing
    let e := Equiv.piCongrRight read
    refine Finset.sum_nbij' e e.symm (fun _ _ => by simp)
      (fun _ _ => by simp) (fun a _ => e.symm_apply_apply a)
      (fun b _ => e.apply_symm_apply b) ?_
    intro a _
    have hw := G.wiring_eq_prod_edgeFactor (K := MvPolynomial I F) A S (fun i => read i) T hT
      (Triangulation.polygonState a)
    simp only [Triangulation.polygonState_fin] at hw
    change _ * _ = MvPolynomial.C (G.wiring A (e a)) * _
    rw [mul_comm, ← hw]
    apply congrArg₂ (· * ·)
    · change G.wiring A (e a) = MvPolynomial.C (G.wiring A (e a))
      unfold PortGraph.wiring
      split <;> simp_all
    · apply Finset.prod_congr (by ext; simp)
      intro i _
      exact corner_cast U x (site_val i) (a i)

end CornerReplacement

namespace ChordGraph

/-- A rooted polygon triangulation containing all positive-width chords. -/
theorem exists_support_triangulation {n : ℕ} (hn : 0 < n) (g : Widths (n+1))
    (hg : Noncrossing g) : ∃ T : PlanarPatch.Triangulation 0 n, ∀ e : Chord (n+1),
      g e ≠ 0 → (e.1.1.val, e.1.2.val) ∈ T.edges := by
  let W (a b : ℕ) := ∃ e : Chord (n+1), e.1.1.val = a ∧ e.1.2.val = b ∧ g e ≠ 0
  have hW : ∀ a b c d, W a c → W b d → a < b → b < c → c < d → False := by
    rintro _ _ _ _ ⟨⟨⟨a,c⟩,hac⟩, rfl, rfl, hp⟩ ⟨⟨⟨b,d⟩,hbd⟩,rfl,rfl,hq⟩ hab hbc hcd
    exact (hg (a := a) (b := b) (c := c) (d := d) hab hbc hcd).elim hp hq
  obtain ⟨T,hT⟩ := PlanarPatch.exists_triangulation W hW 0 n hn
  exact ⟨T, fun e he => hT _ _ (Nat.zero_le _) e.2 (by have := e.1.2.isLt; omega)
    ⟨e,rfl,rfl,he⟩⟩

set_option maxHeartbeats 600000 in
/-- The transformed tables of a straightening term admit a single ordered tree.
The load bound controls both endpoints of every separator, giving width `8*w`. -/
theorem noncrossing_term_tree {n w C : ℕ} {F I V : Type*} [Field F] {d : V → ℕ}
    (hn : 0 < n) (g : Widths (n+1)) (hg : Noncrossing g)
    (hload : ∀ i, load i g ≤ 4*w)
    (U : ∀ i, CornerTable (MvPolynomial I F) d ((raw F g).Leg i))
    (v : V) (hroot : (U (Fin.last n)).label = some v)
    (hlabel : ∀ i u, (U i).label = some u → d u ≤ 2^(8*w))
    (hformula : ∀ i, (U i).FormulaBound C) :
    ∃ t : OrderedTensorTree (MvPolynomial I F) d (d v),
      t.labels = (List.finRange n).filterMap (fun i => (U i.castSucc).label) ∧
      t.Bounded (2^(8*w)) ∧ t.height ≤ n ∧ t.FormulaBound (C+1) ∧
      ∀ x, t.eval x (x v) = tablePairing MvPolynomial.C (raw F g).coeff
        (fun i => (U i).value x) := by
  obtain ⟨T, hT⟩ := exists_support_triangulation hn g hg
  have hc := CornerReplacement.exists_tree (D := 2^(8*w)) (C := C) (M := 2^(4*w))
    (F := F) (I := I) (d := d) (stateFinite := (raw F g).finiteLeg) (portGraph (n+1)) (Index g) U v hroot hn T
  refine hc ?_ ?_ ?_ hlabel hformula
  · intro e he
    have hp : g e ≠ 0 := by
      intro hz
      apply he
      simp only [Index, hz, pow_zero]
      infer_instance
    simpa [PortGraph.sortedEnds,portGraph, Nat.min_eq_left e.2.le, Nat.max_eq_right e.2.le]
      using hT e hp
  · intro i
    exact (card_state g i).le.trans (Nat.pow_le_pow_right (by decide) (hload i))
  · rw [← pow_add, show 4*w+4*w=8*w by omega]

end ChordGraph
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ChordGraph/BoundedPatchReplacement.lean
section

/-! # Replacing a bounded polygon patch by an ordinary sum of ordered trees

The straightening matrices depend only on the coordinate wiring. The entries of
the corner tables can in particular be independent polynomial indeterminates.
One division-free arithmetic program computes every entry of every pruned tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace ChordGraph

open SiteTensor PlanarPatch Arithmetic

private theorem transformed_cost (w : ℕ) : (2^(4*w)+1)*2+1 ≤ 2^(7*(w+1)) := by
  have h : 1 ≤ 2^(4*w) := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 2^(4*w)*2^3 := by omega
    _ = 2^(4*w+3) := (pow_add 2 _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The uniform bound holds for all polynomial inputs in a finite local format
representing the wiring. The final polygon site carries the distinguished output
stub, and each of the other stubs appears in the polygon order. -/
theorem bounded_replacement_in_format {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ {n w : ℕ}, 0 < n → n+1 ≤ 5*K → ∀ (g : Widths (n+1)),
      total g ≤ 4*K*w → (∀ i, load i g ≤ 4*w) →
      ∀ R : Raw.{0} (Fin (n+1)) F, ofRaw R = graphClass F g →
      (∀ i, Fintype.card (R.Leg i) ≤ 2^(4*w)) →
      ∀ {V I : Type} {d : V → ℕ} (U : ∀ i, CornerTable (MvPolynomial I F) d (R.Leg i))
        (v : V), (U (Fin.last n)).label = some v →
      (∀ i b, (U i).label = some b → d b ≤ 2^(8*w)) → (∀ i, (U i).FormulaBound 1) →
      let labels := (List.finRange n).filterMap (fun i => (U i.castSucc).label)
      2 ≤ labels.length →
      ∃ (L : ℕ) (u : Fin L → TrivalentTree (MvPolynomial I F) d (d v)),
        L ≤ 2^(w+c) ∧
        (∀ j, (u j).labels = labels ∧ (u j).Bounded (2^(8*w)) ∧
          (u j).vertices + 2 = labels.length + 1) ∧
        (∀ j, (u j).FormulaBound (2^((20*(2*(5*K)+1)+7)*(w+1)))) ∧
        (∀ x, tablePairing MvPolynomial.C R.coeff (fun i => (U i).value x) =
          ∑ j, (u j).eval x (x v)) ∧
        ∃ (r : ℕ) (p : Program F I r) (out : (j : Fin L) → (u j).Entry → Fin r),
          (∀ j e, registerPolynomial p (out j e) = (u j).entry e) ∧
          p.cost ≤ 2^((c+1+5*K+24+20*(2*(5*K)+1)+7)*(w+1)) := by
  obtain ⟨c,hc⟩ := bounded_patch_maps noPlane K hK
  refine ⟨c,?_⟩
  intro n w hn hnk g hg hload R hR hcard V I d U v hv hlabel hform labels hlen
  obtain ⟨L,t,M,hL,hterms,heq⟩ := hc n hnk w g hg R hR (raw F) (ofRaw_raw F)
  let U' (j : Fin L) (i : Fin (n+1)) := (U i).transpose (fun b a => MvPolynomial.C (M j i b a))
  have hlabel' (j i) : (U' j i).label = (U i).label := CornerTable.label_transpose _ _
  have hf (j i) : (U' j i).FormulaBound ((2^(4*w)+1)*2) := by
    have h := (U i).transpose_formulaBound (M j i) (hform i)
    cases hU : U i with
    | scalar f =>
      simp only [U', hU, CornerTable.transpose, CornerTable.FormulaBound] at *
      exact fun b => (h b).mono (by gcongr; exact hcard i)
    | stub s f =>
      simp only [U', hU, CornerTable.transpose, CornerTable.FormulaBound] at *
      exact fun b o => (h b o).mono (by gcongr; exact hcard i)
  choose trees hlabels hb hh hf' heval using fun j => noncrossing_term_tree hn (t j)
    (hterms j).1 (fun i => ((hterms j).2 i).trans (hload i)) (U' j) v
    ((hlabel' j _).trans hv) (fun i b h => hlabel i b ((hlabel' j i).symm.trans h)) (hf j)
  have hl (j) : (trees j).labels = labels := by
    simpa only [hlabel', labels] using hlabels j
  have hln : labels.length ≤ n := by
    exact (List.length_filterMap_le _ _).trans_eq List.length_finRange
  obtain ⟨u,hu,hformulas,r,p,out,he,hcost⟩ := compile_pruned_patch_with_formulas (w := w) (D := 2^(8*w)) (C := (2^(4*w)+1)*2+1) (c := c) (a := 7) (H := 5*K)
    (n := 5*K) trees (by simpa only [Fintype.card_fin] using hL) le_rfl (Nat.le_add_left 1 _) (transformed_cost w) hb hf'
    (fun j => (hh j).trans (Nat.le_trans (Nat.le_succ n) hnk)) (fun j => (hl j).symm ▸ hlen)
    (fun j => by rw [hl]; exact hln.trans ((Nat.le_succ _).trans (hnk.trans (Nat.le_succ _))))
  refine ⟨L,u,hL,fun j => ⟨(hu j).1.trans (hl j),(hu j).2.1,by rw [(hu j).2.2.1, hl]⟩,
    hformulas,?_,r,p,out,he,hcost⟩
  let z (j : Fin L) (b : ∀ i, R.Leg i) :=
    ∑ a, (raw F (t j)).coeff a * ∏ i, M j i (b i) (a i)
  have hz : R.coeff = ∑ j, z j := by
    ext x
    rw [Finset.sum_apply]
    exact heq x
  intro x
  rw [hz, tablePairing_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [congrFun ((hu j).2.2.2 x) (x v), heval]
  rw [tablePairing_transpose MvPolynomial.C (z j) (raw F (t j)).coeff (M j) (fun _ => Finset.sum_congr (by ext; simp) (fun _ _ => rfl))]
  congr 1
  funext i a
  exact ((U i).value_transpose (fun b s => MvPolynomial.C (M j i b s)) x a).symm

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/BoundedPatchReplacementOpen.lean
section

/-! # The patch replacement theorem on the original open incidence graph -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

open SiteTensor ChordGraph PlanarPatch Arithmetic

variable {V E B : Type} [Fintype E] [Fintype V] [Fintype B]

/-- One independent variable for each entry of an original local table. -/
abbrev PatchEntry (G : PortGraph V E) (attach : B → V) (q : ℕ) :=
  (v : V) × (G.Port v → Fin q) × ({b // attach b = v} → Fin q)

def inputTable (G : PortGraph V E) (attach : B → V) (q : ℕ) (F : Type*) [Field F] :
    G.StubTable attach (Fin q) (MvPolynomial (G.PatchEntry attach q) F) :=
  fun v a s => MvPolynomial.X ⟨v,a,s⟩

omit [Fintype B] in
/-- Specialize the independent input entries to any tables over a commutative
algebra. The enumeration of internal assignments is unchanged. -/
theorem specialize_inputTable (G : PortGraph V E) (attach : B → V) (q : ℕ)
    {F R : Type*} [Field F] [CommSemiring R] (h : F →+* R) (u : G.StubTable attach (Fin q) R)
    (x : B → Fin q) :
    MvPolynomial.eval₂Hom h (fun e : G.PatchEntry attach q => u e.1 e.2.1 e.2.2)
      (G.openValue attach (G.inputTable attach q F) x) = G.openValue attach u x := by
  simp [openValue, inputTable]

private theorem card_le_transport {α : Type*} {f g : Fintype α} {N : ℕ}
    (h : @Fintype.card α f ≤ N) : @Fintype.card α g ≤ N := by
  cases Subsingleton.elim f g
  exact h

private theorem contraction_eq_raw_pairing {J D : Type} [Fintype J] [Fintype D]
    {F R : Type*} [Field F] [CommSemiring R] (h : F →+* R)
    (H : PortGraph J D) (A : D → Type) [∀ e, Fintype (A e)]
    (U : ∀ j, (H.rawWiring F A).Leg j → R) :
    H.contraction (A := A) U = tablePairing h (H.rawWiring F A).coeff U := by
  unfold rawWiring at U ⊢
  dsimp only at U ⊢
  rw [contraction_eq_wiring]
  unfold tablePairing
  apply Finset.sum_congr (by ext; simp)
  intro a _
  congr 1
  unfold wiring
  split <;> simp

set_option maxHeartbeats 1200000 in
/-- The large-stub case of patch replacement. The closure uses an arbitrary polygon
numbering with the prescribed boundary order, ending at the designated root.
The symbolic trees and the program for their entries depend only on this numbering,
the original incidence map, and the ground field. -/
theorem large_stub_replacement {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ {V E B : Type} [Fintype E] [Fintype V] [Fintype B] (G : PortGraph V E) (attach : B → V) (w n : ℕ)
      (order : V ⊕ B ≃ Fin (n+1)) (b : B), order (.inr b) = Fin.last n →
      Fintype.card V ≤ K → (∀ v, Fintype.card (G.Port v) + Fintype.card {s // attach s = v} ≤ 4) →
      4 ≤ Fintype.card B →
      ∃ (L : ℕ) (u : Fin L → TrivalentTree (MvPolynomial (G.PatchEntry attach (2^w)) F)
        (fun _ : B => 2^w) (2^w)),
        L ≤ 2^(w+c) ∧
        (∀ j, (u j).labels = (List.finRange n).filterMap (fun i => stubLabel order i.castSucc) ∧
          (u j).Bounded (2^(8*w)) ∧ (u j).vertices + 2 = Fintype.card B) ∧
        (∀ j, (u j).FormulaBound (2^((20*(2*(5*K)+1)+7)*(w+1)))) ∧
        (∀ x, G.openValue attach (G.inputTable attach (2^w) F) x = ∑ j, (u j).eval x (x b)) ∧
        ∃ (r : ℕ) (p : Program F (G.PatchEntry attach (2^w)) r) (out : (j : Fin L) → (u j).Entry → Fin r),
          (∀ j e, registerPolynomial p (out j e) = (u j).entry e) ∧
          p.cost ≤ 2^((c+1+5*K+24+20*(2*(5*K)+1)+7)*(w+1)) := by
  obtain ⟨c,hc⟩ := bounded_replacement_in_format noPlane K hK
  refine ⟨c,?_⟩
  intro V E B _ _ _ G attach w n order b hroot hVK hdeg hlarge
  let H := G.closeStubs attach order
  let g := H.chordWidths (fun _ => w)
  let A := fun _ : E ⊕ B => Fin (2^w)
  let R := H.rawWiring F A
  let table := G.inputTable attach (2^w) F
  let U : ∀ i, CornerTable (MvPolynomial (G.PatchEntry attach (2^w)) F) (fun _ : B => 2^w) (R.Leg i) :=
    G.closedCorners attach order table
  obtain ⟨hv,he⟩ := G.closed_size_bounds attach hVK hdeg
  have hverts := Fintype.card_congr order
  rw [Fintype.card_fin] at hverts
  have hsum : total g ≤ 4*K*w := (H.total_chordWidths_le _).trans (by simpa using Nat.mul_le_mul_right w he)
  have hdeg' (i) : Fintype.card (H.Port i) ≤ 4 :=
    card_le_transport (G.closed_degree_le attach order hdeg i)
  have hload i : load i g ≤ 4*w := (H.load_chordWidths_le _ i).trans
    (by simpa using Nat.mul_le_mul_right w (hdeg' i))
  have hstate i : Fintype.card (R.Leg i) ≤ 2^(4*w) := by
    have h : Fintype.card (H.Port i → Fin (2^w)) ≤ 2^(4*w) := by
      rw [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w (hdeg' i))
    exact card_le_transport h
  have hUF (i) : (U i).FormulaBound 1 :=
    G.closedCorners_formula attach order table (fun v a s => HasFormula.input _) i
  have hUlabel (i) : (U i).label = stubLabel order i := G.closedCorners_label attach order table i
  have hlab : (List.finRange n).filterMap (fun i => (U i.castSucc).label) =
      (List.finRange n).filterMap (fun i => stubLabel order i.castSucc) := by simp only [hUlabel]
  have hlen := nonroot_stub_count order hroot
  have hn : 0 < n := by rw [Fintype.card_sum] at hverts; omega
  obtain ⟨L,u,hL,hu,hform,hval,r,p,out,hp,hcost⟩ := hc hn (hverts ▸ hv) g hsum hload R
    (H.ofRaw_rawWiring_eq_graphClass F _) hstate U b
    (by rw [hUlabel, ← hroot]; simp [stubLabel])
    (fun _ _ _ => Nat.pow_le_pow_right (by decide) (by omega : w ≤ 8*w)) hUF
    (by rw [hlab]; omega)
  refine ⟨L,u,hL,fun j => ⟨?_,(hu j).2.1,?_⟩,hform,?_,r,p,out,hp,hcost⟩
  · simpa only [hlab] using (hu j).1
  · have hj := (hu j).2.2
    simpa only [hlab, hlen] using hj
  · intro x
    rw [G.openValue_eq_closed attach order table x]
    refine Eq.trans ?_ (hval x)
    exact contraction_eq_raw_pairing MvPolynomial.C H A (fun i => (U i).value x)

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/BoundedPatchReplacementPrescribed.lean
section

/-! # Patch replacement with a prescribed cyclic order on the named stubs -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

open PlanarPatch Arithmetic

/-- A cut of the prescribed cyclic order lists the stubs in `Fin (b+1)`, with
the last one serving as the root. The wiring alone determines the list of
trees. Their symbolic identity specializes to every assignment of patch entries
over every commutative ground-field algebra. -/
theorem ordered_patch_replacement {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ {V E B : Type} [Fintype E] [Fintype V] [Fintype B]
      (G : PortGraph V E) (attach : B → V) (w b : ℕ) (stubs : B ≃ Fin (b+1)),
      Fintype.card V ≤ K → (∀ v, Fintype.card (G.Port v) + Fintype.card {s // attach s = v} ≤ 4) →
      3 ≤ b →
      ∃ (L : ℕ) (u : Fin L → TrivalentTree (MvPolynomial (G.PatchEntry attach (2^w)) F)
        (fun _ : B => 2^w) (2^w)), L ≤ 2^(w+c) ∧
        (∀ j, (u j).labels = (List.finRange b).map (fun i => stubs.symm i.castSucc) ∧
          (u j).Bounded (2^(8*w)) ∧ (u j).vertices + 2 = Fintype.card B) ∧
        (∀ j, (u j).FormulaBound (2^((20*(2*(5*K)+1)+7)*(w+1)))) ∧
        (∀ {R : Type*} [CommSemiring R] (h : F →+* R) (T : G.StubTable attach (Fin (2^w)) R)
          (x : B → Fin (2^w)), G.openValue attach T x =
            ∑ j, ((u j).map (MvPolynomial.eval₂Hom h (fun e : G.PatchEntry attach (2^w) =>
              T e.1 e.2.1 e.2.2))).eval x (x (stubs.symm (Fin.last b)))) ∧
        ∃ (r : ℕ) (p : Program F (G.PatchEntry attach (2^w)) r) (out : (j : Fin L) → (u j).Entry → Fin r),
          (∀ j e, registerPolynomial p (out j e) = (u j).entry e) ∧
          p.cost ≤ 2^((c+1+5*K+24+20*(2*(5*K)+1)+7)*(w+1)) := by
  obtain ⟨c,hc⟩ := large_stub_replacement noPlane K hK
  refine ⟨c,?_⟩
  intro V E B _ _ _ G attach w b stubs hv hd hlarge
  let old := Fintype.equivFin V
  let order := polygonOrder old stubs
  have hb : Fintype.card B = b+1 := (Fintype.card_congr stubs).trans (Fintype.card_fin _)
  obtain ⟨L,u,hL,hu,hw,hval,hprog⟩ := hc G attach w (Fintype.card V + b) order
    (stubs.symm (Fin.last b)) (polygonOrder_root old stubs) hv hd (by omega)
  refine ⟨L,u,hL,fun j => ⟨(hu j).1.trans (polygonOrder_stubs old stubs),(hu j).2⟩,
    hw,?_,hprog⟩
  intro R _ h T x
  let f := MvPolynomial.eval₂Hom h (fun e : G.PatchEntry attach (2^w) => T e.1 e.2.1 e.2.2)
  calc
    _ = f (G.openValue attach (G.inputTable attach (2^w) F) x) :=
      (G.specialize_inputTable attach _ h T x).symm
    _ = ∑ j, f ((u j).eval x (x (stubs.symm (Fin.last b)))) := by rw [hval, map_sum]
    _ = _ := Finset.sum_congr rfl (fun j _ => ((u j).eval_map f _ _).symm)

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementList.lean
section

/-! # The record-indexed list of planar replacements

The canonical spanning-tree contour determines all boundary indices. The
symbolic patch program uses one variable per old vertex table entry. Renaming
these variables to the addresses of the shared tables preserves formula weight.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.PatchShape

open PlanarPatch Arithmetic UniformDecorations MvPolynomial

private theorem hasFormula_relabel {F I J : Type*} [Field F] (f : I → J) {C : ℕ}
    {p : MvPolynomial I F} (hp : HasFormula C p) :
    HasFormula C (eval₂Hom MvPolynomial.C (fun i => X (f i)) p) := by
  obtain ⟨e,rfl,hc⟩ := hp
  have go (t : Expression F I) : ∃ t' : Expression F J, expressionPolynomial t' =
      eval₂Hom MvPolynomial.C (fun i => X (f i)) (expressionPolynomial t) ∧ t'.cost = t.cost := by
    induction t with
    | constant c => exact ⟨.constant c, by simp only [expressionPolynomial, eval₂Hom_C],rfl⟩
    | input i => exact ⟨.input (f i), by simp only [expressionPolynomial, eval₂Hom_X'],rfl⟩
    | add l r il ir =>
      obtain ⟨a,ha,ca⟩ := il
      obtain ⟨b,hb,cb⟩ := ir
      exact ⟨.add a b, by simp only [expressionPolynomial, map_add, ha, hb],
        by simp [Expression.cost, ca, cb]⟩
    | sub l r il ir =>
      obtain ⟨a,ha,ca⟩ := il
      obtain ⟨b,hb,cb⟩ := ir
      exact ⟨.sub a b, by simp only [expressionPolynomial, map_sub, ha, hb],
        by simp [Expression.cost, ca, cb]⟩
    | mul l r il ir =>
      obtain ⟨a,ha,ca⟩ := il
      obtain ⟨b,hb,cb⟩ := ir
      exact ⟨.mul a b, by simp only [expressionPolynomial, map_mul, ha, hb],
        by simp [Expression.cost, ca, cb]⟩
  obtain ⟨u,hu,hcost⟩ := go e
  exact ⟨u,hu, hcost ▸ hc⟩

private theorem tree_formula_map {F I J V : Type*} [Field F] {d : V → ℕ}
    (f : I → J) {q C : ℕ} (t : TrivalentTree (MvPolynomial I F) d q) (hf : t.FormulaBound C) :
    (t.map (eval₂Hom MvPolynomial.C (fun i => X (f i)))).FormulaBound C := by
  induction t with
  | port => exact fun e => nomatch e
  | branch B l r hl hr =>
    rintro (⟨i,a,b⟩ | (e | e))
    · exact hasFormula_relabel f (hf (.inl (i,a,b)))
    · exact hl (fun e => hf (.inr (.inl e))) e
    · exact hr (fun e => hf (.inr (.inr e))) e

/-- The same list-length constant works for every valid shape and every old
width. In the direct case the list has precisely one element, even on the
scalar patch. List indices remain distinguishable if two tree tensors agree. -/
theorem recordCatalogue {F : Type} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ (R : PatchShape K) (hc : R.InternallyConnected) (w : ℕ),
      ∃ (L : ℕ) (u : Fin L → R.RecordTerm hc w F), L ≤ 2^(w+c) ∧
        ∀ x, R.oldValue (fun θ a => X ⟨θ,a⟩) x = ∑ j, (u j).value x := by
  obtain ⟨c,hc⟩ := ordered_patch_replacement noPlane K hK
  refine ⟨c,?_⟩
  intro R hconn w
  by_cases small : Fintype.card R.Stub ≤ 3
  · refine ⟨1, fun _ => .direct small, Nat.one_le_pow _ _ (by decide), ?_⟩
    intro x
    simp [RecordTerm.value]
  let b := Fintype.card R.Stub - 1
  have card : Fintype.card R.Stub = b+1 := by dsimp [b]; omega
  let e := R.contourSlots hconn card
  let G := R.toPiece.graph
  let A := R.toPiece.attach
  obtain ⟨L,trees,hL,ht,hf,he,-⟩ := hc G A w b e (by
    change Fintype.card (Fin R.size.val) ≤ K
    simpa using Nat.le_of_lt_succ R.size.isLt) R.total_degree_le (by omega)
  let addr (i : G.PatchEntry A (2^w)) := R.oldAddress i.1 i.2.1 i.2.2
  let U (θ : MapType) (a : Fin θ.degree.val → Bits w) : MvPolynomial (Address w) F := X ⟨θ,a⟩
  let φ := eval₂Hom MvPolynomial.C (fun i => X (R := F) (addr i))
  let u (j : Fin L) : R.RecordTerm hconn w F :=
    .pruned card (by omega) ((trees j).map φ) (by simpa using (ht j).1)
      (by simpa using (ht j).2.1) (by simpa using (ht j).2.2)
      (fun e => ((tree_formula_map addr _ (hf j)) e).mono (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (Nat.le_max_right ..))))
  exact ⟨L,u,hL,fun x => he MvPolynomial.C (R.oldTable U) x⟩

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI

end
