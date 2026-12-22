module

public import specs.LoopAlgebras.Lifting
public import proofs.LoopAlgebras.UniformSchedules
public import proofs.LoopAlgebras.Schedule
public import proofs.LoopAlgebras.Main
public import proofs.LoopAlgebras.CentralAlgorithm
public import proofs.LoopAlgebras.CentralProduct
public import proofs.LoopAlgebras.SignedLoop
public import proofs.LoopAlgebras.HadamardSchedule
public import proofs.LoopAlgebras.AlgorithmResources
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.BigOperators

/-! Proofs of the lifting statements specified in
`specs/LoopAlgebras/Lifting.lean`. -/

set_option autoImplicit false

public section

open Classical Polynomial

namespace MachineProofs.LoopAlgebras.Proofs

open Arithmetic Arithmetic.Proofs

theorem binary_irreducible_monic : Statements.BinaryIrreducibleMonic := by
  intro f hf
  have h0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf.ne_zero
  unfold Monic
  revert h0
  generalize f.leadingCoeff = c
  intro h0
  fin_cases c
  · exact absurd rfl h0
  · rfl

theorem digit_representative_unique : Statements.DigitRepresentativeUnique := by
  intro p hp φ hφ e
  haveI : Fact p.Prime := ⟨hp⟩
  set d := φ.natDegree with hd
  set g := Function.surjInv (AdjoinRoot.mk_surjective (g := φ)) e with hg
  set r := g %ₘ φ with hr
  have hge : AdjoinRoot.mk φ g = e := Function.surjInv_eq _ e
  have hrdeg : r.degree < φ.degree := degree_modByMonic_lt g hφ
  have hre : AdjoinRoot.mk φ r = e := by
    rw [← hge, AdjoinRoot.mk_eq_mk]
    refine ⟨-(g /ₘ φ), ?_⟩
    have := modByMonic_add_div g φ
    linear_combination this
  have hrzero : ∀ i, d ≤ i → r.coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hrdeg (by
      rw [degree_eq_natDegree hφ.ne_zero]; exact_mod_cast hi))
  have hcoeff : ∀ i, (digitRepresentative p φ e).coeff i =
      if i < d then ((r.coeff i).val : ℤ) else 0 := by
    intro i
    simp only [digitRepresentative, ← hg, ← hr, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · by_cases hi : i < d
      · simp [hi, Finset.mem_range]
      · simp [hi, Finset.mem_range, hrzero i (by omega)]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hi; simp only [Finset.mem_range, not_lt] at hi
      simp [show ¬ i < d by omega, hrzero i hi]
  have hmap : (digitRepresentative p φ e).map (Int.castRingHom (ZMod p)) = r := by
    ext i
    rw [coeff_map, hcoeff]
    by_cases hi : i < d
    · simp [hi]
    · simp only [hi, if_false, map_zero]
      symm
      apply coeff_eq_zero_of_degree_lt
      calc r.degree < φ.degree := hrdeg
        _ = d := degree_eq_natDegree hφ.ne_zero
        _ ≤ i := by exact_mod_cast (not_lt.mp hi)
  have hrep : IsDigitRepresentative (reduceDigits p φ) d p (digitRepresentative p φ e) e := by
    refine ⟨?_, fun i => ?_, ?_⟩
    · rw [degree_lt_iff_coeff_zero]
      intro i hi
      rw [hcoeff, if_neg (by exact_mod_cast not_lt.mpr hi)]
    · rw [hcoeff]
      split_ifs
      · exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
      · exact ⟨le_rfl, by exact_mod_cast hp.pos⟩
    · simp [reduceDigits, hmap, hre]
  refine ⟨hrep, fun P hP => ?_⟩
  obtain ⟨hPdeg, hPcoeff, hPred⟩ := hP
  obtain ⟨hQdeg, hQcoeff, hQred⟩ := hrep
  set Q := digitRepresentative p φ e
  have hdiff : (P.map (Int.castRingHom (ZMod p))) - (Q.map (Int.castRingHom (ZMod p))) = 0 := by
    apply eq_zero_of_dvd_of_degree_lt
    · rw [← AdjoinRoot.mk_eq_mk]
      have h1 : reduceDigits p φ P = AdjoinRoot.mk φ (P.map (Int.castRingHom (ZMod p))) := rfl
      have h2 : reduceDigits p φ Q = AdjoinRoot.mk φ (Q.map (Int.castRingHom (ZMod p))) := rfl
      rw [← h1, ← h2, hPred, hQred]
    · calc ((P.map (Int.castRingHom (ZMod p))) - (Q.map (Int.castRingHom (ZMod p)))).degree
          ≤ max (P.map (Int.castRingHom (ZMod p))).degree (Q.map (Int.castRingHom (ZMod p))).degree :=
            degree_sub_le _ _
        _ < φ.degree := by
            rw [degree_eq_natDegree hφ.ne_zero]
            exact max_lt (lt_of_le_of_lt (degree_map_le) hPdeg) (lt_of_le_of_lt (degree_map_le) hQdeg)
  ext i
  have hi := congrArg (fun q => q.coeff i) hdiff
  simp only [coeff_sub, coeff_map, eq_intCast, coeff_zero, sub_eq_zero] at hi
  have hP' := hPcoeff i
  have hQ' := hQcoeff i
  rw [ZMod.intCast_eq_intCast_iff'] at hi
  rw [Int.emod_eq_of_lt hP'.1 hP'.2, Int.emod_eq_of_lt hQ'.1 hQ'.2] at hi
  exact hi

/-- Ring homomorphisms commute with the signed loop product. -/
theorem signed_lifting_lemma : Statements.SignedLiftingLemma := by
  intro f hf l σ x y
  have hmon := binary_irreducible_monic f hf
  have hdeg : 1 ≤ f.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hf)
  have hrep := fun c => (digit_representative_unique 2 Nat.prime_two f hmon c).1
  -- coefficientwise ring homomorphisms commute with the loop product
  have hmap : ∀ {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (a b : LoopCoordinates S l) g,
      φ (loopProductWith σ a b g) = loopProductWith σ (fun h => φ (a h)) (fun h => φ (b h)) g := by
    intro S T _ _ φ a b g
    simp [loopProductWith, map_sum, apply_ite φ]
  -- for each first factor exactly one second factor has a given product
  have hunique : ∀ (a g : SignedIndex l), ∃! b : SignedIndex l, signedMultiplyWith σ a b = g := by
    intro a g
    refine ⟨(Bool.xor (Bool.xor a.1 g.1) (σ a.2 (xorIndex a.2 g.2)), xorIndex a.2 g.2), ?_, ?_⟩
    · ext
      · simp only [signedMultiplyWith, (xor_index_cancel l a.2 g.2).1]
        cases a.1 <;> cases g.1 <;> cases σ a.2 (xorIndex a.2 g.2) <;> rfl
      · simp only [signedMultiplyWith, (xor_index_cancel l a.2 g.2).1]
    · rintro ⟨s, q⟩ hb
      have hq : q = xorIndex a.2 g.2 := by
        rw [← hb]; simp only [signedMultiplyWith, (xor_index_cancel l a.2 q).1]
      subst hq
      ext
      · have := congrArg Prod.fst hb
        simp only [signedMultiplyWith] at this ⊢
        rw [← this]
        cases a.1 <;> cases s <;> cases σ a.2 (xorIndex a.2 g.2) <;> rfl
      · rfl
  -- the coefficients of a product of two binary polynomials of degree below `k`
  have hpoly : ∀ P Q : ℤ[X], P.degree < f.natDegree → Q.degree < f.natDegree →
      (∀ i, 0 ≤ P.coeff i ∧ P.coeff i < 2) → (∀ i, 0 ≤ Q.coeff i ∧ Q.coeff i < 2) →
      (P * Q).natDegree ≤ 2 * f.natDegree - 2 ∧
      ∀ i, 0 ≤ (P * Q).coeff i ∧ (P * Q).coeff i ≤ f.natDegree := by
    intro P Q hP hQ hPc hQc
    have hPn : P.natDegree ≤ f.natDegree - 1 := by
      rcases eq_or_ne P 0 with h | h
      · simp [h]
      · have := (natDegree_lt_iff_degree_lt h).mpr hP
        omega
    have hQn : Q.natDegree ≤ f.natDegree - 1 := by
      rcases eq_or_ne Q 0 with h | h
      · simp [h]
      · have := (natDegree_lt_iff_degree_lt h).mpr hQ
        omega
    refine ⟨(natDegree_mul_le).trans (by omega), fun i => ⟨?_, ?_⟩⟩
    · rw [coeff_mul]
      exact Finset.sum_nonneg (fun x _ => mul_nonneg (hPc _).1 (hQc _).1)
    · rw [coeff_mul]
      calc ∑ x ∈ Finset.antidiagonal i, P.coeff x.1 * Q.coeff x.2
          ≤ ∑ x ∈ (Finset.antidiagonal i).filter (fun x => x.1 < f.natDegree), (1 : ℤ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum (fun x _ => ?_)
            split_ifs with hx
            · have h1 : P.coeff x.1 ≤ 1 := by linarith [(hPc x.1).2]
              have h2 : Q.coeff x.2 ≤ 1 := by linarith [(hQc x.2).2]
              nlinarith [(hPc x.1).1, (hQc x.2).1]
            · have : P.coeff x.1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
              simp [this]
        _ ≤ f.natDegree := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            have : ((Finset.antidiagonal i).filter (fun x => x.1 < f.natDegree)).card ≤ f.natDegree := by
              calc ((Finset.antidiagonal i).filter (fun x => x.1 < f.natDegree)).card
                  ≤ (Finset.range f.natDegree).card := by
                    apply Finset.card_le_card_of_injOn (fun x => x.1)
                    · intro x hx; simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx
                      simpa using hx.2
                    · intro x hx y hy hxy
                      simp only [Finset.coe_filter, Finset.mem_antidiagonal, Set.mem_setOf_eq] at hx hy
                      ext
                      · exact hxy
                      · simp only at hxy; omega
                _ = f.natDegree := Finset.card_range _
            exact_mod_cast this
  -- the product as a sum over the first factor
  let dv : SignedIndex l → SignedIndex l → SignedIndex l := fun a g => (hunique a g).choose
  have hdv : ∀ a g, signedMultiplyWith σ a (dv a g) = g := fun a g => (hunique a g).choose_spec.1
  have hsum : ∀ g, loopProductWith σ (binaryLift f x) (binaryLift f y) g =
      ∑ a, binaryLift f x a * binaryLift f y (dv a g) := by
    intro g
    simp only [loopProductWith]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single (dv a g)]
    · rw [if_pos (hdv a g)]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb ((hunique a g).choose_spec.2 b h)
    · simp
  have hcard : Fintype.card (SignedIndex l) = 2 * 2 ^ l := by
    simp [SignedIndex, Fintype.card_prod, index_cardinality]
  have hbounds : ∀ g, (loopProductWith σ (binaryLift f x) (binaryLift f y) g).natDegree ≤
        2 * f.natDegree - 2 ∧
      ∀ i, 0 ≤ (loopProductWith σ (binaryLift f x) (binaryLift f y) g).coeff i ∧
        (loopProductWith σ (binaryLift f x) (binaryLift f y) g).coeff i ≤ 2 * f.natDegree * 2 ^ l := by
    intro g
    have hterm := fun a => hpoly (binaryLift f x a) (binaryLift f y (dv a g))
      (hrep (x a)).1 (hrep (y (dv a g))).1 (hrep (x a)).2.1 (hrep (y (dv a g))).2.1
    rw [hsum]
    refine ⟨natDegree_sum_le_of_forall_le _ _ (fun a _ => (hterm a).1), fun i => ⟨?_, ?_⟩⟩
    · rw [finset_sum_coeff]
      exact Finset.sum_nonneg (fun a _ => ((hterm a).2 i).1)
    · rw [finset_sum_coeff]
      calc ∑ a, (binaryLift f x a * binaryLift f y (dv a g)).coeff i
          ≤ ∑ _a : SignedIndex l, (f.natDegree : ℤ) := Finset.sum_le_sum (fun a _ => ((hterm a).2 i).2)
        _ = 2 * f.natDegree * 2 ^ l := by
            rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
            push_cast
            ring
  refine ⟨?_, hbounds, ?_⟩
  · funext g
    rw [hmap]
    congr 1 <;> funext h <;> exact (hrep _).2.2
  · intro p hp hbig φ hφ hφdeg g
    obtain ⟨hnd, hco⟩ := hbounds g
    refine ⟨?_, fun i => ⟨(hco i).1, lt_of_le_of_lt (hco i).2 (by exact_mod_cast hbig)⟩, (hmap _ _ _ g)⟩
    calc (loopProductWith σ (binaryLift f x) (binaryLift f y) g).degree
        ≤ (loopProductWith σ (binaryLift f x) (binaryLift f y) g).natDegree := degree_le_natDegree
      _ < ((2 * f.natDegree - 1 : ℕ) : WithBot ℕ) := by exact_mod_cast (show _ < 2 * f.natDegree - 1 by omega)

theorem lifting_lemma : Statements.LiftingLemma := by
  intro f hf n _ x y
  exact signed_lifting_lemma f hf n (twist n) x y

theorem central_lifting_lemma : Statements.CentralLiftingLemma := by
  intro f hf n m _ _ x y
  have h := signed_lifting_lemma f hf (n + m) (centralTwist n m) x y
  simp only [pow_add] at h
  exact h

theorem lifted_loop_multiplication : Statements.LiftedLoopMultiplication := by
  -- the lifted product agrees with the loop product whenever the routine is correct
  have hcore : ∀ (f : (ZMod 2)[X]), Irreducible f → ∀ n : ℕ, 1 ≤ n → ∀ (p : ℕ), p.Prime →
      2 * f.natDegree * 2 ^ n < p → ∀ φ : (ZMod p)[X], φ.Monic → φ.natDegree = 2 * f.natDegree - 1 →
      ∀ M : LoopCoordinates (AdjoinRoot φ) n → LoopCoordinates (AdjoinRoot φ) n →
        LoopCoordinates (AdjoinRoot φ) n, (∀ a b, M a b = loopProduct n a b) →
      ∀ x y, liftedProduct f p φ M x y = loopProduct n x y := by
    intro f hf n hn p hp hbig φ hφ hφdeg M hM x y
    obtain ⟨hi, _, hiii⟩ := lifting_lemma f hf n hn x y
    funext g
    simp only [liftedProduct, hM]
    have hrep := hiii p hp hbig φ hφ hφdeg g
    rw [← hφdeg] at hrep
    rw [← (digit_representative_unique p hp φ hφ _).2 _ hrep]
    exact congrFun hi g
  refine ⟨fun f hf n hn p hp hbig φ hφ hφdeg half hh x y => ?_, ?_, ?_⟩
  · exact hcore f hf n hn p hp hbig φ hφ hφdeg _ (fun a b => by
      exact congrFun (congrFun (funext fun a => funext fun b =>
        loop_algorithm_correct half hh n _ (fun _ _ => rfl) a b) a) b) x y
  · obtain ⟨Ct, Cs, hu⟩ := uniform_scalar_schedules.{0}
    refine ⟨Ct + 13, fun f hf n hn p hp hbig φ hφ hφdeg half hh => ?_⟩
    have htwo : IsUnit (2 : AdjoinRoot φ) := IsUnit.of_mul_eq_one half (by rw [mul_comm]; exact hh)
    obtain ⟨model, data, -, -, -, -, -, -, -, hsched, hcost, -⟩ := hu (AdjoinRoot φ) htwo n hn
    set P := scalarProgram (CayleyDickson.packedOneMultiplicationProgram model data n)
    have hloop := loop_program_correct half hh n P hsched.1
    refine ⟨P, hsched, fun x y => hcore f hf n hn p hp hbig φ hφ hφdeg _ (fun a b => ?_) x y, ?_⟩
    · rw [hloop.1]
      rfl
    · rw [hloop.2.1]
      have hNle : 2 ^ n ≤ n * 2 ^ n := by simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ n) hn
      nlinarith
  · intro n
    simp [SignedIndex, Fintype.card_prod, index_cardinality]

theorem lifted_central_multiplication : Statements.LiftedCentralMultiplication := by
  have hcore : ∀ (f : (ZMod 2)[X]), Irreducible f → ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ∀ (p : ℕ), p.Prime →
      2 * f.natDegree * (2 ^ n * 2 ^ m) < p → ∀ φ : (ZMod p)[X], φ.Monic →
      φ.natDegree = 2 * f.natDegree - 1 →
      ∀ M : CentralLoopCoordinates (AdjoinRoot φ) n m → CentralLoopCoordinates (AdjoinRoot φ) n m →
        CentralLoopCoordinates (AdjoinRoot φ) n m, (∀ a b, M a b = centralLoopProduct n m a b) →
      ∀ x y, liftedProduct f p φ M x y = centralLoopProduct n m x y := by
    intro f hf n m hn hm p hp hbig φ hφ hφdeg M hM x y
    obtain ⟨hi, _, hiii⟩ := central_lifting_lemma f hf n m hn hm x y
    funext g
    simp only [liftedProduct, hM]
    have hrep := hiii p hp hbig φ hφ hφdeg g
    rw [← hφdeg] at hrep
    rw [← (digit_representative_unique p hp φ hφ _).2 _ hrep]
    exact congrFun hi g
  refine ⟨fun f hf n m hn hm p hp hbig φ hφ hφdeg half hh x y => ?_, ?_, ?_⟩
  · exact hcore f hf n m hn hm p hp hbig φ hφ hφdeg _
      (fun a b => central_algorithm_correct half hh n m a b) x y
  · obtain ⟨Ct, Cs, hu⟩ := uniform_scalar_schedules.{0}
    refine ⟨Ct * Ct + Ct + 16, fun f hf n m hn hm p hp hbig φ hφ hφdeg half hh => ?_⟩
    have htwo : IsUnit (2 : AdjoinRoot φ) := IsUnit.of_mul_eq_one half (by rw [mul_comm]; exact hh)
    obtain ⟨mn, dn, -, -, -, -, -, -, -, hsn, hcn, -⟩ := hu (AdjoinRoot φ) htwo n hn
    obtain ⟨mm, dm, -, -, -, -, -, -, -, hsm, hcm, -⟩ := hu (AdjoinRoot φ) htwo m hm
    set P := scalarProgram (CayleyDickson.packedOneMultiplicationProgram mn dn n)
    set Q := scalarProgram (CayleyDickson.packedOneMultiplicationProgram mm dm m)
    have hcentral := central_program_correct half hh n m P Q hsn.2.1.2.1 hsn.1 hsm.1
    refine ⟨P, Q, hsn, hsm, fun x y => hcore f hf n m hn hm p hp hbig φ hφ hφdeg _ (fun a b => ?_) x y, ?_⟩
    · rw [hcentral.1]
      rfl
    · rw [hcentral.2.1]
      have hpart := program_cost_parts P
      have hlin : P.additions + P.fixedScalarProducts ≤ Ct * n * 2 ^ n := by omega
      have hvar : P.variableProducts ≤ Ct * n * 2 ^ n := by omega
      have h1 : 2 ^ m * (P.additions + P.fixedScalarProducts) ≤ Ct * n * m * (2 ^ n * 2 ^ m) := by
        calc 2 ^ m * (P.additions + P.fixedScalarProducts) ≤ 2 ^ m * (Ct * n * 2 ^ n) :=
              Nat.mul_le_mul_left _ hlin
          _ = Ct * n * 1 * (2 ^ n * 2 ^ m) := by ring
          _ ≤ Ct * n * m * (2 ^ n * 2 ^ m) := by gcongr
      have h2 : P.variableProducts * Q.cost ≤ Ct * Ct * n * m * (2 ^ n * 2 ^ m) := by
        calc P.variableProducts * Q.cost ≤ (Ct * n * 2 ^ n) * (Ct * m * 2 ^ m) := Nat.mul_le_mul hvar hcm
          _ = Ct * Ct * n * m * (2 ^ n * 2 ^ m) := by ring
      have hnm : 3 * (n + m) + 10 ≤ 16 * n * m := by
        have e1 := Nat.mul_le_mul_right m hn
        have e2 := Nat.mul_le_mul_left n hm
        simp only [one_mul, mul_one] at e1 e2
        nlinarith
      have h3 : 3 * (n + m) * (2 ^ n * 2 ^ m) + 10 * (2 ^ n * 2 ^ m) ≤ 16 * n * m * (2 ^ n * 2 ^ m) := by
        calc 3 * (n + m) * (2 ^ n * 2 ^ m) + 10 * (2 ^ n * 2 ^ m) =
              (3 * (n + m) + 10) * (2 ^ n * 2 ^ m) := by ring
          _ ≤ 16 * n * m * (2 ^ n * 2 ^ m) := Nat.mul_le_mul_right _ hnm
      calc 2 ^ m * (P.additions + P.fixedScalarProducts) + P.variableProducts * Q.cost +
            3 * (n + m) * (2 ^ n * 2 ^ m) + 10 * (2 ^ n * 2 ^ m)
          ≤ Ct * n * m * (2 ^ n * 2 ^ m) + Ct * Ct * n * m * (2 ^ n * 2 ^ m) +
            16 * n * m * (2 ^ n * 2 ^ m) := by omega
        _ = (Ct * Ct + Ct + 16) * n * m * (2 ^ n * 2 ^ m) := by ring
  · intro n m
    simp [SignedIndex, Fintype.card_prod, index_cardinality, pow_add]

end MachineProofs.LoopAlgebras.Proofs
