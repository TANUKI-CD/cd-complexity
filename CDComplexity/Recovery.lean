import CDComplexity.Tagged

/-!
# Recovery from one product (equation 4.14)

The Haar test vectors isolate the coordinates of the mirror map. The
output vector v uses the transpose of the inverse transform, including
the scalar normalization, followed by selection of tag 01.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open MachineProofs.CayleyDickson MachineProofs.CayleyDickson.Proofs
open MachineProofs.LoopAlgebras MachineProofs.LoopAlgebras.Proofs

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The unnormalized Haar test vector χ, zero outside the chosen block. -/
def wave : {n : ℕ} → Node n → Coordinates R n
  | _, .root => pair (fun _ => 1) (fun _ => -1)
  | _, .down false p => pair (wave p) 0
  | _, .down true p => pair 0 (wave p)

@[simp] theorem total_const (c : R) : total (n := n) (fun _ => c) = 2^n * c := by
  simp [total]

@[simp] theorem total_zero : total (0 : Coordinates R n) = 0 := by simp [total]

@[simp] theorem total_wave (p : Node n) : total (wave p : Coordinates R n) = 0 := by
  induction p with
  | root => rw [wave, total_split]; simp
  | down b p ih => cases b <;> rw [wave, total_split] <;> simp [ih]

theorem delta_const (c : R) (p : Node n) : delta p (fun _ => c) = 0 := by
  induction p with
  | root => rw [delta]; exact sub_self _
  | down b p ih => exact ih

@[simp] theorem delta_zero (p : Node n) : delta p (0 : Coordinates R n) = 0 :=
  delta_const 0 p

theorem form_wave (x : Coordinates R n) (p : Node n) : form x (wave p) = delta p x := by
  induction p with
  | root =>
    rw [wave, form_doubled, delta, left_pair, right_pair, form_sum, form_sum]
    simp [total, sub_eq_add_neg]
  | down b p ih =>
    have hz (k : ℕ) (a : Coordinates R k) : form a 0 = 0 := by simp [form_sum]
    cases b <;> simp [wave, form_doubled, delta, ih, hz] <;> rfl

omit [CommRing R] in
theorem part_false (x : Coordinates R (n+1)) : part false x = left x := rfl
omit [CommRing R] in
theorem part_true (x : Coordinates R (n+1)) : part true x = right x := rfl

/-- Orthogonality with the factor 2^depth already incorporated. -/
theorem haar_wave (p q : Node n) :
    haarWeight (wave p : Coordinates R n) q = if q = p then 2^n else 0 := by
  induction p with
  | root =>
    cases q with
    | root => simp [haarWeight, wave, delta, Node.depth, pow_succ, mul_two]
    | down b q =>
      cases b <;> simp [haarWeight, wave, delta,
        part_false, part_true, delta_const]
  | down b p ih =>
    cases q with
    | root => cases b <;> simp [haarWeight, wave, delta]
    | down c q =>
      have h := ih q
      unfold haarWeight at h
      cases b <;> cases c <;>
        simp only [haarWeight, wave, delta, Node.depth, pow_succ', mul_assoc,
          part_false, part_true,
          left_pair, right_pair, delta_zero, h] <;> simp [mul_ite]

theorem weighted_wave (a b : Coordinates R n) (p : Node n) :
    omegaForm (haarWeight (wave p)) a b = 2^n * omegaAt p a b := by
  simp [omegaForm, haar_wave, ite_mul]

/-- Haar tests in (4.13) remove the scalar term and isolate one node. -/
theorem tagged_wave (ι half : R) (hi : ι^2 = -1) (hh : half * 2 = 1)
    (a b : Coordinates R n) (p : Node n) :
    4^(n+2) * triple (taggedInput ι half t0 a) (taggedInput ι half t3 b)
      (taggedInput ι half t1 (wave p)) =
      -(2^n) * (omegaAt p a b + delta p (a*b)) := by
  rw [tagged_identity ι half hi hh, total_wave, weighted_wave, form_wave]
  ring

/-- Transpose, over the coefficient ring, of the inverse phase transform. -/
def inverseTranspose (ι half : R) (x : Coordinates R n) : Coordinates R n :=
  hadamard n fun p => phase ι p * (half^n * x p)

theorem form_unpsi (ι half : R) (x y : Coordinates R n) :
    form x (unpsi ι half y) = form (inverseTranspose ι half x) y := by
  have hs (p q : Index n) : hadamardEntry (R := R) p q = hadamardEntry q p := by
    simp [hadamardEntry, Bool.and_comm]
  simp only [form_sum, unpsi, inverseTranspose, hadamard_matrix_entries,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs]
  ring

theorem form_tag (x : Coordinates R (n+2)) (z : Coordinates R n) (t : Index 2) :
    form x (atTag t z) = form (fun p => x (tag p t)) z := by
  rw [form_sum, form_sum, ← Equiv.sum_comp (tagEquiv n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [atTag, mul_ite]
  rfl

/-- The vector v in the proof of Proposition 4.8. -/
def readProduct (ι half : R) (a b : Coordinates R n) : Coordinates R n :=
  let x := taggedInput ι half t0 a
  let y := taggedInput ι half t3 b
  fun q => 4^(n+2) * inverseTranspose ι half (product (n+2) x y) (tag q t1)

/-- Equation (4.14). Every mirror pairing is read from the same product. -/
theorem recover (ι half : R) (hi : ι^2 = -1) (hh : half * 2 = 1)
    (a b : Coordinates R n) (p : Node n) :
    omegaAt p a b = -(half^n) * delta p (readProduct ι half a b) - delta p (a*b) := by
  have h := tagged_wave ι half hi hh a b p
  unfold taggedInput at h
  rw [triple, form_unpsi, form_tag, ← form_scale, form_wave] at h
  change delta p (readProduct ι half a b) = _ at h
  rw [h, ← mul_assoc, neg_mul_neg, ← mul_pow, hh, one_pow, one_mul, add_sub_cancel_right]

end CDComplexity
