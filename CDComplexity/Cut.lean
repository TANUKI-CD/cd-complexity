import CDComplexity.Paths
import CDComplexity.Ranks

/-!
# The weighted cube and the cut identity

The K copies may be labelled by any finite type. For the cut their
labels are the m trailing Gray digits, so K = 2^m. All maps used to
obtain the cube and the smaller trees are explicit linear substitutions.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open MachineProofs.CayleyDickson MachineProofs.LoopAlgebras

variable {L m : ℕ} {R I : Type*} [CommRing R]

abbrev Weights (R : Type*) (L : ℕ) := Index L × Fin L → R
abbrev Data (R : Type*) (L : ℕ) (I : Type*) := Index L × I → R

def cube [Fintype I] (w : Weights R L) (f h : Data R L I) : R :=
  ∑ x, ∑ i, w (x,i) * ∑ s, f (x,s) * h (toggle x i,s)

def cubeMap (w : Weights R L) (f : Data R L I) : Data R L I :=
  fun q => ∑ i, w (toggle q.1 i,i) * f (toggle q.1 i,q.2)

/-- The bilinear map (5.2) represents (5.1) without a factor of two. -/
theorem cube_map [Fintype I] (w : Weights R L) (f h : Data R L I) :
    cube w f h = row (cubeMap w f) h := by
  simp only [cube, cubeMap, row_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun x _ =>
    Finset.sum_comm (f := fun s i => w (toggle x i, i) * f (toggle x i, s) * h (x,s)))]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (toggleEquiv i)]
  simp only [toggleEquiv, Equiv.coe_fn_mk, toggle_twice, mul_assoc]

/-- The permutation applied to both data vectors. -/
def cubeOrder (L m : ℕ) : Index L × Index m ≃ Index (m+L) :=
  (joinEquiv L m).trans (gray (m+L)).symm

theorem cubeOrder_apply (x : Index L) (s : Index m) :
    cubeOrder L m (x,s) = decode false (joinWord x s) := rfl

theorem cubeOrder_encode (q : Index L) (r : Index m) :
    cubeOrder L m (encode false q, encode (lastBit false q) r) = joinWord q r := by
  rw [cubeOrder_apply, ← encode_join, decode_encode]

theorem cubeOrder_toggle (q : Index L) (r : Index m) (i : Fin L) :
    cubeOrder L m (toggle (encode false q) i, encode (lastBit false q) r) =
      suffixFlip (joinWord q r) (front m i) := by
  rw [cubeOrder_apply, ← toggle_join, ← encode_join, ← encode_suffix, decode_encode]

def cubeData (L m : ℕ) : Coordinates R (m+L) →ₗ[R] Data R L (Index m) :=
  LinearMap.pi fun p => LinearMap.proj (cubeOrder L m p)

def cubeWeight (L m : ℕ) : (Node (m+L) → R) →ₗ[R] Weights R L :=
  LinearMap.pi fun p =>
    let q := decode false p.1
    bitSign R (q p.2) • LinearMap.proj (raiseNode m (pathNode q p.2))

theorem cubeWeight_apply (z : Node (m+L) → R) (q : Index L) (i : Fin L) :
    cubeWeight L m z (encode false q,i) = bitSign R (q i) * z (raiseNode m (pathNode q i)) := by
  simp [cubeWeight, decode_encode]

def subWeights (q : Index L) (m : ℕ) : (Node (m+L) → R) →ₗ[R] (Node m → R) :=
  LinearMap.pi fun p => LinearMap.proj (under q p)

def subData (q : Index L) (m : ℕ) : Coordinates R (m+L) →ₗ[R] Coordinates R m :=
  LinearMap.pi fun r => LinearMap.proj (joinWord q r)

theorem cube_top (L m : ℕ) (z : Node (m+L) → R) (a b : Coordinates R (m+L)) :
    cube (cubeWeight L m z) (cubeData L m a) (cubeData L m b) =
      ∑ q : Index L, ∑ r : Index m, ∑ i : Fin L, pathTerm z a b (joinWord q r) (front m i) := by
  rw [cube, ← Equiv.sum_comp (gray L)]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (grayFrom (lastBit false q) m), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  change cubeWeight L m z (encode false q, i) *
    (a (cubeOrder L m (encode false q, encode (lastBit false q) r)) *
     b (cubeOrder L m (toggle (encode false q) i, encode (lastBit false q) r))) = _
  rw [cubeOrder_encode, cubeOrder_toggle, cubeWeight_apply, pathTerm, join_front,
    path_front, ← mul_assoc]

theorem cube_bottom (q : Index L) (m : ℕ) (z : Node (m+L) → R) (a b : Coordinates R (m+L)) :
    omegaForm (subWeights q m z) (subData q m a) (subData q m b) =
      ∑ r : Index m, ∑ j : Fin m, pathTerm z a b (joinWord q r) (back L j) := by
  rw [omega_paths]
  simp only [subWeights, subData, pathTerm, LinearMap.pi_apply, LinearMap.proj_apply,
    join_back, path_back, suffix_back]

/-- Lemma 5.2. The edge cases L = 0 and L = k are included. -/
theorem cut (L m : ℕ) (z : Node (m+L) → R) (a b : Coordinates R (m+L)) :
    omegaForm z a b =
      cube (cubeWeight L m z) (cubeData L m a) (cubeData L m b) +
      ∑ q : Index L, omegaForm (subWeights q m z) (subData q m a) (subData q m b) := by
  rw [omega_paths, ← Equiv.sum_comp (joinEquiv L m), Fintype.sum_prod_type, cube_top]
  simp only [cube_bottom, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  exact sum_directions L m (pathTerm z a b (joinWord q r))

/-- The unnormalized recurrence used in Theorem C. -/
theorem rank_cut {r : ℕ}
    (h : TriRankLE (cube (R := R) (L := L) (I := Index m)) r) :
    omegaRank R (m+L) ≤ r + 2^L * omegaRank R m := by
  apply omegaRank_tri.mpr
  have h₁ := h.comp (cubeWeight L m) (cubeData L m) (cubeData L m)
  have h₂ := TriRankLE.sum (fun q : Index L =>
    ((omegaRank_tri (R := R) (n := m)).mp le_rfl).comp
      (subWeights q m) (subData q m) (subData q m))
  rw [show Fintype.card (Index L) = 2^L by simp [Index]] at h₂
  exact (h₁.add h₂).congr (fun z a b => (cut L m z a b).symm)

/-- The empty bottom tree. -/
@[simp] theorem omegaRank_zero (R : Type*) [CommRing R] : omegaRank R 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply omegaRank_tri.mpr
  exact TriRankLE.zero.congr (by simp [omegaForm])

/-- The elementary bound obtained by paying once for each directed
product. No hypothesis on R or on the depth is needed. -/
theorem omegaRank_naive (R : Type*) [CommRing R] (n : ℕ) : omegaRank R n ≤ n * 2^n := by
  apply omegaRank_tri.mpr
  rw [← show Fintype.card (Index n × Fin n) = n * 2^n by simp [Index, mul_comm]]
  apply TriRankLE.of_sum
    (fun p : Index n × Fin n => bitSign R (p.1 p.2) • LinearMap.proj (pathNode p.1 p.2))
    (fun p => LinearMap.proj p.1) (fun p => LinearMap.proj (suffixFlip p.1 p.2))
  intro z x y
  rw [omega_paths, Fintype.sum_prod_type]
  rfl

end CDComplexity
