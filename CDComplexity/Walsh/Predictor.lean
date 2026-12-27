import CDComplexity.Walsh.Pencil
import CDComplexity.Walsh.Interpolation
import Mathlib.Data.Finset.Powerset

/-!
# An exact sign predictor on a window of Hamming weights

On a binary input, the k-th binomial of the count is a sum over
k-subsets. Each summand is a product of k affine-linear functions
of the signs. Padding to b factors permits evaluation by a pencil.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open MachineProofs.LoopAlgebras Finset

variable {R : Type*} [CommRing R] {m b d : ℕ} {q : R}

theorem Extend.monomial (hq : Principal q b) (a : R)
    {I : Type} [Fintype I] (hi : Fintype.card I ≤ b)
    (u : I → Index m → R) (hu : ∀ i, Affine (u i)) :
    Extend b (fun k => a * ∏ i, u i k) := by
  let _ : NeZero b := ⟨hq.pos.ne'⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin b) by simpa using hi)
  let v := Function.extend e u (fun _ => fun _ => 1)
  have hv (i : Fin b) : Affine (v i) := by
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      rw [show v (e j) = u j from e.injective.extend_apply ..]
      exact hu j
    · unfold v
      rw [Function.extend_apply' _ _ _ h]
      exact .const 1
  have he (k : Index m) : (∏ i, u i k) = ∏ i, v i k :=
    Fintype.prod_of_injective e e.injective _ _
      (fun _ h => by simp only [v,Function.extend_apply' _ _ _ h])
      (fun i => by simp only [v,e.injective.extend_apply])
  let r (i : Fin b) := if (0:Fin b) = i then a else 1
  have hr : ∏ i, r i = a := by simp [r]
  simpa only [prod_mul_distrib,hr,he] using
    Extend.prod hq (fun i k => r i * v i k) (fun i => (hv i).scale (r i))

def ones (k : Index m) := univ.filter fun i => k i = true

def count (k : Index m) := (ones k).card

def parity (R : Type*) [CommRing R] (k : Index m) := ∏ i, bitSign R (k i)

theorem parity_eq (k : Index m) : parity R k = (-1:R)^count k := by
  rw [parity,count,ones,←prod_const,prod_filter]
  rfl

theorem parity_mul (k β : Index m) :
    parity R (xorIndex k β) = parity R k * parity R β := by
  simp [parity,xorIndex,bitSign_xor,prod_mul_distrib]

@[simp] theorem parity_sq (k : Index m) : parity R k * parity R k = 1 := by
  simp [parity,←prod_mul_distrib]

theorem count_choose (R : Type*) [CommRing R] (k : Index m) (d : ℕ) :
    ((count k).choose d:R) = ∑ s ∈ powersetCard d (univ : Finset (Fin m)),
      ∏ i : s, if k i then (1:R) else 0 := by
  have hm (s : Finset (Fin m)) :
      (∏ i : s, if k i then (1:R) else 0) = if s ⊆ ones k then 1 else 0 := by
    by_cases h : s ⊆ ones k
    · rw [ite_eq_left h]
      exact prod_eq_one fun i _ => ite_eq_left (mem_filter.mp (h i.property)).2
    · obtain ⟨i,hi,hn⟩ := not_subset.mp h
      rw [ite_eq_right h]
      have he : ¬k i = true := fun he => hn (mem_filter.mpr ⟨mem_univ _,he⟩)
      exact prod_eq_zero (mem_univ (⟨i,hi⟩ : s)) (ite_eq_right he)
  simp_rw [hm]
  rw [sum_boole,show (powersetCard d (univ : Finset (Fin m))).filter
      (fun s => s ⊆ ones k) = powersetCard d (ones k) by
    ext; simp [mem_powersetCard,and_comm],card_powersetCard]
  rfl

theorem Binomial.pencil {P : ℕ → R} (hp : Binomial d P) (h2 : IsUnit (2:R))
    (hq : Principal q b) (hd : d ≤ b) :
    Extend b (fun k : Index m => P (count k)) := by
  induction hp with
  | term r hr c =>
    simp only [count_choose R _ r,Finset.mul_sum]
    refine Extend.sum _ (fun (s : Finset (Fin m)) (k : Index m) => c * ∏ i : s, if k i.val then (1:R) else 0) ?_
    intro s hs
    exact Extend.monomial hq c
      (show Fintype.card s ≤ b by rw [Fintype.card_coe,(mem_powersetCard.mp hs).2];exact hr.trans hd)
      (fun (i : s) (k : Index m) => if k i.val then (1:R) else 0) (fun i => Affine.digit h2 i.val)
  | add _ _ hf hg => exact hf.add hg

theorem predictor (h2 : IsUnit (2:R)) (hq : Principal q b) (m u : ℕ) :
    ∃ P : Index m → R, Powered b P ∧
      ∀ k, u ≤ count k → count k ≤ u+b → P k = parity R k := by
  obtain ⟨F,hf,he⟩ := Binomial.interpolate h2 (Or.inl rfl) u b (fun i => (-1:R)^(u+i))
  refine ⟨_,(hf.pencil h2 hq le_rfl).powered hq.pos,fun k hu hk => ?_⟩
  have h := he (count k-u) (by omega)
  rwa [one_mul,Nat.add_sub_of_le hu,←parity_eq] at h

end CDComplexity.Walsh
