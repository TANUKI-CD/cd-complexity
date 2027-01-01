import CDComplexity.Local.Neighbors
import CDComplexity.Cut
import CDComplexity.Coordinates

/-!
# Mirror weights in the Walsh basis

An independent check of the source convention of cubeMap. The matrix
of the cut is a skew triangular XOR convolution in Walsh coordinates
ordered by bit-reversed word number.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Triangular
open MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
open MachineProofs.LoopAlgebras.Proofs

variable {L m : ℕ} {R : Type*} [CommRing R]

theorem first_lt (x y : Index L) (i : Fin L) (h : ∀ j < i, x j = y j)
    (hx : x i = false) (hy : y i = true) : number x < number y := by
  induction L with
  | zero => exact Fin.elim0 i
  | succ L ih =>
    rw [number, number]
    cases i using Fin.cases with
    | zero =>
      have e := number_lt (Fin.tail x)
      simp only [hx, hy, Bool.false_eq_true, ite_false, ite_true]
      omega
    | succ i =>
      rw [h 0 (Fin.succ_pos _)]
      exact Nat.add_lt_add_left (ih (Fin.tail x) (Fin.tail y) i
        (fun j hj => h j.succ (Fin.succ_lt_succ_iff.mpr hj)) hx hy) _

/-- The first Gray digit is the least significant digit in this order. -/
def rank (p : Index L) := number (p ∘ Fin.rev)

def skew (R : Type*) [CommRing R] (p q : Index L) : R :=
  if rank p < rank q then 1 else if rank q < rank p then -1 else 0

theorem last_lt (p q : Index L) (i : Fin L) (h : ∀ j, i < j → p j = q j)
    (hp : p i = false) (hq : q i = true) : rank p < rank q := by
  apply first_lt _ _ i.rev
  · intro j hj
    exact h j.rev (Fin.lt_rev_iff.mp hj)
  · simpa
  · simpa

theorem sign_last (p q : Index L) (i : Fin L)
    (hi : xorIndex p q i = true) (hl : ∀ j, i < j → xorIndex p q j = false) :
    skew R p q = bitSign R (p i) := by
  have ht (j : Fin L) (hj : i < j) : p j = q j := by
    simpa [xorIndex] using hl j hj
  cases hp : p i <;> cases hq : q i <;> simp [xorIndex,hp,hq] at hi
  · simp [skew,last_lt p q i ht hp hq,bitSign]
  · have e := last_lt q p i (fun j hj => (ht j hj).symm) hq hp
    simp [skew,e,e.not_gt,bitSign]

theorem path_stays (u : Index L) (i j : Fin L) (h : i ≤ j) :
    pathNode (suffixFlip u j) i = pathNode u i := by
  induction L with
  | zero => exact Fin.elim0 i
  | succ L ih =>
    obtain ⟨b,u,rfl⟩ : ∃ b v, u = Fin.cons b v := ⟨_,_,(Fin.cons_self_tail u).symm⟩
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim ((Fin.succ_pos i).not_ge h)
      | succ j => simp [ih u i j (Fin.succ_le_succ_iff.mp h)]

theorem weight_toggle (z : Node (m+L) → R) (x : Index L) (i j : Fin L) (h : i ≤ j) :
    cubeWeight L m z (toggle x j,i) =
      if j = i then -cubeWeight L m z (x,i) else cubeWeight L m z (x,i) := by
  obtain ⟨u,rfl⟩ := (gray L).surjective x
  rw [← gray_suffix]
  change cubeWeight L m z (encode false _,i) =
    if _ then -cubeWeight L m z (encode false u,i) else cubeWeight L m z (encode false u,i)
  rw [cubeWeight_apply, cubeWeight_apply, path_stays u i j h]
  by_cases e : j = i
  · subst j
    simp [suffixFlip]
  · simp [suffixFlip, e, not_le.mpr (lt_of_le_of_ne h (Ne.symm e))]

def spectrum (z : Node (m+L) → R) (i : Fin L) (d : Index L) :=
  hadamard L (fun v => cubeWeight L m z (v,i)) d

theorem outside (z : Node (m+L) → R) (i : Fin L) (d : Index L)
    (j : Fin L) (h : i ≤ j) (e : d j = false ↔ j = i) :
    spectrum z i d = 0 := by
  rw [spectrum,hadamard_matrix_entries]
  refine Finset.sum_involution (fun x _ => toggle x j) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro v _
    rw [Local.character_toggle,weight_toggle z v i j h]
    cases hd : d j <;> simp [hd,bitSign] at e ⊢ <;> simp [e]
  · intro v _ _ et
    have he := congrFun et j
    simp at he
  · intro v _
    exact toggle_twice v j

theorem in_band (z : Node (m+L) → R) (i : Fin L) (d : Index L)
    (hn : spectrum z i d ≠ 0) :
    d i = true ∧ ∀ j, i < j → d j = false := by
  constructor
  · cases he : d i with
    | true => rfl
    | false => exact (hn (outside z i d i le_rfl (by simp [he]))).elim
  · intro j hj
    cases he : d j with
    | false => rfl
    | true => exact (hn (outside z i d j hj.le (by simp [he,hj.ne']))).elim

theorem character_mul (p q x : Index L) :
    hadamardEntry (R := R) p x * hadamardEntry x q = hadamardEntry (xorIndex p q) x := by
  rw [hadamardEntry,hadamardEntry,hadamardEntry,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h (a b c : Bool) :
      (if a && c then (-1:R) else 1) * (if c && b then -1 else 1) =
      if (a ^^ b) && c then -1 else 1 := by
    cases a <;> cases b <;> cases c <;> simp
  exact h (p i) (q i) (x i)

def coefficients (half : R) (z : Node (m+L) → R) (d : Index L) :=
  half^L * ∑ i : Fin L, spectrum z i d

/-- Column q of the Walsh conjugate of the original directed operator.
Taking half = 1/2 gives the usual normalization. -/
theorem conjugate (half : R) (z : Node (m+L) → R) (p q : Index L) :
    half^L * hadamard L (fun x =>
      cubeMap (cubeWeight L m z) (fun t => hadamardEntry t.1 q) (x,())) p =
    skew R p q * coefficients half z (xorIndex p q) := by
  rw [coefficients,mul_left_comm (skew R p q),hadamard_matrix_entries]
  congr 1
  simp only [cubeMap,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (toggleEquiv i)]
  simp only [toggleEquiv, Equiv.coe_fn_mk, Local.character_toggle, toggle_twice]
  calc
    _ = bitSign R (p i) * spectrum z i (xorIndex p q) := by
      rw [spectrum, hadamard_matrix_entries, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← character_mul]
      ring
    _ = _ := by
      by_cases h : spectrum z i (xorIndex p q) = 0
      · simp [h]
      · obtain ⟨hi,hl⟩ := in_band z i _ h
        rw [sign_last p q i hi hl]

/-- Every column of the data is transformed by the same skew kernel. -/
theorem walsh_cut {I : Type*} {half : R} (h : half * 2 = 1)
    (z : Node (m+L) → R) (f : Data R L I) (s : I) (p : Index L) :
    hadamard L (fun x => cubeMap (cubeWeight L m z) f (x,s)) p =
      ∑ q, skew R p q * coefficients half z (xorIndex p q) *
        hadamard L (fun v => f (v,s)) q := by
  let y := hadamard L (fun v => f (v,s))
  have inv (v : Index L) : f (v,s) = half^L * ∑ q, hadamardEntry v q * y q := by
    rw [← hadamard_matrix_entries]
    dsimp [y]
    rw [hadamard_square,Pi.smul_apply,smul_eq_mul,←mul_assoc,←mul_pow,h,one_pow,one_mul]
  simp only [←conjugate]
  rw [hadamard_matrix_entries]
  conv_rhs =>
    arg 2; ext q
    arg 1; rw [hadamard_matrix_entries]
  simp only [cubeMap,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inv]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp [y]
  ring

end CDComplexity.Triangular
