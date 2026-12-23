module

public import OctonionRank.RankTwenty.FourRank
public import OctonionRank.LowerBound.UniformRestriction

@[expose] public section

/-! Use the trace pairing in the last slot, allowing cyclic permutations
without changing any coefficient lists. Conversion to the coordinate
tensor and extension of the ground field are explicit. -/

namespace OctonionRank.RankTwenty
open Module LinearMap

noncomputable section
variable {F : Type*} [Field F] {ι : Type*} {n r : ℕ}

def traceDual : Vec 8 F →ₗ[F] Vec 8 F where
  toFun v := ![v 0,v 4,v 5,v 6,v 1,v 2,v 3,v 7]
  map_add' u v := by funext i; fin_cases i <;> simp
  map_smul' r v := by funext i; fin_cases i <;> simp

@[simp] theorem traceDual_invol (x : Vec 8 F) : traceDual (traceDual x) = x := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem traceDual_norm (x : Vec 8 F) : zornNorm (traceDual x) = zornNorm x := by
  simp [zornNorm, traceDual, mul_comm]

def trEquiv : Vec 8 F ≃ₗ[F] Vec 8 F :=
  asEquiv traceDual ((show Function.Involutive traceDual from traceDual_invol).injective)

def conjEquiv : Vec 8 F ≃ₗ[F] Vec 8 F :=
  asEquiv zornConjugateLinear ((show Function.Involutive zornConjugateLinear from
    zornConjugate_involutive).injective)

@[simp] theorem trEquiv_apply (x : Vec 8 F) : trEquiv x = traceDual x := rfl
@[simp] theorem conjEquiv_apply (x : Vec 8 F) : conjEquiv x = zornConjugate x := rfl

def cyc (x y z : Vec 8 F) : F := tri x y (traceDual z)

theorem cyc_rot (x y z : Vec 8 F) : cyc x y z = cyc y z x := by
  simp [cyc,tri,dot,zorn,traceDual,Fin.sum_univ_succ]
  ring

theorem cyc_rev (x y z : Vec 8 F) :
    cyc x y z = cyc (conjEquiv x) (conjEquiv z) (conjEquiv y) := by
  simp [cyc,tri,dot,zorn,traceDual,Fin.sum_univ_succ,zornConjugate]
  ring

theorem cyc_zero_iff (x y : Vec 8 F) : (∀ z, cyc x y z = 0) ↔ zorn x y = 0 := by
  constructor
  · intro h
    funext i
    simpa only [cyc,tri,traceDual_invol,dot_single,Pi.zero_apply] using
      h (traceDual (Pi.single i 1))
  · intro h z
    simp [cyc,tri,h,dot]

theorem zero_product_left {x y : Vec 8 F} (hy : y ≠ 0) (he : zorn x y = 0) :
    zornNorm x = 0 := by
  have hn : zornConjugate y ≠ 0 := conjEquiv.map_ne_zero_iff.mpr hy
  rw [← zornNorm_conjugate]
  apply zornNorm_eq_zero_of_mul_eq_zero_right hn
  rw [← zorn_conjugate_product, he]
  exact map_zero zornConjugateLinear

def pull (a : ι → Form F) (e : Vec 8 F ≃ₗ[F] Vec 8 F) : ι → Form F :=
  fun i => (a i).comp e.toLinearMap

@[simp] theorem pull_apply (a : ι → Form F) (e : Vec 8 F ≃ₗ[F] Vec 8 F) (i : ι) (v : Vec 8 F) :
    pull a e i v = a i (e v) := rfl

theorem evaluate_pull (a : ι → Form F) (e : Vec 8 F ≃ₗ[F] Vec 8 F) (s : Finset ι) :
    evaluate (pull a e) s = (evaluate a s).comp e.toLinearMap := by
  ext x i
  rfl

@[simp] theorem localRank_pull (a : ι → Form F) (e : Vec 8 F ≃ₗ[F] Vec 8 F) (s : Finset ι) :
    localRank (pull a e) s = localRank a s := by
  rw [localRank, evaluate_pull, range_comp, range_eq_top.mpr e.surjective, Submodule.map_top]
  rfl

variable [Fintype ι] {a b c : ι → Form F}

def Law (a b c : ι → Form F) : Prop :=
  ∀ x y z, cyc x y z = ∑ i, a i x * b i y * c i z

theorem Law.rot (h : Law a b c) : Law b c a := by
  intro x y z
  rw [cyc_rot, cyc_rot y, h]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Law.rev (h : Law a b c) :
    Law (pull a conjEquiv) (pull c conjEquiv) (pull b conjEquiv) := by
  intro x y z
  rw [cyc_rev, h]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pull_apply]
  ring

theorem Law.onSpace (h : Law a b c) : OnSpace ⊤ Finset.univ a b (pull c trEquiv) := by
  intro x _ y z
  simpa only [cyc, traceDual_invol, pull_apply, trEquiv_apply] using h x y (traceDual z)

theorem law_of_decomposition (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) :
    Law (fun i => dotLinear (d.a i)) (fun i => dotLinear (d.b i))
      (pull (fun i => dotLinear (d.c i)) trEquiv) := by
  intro x y z
  rw [cyc, tri, ← eval_zornTensor]
  exact dot_eval d x y (traceDual z)

def pad (v : Fin r → Form F) : Fin (r+1) → Form F :=
  Fin.snoc (α := fun _ => Form F) v 0

theorem Law.pad {a b c : Fin r → Form F} (h : Law a b c) : Law (pad a) (pad b) (pad c) := by
  intro x y z
  rw [h, Fin.sum_univ_castSucc]
  simp [RankTwenty.pad]

theorem law_of_rank_le (hr : tensorRank (zornTensor : Tensor 8 8 8 F) ≤ n) :
    ∃ a b c : Fin n → Form F, Law a b c := by
  induction n,hr using Nat.le_induction with
  | base =>
    obtain ⟨d⟩ := rank_hasDecomposition (zornTensor : Tensor 8 8 8 F)
    exact ⟨_,_,_,law_of_decomposition d⟩
  | succ n _ ih =>
    obtain ⟨a,b,c,h⟩ := ih
    exact ⟨_,_,_,h.pad⟩

/-- The only remaining input to field descent is exclusion of precisely
nineteen labeled terms over the algebraic closure, including zero terms. -/
theorem rank_twenty_of_exclusion (h2 : (2 : F) ≠ 0)
    (h : (2 : AlgebraicClosure F) ≠ 0 →
      ∀ a b c : Fin 19 → Form (AlgebraicClosure F), ¬ Law a b c) :
    20 ≤ tensorRank (zornTensor : Tensor 8 8 8 F) := by
  apply le_trans _ (zornRank_algebraicClosure_le (F := F))
  by_contra! hlt
  obtain ⟨a,b,c,hh⟩ := law_of_rank_le (n := 19) (F := AlgebraicClosure F) (by omega)
  have h₂ : (2 : AlgebraicClosure F) ≠ 0 := by
    rw [← map_ofNat (algebraMap F (AlgebraicClosure F)) 2, map_ne_zero]
    exact h2
  exact h h₂ a b c hh

end
end OctonionRank.RankTwenty
