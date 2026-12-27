import CDComplexity.Walsh.Action

/-!
# The cost of a spectral table

Before the change of basis all group elements act by permutations.
Consequently the entire table can be evaluated after one conversion
on each input row and followed by one conversion on each output row.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset MachineProofs.LoopAlgebras
open scoped Kronecker

variable {R U V : Type} [CommRing R] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {m c : ℕ} {h : R}

namespace Spectrum
variable {X : Type} [Fintype X] [DecidableEq X] (s : Spectrum R X m)
    {A B : Matrix X X R} (ha : A*B = 1) (hb : B*A = 1)

def change (s : Spectrum R X m) {A B : Matrix X X R} (ha : A*B = 1) (hb : B*A = 1) :
    Spectrum R X m where
  proj k := A * s.proj k * B
  complete := by rw [←Matrix.sum_mul,←Matrix.mul_sum,s.complete,Matrix.mul_one,ha]
  orthogonal k l := by
    rw [Matrix.mul_assoc,←Matrix.mul_assoc B,←Matrix.mul_assoc B,hb,Matrix.one_mul,
      ←Matrix.mul_assoc,Matrix.mul_assoc A,s.orthogonal]
    split <;> simp

theorem change_query (j : Fin m) : (s.change ha hb).query j = A * s.query j * B := by
  simp only [query,change,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul]

theorem change_total : (s.change ha hb).total = A * s.total * B := by
  simp only [total,change,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul]

theorem change_realize (T : Index m → Matrix U U R) :
    (s.change ha hb).realize T =
      ((1 : Matrix U U R) ⊗ₖ A) * s.realize T * ((1 : Matrix U U R) ⊗ₖ B) := by
  simp only [change,realize,Matrix.mul_sum,Matrix.sum_mul,←mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

end Spectrum

variable {X : ℕ → Type} [∀ f, Fintype (X f)] [∀ f, DecidableEq (X f)]
  {A B : ∀ f, Matrix (X f) (X f) R} {a : ∀ f, Action R (X f) m}

theorem Action.fast_proj (h : R)
    (ha : ∀ t, Fast (volume X) (fun f => (a f).op t) 0) (k : Index m) :
    Fast (volume X) (fun f => (a f).proj h k) 0 := by
  exact (Fast.sum_zero univ _ (fun t _ => (ha t).scale (fun _ => H R m k t) (.base _))
    (.base _)).scale (fun _ => h^m) (.base _)

theorem Action.fast_table (hh : h*2=1) (hop : ∀ t, Fast (volume X) (fun f => (a f).op t) 0)
    (ha : ∀ f, A f * B f = 1) (hb : ∀ f, B f * A f = 1)
    (ga : Fast (volume X) A c) (gb : Fast (volume X) B c) (T : Index m → Matrix U U R) :
    OnRows V (fun f => ((a f).spectrum hh).change (ha f) (hb f)) T
      (2 * Fintype.card V * Fintype.card U * c) := by
  have ht : Fast (volume X) (fun f => ((a f).spectrum hh).realize T) 0 := by
    refine Fast.sum_zero _ _ (fun k _ => ?_) ((Sized.base X).prod U)
    simpa only [mul_zero,spectrum] using (fast_proj h hop k).kron (fun _ => T k) (.base _)
  have hg := (((ga.left U).mul ht).mul (gb.left U)).left V
  exact (hg.mono (le_of_eq (by ring))).congr fun f => by rw [Spectrum.change_realize]

end CDComplexity.Walsh
