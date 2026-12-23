module

public import OctonionRank.RankTwenty.TensorBlock

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Numerical Hilbert.System
variable {X : Type*} {B : Cone F Γ X σ}
  {x : X} {g h a b d k : Γ} {S U : Set X} {f : X → F}
  {u v : X → E}

namespace TwoStep
variable {C D : TwoStep B E}

open Tensor
variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
  {R : TwoStep B (ρ → F)} {t : X → F}


def diff (p q : Module.End F (ρ → F)) (u v : Module.End F E) :
    Module.End F ((ρ → E) × (ρ → E)) := block (right ρ u) (left E q) (left E p) (-(right ρ v))

theorem diff_square {p q : Module.End F (ρ → F)} {u v : Module.End F E} {r s : F}
    (h1 : ∀ w, q (p w) = r • w) (h2 : ∀ w, p (q w) = r • w)
    (h3 : ∀ w, v (u w) = s • w) (h4 : ∀ w, u (v w) = s • w)
    (w : (ρ → E) × (ρ → E)) : diff p q v u (diff p q u v w) = (r+s) • w := by
  simp only [diff,block_apply,LinearMap.neg_apply,map_add,map_neg,
    left_mul h1,left_mul h2,right_mul h3,right_mul h4,commute]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,add_smul] <;> abel

def tensor (R : TwoStep B (ρ → F)) (C : TwoStep B E) (k : Γ) :
    TwoStep B ((ρ → E) × (ρ → E)) where
  P := (R.P.tensor C.P).prod ((R.Q.tensor C.Q).shift k)
  Q := (R.P.tensor C.Q).prod (R.Q.tensor C.P)
  p y := diff (R.p y) (R.q y) (C.p y) (C.q y)
  q y := diff (R.p y) (R.q y) (C.q y) (C.p y)

theorem Nice.tensor (hr : R.Nice) (hc : C.Nice) (k : Γ) : (R.tensor C k).Nice :=
  ⟨(hr.pc.tensor hc.pc).prod ((hr.qc.tensor hc.qc).shift _),
    (hr.pc.tensor hc.qc).prod (hr.qc.tensor hc.pc),
    (hr.pf.tensor hc.pf).prod ((hr.qf.tensor hc.qf).shift _),
    (hr.pf.tensor hc.qf).prod (hr.qf.tensor hc.pf)⟩

theorem Square.tensor (hr : R.Square S f) (hc : C.Square S t) (k : Γ) :
    (R.tensor C k).Square S (f+t) :=
  ⟨fun y hy => diff_square (hr.qp y hy) (hr.pq y hy) (hc.qp y hy) (hc.pq y hy),
    fun y hy => diff_square (hr.qp y hy) (hr.pq y hy) (hc.pq y hy) (hc.qp y hy)⟩

theorem Homog.tensor (hr : R.Homog S x 0 k) (hc : C.Homog S x 0 k) :
    (R.tensor C k).Homog S x 0 k := by
  constructor <;> simp only [TwoStep.tensor,prod_trim,trim_shift]
  · exact (hc.up.right R.P).block ((hr.down.left C.Q).shift_source (add_zero k).symm)
      (hr.up.left C.P) ((hc.down.right R.Q).neg.shift_source (add_zero k).symm)
  exact (hc.down.right R.P).block (hr.down.left C.P)
    ((hr.up.left C.Q).shift_target (zero_add k)) ((hc.up.right R.Q).neg.shift_target (zero_add k))

end TwoStep

end
end OctonionRank.RankTwenty.Hilbert
