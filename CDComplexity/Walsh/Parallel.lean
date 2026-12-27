import CDComplexity.Walsh.Spectrum

/-!
# Cost of prediction and repair in parallel

The expansion of the correction uses nine predictor applications
and four conversions of the check rows. This counts repeated work
separately, so no reuse of intermediate circuits is needed.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open MachineProofs.LoopAlgebras Matrix
open scoped Kronecker

variable {R V I J L W U : Type} [CommRing R] [Fintype V] [DecidableEq V]
    [Fintype I] [Fintype J] [Fintype L] [Fintype W] [DecidableEq W] [Fintype U]
    {X : ℕ → Type} [∀ f, Fintype (X f)] [∀ f, DecidableEq (X f)] {m b c d : ℕ}
    {s : ∀ f, Spectrum R (X f) m}

def OnRows (V : Type) [Fintype V] [DecidableEq V] (s : ∀ f, Spectrum R (X f) m)
    (P : Index m → Matrix I J R) (c : ℕ) : Prop :=
  Fast (volume X) (fun f => (1 : Matrix V V R) ⊗ₖ (s f).realize P) c

namespace OnRows

variable {P Q : Index m → Matrix I J R} {T : Index m → Matrix J L R}

omit [Fintype I] in
theorem mul (h : OnRows V s P c) (g : OnRows V s T d) :
    OnRows V s (fun k => P k * T k) (c+d) := by
  unfold OnRows at *
  exact (h.mul g).congr fun f => by rw [Spectrum.mul,←mul_kronecker_mul,Matrix.one_mul]

theorem add (h : OnRows V s P c) (g : OnRows V s Q d) :
    OnRows V s (fun k => P k + Q k) (c+d) := by
  unfold OnRows at *
  exact (h.add g (((Sized.base X).prod I).prod V)).congr fun f => by rw [Spectrum.add,kronecker_add]

theorem sub (h : OnRows V s P c) (g : OnRows V s Q d) :
    OnRows V s (fun k => P k - Q k) (c+d) := by
  unfold OnRows at *
  refine (h.sub g (((Sized.base X).prod I).prod V)).congr fun f => ?_
  rw [Spectrum.sub]
  ext ⟨v,i⟩ ⟨w,j⟩
  simp [mul_sub]

theorem scale (h : OnRows V s P c) (a : R) :
    OnRows V s (fun k => a • P k) c := by
  unfold OnRows at *
  exact (h.scale (fun _ => a) (((Sized.base X).prod I).prod V)).congr fun f => by
    rw [Spectrum.scale,kronecker_smul]

theorem const (A : Matrix I J R) : OnRows V s (fun _ => A) 0 := by
  have h := (Fast.mix (fun _ => A) (Sized.base X)).left V
  rw [mul_zero] at h
  exact h.congr fun f => by rw [Spectrum.const]

theorem pow {M : Index m → Matrix W W R} (h : OnRows V s M c) (n : ℕ) :
    OnRows V s (fun k => M k ^ n) (n*c) := by
  induction n with
  | zero =>
    simp only [pow_zero,zero_mul]
    exact const _
  | succ n ih =>
    simp only [pow_succ,Nat.succ_mul]
    exact ih.mul h

omit [DecidableEq W] in
theorem pencil {M : Index m → Matrix W W R} (hm : Pencil M)
    (hq : ∀ B : Fin m → Matrix W W R, Fast (volume X)
      (fun f => (1 : Matrix V V R) ⊗ₖ (∑ j, B j ⊗ₖ (s f).query j)) c) :
    OnRows V s M c := by
  obtain ⟨A,B,h⟩ := hm.coefficients
  have ha : OnRows V s (fun _ => A) 0 := const A
  unfold OnRows at ha
  have g := ha.add (hq B) (((Sized.base X).prod W).prod V)
  rw [zero_add] at g
  exact g.congr fun f => by rw [Spectrum.pencil _ A B h,kronecker_add,Spectrum.const]

end OnRows

theorem Scheme.run (a : Scheme R m b W U)
    (hq : ∀ B : Fin m → Matrix W W R, Fast (volume X)
      (fun f => (1 : Matrix V V R) ⊗ₖ (∑ j, B j ⊗ₖ (s f).query j)) c)
    (ht : ∀ T : Index m → Matrix U U R, OnRows V s T d) :
    Fast (volume X) (fun f => (1 : Matrix V V R) ⊗ₖ
      ((1 : Matrix W W R) ⊗ₖ (s f).total)) (9*b*c + 4*d) := by
  have hp : OnRows V s (fun k => a.A * (a.M k)^b) (b*c) := by
    rw [←zero_add (b*c)]
    exact (OnRows.const a.A).mul ((OnRows.pencil a.pencil hq).pow b)
  have hu (T : Index m → Matrix U U R) :
      OnRows V s (fun k => a.G * T k * a.H) d := by
    simpa only [zero_add,add_zero] using
      ((OnRows.const a.G).mul (ht T)).mul (OnRows.const a.H)
  have h₁ := hu a.T
  have h₂ := hu (fun k => parity R k • a.T k)
  have h₃ := hp.add ((hp.sub (hp.pow 3)).scale a.half)
  have h := ((((h₃.sub ((hp.mul h₁).mul hp)).add (hp.mul h₂)).add (h₂.mul hp)).sub h₁)
  have g : OnRows V s (fun k => parity R k • (1 : Matrix W W R)) (9*b*c + 4*d) := by
    rw [show (fun k => parity R k • (1 : Matrix W W R)) = _ from
      funext (fun k => (a.repair k).expand (parity_sq k))]
    unfold OnRows at *
    exact h.mono (le_of_eq (by ring))
  unfold OnRows at g
  exact g.congr fun f => by rw [Spectrum.sign]

end CDComplexity.Walsh
