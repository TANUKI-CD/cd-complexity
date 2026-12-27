import CDComplexity.Walsh.Run
import CDComplexity.Arithmetic.Fourier

/-!
# Counting recursive calls

One array has N f entries. A cost of c means that the circuit uses
at most c normalized calls to the f-bit transform, plus a linear
number of operations. The constant in this linear term is uniform
in f, and may depend on the fixed routing and repair parameters.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix
open scoped Kronecker

def unitCost (f : ℕ) := walshCost f / 2^f + 1

def volume (X : ℕ → Type) [∀ f, Fintype (X f)] := fun f => Fintype.card (X f)

def Sized (N : ℕ → ℕ) (X : ℕ → Type) [∀ f, Fintype (X f)] : Prop :=
  ∃ k : ℕ, ∀ f, Fintype.card (X f) ≤ k * N f

def Fast {R : Type} [CommRing R] {X Y : ℕ → Type} [∀ f, Fintype (X f)]
    (N : ℕ → ℕ) (M : ∀ f, Matrix (Y f) (X f) R) (c : ℕ) : Prop :=
  ∃ k : ℕ, ∀ f, Run (M f) ((c * unitCost f + k) * N f)

variable {R : Type} [CommRing R] {X Y Z : ℕ → Type} [∀ f, Fintype (X f)]
  [∀ f, Fintype (Y f)] [∀ f, Fintype (Z f)] {N : ℕ → ℕ} {I : Type}
  {M L : ∀ f, Matrix (Y f) (X f) R} {P : ∀ f, Matrix (Z f) (Y f) R} {c d : ℕ}

theorem Sized.base (X : ℕ → Type) [∀ f, Fintype (X f)] : Sized (volume X) X :=
  ⟨1,fun _ => by simp [volume]⟩

theorem Sized.prod (h : Sized N X) (I : Type) [Fintype I] :
    Sized N (fun f => I × X f) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨Fintype.card I*k,fun f => by
    rw [Fintype.card_prod,mul_assoc]; exact Nat.mul_le_mul_left _ (hk f)⟩

namespace Fast

omit [∀ f, Fintype (Y f)] in
theorem mono (h : Fast N M c) (hc : c ≤ d) : Fast N M d := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun f => (hk f).mono (by gcongr)⟩

omit [∀ f, Fintype (Y f)] in
theorem congr (h : Fast N M c) (e : ∀ f, M f = L f) : Fast N L c := funext e ▸ h

omit [∀ f, Fintype (Z f)] in
theorem mul (h : Fast N P c) (g : Fast N M d) :
    Fast N (fun f => P f * M f) (c+d) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := g
  exact ⟨k+l,fun f => ((hk f).mul (hl f)).mono (le_of_eq (by ring))⟩

theorem add (h : Fast N M c) (g : Fast N L d) (hs : Sized N Y) :
    Fast N (fun f => M f + L f) (c+d) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := g
  obtain ⟨p,hp⟩ := hs
  exact ⟨k+l+p,fun f => ((hk f).add (hl f)).mono
    ((Nat.add_le_add_left (hp f) _).trans_eq (by ring))⟩

theorem sub (h : Fast N M c) (g : Fast N L d) (hs : Sized N Y) :
    Fast N (fun f => M f - L f) (c+d) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := g
  obtain ⟨p,hp⟩ := hs
  exact ⟨k+l+p,fun f => ((hk f).sub (hl f)).mono
    ((Nat.add_le_add_left (hp f) _).trans_eq (by ring))⟩

theorem scale (h : Fast N M c) (a : ℕ → R) (hs : Sized N Y) :
    Fast N (fun f => a f • M f) c := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨p,hp⟩ := hs
  exact ⟨k+p,fun f => ((hk f).scale (a f)).mono
    ((Nat.add_le_add_left (hp f) _).trans_eq (by ring))⟩

omit [∀ f, Fintype (Y f)] in
theorem zero (N : ℕ → ℕ) : Fast N (fun f => (0 : Matrix (Y f) (X f) R)) 0 :=
  ⟨0,fun _ => Run.zero.mono (Nat.zero_le _)⟩

theorem one (N : ℕ → ℕ) [∀ f, DecidableEq (X f)] :
    Fast N (fun f => (1 : Matrix (X f) (X f) R)) 0 :=
  ⟨0,fun _ => Run.one.mono (Nat.zero_le _)⟩

theorem pow [∀ f, DecidableEq (X f)] {Q : ∀ f, Matrix (X f) (X f) R}
    (h : Fast N Q c) (n : ℕ) : Fast N (fun f => Q f ^ n) (n*c) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨n*k,fun f => ((hk f).pow n).mono (le_of_eq (by ring))⟩

theorem sum (s : Finset I) (B : I → ∀ f, Matrix (Y f) (X f) R) {b : I → ℕ}
    (h : ∀ i ∈ s, Fast N (B i) (b i)) (hs : Sized N Y) :
    Fast N (fun f => ∑ i ∈ s, B i f) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))) hs

theorem sum_const (s : Finset I) (B : I → ∀ f, Matrix (Y f) (X f) R)
    (h : ∀ i ∈ s, Fast N (B i) c) (hs : Sized N Y) :
    Fast N (fun f => ∑ i ∈ s, B i f) (s.card*c) := by
  simpa only [Finset.sum_const,smul_eq_mul] using sum (b := fun _ => c) s B h hs

theorem sparse (h : ∀ f i, (∀ j, M f i j = 0) ∨ ∃ j, ∀ k, k ≠ j → M f i k = 0)
    (hs : Sized N Y) : Fast N M 0 := by
  obtain ⟨p,hp⟩ := hs
  exact ⟨p,fun f => (Run.sparse (h f)).mono (by simpa using hp f)⟩

omit [∀ f, Fintype (Y f)] in
theorem of_free (h : ∀ f, Run (M f) 0) : Fast N M 0 :=
  ⟨0,fun f => (h f).mono (Nat.zero_le _)⟩

omit [∀ f, Fintype (Y f)] in
theorem left (h : Fast N M c) (I : Type) [Fintype I] [DecidableEq I] :
    Fast N (fun f => (1 : Matrix I I R) ⊗ₖ M f) (Fintype.card I*c) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨Fintype.card I*k,fun f => ((hk f).left I).mono (le_of_eq (by ring))⟩

theorem mix {J : Type} [Fintype I] [Fintype J] (A : ℕ → Matrix I J R)
    [∀ f, DecidableEq (X f)] (hs : Sized N X) :
    Fast N (fun f => A f ⊗ₖ (1 : Matrix (X f) (X f) R)) 0 := by
  obtain ⟨p,hp⟩ := hs
  exact ⟨p*(Fintype.card I * (Fintype.card J * 2)),fun f => ((Run.dense (A f)).right (X f)).mono
    ((Nat.mul_le_mul_right _ (hp f)).trans_eq (by ring))⟩

theorem kron {J : Type} [Fintype I] [Fintype J] [DecidableEq J] (h : Fast N M c)
    (A : ℕ → Matrix I J R) [∀ f, DecidableEq (Y f)] (hs : Sized N Y) :
    Fast N (fun f => A f ⊗ₖ M f) (Fintype.card J*c) := by
  simpa only [←mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,zero_add] using
    (mix A hs).mul (h.left J)

end Fast
end CDComplexity.Walsh
