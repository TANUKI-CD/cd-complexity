import CDComplexity.Walsh.BundleCost

/-!
# Circuit cost of a routed pencil

The linear maps act on W independent data rows for each label. We
charge each of the first rectangles once per query, and each of the
second rectangles once per incident label.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset
open scoped Kronecker

variable {R V W D C F : Type} [CommRing R] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype D] [Fintype C] [Fintype F]
  {X Y : ℕ → Type} [∀ f, Fintype (X f)] [∀ f, DecidableEq (X f)]
  [∀ f, Fintype (Y f)] [∀ f, DecidableEq (Y f)] {m c : ℕ}
  {M : ∀ f, V → V → Fin m → Matrix (X f) (X f) R}

def Charged (Y : ℕ → Type) [∀ f, Fintype (Y f)]
    (M : ∀ f, V → V → Fin m → Matrix (X f) (X f) R) (c : ℕ) : Prop :=
  ∃ (A : ∀ f, V → Fin m → Matrix (X f) (Y f) R)
    (K : ∀ f, Fin m → Matrix (Y f) (Y f) R)
    (B : ∀ f, V → Fin m → Matrix (Y f) (X f) R),
    (∀ w j, Fast (volume X) (fun f => A f w j) 0) ∧
    (∀ j, Fast (volume X) (fun f => K f j) c) ∧
    (∀ v j, Fast (volume X) (fun f => B f v j) 0) ∧
    (∀ f v w j, M f v w j = A f w j * K f j * B f v j)

def Shared (Y : ℕ → Type) [∀ f, Fintype (Y f)]
    (M : ∀ f, V → V → Fin m → Matrix (X f) (X f) R) (L T : Finset V) (c : ℕ) : Prop :=
  ∃ (A : ∀ f, V → Matrix (X f) (Y f) R)
    (K : ∀ f, V → V → Fin m → Matrix (Y f) (Y f) R)
    (B : ∀ f, V → Matrix (Y f) (X f) R),
    (∀ w ∈ T, Fast (volume X) (fun f => A f w) c) ∧
    (∀ v ∈ L, ∀ w ∈ T, ∀ j, Fast (volume X) (fun f => K f v w j) 0) ∧
    (∀ v ∈ L, Fast (volume X) (fun f => B f v) c) ∧
    (∀ f, ∀ v ∈ L, ∀ w ∈ T, ∀ j, M f v w j = A f w * K f v w j * B f v)

def rows (P : Fin m → Matrix W W R) (M : V → V → Fin m → Matrix D D R) :=
  fun v w j => P j ⊗ₖ M v w j

theorem Charged.cost (a : Charged Y M c) (hy : Sized (volume X) Y)
    (P : Fin m → Matrix W W R) (L T : Finset V) :
    Fast (volume X) (fun f => bundle L T (rows P (M f))) (m*(Fintype.card W*c)) := by
  obtain ⟨A,K,B,ha,hk,hb,h⟩ := a
  refine Fast.charged_rect ((Sized.base X).prod W) (hy.prod W)
    (fun f w j => (1 : Matrix W W R) ⊗ₖ A f w j) (fun f j => P j ⊗ₖ K f j)
    (fun f v j => (1 : Matrix W W R) ⊗ₖ B f v j) ?_ ?_ ?_ ?_
  · intro w j;simpa only [mul_zero] using (ha w j).left W
  · intro j;exact (hk j).kron (fun _ => P j) hy
  · intro v j;simpa only [mul_zero] using (hb v j).left W
  · intro f v w j
    rw [rows,h,←mul_kronecker_mul,←mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem Shared.cost {L T : Finset V} (a : Shared Y M L T c) (hy : Sized (volume X) Y)
    (P : Fin m → Matrix W W R) :
    Fast (volume X) (fun f => bundle L T (rows P (M f))) ((L.card+T.card)*(Fintype.card W*c)) := by
  obtain ⟨A,K,B,ha,hk,hb,h⟩ := a
  refine Fast.free_rect ((Sized.base X).prod W) (hy.prod W)
    (fun f w => (1 : Matrix W W R) ⊗ₖ A f w) (fun f v w j => P j ⊗ₖ K f v w j)
    (fun f v => (1 : Matrix W W R) ⊗ₖ B f v) ?_ ?_ ?_ ?_
  · intro w hw;exact (ha w hw).left W
  · intro v hv w hw j
    simpa only [mul_zero] using (hk v hv w hw j).kron (fun _ => P j) hy
  · intro v hv;exact (hb v hv).left W
  · intro f v hv w hw j
    rw [rows,h f v hv w hw j,←mul_kronecker_mul,←mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem Routing.cost (ρ : Routing R V D C F)
    (hy : Sized (volume X) Y) (a : Charged Y M c)
    (g : ∀ r, Shared Y M (ρ.free.left r) (ρ.free.right r) c)
    (Q : ∀ f, Fin m → Matrix (X f) (X f) R) (he : ∀ f v j, M f v v j = Q f j)
    (P : Fin m → Matrix W W R) :
    Fast (volume X) (fun f => (1 : Matrix V V R) ⊗ₖ (∑ j, P j ⊗ₖ Q f j))
      ((Fintype.card C*m+ρ.free.incidences)*(Fintype.card W*c)) := by
  have hs := ((Sized.base X).prod W).prod V
  have ha := Fast.sum_const univ _ (fun r _ =>
    (a.cost hy P (ρ.charged.left r) (ρ.charged.right r)).scale (fun _ => ρ.charged.cost r) hs) hs
  have hb := Fast.sum univ _ (fun r _ => ((g r).cost hy P).scale (fun _ => ρ.free.cost r) hs) hs
  have ht := ha.add hb hs
  rw [card_univ,←Finset.sum_mul,←mul_assoc,←add_mul] at ht
  exact ht.congr fun f => ρ.operate (rows P (M f)) (fun j => P j ⊗ₖ Q f j)
    (fun v j => by rw [rows,he])

end CDComplexity.Walsh
