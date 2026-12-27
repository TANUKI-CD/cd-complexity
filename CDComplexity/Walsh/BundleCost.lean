import CDComplexity.Walsh.Bundle

/-! # Costs of the two rectangle factorizations -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset
open scoped Kronecker

namespace Fast
variable {R V I : Type} [CommRing R] [Fintype V] [DecidableEq V]
  {X Y : ℕ → Type} [∀ f, Fintype (X f)] [∀ f, DecidableEq (X f)]
  [∀ f, Fintype (Y f)] [∀ f, DecidableEq (Y f)] {m c : ℕ}
  {N : ℕ → ℕ} {L T : Finset V} {M : ∀ f, V → V → Fin m → Matrix (X f) (X f) R}

omit [∀ f, DecidableEq (X f)] [∀ f, DecidableEq (Y f)] in
theorem sum_zero (s : Finset I) (B : I → ∀ f, Matrix (Y f) (X f) R)
    (h : ∀ i ∈ s, Fast N (B i) 0) (hs : Sized N Y) :
    Fast N (fun f => ∑ i ∈ s, B i f) 0 := by
  simpa only [mul_zero] using sum_const s B h hs

theorem get (N : ℕ → ℕ) (X : ℕ → Type) [∀ f, Fintype (X f)] [∀ f, DecidableEq (X f)]
    (v : V) : Fast N (fun f => Walsh.get R (X f) v) 0 := of_free fun _ => Run.get _

omit [Fintype V] in
theorem put (N : ℕ → ℕ) (X : ℕ → Type) [∀ f, Fintype (X f)] [∀ f, DecidableEq (X f)]
    (v : V) : Fast N (fun f => Walsh.put R (X f) v) 0 := of_free fun _ => Run.put _

theorem gates {A : ∀ f, V → Matrix (Y f) (X f) R}
    (h : ∀ v ∈ L, Fast N (fun f => A f v) c) (hs : Sized N Y) :
    Fast N (fun f => Walsh.gates L (A f)) (L.card*c) := by
  refine sum_const L _ (fun v hv => ?_) (hs.prod V)
  simpa only [zero_add,add_zero] using ((put N Y v).mul (h v hv)).mul (get N X v)

theorem bundle_zero (h : ∀ v ∈ L, ∀ w ∈ T, ∀ j, Fast N (fun f => M f v w j) 0)
    (hs : Sized N X) : Fast N (fun f => bundle L T (M f)) 0 := by
  refine sum_zero _ _ (fun j _ => sum_zero _ _ (fun w hw => sum_zero _ _ (fun v hv => ?_)
    (hs.prod V)) (hs.prod V)) (hs.prod V)
  exact ((put N X w).mul (h v hv w hw j)).mul (get N X v)

theorem free_rect (hx : Sized N X) (hy : Sized N Y)
    (A : ∀ f, V → Matrix (X f) (Y f) R)
    (K : ∀ f, V → V → Fin m → Matrix (Y f) (Y f) R)
    (B : ∀ f, V → Matrix (Y f) (X f) R)
    (ha : ∀ w ∈ T, Fast N (fun f => A f w) c)
    (hk : ∀ v ∈ L, ∀ w ∈ T, ∀ j, Fast N (fun f => K f v w j) 0)
    (hb : ∀ v ∈ L, Fast N (fun f => B f v) c)
    (h : ∀ f, ∀ v ∈ L, ∀ w ∈ T, ∀ j, M f v w j = A f w * K f v w j * B f v) :
    Fast N (fun f => bundle L T (M f)) ((L.card+T.card)*c) := by
  have g := ((gates ha hx).mul (bundle_zero hk hy)).mul (gates hb hy)
  rw [add_zero,add_comm,←add_mul] at g
  exact g.congr fun f => (bundle_free L T (M f) (A f) (K f) (B f) (h f)).symm

omit [∀ f, DecidableEq (Y f)] in
theorem charged_rect (hx : Sized N X) (hy : Sized N Y)
    (A : ∀ f, V → Fin m → Matrix (X f) (Y f) R)
    (K : ∀ f, Fin m → Matrix (Y f) (Y f) R)
    (B : ∀ f, V → Fin m → Matrix (Y f) (X f) R)
    (ha : ∀ w j, Fast N (fun f => A f w j) 0)
    (hk : ∀ j, Fast N (fun f => K f j) c)
    (hb : ∀ v j, Fast N (fun f => B f v j) 0)
    (h : ∀ f v w j, M f v w j = A f w j * K f j * B f v j) :
    Fast N (fun f => bundle L T (M f)) (m*c) := by
  simp_rw [fun f => bundle_charged L T (M f) (A f) (K f) (B f) (h f)]
  rw [show m*c = (univ : Finset (Fin m)).card*c by simp]
  refine sum_const _ _ (fun j _ => ?_) (hx.prod V)
  have hl := sum_zero L _ (fun v _ => (hb v j).mul (get N X v)) hy
  have hr := sum_zero T _ (fun w _ => (put N X w).mul (ha w j)) (hx.prod V)
  simpa only [zero_add,add_zero] using (hr.mul (hk j)).mul hl

end Fast
end CDComplexity.Walsh
