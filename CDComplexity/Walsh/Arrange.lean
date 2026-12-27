import CDComplexity.Walsh.Slice

/-!
# Arranging a query in common coordinates

The addressed pair occupies slot o among the D active pairs. All
other ordinary pairs are spectators. Data supported on the auxiliary
pairs alone is independent of the address in this arrangement.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset
open scoped Kronecker

abbrev Other {I : Type} (i : I) := {j : I // j ≠ i}
abbrev Ordinary {D : Type} (o : D) (m f : ℕ) := Space (Axis m (Other o)) f
abbrev Rest {m : ℕ} (b : Fin m) (f : ℕ) := Space (Other b) f
abbrev Common (D : Type) {m : ℕ} (b : Fin m) (f : ℕ) := Plane D (Rest b f) f

variable {D : Type} [DecidableEq D] {m f : ℕ} (o : D) (b j : Fin m)

def slots : D ⊕ Other b ≃ Axis m (Other o) where
  toFun
    | .inl d => if h : d=o then .inl b else .inr ⟨d,h⟩
    | .inr t => .inl t.val
  invFun
    | .inl t => if h : t=b then .inl o else .inr ⟨t,h⟩
    | .inr d => .inl d.val
  left_inv
    | .inl d => by by_cases h : d=o <;> simp [h]
    | .inr t => by simp [t.property]
  right_inv
    | .inl t => by by_cases h : t=b <;> simp [h]
    | .inr d => by simp [d.property]

def address : D ⊕ Other b ≃ Axis m (Other o) :=
  (slots o b).trans (Equiv.sumCongr (Equiv.swap b j) (Equiv.refl _))

theorem active (d : D) : toggle (digit j) (address o b j (.inl d)) = true := by
  by_cases hd : d=o
  · simp [hd,address,slots,toggle,digit]
  · simp only [address,slots,Equiv.trans_apply,Equiv.coe_fn_mk,dite_eq_right hd]
    exact toggle_digit _ _

theorem spectator (t : Other b) :
    toggle (digit j) (address o b j (.inr t)) = false := by
  change decide (Equiv.swap b j t.val = j) = false
  simp [Equiv.swap_apply_eq_iff,t.property]

def arrange (f : ℕ) : Ordinary o m f ≃ₗ[Bit] Common D b f :=
  (LinearEquiv.funCongrLeft Bit (Pair f) (address o b j)).trans
    (LinearEquiv.sumArrowLequivProdArrow D (Other b) Bit (Pair f))

theorem arrange_fst (x : Ordinary o m f) (d : D) :
    (arrange o b j f x).1 d = x (address o b j (.inl d)) := rfl

theorem arrange_snd (x : Ordinary o m f) (t : Other b) :
    (arrange o b j f x).2 t = x (address o b j (.inr t)) := rfl

theorem arrange_aux (x : Space D f) (hx : x o = 0) :
    (arrange o b j f).symm (x,0) = Sum.elim (fun _ => 0) (fun t => x t.val) := by
  apply (arrange o b j f).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Prod.ext
  · funext d
    rw [arrange_fst]
    by_cases hd : d=o
    · simp [address,slots,hd,hx]
    · simp only [address,slots,Equiv.trans_apply,Equiv.coe_fn_mk,dite_eq_right hd]
      rfl
  · funext t
    rw [arrange_snd];rfl

variable [Fintype D] {R : Type} [CommRing R] {h : R}

theorem arranged (hh : h*2=1) (x y : Ordinary o m f) :
    (queries hh (Other o) m f).query j x y =
      whole h D (Rest b f) f (arrange o b j f x) (arrange o b j f y) := by
  rw [query_eq,grid_apply,←(address o b j).prod_comp,Fintype.prod_sum_type]
  simp only [active,spectator,ite_true]
  have he (p q : Rest b f) :
      (1 : Matrix (Rest b f) (Rest b f) R) p q =
      ∏ i, (1 : Matrix (Pair f) (Pair f) R) (p i) (q i) := by
    rw [←grid_one];rfl
  rw [whole,kroneckerMap_apply,he]
  rfl

theorem common_volume :
    volume (Common D b) = volume (Ordinary o m) :=
  funext fun f => Fintype.card_congr (arrange o b b f).symm.toEquiv

end CDComplexity.Walsh
