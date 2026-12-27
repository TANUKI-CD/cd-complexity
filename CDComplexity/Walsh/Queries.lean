import CDComplexity.Walsh.Conversion
import CDComplexity.Walsh.Cross

/-!
# Commuting queries on the ordinary array

Query j acts on pair j and on every auxiliary pair. In the swap
basis a group element exchanges the indicated ordinary pairs and
exchanges the auxiliary pairs according to the parity of its mask.
For odd m the product of all queries transforms every pair.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset MachineProofs.LoopAlgebras
open scoped Kronecker

abbrev Axis (m : ℕ) (Δ : Type) := Fin m ⊕ Δ
abbrev Space (I : Type) (f : ℕ) := I → Pair f

variable {R I Δ : Type} [CommRing R] [Fintype I] [DecidableEq I] [Fintype Δ] [DecidableEq Δ]
  {m f : ℕ} {h : R}

def toggle (t : Index m) : Axis m Δ → Bool
  | .inl i => t i
  | .inr _ => boolEquiv (∑ i, boolEquiv.symm (t i))

omit [Fintype Δ] [DecidableEq Δ] in
theorem toggle_xor (t u : Index m) (a : Axis m Δ) :
    toggle (xorIndex t u) a = (toggle t a ^^ toggle u a) := by
  cases a with
  | inl i => rfl
  | inr _ =>
    have h₁ : ∀ a b, boolEquiv.symm (a ^^ b) = boolEquiv.symm a + boolEquiv.symm b := by decide
    have h₂ : ∀ a b, boolEquiv (a+b) = (boolEquiv a ^^ boolEquiv b) := by decide
    simp only [toggle,xorIndex,h₁,sum_add_distrib,h₂]

omit [Fintype Δ] [DecidableEq Δ] in
theorem toggle_digit (j : Fin m) (d : Δ) :
    toggle (digit j) (.inr d) = true := by
  rw [toggle,Fintype.sum_eq_single j]
  · simp [digit]
  · intro i hi
    simp [digit,hi]; rfl

omit [Fintype Δ] [DecidableEq Δ] in
theorem toggle_all (hm : Odd m) (a : Axis m Δ) :
    toggle (m := m) (fun _ => true) a = true := by
  cases a with
  | inl i => rfl
  | inr d =>
    obtain ⟨k,rfl⟩ := hm
    rw [toggle,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,show (2:Bit) = 0 by decide,
      zero_mul,zero_add,one_mul,Equiv.apply_symm_apply]

def flip (b : Bool) (x : Pair f) := if b then x.swap else x

def swaps (R Δ : Type) [CommRing R] [Fintype Δ] [DecidableEq Δ] (m f : ℕ) :
    Action R (Space (Axis m Δ) f) m where
  op t := grid fun i => pull R (flip (f := f) (toggle t (Δ := Δ) i))
  id := by
    rw [grid_pull]
    have he (x : Space (Axis m Δ) f) :
        (fun i => flip (toggle (fun _ : Fin m => false) i) (x i)) = x := by
      funext i
      cases i <;> simp [toggle,flip,show boolEquiv.symm false = 0 by rfl,show boolEquiv 0 = false by rfl]
    ext x y;simp only [pull,of_apply,he,Matrix.one_apply]
  mul t u := by
    rw [grid_mul]
    congr 1
    funext i
    rw [pull_comp,toggle_xor]
    congr 1
    funext x
    cases toggle t i <;> cases toggle u i <;> simp [flip]

def forward (R I : Type) [CommRing R] [Fintype I] (f : ℕ) :=
  grid fun _ : I => first R f

def backward (h : R) (I : Type) [Fintype I] (f : ℕ) :=
  grid fun _ : I => h^f • first R f

theorem backward_forward (hh : h*2=1) (I : Type) [Fintype I] [DecidableEq I] (f : ℕ) :
    backward h I f * forward R I f = 1 := by
  simp only [backward,forward,grid_mul,first_inv hh,grid_one]

theorem forward_backward (hh : h*2=1) (I : Type) [Fintype I] [DecidableEq I] (f : ℕ) :
    forward R I f * backward h I f = 1 := by
  simp only [forward,backward,grid_mul,Matrix.mul_smul,←Matrix.smul_mul,first_inv hh,grid_one]

def queries (hh : h*2=1) (Δ : Type) [Fintype Δ] [DecidableEq Δ] (m f : ℕ) :=
  ((swaps R Δ m f).spectrum hh).change (backward_forward hh _ f) (forward_backward hh _ f)

theorem swapped (hh : h*2=1) (b : Bool) (f : ℕ) :
    (h^f • first R f) * pull R (flip (f := f) b) * first R f = if b then cross h f else 1 := by
  cases b
  · have he : pull R (flip (f := f) false) = 1 := by ext x y; simp [pull,flip,Matrix.one_apply]
    rw [he,Matrix.mul_one,first_inv hh];rfl
  · exact first_cross h f

theorem query_eq (hh : h*2=1) (j : Fin m) (f : ℕ) :
    (queries hh Δ m f).query j =
      grid fun i : Axis m Δ => if toggle (digit j) i then cross h f else 1 := by
  rw [queries,Spectrum.change_query,Action.query]
  simp only [swaps,backward,forward,grid_mul,swapped hh]

theorem total_eq (hh : h*2=1) (hm : Odd m) (f : ℕ) :
    (queries hh Δ m f).total = grid fun _ : Axis m Δ => cross h f := by
  rw [queries,Spectrum.change_total,Action.total]
  simp only [swaps,backward,forward,grid_mul,swapped hh,toggle_all hm,ite_true]

theorem table {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (h2 : IsUnit (2:R)) (hh : h*2=1) (T : Index m → Matrix U U R) :
    OnRows V (queries hh Δ m) T (2*Fintype.card V*Fintype.card U*Fintype.card (Axis m Δ)) := by
  refine Action.fast_table hh ?_ _ _ ?_ ?_ T
  · intro t;apply Fast.of_free;intro f
    simp only [swaps,grid_pull];exact Run.pull _
  · simpa only [mul_one] using! Fast.grid (I := Axis m Δ) (fun f _ => h^f • first R f)
      (fun _ => (fast_first h2).scale (fun f => h^f) (.base _))
  · simpa only [mul_one] using! Fast.grid (I := Axis m Δ) (fun f _ => first R f)
      (fun _ => fast_first h2)

end CDComplexity.Walsh
