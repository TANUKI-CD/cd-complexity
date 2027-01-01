import CDComplexity.SmallPower.Long

/-!
# Splitting the directions of a cube

A prefix direction leaves the suffix fixed, and conversely. Two
independent families of smaller cubes therefore partition the terms
of the weighted scalar expression. Padding a copy index costs no
arithmetic and is performed independently for each call.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.SmallPower
open MachineProofs.LoopAlgebras
universe u

variable {A R : Type u} [CommRing A] [CommRing R] {L M m c d : ℕ} {T : Type}

theorem toggle_back (x : Index L) (y : Index M) (j : Fin M) :
    toggle (joinWord x y) (back L j) = joinWord x (toggle y j) := by
  induction L with
  | zero => rfl
  | succ l ih => simp [joinWord,back,ih]

theorem cube_split [Fintype T] (L M : ℕ) (w : Weights A (M+L)) (x y : Data A (M+L) T) :
    cube w x y =
      (∑ z : Index M, cube (L := L) (fun t => w (joinWord t.1 z,front M t.2))
        (fun t => x (joinWord t.1 z,t.2)) (fun t => y (joinWord t.1 z,t.2))) +
      (∑ z : Index L, cube (L := M) (fun t => w (joinWord z t.1,back L t.2))
        (fun t => x (joinWord z t.1,t.2)) (fun t => y (joinWord z t.1,t.2))) := by
  unfold cube
  rw [← Equiv.sum_comp (joinEquiv L M),Fintype.sum_prod_type]
  simp only [joinEquiv,Equiv.ofBijective_apply,sum_directions L M,toggle_join,toggle_back,
    Finset.sum_add_distrib]
  exact congrArg (· + _) Finset.sum_comm

theorem split_steps (h : CubeSteps R L (m+1) c) (g : CubeSteps R M (m+1) d) :
    CubeSteps R (M+L) m (2^M*(c+1)+2^L*(d+1)+1) := by
  intro A _ _ S w x y hw hx hy
  let e : Index m ↪ Index (m+1) :=
    ⟨fun v => Fin.cons false v,fun _ _ he => by simpa using congrArg Fin.tail he⟩
  have hpad {n k : ℕ} (hk : CubeSteps R n (m+1) k)
      (W : Weights A n) (X Y : Data A n (Index m))
      (hW : ∀ i, W i ∈ S) (hX : ∀ i, X i ∈ S) (hY : ∀ i, Y i ∈ S) :
      Steps R S k {cube W X Y} := by
    rw [Local.cube_pad e W X Y,← Nat.zero_add k]
    exact (Steps.zero (R := R) (S := S)).chain
      (hk A _ W _ _ (fun i => Or.inl (hW i)) (Local.pad_mem e X hX) (Local.pad_mem e Y hY))
  rw [cube_split L M,←show Fintype.card (Index M) = 2^M by simp [Index],
    ←show Fintype.card (Index L) = 2^L by simp [Index]]
  exact (Steps.sumOf _ (fun _ => hpad h _ _ _ (fun _ => hw _) (fun _ => hx _) (fun _ => hy _))).plus
    (Steps.sumOf _ (fun _ => hpad g _ _ _ (fun _ => hw _) (fun _ => hx _) (fun _ => hy _)))

end CDComplexity.SmallPower
