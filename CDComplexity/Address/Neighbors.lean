import CDComplexity.Address.FlowCost

/-!
# Returning to the vertex coordinates

At each site the output wiring remembers the control word and the
site itself identifies the shift to undo on the input. All logical
vertices and all copy indices are used.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace CDComplexity.Address
open Local Set Fintype Classical
open MachineProofs.LoopAlgebras
universe u

abbrev Copies (C D K : Type) [Fintype D] [Fintype K] :=
  Site C D K × Control D K × Memory C D K

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {S : Set A}
  {C D K I J T : Type} {L n r W : ℕ} [Fintype C] [Fintype D] [Fintype K]
  [DecidableEq C] [DecidableEq D] [DecidableEq K] [Nonempty D]
  [Fintype T] [Fintype I] [Fintype J]
  (p : C ↪ (D → K)) (x : Fin L ↪ (D → K))

def change (a : C) (z : Control D K) := (wiring p x a z).choose

omit [Fintype K] [DecidableEq C] in
theorem change_step (a : C) (z : Control D K) (i : Fin L) (v : Index L) (m : Memory C D K) :
    step p x a i z (change p x a z (v,m)) = change p x a z (toggle v i,m) := by
  let w : Word D K := fun s => star (x i s.1)
  have hw : Matches (p a) (x i) w := fun _ => rfl
  rw [step,change,←advance_twice p x a z i _ hw]
  exact ((wiring p x a z).choose_spec i v m w hw).symm

def pack (y : Arrays A L (Copies C D K × T) I) : Panel A L C D K T I :=
  fun s z q b =>
    let z' := z + delta (p s.1)
    let m := (change p x s.1 z').symm q
    y m.1 ((s,z',m.2),b)

omit [Fintype J] [Fintype T] [DecidableEq C] in
theorem packed_flow (N : Family (Fin L) I J) (y : Arrays A L (Copies C D K × T) I)
    (s : Site C D K) (z : Control D K) (v : Index L) (m : Memory C D K) (b : T) (j : J) :
    flow p x N (pack p x y) s z (change p x s.1 z (v,m)) b j =
      neighbors N y v ((s,z,m),b) j := by
  rw [flow_eq,neighbors]
  simp only [pack,twice_right,change_step,Equiv.symm_apply_apply]

include p x in
theorem neighbor_steps {N : Family (Fin L) I J} (hn : Fast.{u} r n W N)
    (h2 : IsUnit (2:R)) (ht : 2^(n*r) ∣ card T)
    (he : tableSize n r L ≤ card T * W)
    (y : Arrays A L (Copies C D K × T) I) (hy : ∀ v t i, y v t i ∈ S) :
    Steps R S (flowRate D K n r *
        (card (Word D K) * card (Control D K) * card (Position L C D K) * (card T * W)))
      (wires (neighbors N y)) := by
  obtain ⟨_,h,hf⟩ := flow_steps p x hn h2 ht he (pack p x y) (fun _ _ _ _ _ => hy _ _ _)
  refine h.outputs ?_
  intro a ha
  obtain ⟨v,⟨⟨⟨s,z,m⟩,b⟩,j⟩,rfl⟩ := mem_iUnion.mp ha
  change neighbors N y v ((s,z,m),b) j ∈ _
  rw [←packed_flow p x]
  exact hf _ _ _ _ _

end CDComplexity.Address
