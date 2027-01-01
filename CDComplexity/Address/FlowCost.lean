import CDComplexity.Address.Flow

/-!
# Cost of the physical circuit

The two dense single-letter passes run independently along lines
of the grid. Each middle word and physical position needs one call
on the control bits. All three estimates use the same bound on the
input and output widths.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace CDComplexity.Address
open Local Set Fintype
universe u

abbrev Triple (D K : Type) := (D × K) × (D × K) × (D × K)

def lineRate (D K : Type) [Fintype D] [Fintype K] :=
  card (D × K) * (card (Letter K)*2)

def flowRate (D K : Type) [Fintype D] [Fintype K] (n r : ℕ) :=
  2 * lineRate D K + (work n r + 2 * card (Triple D K) + 1)

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {S : Set A}
  {C D K I J T : Type} {L n r W : ℕ} [Fintype C] [Fintype D] [Fintype K]
  [DecidableEq C] [DecidableEq D] [DecidableEq K] [Nonempty D]
  [Fintype T] [Fintype I] [Fintype J]
  (p : C ↪ (D → K)) (x : Fin L ↪ (D → K))

theorem flow_steps {N : Family (Fin L) I J} (hn : Fast.{u} r n W N)
    (h2 : IsUnit (2:R)) (ht : 2^(n*r) ∣ card T)
    (he : tableSize n r L ≤ card T * W)
    (y : Panel A L C D K T I) (hy : ∀ s z q t i, y s z q t i ∈ S) :
    ∃ S', Steps R S (flowRate D K n r *
        (card (Word D K) * card (Control D K) * card (Position L C D K) * (card T * W))) S' ∧
      ∀ s z q b j, flow p x N y s z q b j ∈ S' := by
  let P := Position L C D K
  let Z := Control D K
  let B := Word D K
  let f (a : Z × P × T × I) := pass (before D K) (face p) (fun s =>
    y s a.1 a.2.1 a.2.2.1 a.2.2.2)
  have h₁ : Steps R S (card (Z × P × T × I) * (lineRate D K * card B))
      (⋃ a, range (f a)) :=
    Steps.gather _ fun _ => pass_steps (grid_run _) _ (face_injective p) _ (fun _ => hy _ _ _ _ _)
  let g (a : B × P) := ⋃ z, values (combine p x N y a.1 a.2 z)
  have h₂ : Steps R (⋃ a, range (f a))
      (card (B × P) * ((work n r + 2 * card (Triple D K) + 1) * (card Z * (card T * W))))
      (⋃ a, g a) := by
    refine Steps.gather _ fun a => mix_steps hn h2 ht he _ _ _ ?_
    intro z t i
    exact mem_iUnion.mpr ⟨(z,visit p a.1 z a.2,t,i),a.1,rfl⟩
  let k (a : Z × P × T × J) := pass (after D K) id
    (fun w => combine p x N y w (visit p w a.1 a.2.1) a.1 a.2.2.1 a.2.2.2)
  have h₃ : Steps R (⋃ a, g a)
      (card (Z × P × T × J) * (lineRate D K * card B)) (⋃ a, range (k a)) := by
    refine Steps.gather _ fun a => pass_steps (grid_run _) id Function.injective_id _ ?_
    intro w
    exact mem_iUnion.mpr ⟨(w,visit p w a.1 a.2.1),mem_iUnion.mpr
      ⟨a.1,in_values _ a.2.2.1 a.2.2.2⟩⟩
  refine ⟨_,((h₁.thenDo h₂).thenDo h₃).mono ?_,fun s z q b j =>
    mem_iUnion.mpr ⟨(z,q,b,j),face p s,rfl⟩⟩
  rw [card_prod Z,card_prod P,card_prod T,card_prod B,card_prod Z,card_prod P,card_prod T]
  apply le_trans (b :=
    card Z * (card P * (card T * W)) * (lineRate D K * card B) +
    card B * card P * ((work n r + 2 * card (Triple D K) + 1) * (card Z * (card T * W))) +
    card Z * (card P * (card T * W)) * (lineRate D K * card B))
  · have := hn.input
    have := hn.output
    gcongr
  · unfold flowRate Z P B
    exact le_of_eq (by ring)

end CDComplexity.Address
