import CDComplexity.Cube.Amplify
import CDComplexity.Cube.BatchProduct

/-!
# A second coefficient shift for the common multiplier

For a d-dimensional algebra, multiplication by one basis element is
a fixed matrix. The d such matrices can be handled with a configuration
for d labels. Only this last configuration uses the 2^m copies from
the Clifford construction, where m is polynomial in log d.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open MachineProofs.LoopAlgebras Matrix
open scoped Kronecker

variable {R E : Type*} [CommRing R] [Nontrivial R] [CommRing E] [Algebra R E]
  {I J B W X Y : Type} [DecidableEq I] [DecidableEq J] [Fintype B] {d u : ℕ}

omit [Nontrivial R] in
theorem Factored.regroup {M : W → Matrix X Y R}
    (h : Factored (fun w => (M w ⊗ₖ (1 : Matrix I I R)) ⊗ₖ (1 : Matrix J J R)) 1 B) :
    Factored (fun w => M w ⊗ₖ (1 : Matrix (I × J) (I × J) R)) 1 B := by
  obtain ⟨p,q,r,h⟩ := h
  refine ⟨p,fun y => q ((y.1,y.2.1),y.2.2),fun x => r ((x.1,x.2.1),x.2.2),?_⟩
  rintro w ⟨x,i,j⟩ ⟨y,i',j'⟩
  rw [←h]
  by_cases hi : i=i' <;> by_cases hj : j=j' <;> simp [hi,hj]

namespace Cloud
variable (G : Cloud (Fin d) u)

abbrev groups := G.A × Channels (degree (6*u)) (6*u)
abbrev operations :=
  ((Fin d × G.B) ⊕ (Fin d × G.B)) × Fin (4*degree (6*u)*2^(degree (6*u)))

theorem multiplier (b : Module.Basis (Fin d) R E) :
    BatchProduct R E G.groups G.operations := by
  let S := Truncated R (6*u)
  let f := algebraMap R S
  let M := timesMatrix b
  have h : Factored (fun i => (M i ⊗ₖ (1 : Matrix G.A G.A R)).map f)
      (parameter R (6*u) ^ (6*u)) ((Fin d × G.B) ⊕ (Fin d × G.B)) := by
    refine (G.shared_list (nilpotent R (6*u)) (fun i => (M i).map f)).congr ?_
    intro i
    congr 1
    ext ⟨x,j⟩ ⟨y,k⟩
    by_cases he : j=k <;> simp [he]
  exact BatchProduct.of_factored b (h.descend (BatchProduct.clifford (powers R (6*u)))).regroup

theorem groups_pos : 0 < Fintype.card G.groups := by
  unfold groups
  rw [Fintype.card_prod]
  exact Nat.mul_pos G.pos Fintype.card_pos

theorem groups_size : Fintype.card G.groups ≤ 2^(19*u+2) := by
  unfold groups Channels
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    show Fintype.card (Index (degree (6*u))) = 2^(degree (6*u)) by simp [Index],
    show 19*u+2 = u+(degree (6*u)+(6*u+1)) by unfold degree;omega,
    pow_add (2:ℕ) u,pow_add (2:ℕ) (degree (6*u))]
  exact Nat.mul_le_mul G.size (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)

theorem operations_size :
    Fintype.card G.operations ≤ 2^10 * d * Fintype.card G.groups := by
  unfold groups operations Channels
  rw [Fintype.card_prod,Fintype.card_sum,←two_mul,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    show Fintype.card (Index (degree (6*u))) = 2^(degree (6*u)) by simp [Index]]
  have he : 4*degree (6*u) ≤ 8*(6*u+1) := by unfold degree;omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d G.expand))
    (Nat.mul_le_mul_right _ he)).trans
  exact le_of_eq (by ring)

end Cloud
end CDComplexity.Cube
