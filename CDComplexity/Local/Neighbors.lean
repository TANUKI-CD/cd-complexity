import CDComplexity.Local.Apply
import CDComplexity.Arithmetic.Fourier

/-!
# The neighbor sum in the Walsh basis

After a Walsh transform on each data coordinate, the operator summing
over incident edges acts separately at each frequency. The inverse
transform, including its normalization, is charged to the circuit.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
open MachineProofs.LoopAlgebras.Proofs Set
universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {T I J : Type} {S : Set A} {L p r W : ℕ}

abbrev Arrays (A : Type*) (L : ℕ) (T I : Type) := Index L → T → I → A

def wires (x : Arrays A L T I) := ⋃ v, values (x v)

omit [CommRing A] in
theorem in_wires (x : Arrays A L T I) (v : Index L) (t : T) (i : I) :
    x v t i ∈ wires x := mem_iUnion.mpr ⟨v,in_values _ _ _⟩

def walsh (x : Arrays A L T I) : Arrays A L T I :=
  fun v t i => hadamard L (fun y => x y t i) v

theorem character_toggle (v x : Index L) (i : Fin L) :
    hadamardEntry (R := A) v (toggle x i) = bitSign A (v i) * hadamardEntry v x := by
  have e (j : Fin L) : (if v j && toggle x i j then (-1:A) else 1) =
      (if j = i then bitSign A (v j) else 1) * (if v j && x j then -1 else 1) := by
    by_cases h : j = i
    · subst j;cases v i <;> cases hx : x i <;> simp [hx,bitSign]
    · simp [toggle,h]
  simp only [hadamardEntry,e,Finset.prod_mul_distrib]
  simp

variable [Fintype I]

def neighbors (N : Family (Fin L) I J) (x : Arrays A L T I) : Arrays A L T J :=
  fun v t j => ∑ i, ∑ k, flag A (N i k j) * x (toggle v i) t k

theorem walsh_neighbors (N : Family (Fin L) I J) (x : Arrays A L T I) (v : Index L) :
    walsh (neighbors N x) v = parallel N (fun i => bitSign A (v i)) (walsh x v) := by
  funext t j
  simp only [walsh,neighbors,parallel,applyFamily,hadamard_matrix_entries,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp (toggleEquiv i)]
  simp only [toggleEquiv,Equiv.coe_fn_mk,character_toggle,toggle_twice]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [Fintype T]

theorem walsh_array_steps (h2 : IsUnit (2:R)) (x : Arrays A L T I) (hx : ∀ v t i, x v t i ∈ S) :
    Steps R S (Fintype.card T*Fintype.card I*walshCost L) (wires (walsh x)) := by
  rw [←Fintype.card_prod]
  let y (z : T × I) (v : Index L) := x v z.1 z.2
  have h : Steps R S (Fintype.card (T × I)*walshCost L)
      (⋃ z, range (hadamard L (y z))) :=
    .gather _ fun z => (walsh_steps h2 _).weaken (by rintro _ ⟨v,rfl⟩;exact hx v _ _)
  refine h.outputs ?_
  intro a ha
  obtain ⟨v,⟨z,rfl⟩⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨z,v,rfl⟩

theorem inverse_array_steps (h2 : IsUnit (2:R)) (x : Arrays A L T I) :
    Steps R (wires (walsh x)) (Fintype.card T*Fintype.card I*(walshCost L + 2^L))
      (wires x) := by
  obtain ⟨a,ha⟩ := exists_half h2
  have hh := map_half (algebraMap R A) ha
  rw [← Fintype.card_prod]
  let y (z : T × I) (v : Index L) := x v z.1 z.2
  have h : Steps R (wires (walsh x)) (Fintype.card (T × I)*(walshCost L+2^L))
      (⋃ z, range (y z)) := by
    refine Steps.gather _ fun z => ?_
    have hu := inverse_walsh_steps h2 a (hadamard L (y z))
    rw [hadamard_square,←mul_smul,←mul_pow,hh,one_pow,one_smul] at hu
    exact hu.weaken (by rintro _ ⟨v,rfl⟩;exact in_wires (walsh x) v z.1 z.2)
  refine h.outputs ?_
  intro b hb
  obtain ⟨v,⟨z,rfl⟩⟩ := mem_iUnion.mp hb
  exact mem_iUnion.mpr ⟨z,v,rfl⟩

variable [Fintype J]

def neighborCost (L p r T W : ℕ) :=
  2^L * budget p r L (T*W) + T*W*(2*walshCost L+2^L)

theorem Fast.neighbors {N : Family (Fin L) I J} (hn : Fast.{u} r p W N)
    (h2 : IsUnit (2:R)) (ht : 2^(p*r) ∣ Fintype.card T) (x : Arrays A L T I)
    (hx : ∀ v t i, x v t i ∈ S) :
    Steps R S (neighborCost L p r (Fintype.card T) W) (wires (Local.neighbors N x)) := by
  have h₁ := walsh_array_steps h2 x hx
  have h₂ : Steps R (wires (walsh x)) (Fintype.card (Index L) *
      budget p r (Fintype.card (Fin L)) (Fintype.card T*W))
      (wires (walsh (Local.neighbors N x))) := by
    refine Steps.gather _ fun v => ?_
    rw [walsh_neighbors]
    exact hn.run h2 ht _ (fun i => by rw [←map_bit (R := R)];exact .lit _)
      _ (in_wires _ v)
  rw [show Fintype.card (Index L) = 2^L by simp [Index],Fintype.card_fin] at h₂
  refine ((h₁.thenDo h₂).thenDo (inverse_array_steps h2 _)).mono ?_
  unfold neighborCost
  apply le_trans (b := Fintype.card T*W*walshCost L +
    2^L * budget p r L (Fintype.card T*W) + Fintype.card T*W*(walshCost L+2^L))
  · have := hn.input
    have := hn.output
    gcongr
  · exact le_of_eq (by ring)

end CDComplexity.Local
