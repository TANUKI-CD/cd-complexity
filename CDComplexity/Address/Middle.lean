import CDComplexity.Address.Free
import CDComplexity.Local.Cost

/-!
# A masked sum of translations

The control word is Fourier transformed, leaving one fixed combination
of the local matrices at each frequency. The masks here are constants,
independent of the edge weights. The bounds include both transforms,
the local computation and its coefficient table.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Address
open Local Set Finset Classical
open MachineProofs.LoopAlgebras MachineProofs.LoopAlgebras.Proofs
open MachineProofs.CayleyDickson
universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {C U T I J : Type} [Fintype C] [Fintype I]
  {L q p r W : ℕ} {S : Set A}

abbrev Bank (A : Type*) (U T I : Type) := Bits U → T → I → A

def mix (N : Family (Fin L) I J) (mask : Fin L → C → Prop)
    (d : C → Bits U) (x : Bank A U T I) : Bank A U T J :=
  fun z t j => ∑ i, ∑ k, flag A (N i k j) * ∑ a, flag A (mask i a) * x (z + d a) t k

variable [Fintype U] [DecidableEq U]

def asWord (U : Type) [Fintype U] : Bits U ≃ Index (Fintype.card U) :=
  Equiv.arrowCongr (Fintype.equivFin U) Walsh.boolEquiv

omit [DecidableEq U] in
theorem asWord_add (x y : Bits U) :
    asWord U (x+y) = xorIndex (asWord U x) (asWord U y) := by
  have h : ∀ x y : Walsh.Bit, Walsh.boolEquiv (x+y) =
    (Walsh.boolEquiv x ^^ Walsh.boolEquiv y) := by decide
  funext i
  exact h _ _

omit [CommRing R] [Algebra R A] in
theorem translate (x : Bits U → A) (d : Bits U) (v : Index (Fintype.card U)) :
    (∑ z, hadamardEntry v (asWord U z) * x (z+d)) =
     hadamardEntry v (asWord U d) * ∑ z, hadamardEntry v (asWord U z) * x z := by
  have hp : Function.Involutive (fun z => z + d) := fun z => twice_right z d
  rw [←Equiv.sum_comp hp.toPerm,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  change hadamardEntry _ (asWord U (z+d)) * x (z+d+d) = _
  rw [twice_right,asWord_add]
  have h (i : Fin (Fintype.card U)) (b c : Bool) :
      bitSign A (v i && (b ^^ c)) = bitSign A (v i && b) * bitSign A (v i && c) := by
    cases v i <;> cases b <;> cases c <;> simp [bitSign]
  change (∏ i, bitSign A (v i && (asWord U z i ^^ asWord U d i))) * x z =
    (∏ i, bitSign A (v i && asWord U d i)) * ((∏ i, bitSign A (v i && asWord U z i)) * x z)
  simp only [h,prod_mul_distrib]
  ring

def freq (A : Type*) [CommRing A] (mask : Fin L → C → Prop) (d : C → Bits U)
    (v : Index (Fintype.card U)) (i : Fin L) :=
  ∑ a, flag A (mask i a) * hadamardEntry (R := A) v (asWord U (d a))

def unpack (x : Bank A U T I) : Arrays A (Fintype.card U) T I :=
  fun v => x ((asWord U).symm v)

theorem walsh_mix (N : Family (Fin L) I J) (mask : Fin L → C → Prop)
    (d : C → Bits U) (x : Bank A U T I) (v : Index (Fintype.card U)) :
    walsh (unpack (mix N mask d x)) v = parallel N (freq A mask d v) (walsh (unpack x) v) := by
  funext t j
  have he {B : Type} (y : Bank A U T B) (b : B) :
      walsh (unpack y) v t b = ∑ z, hadamardEntry v (asWord U z) * y z t b := by
    rw [walsh,hadamard_matrix_entries,←Equiv.sum_comp (asWord U)]
    simp only [unpack,Equiv.symm_apply_apply]
  simp only [parallel,applyFamily,he,mix,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm,←mul_sum,←mul_sum,freq,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have h := translate (fun z => x z t k) (d a) v
  calc
    _ = flag A (N i k j) * flag A (mask i a) *
        ∑ z, hadamardEntry v (asWord U z) * x (z+d a) t k := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h];ring

omit [DecidableEq U] in
theorem freq_map (mask : Fin L → C → Prop) (d : C → Bits U)
    (v : Index (Fintype.card U)) (i : Fin L) :
    algebraMap R A (freq R mask d v i) = freq A mask d v i := by
  simp [freq,flag,hadamardEntry,map_sum,map_prod,apply_ite (algebraMap R A)]

end CDComplexity.Address
