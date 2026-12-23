module

public import specs.Arithmetic.BilinearTensors

/-! The Zorn product and multiplication tensor of the split octonions. -/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Octonions

universe u

/-- Zorn multiplication in coordinates `(a,u₀,u₁,u₂,v₀,v₁,v₂,b)`. -/
def splitMultiply {R : Type u} [CommRing R] (x y : Fin 8 → R) : Fin 8 → R := fun k =>
  match k.val with
  | 0 => x 0 * y 0 + x 1 * y 4 + x 2 * y 5 + x 3 * y 6
  | 1 => x 0 * y 1 + y 7 * x 1 - (x 5 * y 6 - x 6 * y 5)
  | 2 => x 0 * y 2 + y 7 * x 2 - (x 6 * y 4 - x 4 * y 6)
  | 3 => x 0 * y 3 + y 7 * x 3 - (x 4 * y 5 - x 5 * y 4)
  | 4 => y 0 * x 4 + x 7 * y 4 + (x 2 * y 3 - x 3 * y 2)
  | 5 => y 0 * x 5 + x 7 * y 5 + (x 3 * y 1 - x 1 * y 3)
  | 6 => y 0 * x 6 + x 7 * y 6 + (x 1 * y 2 - x 2 * y 1)
  | _ => x 4 * y 1 + x 5 * y 2 + x 6 * y 3 + x 7 * y 7

/-- The structure-constant tensor of Zorn multiplication. -/
noncomputable def splitMultiplicationTensor (R : Type u) [CommRing R] :
    Arithmetic.BilinearTensor R (Fin 8 → R) (Fin 8 → R) (Fin 8 → R) :=
  Arithmetic.coordinateBilinearTensor splitMultiply

end MachineProofs.Octonions
