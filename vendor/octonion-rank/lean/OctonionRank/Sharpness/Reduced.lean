module

public import OctonionRank.Sharpness.FamilyTable
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
The four representatives have been scaled by 1024 h b^4 in each
triple of vectors. The order-four character sum makes the contribution
zero unless the total weight is zero modulo four. In that case divide
both sides of the integer polynomial identity by four before checking.
-/
namespace OctonionRank.Sharpness

variable {F : Type*} [Field F]

def totalWeight (i j k : Fin 8) := weightA i + weightB j + weightC k

def scalar (h b : F) := 256 * h * b^4

def extra (F : Type*) [Field F] (i j k : Fin 8) : F :=
  ∑ t, monoA F t i * monoB F t j * monoC F t k

def representatives (ι h b : F) (i j k : Fin 8) :=
  ∑ t, repA ι h b t i * repB ι h b t j * repC ι h b t k

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
set_option linter.unusedSimpArgs false in
theorem reduced (ι h b : F) (hi : ι^2 = -1) (he : b^2 = h^2+1) (i j k : Fin 8) :
    (if totalWeight i j k % 4 = 0 then representatives ι h b i j k else 0) =
      scalar h b * (zornTensor i j k - extra F i j k) := by
  have hi3 : ι^3 = -ι := by rw [pow_succ, hi]; ring
  have hb3 : b^3 = b*(h^2+1) := by rw [pow_succ, he, mul_comm]
  have hb4 : b^4 = (h^2+1)^2 := by rw [← he]; ring
  have hb5 : b^5 = b*(h^2+1)^2 := by rw [← he]; ring
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [zornTensor, zorn, Pi.single_apply, totalWeight, weightA, weightB, weightC,
      representatives, repA, repB, repC, extra, monoA, monoB, monoC, scalar, Fin.sum_univ_succ] <;>
    ring_nf <;> (try simp only [hi3, hi, hb5, hb4, hb3, he]) <;> ring

end OctonionRank.Sharpness
