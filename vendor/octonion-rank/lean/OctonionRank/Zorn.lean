module

public import OctonionRank.Core
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace OctonionRank

variable {R : Type*} [CommRing R]

/-- Coordinates are (a,u₀,u₁,u₂,v₀,v₁,v₂,b), exactly as in octonions.py. -/
def zorn (x y : Vec 8 R) : Vec 8 R := fun o => match o.val with
  | 0 => x 0 * y 0 + x 1 * y 4 + x 2 * y 5 + x 3 * y 6
  | 1 => x 0 * y 1 + y 7 * x 1 - (x 5 * y 6 - x 6 * y 5)
  | 2 => x 0 * y 2 + y 7 * x 2 - (x 6 * y 4 - x 4 * y 6)
  | 3 => x 0 * y 3 + y 7 * x 3 - (x 4 * y 5 - x 5 * y 4)
  | 4 => y 0 * x 4 + x 7 * y 4 + (x 2 * y 3 - x 3 * y 2)
  | 5 => y 0 * x 5 + x 7 * y 5 + (x 3 * y 1 - x 1 * y 3)
  | 6 => y 0 * x 6 + x 7 * y 6 + (x 1 * y 2 - x 2 * y 1)
  | _ => x 4 * y 1 + x 5 * y 2 + x 6 * y 3 + x 7 * y 7

def zornNorm (x : Vec 8 R) : R :=
  x 0 * x 7 - (x 1 * x 4 + x 2 * x 5 + x 3 * x 6)

def zornTensor : Tensor 8 8 8 R :=
  fun i j o => zorn (Pi.single i 1) (Pi.single j 1) o

theorem eval_zornTensor (x y : Vec 8 R) : eval zornTensor x y = zorn x y := by
  funext o
  fin_cases o <;>
    simp [eval, zornTensor, zorn, Fin.sum_univ_succ, Pi.single_apply] <;> ring

def zornOne : Vec 8 R := ![1, 0, 0, 0, 0, 0, 0, 1]

theorem zorn_one_right (x : Vec 8 R) : zorn x zornOne = x := by
  funext i
  fin_cases i <;> simp [zorn, zornOne]

theorem zorn_one_left (x : Vec 8 R) : zorn zornOne x = x := by
  funext i
  fin_cases i <;> simp [zorn, zornOne]

theorem zorn_add_left (x y z : Vec 8 R) : zorn (x + y) z = zorn x z + zorn y z := by
  funext i
  fin_cases i <;> simp [zorn] <;> ring

theorem zorn_add_right (x y z : Vec 8 R) : zorn x (y + z) = zorn x y + zorn x z := by
  funext i
  fin_cases i <;> simp [zorn] <;> ring

theorem zorn_smul_left (s : R) (x y : Vec 8 R) : zorn (s • x) y = s • zorn x y := by
  funext i
  fin_cases i <;> simp [zorn] <;> ring

theorem zorn_smul_right (s : R) (x y : Vec 8 R) : zorn x (s • y) = s • zorn x y := by
  funext i
  fin_cases i <;> simp [zorn] <;> ring

theorem map_zorn {S : Type*} [CommRing S] (f : R →+* S) (x y : Vec 8 R) :
    (fun i => f (zorn x y i)) = zorn (fun i => f (x i)) (fun i => f (y i)) := by
  funext i
  fin_cases i <;> simp [zorn, map_add, map_sub, map_mul]

theorem map_zornTensor {S : Type*} [CommRing S] (f : R →+* S) (i j o : Fin 8) :
    f (zornTensor i j o) = (zornTensor : Tensor 8 8 8 S) i j o := by
  have h := congrFun (map_zorn f (Pi.single i 1) (Pi.single j 1)) o
  have hs (a : Fin 8) : (fun u => f ((Pi.single a 1 : Vec 8 R) u)) =
      (Pi.single a 1 : Vec 8 S) := by
    funext u
    by_cases hu : u = a <;> simp [hu]
  simpa only [hs, zornTensor] using h

end OctonionRank
