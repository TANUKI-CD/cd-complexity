module

public import OctonionRank.Core

@[expose] public section

namespace OctonionRank

open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S] {m n k r : ℕ}
variable {T : Tensor m n k R}

def mapTensor (f : R →+* S) (T : Tensor m n k R) : Tensor m n k S :=
  fun i j o => f (T i j o)

def Decomposition.map (d : Decomposition T r) (f : R →+* S) :
    Decomposition (mapTensor f T) r where
  a t i := f (d.a t i)
  b t j := f (d.b t j)
  c t o := f (d.c t o)
  coefficients i j o := by
    simp only [mapTensor, d.coefficients, map_sum, map_mul]

/-- Inventory unit 1: specialization, including scalar extension, never raises rank. -/
theorem tensorRank_map_le (T : Tensor m n k R) (f : R →+* S) :
    tensorRank (mapTensor f T) ≤ tensorRank T := by
  obtain ⟨d⟩ := rank_hasDecomposition T
  exact tensorRank_le (d.map f)

end OctonionRank
