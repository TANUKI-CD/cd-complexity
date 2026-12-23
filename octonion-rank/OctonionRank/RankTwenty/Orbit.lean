module

public import OctonionRank.RankTwenty.IndexOutput

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

variable {y : Γ}
namespace CyclicTest

abbrev L := ℤ × ℤ × ℤ
def e : L := (1,0,0)
def f : L := (0,1,0)
def j : L := (0,0,1)

def include3 (x z d : Γ) : L →+ Γ where
  toFun r := r.1 • x + r.2.1 • z + r.2.2 • d
  map_add' := by intro r s; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_zero' := by simp

@[simp] theorem include_e (x z d : Γ) : include3 x z d e = x := by simp [include3,e]
@[simp] theorem include_f (x z d : Γ) : include3 x z d f = z := by simp [include3,f]
@[simp] theorem include_j (x z d : Γ) : include3 x z d j = d := by simp [include3,j]

theorem triple_gen :
    difIdeal L ≤ Ideal.span {gap e,gap f,gap j} := by
  let I := Ideal.span ({gap e,gap f,gap j} : Set (Twists L))
  have he : gap e ∈ I := Ideal.subset_span (by simp)
  have hf : gap f ∈ I := Ideal.subset_span (by simp)
  have hj : gap j ∈ I := Ideal.subset_span (by simp)
  apply dif_le
  rintro ⟨a,b,c⟩
  rw [show (a,b,c) = a • e + b • f + c • j by simp [e,f,j],gap_add,gap_add]
  exact I.add_mem (I.add_mem (gap_smul he _) (I.mul_mem_left _ (gap_smul hf _)))
    (I.mul_mem_left _ (gap_smul hj _))

def nextX (x d : Γ) := x+d+d+d
def nextD (x z d : Γ) := -x-z-d-d

def orbit : L →+ L := include3 f (nextX e j) (nextD e f j)

theorem orbit_eq (a b c : ℤ) :
    orbit (a,b,c) = (b-c,a-c,3*b-2*c) := by
  ext <;> simp [orbit,include3,nextX,nextD,e,f,j] <;> ring

theorem orbit_onto : Function.Surjective orbit := by
  rintro ⟨a,b,c⟩
  refine ⟨(b+c-3*a,c-2*a,c-3*a),?_⟩
  rw [orbit_eq]
  congr 1
  · ring
  congr 1 <;> ring

theorem include_nextX (x z d : Γ) : include3 x z d (nextX e j) = nextX x d := by simp [nextX]
theorem include_nextD (x z d : Γ) : include3 x z d (nextD e f j) = nextD x z d := by simp [nextD]

theorem include_comp (x z d : Γ) (g : L) :
    include3 x z d (orbit g) = include3 z (nextX x d) (nextD x z d) g := by
  change include3 x z d (g.1 • f + g.2.1 • nextX e j + g.2.2 • nextD e f j) = _
  simp only [map_add,map_zsmul,include_f,include_nextX,include_nextD]
  rfl

end CyclicTest

end
end OctonionRank.RankTwenty.Hilbert
