import CDComplexity.Walsh.Cycle
import CDComplexity.Paths

/-!
# Simultaneous matrix evaluation of a low-degree predictor

A pencil is a matrix whose entries are affine-linear in the binary
query signs. Every summand is absorbed by one additional tensor factor
of size b. All the coordinates of the resulting matrix carry data.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open MachineProofs.LoopAlgebras Matrix
open scoped Kronecker
variable {R : Type*} [CommRing R] {m b : ℕ} {q : R}
  {I J : Type} {f g : Index m → R}

def Affine (f : Index m → R) : Prop :=
  ∃ (a : R) (u : Fin m → R), ∀ k, f k = a + ∑ i, bitSign R (k i) * u i

namespace Affine

theorem const (a : R) : Affine (fun _ : Index m => a) := ⟨a,0,by simp⟩

theorem add (hf : Affine f) (hg : Affine g) : Affine (fun k => f k + g k) := by
  obtain ⟨a,u,hu⟩ := hf
  obtain ⟨b,v,hv⟩ := hg
  exact ⟨a+b,u+v,fun k => by simp [hu,hv,mul_add,Finset.sum_add_distrib];ring⟩

theorem scale (hf : Affine f) (c : R) : Affine (fun k => c*f k) := by
  obtain ⟨a,u,hu⟩ := hf
  refine ⟨c*a,fun i => c * u i,fun k => ?_⟩
  simp only [hu,mul_add,Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_left_comm ..)

theorem right (hf : Affine f) (c : R) : Affine (fun k => f k*c) := by
  simpa only [mul_comm c] using hf.scale c

theorem shift (hf : Affine f) (β : Index m) : Affine (fun k => f (xorIndex k β)) := by
  obtain ⟨a,u,hu⟩ := hf
  exact ⟨a,fun i => bitSign R (β i) * u i,fun k => by simp [hu,xorIndex,bitSign_xor,mul_assoc]⟩

theorem digit (h2 : IsUnit (2:R)) (i : Fin m) :
    Affine (fun k : Index m => if k i then (1:R) else 0) := by
  obtain ⟨u,hu⟩ := h2
  let c : R := ↑u⁻¹
  have he : c*2=1 := by unfold c;rw [←hu,Units.inv_mul]
  refine ⟨c,Pi.single i (-c),fun k => ?_⟩
  dsimp only
  rw [Fintype.sum_eq_single i,Pi.single_eq_same]
  · cases k i
    · simp [bitSign]
    · simpa [bitSign,mul_two] using he.symm
  · intro j hj; simp [hj]

end Affine

def Pencil (M : Index m → Matrix I J R) : Prop := ∀ i j, Affine (fun k => M k i j)

theorem Pencil.coefficients {M : Index m → Matrix I J R} (h : Pencil M) :
    ∃ (A : Matrix I J R) (B : Fin m → Matrix I J R),
      ∀ k, M k = A + ∑ i, bitSign R (k i) • B i := by
  choose a u hu using h
  refine ⟨Matrix.of a,fun i => Matrix.of fun j l => u j l i,fun k => ?_⟩
  ext j l
  simpa [Matrix.sum_apply] using hu j l k

def Powered (b : ℕ) (f : Index m → R) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
    (M : Index m → Matrix I I R), Pencil M ∧ ∀ k, M k ^ b = f k • (1 : Matrix I I R)

theorem Powered.zero (hb : 0 < b) : Powered b (fun _ : Index m => (0:R)) := by
  refine ⟨Unit,inferInstance,inferInstance,inferInstance,fun _ => 0,fun _ _ => .const 0,?_⟩
  intro k
  change (0 : Matrix Unit Unit R)^b = _
  rw [zero_pow hb.ne',zero_smul]

/-- Stability under adjoining one summand lets us build the pencil by induction. -/
def Extend (b : ℕ) (f : Index m → R) : Prop :=
  ∀ g, Powered b g → Powered b (fun k => g k + f k)

theorem Extend.add (hf : Extend b f) (hg : Extend b g) : Extend b (fun k => f k + g k) := by
  intro u hu
  simpa only [add_assoc] using hg _ (hf _ hu)

theorem Extend.sum {X : Type} (s : Finset X) (p : X → Index m → R)
    (h : ∀ i ∈ s, Extend b (p i)) : Extend b (fun k => ∑ i ∈ s, p i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro u hu;simpa using hu
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Extend.prod (hq : Principal q b) (u : Fin b → Index m → R) (hu : ∀ i, Affine (u i)) :
    Extend b (fun k => ∏ i, u i k) := by
  let _ : NeZero b := ⟨hq.pos.ne'⟩
  intro g hg
  obtain ⟨J,_,_,_,M,hm,he⟩ := hg
  let S := fun k => cycle (fun i => u i k)
  refine ⟨J × Fin b,inferInstance,inferInstance,inferInstance,
    fun k => M k ⊗ₖ clock q b + (1 : Matrix J J R) ⊗ₖ S k,?_,
    fun k => extend_power hq (he k) _⟩
  rintro ⟨x,i⟩ ⟨y,j⟩
  have hc : Affine (fun k => S k i j) := by
    by_cases h : i+1=j
    · simpa [S,cycle,h] using hu i
    · simp only [S,cycle,Matrix.of_apply,ite_eq_right h];exact .const 0
  simp only [Matrix.add_apply,kronecker_apply]
  exact ((hm x y).right _).add (hc.scale _)

theorem Extend.powered (h : Extend b f) (hb : 0 < b) : Powered b f := by
  simpa using h _ (Powered.zero hb)

end CDComplexity.Walsh
