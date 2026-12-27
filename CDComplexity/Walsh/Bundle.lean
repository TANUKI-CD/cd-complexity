import CDComplexity.Walsh.Rectangles
import CDComplexity.Walsh.Wiring

/-!
# Factoring the action of a rectangle

The middle map on a charged rectangle is shared by all label pairs.
On a free rectangle the outer maps are instead shared by all queries.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset
open scoped Kronecker

variable {R X Y V C F D : Type} [CommRing R] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype C] [Fintype F] [Fintype D] {m : ℕ}

def bundle (L T : Finset V) (M : V → V → Fin m → Matrix X X R) :=
  ∑ j, ∑ w ∈ T, ∑ v ∈ L, put R X w * M v w j * get R X v

def gates (s : Finset V) (A : V → Matrix Y X R) :=
  ∑ v ∈ s, put R Y v * A v * get R X v

theorem gates_get (s : Finset V) (A : V → Matrix Y X R) {v : V} (hv : v ∈ s) :
    get R Y v * gates s A = A v * get R X v := by
  rw [gates,Matrix.mul_sum,sum_eq_single_of_mem v hv]
  · rw [←Matrix.mul_assoc,←Matrix.mul_assoc,get_put,ite_eq_left rfl,Matrix.one_mul]
  · intro w _ hw
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,get_put,ite_eq_right (Ne.symm hw),Matrix.zero_mul,
      Matrix.zero_mul]

theorem gates_put (s : Finset V) (A : V → Matrix Y X R) {v : V} (hv : v ∈ s) :
    gates s A * put R X v = put R Y v * A v := by
  rw [gates,Matrix.sum_mul,sum_eq_single_of_mem v hv]
  · rw [Matrix.mul_assoc,get_put,ite_eq_left rfl,Matrix.mul_one]
  · intro w _ hw
    rw [Matrix.mul_assoc,get_put,ite_eq_right hw,Matrix.mul_zero]

theorem bundle_free (L T : Finset V) (M : V → V → Fin m → Matrix X X R)
    (A : V → Matrix X Y R) (K : V → V → Fin m → Matrix Y Y R) (B : V → Matrix Y X R)
    (h : ∀ v ∈ L, ∀ w ∈ T, ∀ j, M v w j = A w * K v w j * B v) :
    bundle L T M = gates T A * bundle L T K * gates L B := by
  simp only [bundle,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun w hw => sum_congr rfl fun v hv => ?_
  rw [←Matrix.mul_assoc (gates T A),←Matrix.mul_assoc (gates T A),gates_put _ _ hw,
    Matrix.mul_assoc _ (get R Y v),gates_get _ _ hv,h v hv w hw j]
  simp only [Matrix.mul_assoc]

omit [DecidableEq Y] [Fintype V] in
theorem bundle_charged (L T : Finset V) (M : V → V → Fin m → Matrix X X R)
    (A : V → Fin m → Matrix X Y R) (K : Fin m → Matrix Y Y R)
    (B : V → Fin m → Matrix Y X R)
    (h : ∀ v w j, M v w j = A w j * K j * B v j) :
    bundle L T M = ∑ j, (∑ w ∈ T, put R X w * A w j) * K j * (∑ v ∈ L, B v j * get R X v) := by
  simp only [bundle,Matrix.sum_mul,Matrix.mul_sum,h,Matrix.mul_assoc]
  exact sum_congr rfl fun _ _ => sum_comm

namespace Rectangles

def operate (ρ : Rectangles R V C) (M : V → V → Fin m → Matrix X X R) :=
  ∑ c, ρ.cost c • bundle (ρ.left c) (ρ.right c) M

theorem weighted {Z : Type} [AddCommMonoid Z] [Module R Z]
    (ρ : Rectangles R V C) (P : V → V → Z) :
    ∑ c, ρ.cost c • (∑ w ∈ ρ.right c, ∑ v ∈ ρ.left c, P v w) =
      ∑ w, ∑ v, ρ.entry v w • P v w := by
  have hb (c : C) :
      ρ.cost c • (∑ w ∈ ρ.right c, ∑ v ∈ ρ.left c, P v w) =
      ∑ w, ∑ v, (if v ∈ ρ.left c ∧ w ∈ ρ.right c then ρ.cost c else 0) • P v w := by
    simp only [smul_sum]
    trans ∑ w, if w ∈ ρ.right c then ∑ v ∈ ρ.left c, ρ.cost c • P v w else 0
    · rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ ρ.right c <;> simp [hw,ite_smul]
  simp only [hb,entry,Finset.sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem operate_eq (ρ : Rectangles R V C) (M : V → V → Fin m → Matrix X X R) :
    ρ.operate M =
      ∑ j, ∑ w, ∑ v, ρ.entry v w • (put R X w * M v w j * get R X v) := by
  simp only [operate,bundle,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by
    simpa only [smul_sum] using ρ.weighted (fun v w => put R X w * M v w j * get R X v)

end Rectangles

theorem Routing.operate (ρ : Routing R V D C F) (M : V → V → Fin m → Matrix X X R)
    (Q : Fin m → Matrix X X R) (h : ∀ v j, M v v j = Q j) :
    ρ.charged.operate M + ρ.free.operate M = (1 : Matrix V V R) ⊗ₖ (∑ j, Q j) := by
  rw [Rectangles.operate_eq,Rectangles.operate_eq,kron_sum]
  simp only [←sum_add_distrib,←add_smul,ρ.identity,ite_smul,one_smul,zero_smul]
  refine sum_congr rfl fun j _ => ?_
  simpa [h] using (assemble (V := V) (Q j))

end CDComplexity.Walsh
