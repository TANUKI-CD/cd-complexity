import Alman.Sharp.HPrice
import CDComplexity.Walsh.Binary

/-!
# Charging scalar multiplications in Alman's circuits

Alman's HMake permits arbitrary rescalings of available wires.
We retain a representation up to a single rational factor until an
addition or an output actually needs the scaled value. This charges
at most three gates per addition and one per requested output.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint
open Set Sharp

variable {A : Type} [CommRing A] [Algebra ℚ A] {S T U V : Set A} {n t : ℕ} {x : A}

def Held (S : Set A) (x : A) := x = 0 ∨ ∃ y ∈ S, ∃ a : ℚ, x = a • y

theorem held_of_mem (h : x ∈ S) : Held S x :=
  Or.inr ⟨x,h,1,(one_smul ℚ x).symm⟩

theorem Held.mono (h : Held S x) (he : S ⊆ T) : Held T x := by
  rcases h with h|⟨y,hy,a,rfl⟩
  · exact .inl h
  · exact .inr ⟨y,he hy,a,rfl⟩

theorem Held.read (h : Held S x) : Steps ℚ S 1 {x} := by
  rcases h with rfl|⟨y,hy,a,rfl⟩
  · exact Steps.zero.mono (by decide)
  · exact .smul a hy

theorem scaled (h : HWire S x t) (hs : ∀ y ∈ S, Held U y) : Held U x := by
  rcases h with h|⟨y,hy,a,_,rfl⟩
  · exact .inl h
  rcases hs y hy with rfl|⟨z,hz,b,rfl⟩
  · exact .inl (smul_zero _)
  · exact .inr ⟨z,hz,a*b,smul_smul ..⟩

theorem compile (h : HMake S T n t) (hu : ∀ x ∈ S, Held U x) :
    ∃ V, Steps ℚ U (3*n) V ∧ ∀ x ∈ T, Held V x := by
  induction h generalizing U with
  | free avail =>
    exact ⟨U,.read Subset.rfl,fun x hx => scaled (avail x hx) hu⟩
  | add a b =>
    exact ⟨_,(scaled a hu).read.plus (scaled b hu).read,fun _ h => held_of_mem h⟩
  | both a b ih ig =>
    obtain ⟨V,hv,hV⟩ := ih hu
    obtain ⟨W,hw,hW⟩ := ig hu
    rw [mul_add]
    exact ⟨_,hv.join hw,fun x h => Or.elim h (fun g => (hV x g).mono subset_union_left)
      (fun g => (hW x g).mono subset_union_right)⟩
  | trans a b ih ig =>
    obtain ⟨V,hv,hV⟩ := ih hu
    obtain ⟨W,hw,hW⟩ := ig hV
    rw [mul_add]
    exact ⟨W,hv.thenDo hw,hW⟩
  | mono _ h ih =>
    obtain ⟨V,hv,hV⟩ := ih hu
    exact ⟨V,hv.mono (Nat.mul_le_mul_left _ h),hV⟩
  | grow _ _ ih => exact ih hu

theorem run {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix Y X ℚ}
    (h : HCircuit M n t) : Walsh.Run M (3*n + Fintype.card Y) := by
  intro A _ _ v
  obtain ⟨V,hv,he⟩ := compile (h A v) (fun _ hx => held_of_mem hx)
  rw [← Nat.mul_one (Fintype.card Y)]
  exact hv.thenDo (Steps.tabulate _ fun i => (he _ (mem_range_self i)).read)

end CDComplexity.Endpoint
