module

public import OctonionRank.RankTwenty.StandardGrading
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


/-- A cone specified by the coordinate functions on its set of points.
The closure condition is stated separately, so that we can use the same
coordinates on an open subset. -/
structure Cone (F Γ X σ : Type*) where
  deg : σ → Γ
  coord : σ → X → F

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace Cone

variable (B : Cone F Γ X σ)

def action (E : Type*) [AddCommGroup E] [Module F E] : Action F Γ (X → E) σ where
  weight := B.deg
  op i := {
    toFun := fun u => (B.coord i) • u
    map_add' := fun _ _ => smul_add _ _ _
    map_smul' := fun _ _ => smul_comm _ _ _ }
  comm _ _ _ := smul_comm _ _ _

omit [AddCommGroup Γ] in
@[simp] theorem weight (i : σ) : (B.action E).weight i = B.deg i := rfl
omit [AddCommGroup Γ] in
@[simp] theorem op (i : σ) (u : X → E) : (B.action E).op i u = B.coord i • u := rfl

def forms : Pieces F Γ (X → F) := Generated (B.action F) {(0,1)}

theorem forms_fg : FinGen (B.action F) B.forms := generated_fg _ (Set.finite_singleton _)

theorem one : (1 : X → F) ∈ B.forms 0 := generated_of (Set.mem_singleton _)

theorem constant (r : F) : (fun _ => r) ∈ B.forms 0 := by
  simpa [Pi.smul_def] using (B.forms 0).smul_mem r B.one

theorem variable_mem (i : σ) : B.coord i ∈ B.forms (B.deg i) := by
  have h := B.forms_fg.stable i 0 _ B.one
  simpa [smul_eq_mul] using h

end Cone

theorem Stable.homogeneous (hm : Stable (B.action E) M)
    (hf : f ∈ B.forms g) (hu : u ∈ M h) : f • u ∈ M (h+g) := by
  refine generated_induction (P := fun g f => f • u ∈ M (h+g)) hf ?_ ?_ ?_ ?_ ?_
  · intro b r hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hr)
    simpa
  · intro b
    simp
  · intro b p q hp hq
    rw [add_smul]
    exact Submodule.add_mem _ hp hq
  · intro b r p hp
    rw [smul_assoc]
    exact Submodule.smul_mem _ r hp
  · intro i b p hp
    rw [Cone.op,smul_eq_mul,mul_smul,← add_assoc]
    exact hm i _ _ hp

theorem Cone.mul (hf : f ∈ B.forms g) (hf' : f' ∈ B.forms h) : f*f' ∈ B.forms (g+h) := by
  rw [mul_comm]
  exact B.forms_fg.stable.homogeneous hf' hf

theorem Cone.pow (hf : f ∈ B.forms g) (k : ℕ) : f^k ∈ B.forms (k • g) := by
  induction k with
  | zero => simpa using B.one
  | succ k ih =>
    rw [pow_succ,succ_nsmul]
    exact Cone.mul ih hf

def LocalAt (B : Cone F Γ X σ) (M : Pieces F Γ (X → E)) (x : X) (g : Γ)
    (u : X → E) : Prop := ∃ h f, f ∈ B.forms h ∧ f x ≠ 0 ∧ f • u ∈ M (g+h)

def LocallyLe (B : Cone F Γ X σ) (M N : Pieces F Γ (X → E)) : Prop :=
  ∀ x g u, u ∈ M g → LocalAt B N x g u

theorem local_of_mem (hu : u ∈ M g) : LocalAt B M x g u :=
  ⟨0,1,B.one,one_ne_zero,by simpa⟩

end
end OctonionRank.RankTwenty.Hilbert
