module

public import OctonionRank.RankTwenty.PowerSpace

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {f k : E → F} {n m : ℤ} {l : Module.Dual F E} {a : E}
  {X ι α : Type*} {B : Cone F Γ X σ} {g : Γ} {p : X → F}

def FormV (B : Cone F Γ X σ) (g : Γ) (a : X → E) : Prop :=
  ∀ l : Module.Dual F E, (fun t => l (a t)) ∈ B.forms g

theorem FormV.basis {a : X → E} [Fintype α] (b : Basis α F E)
    (h : ∀ i, (fun t => b.coord i (a t)) ∈ B.forms g) : FormV B g a := by
  intro l
  have he : (fun t => l (a t)) = ∑ i, l (b i) • (fun t => b.coord i (a t)) := by
    funext t
    rw [Finset.sum_apply]
    calc
      l (a t) = l (∑ i, b.repr (a t) i • b i) := by rw [b.sum_repr]
      _ = _ := by rw [map_sum]; simp [mul_comm,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)

theorem FormV.reg {a : X → E} (h : FormV B g a) (x : X) : RegV B x g a :=
  fun l => local_of_mem (h l)

theorem FormV.eval {a : X → E} (ha : FormV B g a) (hf : f ∈ powers F E n) :
    f ∘ a ∈ B.forms (n • g) := by
  refine powers_induction (P := fun n f => f ∘ a ∈ B.forms (n • g)) hf ?_
    (fun _ => Submodule.zero_mem _) (fun _ _ _ h k => Submodule.add_mem _ h k)
    (fun _ r _ h => Submodule.smul_mem _ r h) ?_
  · rw [zero_smul]; exact B.one
  intro l n f _ h
  rw [add_smul,one_smul]
  exact Cone.mul h (ha l)

theorem FormV.extend (B : Cone F (Degrees ι) X σ) [Finite α] (b : Basis α F E)
    {Y : Type*} (φ : Y → X) (v : Y → E) :
    FormV (B.extend b φ v) (fiberDeg ι) v := by
  classical
  let _ := Fintype.ofFinite α
  exact FormV.basis b (fun j => (B.extend b φ v).variable_mem (.inr j))

def basisCone (b : Basis α F E) : Cone F ℤ E α := ⟨fun _ => 1,fun i => b.coord i⟩

theorem basis_powers [Finite α] (b : Basis α F E) (n : ℤ) :
    (basisCone b).forms n = powers F E n := by
  classical
  let _ := Fintype.ofFinite α
  have h := FormV.basis (B := basisCone b) (a := id) (g := 1) b
    (fun i => (basisCone b).variable_mem i)
  have hp : Cone.Projection (basisCone b) (linearCone F E) id b.coord (AddMonoidHom.id _) :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  refine le_antisymm (fun _ hf => hp.form hf) (fun f hf => ?_)
  simpa only [zsmul_eq_mul,Int.cast_id,mul_one,Function.comp_id] using h.eval hf

instance powers_finite [FiniteDimensional F E] : FiniteDimensional F (powers F E n) := by
  let b := finBasis F E
  rw [← basis_powers b n]
  exact (basisCone b).forms_fg.dim ⟨AddMonoidHom.id _,fun _ => Int.zero_lt_one⟩ n

end
end OctonionRank.RankTwenty.Hilbert
