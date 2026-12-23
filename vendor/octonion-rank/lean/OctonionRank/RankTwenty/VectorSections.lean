module

public import OctonionRank.RankTwenty.RegBasis

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter
variable {Y H ρ : Type*} [AddCommGroup H] [Module F H] {φ : Y → X} {w : X → V}

variable {U W : X → Submodule F E} {A : X → Submodule F V} {r : ℕ}

namespace System

def flat (B : Cone F Γ X σ) (E : Type*) [AddCommGroup E] [Module F E] : System B E where
  atGrade x g := {
    carrier := {u | RegV B x g u}
    zero_mem' := RegV.zero
    add_mem' := RegV.add
    smul_mem' := fun r _ hu => RegV.scale hu r }
  scale := by
    intro x g h f u hf hu
    rw [add_comm]
    exact RegV.smul hf hu
  germ := RegV.congr

theorem mem_flat : u ∈ flat B E x g ↔ RegV B x g u := Iff.rfl

theorem flat_coherent [FiniteDimensional F E] (B : Cone F Γ X σ) : (flat B E).Coherent := by
  let e := finBasis F E
  let G := Set.range (fun i => ((0:Γ),fun _ : X => e i))
  have he : span B G = flat B E := by
    refine le_antisymm (span_le.mpr ?_) ?_
    · rintro y _ ⟨i,rfl⟩
      exact RegV.const _
    intro x g u hu
    have hh : u = ∑ i, (fun y => e.coord i (u y)) • (fun _ : X => e i) := by
      funext y
      rw [Finset.sum_apply]
      exact (e.sum_repr _).symm
    rw [hh]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hi : (fun _ : X => e i) ∈ span B G x 0 := span_mem (B := B) (S := G) (g := 0) (u := fun _ => e i) ⟨i,rfl⟩ x
    simpa only [zero_add] using (span B G).scale (mem_flat.mp hu (e.coord i)) hi
  rw [← he]
  exact span_coherent (Set.finite_range _)

def fibers (B : Cone F Γ X σ) (U : X → Submodule F E) : System B E where
  atGrade x g := {
    carrier := {u | RegV B x g u ∧ ∀ᶠ y in B.near x, u y ∈ U y}
    zero_mem' := ⟨RegV.zero,Eventually.of_forall fun _ => Submodule.zero_mem _⟩
    add_mem' := fun hu hv => ⟨hu.1.add hv.1,(hu.2.and hv.2).mono fun _ h =>
      Submodule.add_mem _ h.1 h.2⟩
    smul_mem' := fun r _ hu => ⟨hu.1.scale r,hu.2.mono fun _ h => Submodule.smul_mem _ r h⟩ }
  scale := by
    intro x g h f u hf hu
    rw [add_comm]
    exact ⟨RegV.smul hf hu.1,hu.2.mono fun y h => Submodule.smul_mem _ (f y) h⟩
  germ := fun hu he => ⟨hu.1.congr he,(hu.2.and he).mono fun y h => h.2 ▸ h.1⟩

theorem mem_fibers :
    u ∈ fibers B U x g ↔ RegV B x g u ∧ ∀ᶠ y in B.near x, u y ∈ U y := Iff.rfl

theorem fibers_kernel {L : X → E →ₗ[F] V} (he : ∀ y, (L y).ker = U y) :
    (flat B E).kernel L = fibers B U := by
  ext x g u
  rw [mem_kernel,mem_flat,mem_fibers]
  simp only [EventuallyEq,act,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,← he,LinearMap.mem_ker]

theorem fibers_coherent [Finite σ] [FiniteDimensional F E] (B : Cone F Γ X σ)
    (U : X → Submodule F E) : (fibers B U).Coherent := by
  choose V h using fun y => (U y).exists_isCompl
  let L := fun y => (V y).projection (U y) (h y).symm
  have hl : ∀ y, (L y).ker = U y := fun y => Submodule.ker_projection _
  rw [← fibers_kernel hl]
  exact (flat_coherent _).kernel _

@[simp] theorem fibers_top : fibers B (fun _ => (⊤ : Submodule F E)) = flat B E := by
  ext x g u
  simp [mem_fibers,mem_flat]

@[simp] theorem fibers_bot : fibers B (fun _ => (⊥ : Submodule F E)) = zero B E := by
  ext x g u
  change (RegV B x g u ∧ ∀ᶠ y in B.near x, u y ∈ (⊥ : Submodule F E)) ↔ u =ᶠ[B.near x] 0
  simp only [Submodule.mem_bot]
  exact ⟨fun h => h.2,fun h => ⟨RegV.zero.congr h.symm,h⟩⟩

end System

end
end OctonionRank.RankTwenty.Hilbert
