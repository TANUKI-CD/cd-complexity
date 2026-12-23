module

public import OctonionRank.RankTwenty.PairedFlag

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

open Hilbert.System
variable {τ : Type*} {r : ρ → ℤ} {d : ρ → Γ} {a b : X → ρ → E} {s : Set ρ} {j : ρ}

variable {p : X → E →ₗ[F] V} {U : X → Submodule F E} {P : X → Submodule F V}

def ray (F : Type*) [Field F] [Module F E] (u : X → E) :=
  fun x => Submodule.span F {u x}

theorem hasLine (hu : ∀ x, u x ≠ 0) (hr : ∀ x, RegV B x g u) :
    HasLines B (ray F u) (fun _ : Unit => g) := by
  refine ⟨fun _ => 0,fun y _ => u y,⟨fun y => linearIndependent_unique_iff.mpr (hu y),?_⟩,?_⟩
  · intro x
    refine ⟨fun y _ => u y,fun _ => hr x,?_⟩
    exact Eventually.of_forall fun y i => by rw [sub_self]; exact Submodule.zero_mem _
  funext x
  simp [totalSpace,ray,Set.range_const]

theorem Triangular.linear {a b : ρ → E} (h : Triangular F r a b) (p : E →ₗ[F] V) :
    Triangular F r (p ∘ a) (p ∘ b) := by
  intro i
  have hh := Submodule.mem_map_of_mem (f := p) (h i)
  rw [part,Submodule.map_span,Set.image_image,map_sub] at hh
  exact hh

theorem HasLines.image [Finite ρ] (h : HasLines B U d)
    (hp : RegularMap B U g p) (hi : ∀ y, Set.InjOn (p y) (U y : Set E))
    (he : ∀ y, images U p y = P y) : HasLines B P (fun j => d j + g) := by
  obtain ⟨r,a,ha,rfl⟩ := h
  refine ⟨r,fun y => p y ∘ a y,⟨fun y => (ha.independent y).map_injOn (p y) (hi y),?_⟩,?_⟩
  · intro x
    obtain ⟨b,hb,ht⟩ := ha.adapt x
    refine ⟨fun y => p y ∘ b y,fun j => hp ⟨hb j,?_⟩,ht.mono fun y h => h.linear _⟩
    filter_upwards [ht] with y hy
    rw [totalSpace,← hy.full]
    exact Submodule.subset_span (Set.mem_range_self _)
  funext y
  rw [← he,images,totalSpace,totalSpace,Submodule.map_span,Set.range_comp]

theorem constant_pair (B : Cone F Γ X σ) (U : X → Submodule F E) (P : X → Submodule F V)
    [FiniteDimensional F E] (p : E →ₗ[F] V →ₗ[F] F) :
    PairRegular B (fun _ => p) U P 0 := by
  intro x g h u v hu hv
  rw [sub_zero]
  exact RegV.scalar.mp (hu.1.bilinear hv.1 p)

end
end OctonionRank.RankTwenty.Hilbert
