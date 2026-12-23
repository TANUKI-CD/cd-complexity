module

public import OctonionRank.RankTwenty.SectionCoordinate

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Hilbert.System Filter
variable {X Y Δ τ : Type*} [AddCommGroup Δ]
  {B : Cone F Γ X σ} {C : Cone F Δ Y τ} {φ : Y → X} {j : σ → τ} {k : Γ →+ Δ}
  {U W : X → Submodule F E} {x : X} {d : Γ} {p : X → E →ₗ[F] V}
  {f : X → Module.Dual F E}
  [FiniteDimensional F E]

theorem Bundled.retraction (h : Bundled B U) (x : X) :
    ∃ L : X → E →ₗ[F] E, RegV B x 0 L ∧
      ∀ᶠ y in B.near x, (∀ v, L y v ∈ U y) ∧ ∀ v ∈ U y, L y v = v := by
  obtain ⟨r,hu⟩ := h
  obtain ⟨a,ha,l,hl,he⟩ := hu.coordinates x
  let L := fun y => (Fintype.linearCombination F (a y)).comp (l y)
  refine ⟨L,RegV.operator ?_,?_⟩
  · intro v
    simp only [L,comp_apply,Fintype.linearCombination_apply]
    exact ha.lincomb (b := fun y => l y v) (hl (RegV.const v))
  filter_upwards [he] with y hy
  rw [← hy.2]
  simp only [L,comp_apply,Fintype.linearCombination_apply]
  exact ⟨fun v => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self _)),fun _ h => hy.1.reconstruct h⟩

theorem AtMap.extend (hp : AtMap B x U d p) (hu : Bundled B U) :
    ∃ q : X → E →ₗ[F] V, RegV B x d q ∧ ∀ᶠ y in B.near x, ∀ v ∈ U y, q y v = p y v := by
  obtain ⟨L,hL,he⟩ := hu.retraction x
  refine ⟨fun y => (p y).comp (L y),RegV.operator ?_,?_⟩
  · intro v
    have hv : (fun y => L y v) ∈ fibers B U x 0 :=
      ⟨hL.linear (applyₗ v),he.mono fun _ h => h.1 _⟩
    have hw := hp hv
    rw [zero_add] at hw
    exact hw
  exact he.mono fun y hy v hv => by rw [comp_apply,hy.2 v hv]

namespace Cone.Projection
variable (e : Projection B C φ j k)
include e

omit [FiniteDimensional F E] in
theorem bundled (hu : Bundled B U) : Bundled C (U ∘ φ) :=
  ⟨_,e.family hu.choose_spec⟩

theorem regular_map (hp : RegularMap B U d p) (hu : Bundled B U) :
    RegularMap C (U ∘ φ) (k d) (p ∘ φ) := by
  intro y g u h
  obtain ⟨q,hq,he⟩ := (hp.atPoint (φ y)).extend hu
  rw [add_comm]
  apply ((e.vector hq).eval h.1).congr
  filter_upwards [(e.tendsto y).eventually he,h.2] with z hz hv
  exact hz _ hv

theorem cut_line (hf : CutLine B U W d f) (hu : Bundled B U) :
    CutLine C (U ∘ φ) (W ∘ φ) (k d) (f ∘ φ) := by
  exact ⟨e.regular_map hf.reg hu,fun _ => hf.onto _,funext fun y => congrFun hf.ker (φ y)⟩

end Cone.Projection

end
end OctonionRank.RankTwenty.Hilbert
