module

public import OctonionRank.RankTwenty.SectionTensor

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Numerical
variable {X ρ κ τ : Type*} {B : Cone F Γ X σ}
    {x : X} {g h k : Γ} {P : System B (ρ → F)} {Q : System B E}
    {r : X → ρ → F} {u : X → E} {w : X → ρ → E}

namespace System

variable {G : Set (Γ × (X → ρ → F))} {H : Set (Γ × (X → E))}
  {R : System B (ρ → E)}

theorem span_tensor_left (hr : r ∈ span B G x g)
    (hm : ∀ p ∈ G, pureSec p.2 u ∈ R x (p.1+h)) : pureSec r u ∈ R x (g+h) := by
  apply span_induction (D := fun g r => pureSec r u ∈ R x (g+h)) hr
  · exact fun _ _ hp => hm _ hp
  · intro a
    rw [show pureSec (0 : X → ρ → F) u = 0 by funext y i; exact zero_smul F (u y)]
    exact Submodule.zero_mem _
  · intro a r s hr hs
    rw [show pureSec (r+s) u = pureSec r u + pureSec s u from
      funext fun y => funext fun i => add_smul (r y i) (s y i) (u y)]
    exact Submodule.add_mem _ hr hs
  · intro a b f v hf hv
    rw [pureSec_scale,add_right_comm]
    exact R.scale hf hv
  intro a b f v hf hx hv
  rw [pureSec_scale,add_right_comm] at hv
  exact R.unscale hf hx hv

theorem span_tensor_right (hu : u ∈ span B H x h)
    (hm : ∀ p ∈ H, pureSec r p.2 ∈ R x (g+p.1)) : pureSec r u ∈ R x (g+h) := by
  apply span_induction (D := fun h u => pureSec r u ∈ R x (g+h)) hu
  · exact fun _ _ hp => hm _ hp
  · intro a
    rw [show pureSec r (0 : X → E) = 0 by funext y i; exact smul_zero (r y i)]
    exact Submodule.zero_mem _
  · intro a u v hu hv
    rw [show pureSec r (u+v) = pureSec r u + pureSec r v from
      funext fun y => funext fun i => smul_add (r y i) (u y) (v y)]
    exact Submodule.add_mem _ hu hv
  · intro a b f v hf hv
    rw [pureSec_scale',← add_assoc]
    exact R.scale hf hv
  intro a b f v hf hx hv
  rw [pureSec_scale',← add_assoc] at hv
  exact R.unscale hf hx hv

theorem Coherent.tensor (hp : P.Coherent) (hq : Q.Coherent) : (P.tensor Q).Coherent := by
  obtain ⟨G,hg,rfl⟩ := hp.span
  obtain ⟨H,hh,rfl⟩ := hq.span
  let z := fun p : (Γ × (X → ρ → F)) × (Γ × (X → E)) =>
    (p.1.1+p.2.1,pureSec p.1.2 p.2.2)
  have he : (System.span B G).tensor (System.span B H) = System.span B (z '' (G ×ˢ H)) := by
    refine le_antisymm (tensor_le ?_) (span_le.mpr ?_)
    · intro x g h r hr u hu
      apply span_tensor_left hr
      intro p hp
      apply span_tensor_right hu
      intro q hq
      exact span_mem (S := z '' (G ×ˢ H)) ⟨(p,q),⟨hp,hq⟩,rfl⟩ x
    rintro x _ ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩
    exact pure_mem (span_mem hp x) (span_mem hq x)
  rw [he]
  exact span_coherent ((hg.prod hh).image _)

end System

end
end OctonionRank.RankTwenty.Hilbert
