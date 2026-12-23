module

public import OctonionRank.RankTwenty.TensorOperators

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

variable [Fintype ρ] [DecidableEq ρ]
    {I J : Type} [Fintype I] [Fintype J]

theorem LocalFrame.read_tensor (e : LocalFrame P x I) (i : I) (hw : w ∈ P.tensor Q x g) :
    act (fun y => Tensor.read E (e.read i y)) w ∈ Q x (g-e.deg i) := by
  let ψ := fun y => Tensor.read E (e.read i y)
  apply tensor_induction (D := fun v => act ψ v ∈ Q x (g-e.deg i)) hw
  · rintro a b rfl r hr u hu
    rw [show act ψ (pureSec r u) = act (e.read i) r • u by
      funext y; exact Tensor.read_pure _ _ _]
    rw [show a+b-e.deg i = b+(a-e.deg i) by abel]
    exact Q.scale (e.coeff i hr) hu
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro v u hv hu
    rw [map_add]; exact Submodule.add_mem _ hv hu
  · intro c u hu
    rw [map_smul]; exact Submodule.smul_mem _ c hu
  exact fun _ _ hv he => Q.germ hv (act_local _ he)

def LocalFrame.tensor (e : LocalFrame P x I) (p : LocalFrame Q x J) :
    LocalFrame (P.tensor Q) x (I × J) where
  deg t := e.deg t.1 + p.deg t.2
  col t := pureSec (e.col t.1) (p.col t.2)
  read t y := (p.read t.2 y).comp (Tensor.read E (e.read t.1 y))
  section_mem t := pure_mem (e.section_mem _) (p.section_mem _)
  coeff := by
    intro t g w hw
    rw [← sub_sub]
    exact p.coeff t.2 (e.read_tensor t.1 hw)
  total := by
    filter_upwards [e.total,p.total] with y he hp w
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (Tensor.pure_total (l := fun i => e.read i y) (e := fun i => e.col i y) he w)
    funext k
    rw [Finset.sum_apply]
    let v := Tensor.read E (e.read i y) w
    change ∑ j, p.read j y v • (e.col i y k • p.col j y) = e.col i y k • v
    conv_rhs => rw [← hp v,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem LocallyFree.tensor (hp : P.LocallyFree) (hq : Q.LocallyFree) :
    (P.tensor Q).LocallyFree := by
  intro x
  obtain ⟨I,_,⟨e⟩⟩ := hp x
  obtain ⟨J,_,⟨p⟩⟩ := hq x
  exact ⟨I × J,inferInstance,⟨e.tensor p⟩⟩

end System

end
end OctonionRank.RankTwenty.Hilbert
