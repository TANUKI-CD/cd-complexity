module

public import OctonionRank.RankTwenty.SectionTrim

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter Numerical
variable {S D : Set X} {P Q : System B E} {T : System B V} {r : Γ}
  {φ : X → E →ₗ[F] V}

open Hilbert.System
namespace System

structure LocalFrame (P : System B E) (x : X) (ρ : Type) [Fintype ρ] where
  deg : ρ → Γ
  col : ρ → X → E
  read : ρ → X → Module.Dual F E
  section_mem : ∀ i, col i ∈ P x (deg i)
  coeff : ∀ i ⦃g u⦄, u ∈ P x g → Reg B x (g-deg i) (act (read i) u)
  total : ∀ᶠ y in B.near x, ∀ v : E, ∑ i, read i y v • col i y = v

def LocallyFree (P : System B E) := ∀ x, ∃ (ρ : Type) (_ : Fintype ρ), Nonempty (LocalFrame P x ρ)

theorem regular_free (B : Cone F Γ X σ) : (regular B).LocallyFree := by
  intro x
  refine ⟨Unit,inferInstance,⟨⟨fun _ => 0,fun _ => 1,fun _ _ => LinearMap.id,
    fun _ => reg_one,?_,?_⟩⟩⟩
  · intro i g u hu
    rw [sub_zero]
    exact hu
  exact Eventually.of_forall fun y v => by simp

theorem LocallyFree.shift (hp : P.LocallyFree) (r : Γ) : (P.shift r).LocallyFree := by
  intro x
  obtain ⟨ρ,_,⟨e⟩⟩ := hp x
  refine ⟨ρ,inferInstance,⟨⟨fun i => e.deg i + r,e.col,e.read,
    fun i => mem_shift.mpr (e.section_mem i),?_,e.total⟩⟩⟩
  intro i g u hu
  rw [show g-(e.deg i + r) = g-r-e.deg i by abel]
  exact e.coeff i hu

namespace LocalFrame

variable {ρ : Type} [Fintype ρ] (e : LocalFrame P x ρ)

theorem read_mem (i : ρ) (hu : u ∈ P.trim S x g) :
    act (e.read i) u ∈ (regular B).trim S x (g-e.deg i) := by
  obtain ⟨⟨v,hv,he⟩,ho⟩ := mem_trim.mp hu
  refine mem_trim.mpr ⟨⟨_,e.coeff i hv,he.mono fun y hy hi => ?_⟩,
    ho.mono fun y hy hi => ?_⟩
  · rw [act_apply,act_apply,hy hi]
  rw [act_apply,hy hi,map_zero]

theorem write_mem (i : ρ) (hf : f ∈ (regular B).trim S x (g-e.deg i)) :
    f • e.col i ∈ P.trim S x g := by
  obtain ⟨hh,ho⟩ := mem_trim.mp hf
  have ht := hh.smul (OnSet.of_mem (e.section_mem i))
  rw [add_sub_cancel] at ht
  exact mem_trim.mpr ⟨ht,ho.mono fun y hy hi => by
    change f y • e.col i y = 0
    rw [hy hi,zero_smul]⟩

theorem write_sum {w : ρ → X → F}
    (hw : ∀ i, w i ∈ (regular B).trim S x (g-e.deg i)) :
    (fun y => ∑ i, w i y • e.col i y) ∈ P.trim S x g := by
  have he : (fun y => ∑ i, w i y • e.col i y) = ∑ i, w i • e.col i := by
    funext y; rw [Finset.sum_apply]; rfl
  rw [he]
  exact Submodule.sum_mem _ fun i _ => e.write_mem _ (hw i)

end LocalFrame
end System

end
end OctonionRank.RankTwenty.Hilbert
