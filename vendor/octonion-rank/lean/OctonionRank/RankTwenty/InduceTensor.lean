module

public import OctonionRank.RankTwenty.LayoutLevel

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
variable {Y : Type*} {e : Y → X} {y : Y} {P Q : System B E} {S : Set X}

namespace System
variable {ρ : Type*}

theorem induce_prod (P : System B E) (R : System B V) (e : Y → X) :
    (P.prod R).induce e = (P.induce e).prod (R.induce e) := by
  apply System.ext
  intro y g w
  rw [mem_induce,mem_prod,mem_induce,mem_induce]
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨⟨_,hu.1,he.mono fun _ h => congrArg Prod.fst h⟩,
      ⟨_,hu.2,he.mono fun _ h => congrArg Prod.snd h⟩⟩
  rintro ⟨⟨u,hu,he⟩,⟨v,hv,hf⟩⟩
  exact ⟨_,prod_mem hu hv,(he.and hf).mono fun _ h => Prod.ext h.1 h.2⟩

theorem induce_shift (P : System B E) (e : Y → X) (g : Γ) :
    (P.shift g).induce e = (P.induce e).shift g := by
  apply System.ext
  exact fun _ _ _ => Iff.rfl

theorem induce_tensor (R : System B (ρ → F)) (P : System B E) (e : Y → X) :
    (R.tensor P).induce e = (R.induce e).tensor (P.induce e) := by
  apply le_antisymm
  · rintro y g w ⟨a,ha,he⟩
    apply ((R.induce e).tensor (P.induce e)).germ _ he
    refine tensor_induction (D := fun a => a ∘ e ∈ (R.induce e).tensor (P.induce e) y g)
      ha ?_ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
      (fun r _ => Submodule.smul_mem _ r)
      (fun _ _ hu hv => System.germ _ hu (hv.comp_tendsto (B.tendsto_along e y)))
    rintro l m rfl _ hl _ hm
    exact pure_mem (induce_mem hl) (induce_mem hm)
  apply tensor_le
  rintro y g h _ ⟨u,hu,he⟩ _ ⟨v,hv,hf⟩
  exact ⟨_,pure_mem hu hv,(he.and hf).mono fun _ h => congrArg₂ pureVec h.1 h.2⟩

theorem induce_diagonal {ρ : Type} [Finite ρ] (B : Cone F Γ X σ) (d : ρ → Γ) (e : Y → X) :
    (diagonal B d).induce e = diagonal (B.along e) d := by
  apply System.ext
  intro y g w
  constructor
  · rintro ⟨u,hu,he⟩
    exact (diagonal _ _).germ (mem_diagonal.mpr fun i => (mem_diagonal.mp hu i).along) he
  intro h
  choose f hf he using fun i => (mem_diagonal.mp h i).lift_along
  exact ⟨fun t i => f i t,mem_diagonal.mpr hf,(eventually_all.mpr he).mono fun _ h => funext h⟩

end System

end
end OctonionRank.RankTwenty.Hilbert
