module

public import OctonionRank.RankTwenty.InduceIndex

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

theorem Cone.eventually_along {p : Y → Prop} :
    (∀ᶠ z in (B.along e).near y, p z) ↔
    ∀ᶠ t in B.near (e y), ∀ z, e z = t → p z := by
  constructor
  · rintro ⟨h,r,hr,hn,hp⟩
    obtain ⟨f,hf,rfl⟩ := along_form e hr
    filter_upwards [near_nonzero hf hn] with t ht z he
    exact hp z (by change f (e z) ≠ 0; rwa [he])
  intro h
  exact ((B.tendsto_along e y).eventually h).mono fun z hz => hz z rfl

theorem RegV.lift_along [FiniteDimensional F E] {w : Y → E} (hw : RegV (B.along e) y g w) :
    ∃ u, RegV B (e y) g u ∧ u ∘ e =ᶠ[(B.along e).near y] w := by
  let a := finBasis F E
  choose f hf he using fun i => (hw (a.coord i)).lift_along
  let u := ∑ i, f i • fun _ : X => a i
  have hu : RegV B (e y) g u := by
    apply RegV.sum
    intro i _
    simpa only [add_zero] using RegV.smul (hf i) (RegV.const (a i))
  refine ⟨_,hu,?_⟩
  filter_upwards [eventually_all.mpr he] with z hz
  change u (e z) = w z
  unfold u
  rw [Finset.sum_apply]
  refine Eq.trans ?_ (a.sum_repr (w z))
  exact Finset.sum_congr rfl fun i _ => congrArg (· • a i) (hz i)

namespace System
variable {U : X → Submodule F E}

theorem induce_fibers [FiniteDimensional F E] (hu : Bundled B U) (e : Y → X) :
    (fibers B U).induce e = fibers (B.along e) (U ∘ e) := by
  apply System.ext
  intro y g w
  constructor
  · rintro ⟨u,hu,he⟩
    exact (fibers (B.along e) (U ∘ e)).germ
      ⟨hu.1.along,(B.tendsto_along e y).eventually hu.2⟩ he
  intro hw
  obtain ⟨v,hv,he⟩ := hw.1.lift_along
  obtain ⟨L,hL,hf⟩ := hu.retraction (e y)
  have hh := hL.eval hv
  rw [zero_add] at hh
  refine ⟨_,⟨hh,hf.mono fun _ h => h.1 _⟩,?_⟩
  filter_upwards [he,hw.2,(B.tendsto_along e y).eventually hf] with z hz h₁ h₂
  change v (e z) = w z at hz
  change L (e z) (v (e z)) = _
  rw [hz,h₂.2 _ h₁]

theorem induce_regular (B : Cone F Γ X σ) (e : Y → X) :
    (regular B).induce e = regular (B.along e) := by
  apply System.ext
  intro y g w
  exact ⟨fun ⟨_,hu,he⟩ => (Reg.along (show Reg B _ _ _ from hu)).congr he,
    fun h => (show Reg (B.along e) y g w from h).lift_along⟩

theorem induce_range (P : System B E) (e : Y → X) (L : X → E →ₗ[F] V) :
    (P.range L).induce e = (P.induce e).range (L ∘ e) := by
  apply System.ext
  intro y g w
  rw [mem_induce,mem_range]
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨u,hu,h⟩ := mem_range.mp hv
    exact ⟨_,induce_mem hu,(h.comp_tendsto (B.tendsto_along e y)).trans he⟩
  rintro ⟨a,⟨u,hu,hh⟩,he⟩
  refine ⟨_,P.range_maps L _ _ u hu,?_⟩
  filter_upwards [hh,he] with z hz hz'
  exact (congrArg (L (e z)) hz).trans hz'

end System

end
end OctonionRank.RankTwenty.Hilbert
