module

public import OctonionRank.RankTwenty.InduceFibers

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter
variable {Y : Type*} {e : Y → X} {y : Y} {P Q : System B E} {S : Set X}

structure Region (B : Cone F Γ X σ) (S : Set X) (e : Y → X) : Prop where
  into : ∀ y, e y ∈ S
  inj : Function.Injective e
  around : ∀ y, ∀ᶠ x in B.near (e y), x ∈ S → x ∈ Set.range e

namespace Region
variable (h : Region B S e)

def path (h : Region B S e) (y : Y) : S := ⟨e y,h.into y⟩

include h
theorem onSet {T : Set X} (ht : ∀ x ∈ S, x ∈ T → x ∈ Set.range e) :
    (Subtype.val : S → X) ⁻¹' T ⊆ Set.range h.path := by
  intro x hx
  obtain ⟨y,he⟩ := ht x x.2 hx
  exact ⟨y,Subtype.ext he⟩

omit h in
theorem openPart {ι : Type*} {B : Cone F (Degrees ι) X σ} (h : Region B S e) :
    OpenPart (B.sectionAtSet S) (B.along e) h.path := by
  refine ⟨rfl,fun _ _ he => h.inj (congrArg Subtype.val he),?_⟩
  intro y
  have hh := (B.tendsto_along Subtype.val (h.path y)).eventually (h.around y)
  exact hh.mono fun t ht => by
    obtain ⟨z,hz⟩ := ht t.2
    exact ⟨z,Subtype.ext hz⟩

omit [AddCommGroup E] [Module F E] in
theorem germ {u v : X → E} (he : u ∘ e =ᶠ[(B.along e).near y] v ∘ e) :
    SameOn B (e y) S u v := by
  filter_upwards [h.around y,Cone.eventually_along.mp he] with x hx hh hi
  obtain ⟨z,rfl⟩ := hx hi
  exact hh z rfl

theorem induce_trim (P : System B E) :
    (P.trim S).induce e = P.induce e := by
  apply System.ext
  intro y g w
  rw [System.mem_induce,System.mem_induce]
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨⟨v,hv,hh⟩,_⟩ := System.mem_trim.mp hu
    refine ⟨v,hv,?_⟩
    filter_upwards [(B.tendsto_along e y).eventually hh,he] with z hz hz'
    exact (hz (h.into z)).trans hz'
  rintro ⟨u,hu,he⟩
  refine ⟨_,System.trim_mem hu,?_⟩
  filter_upwards [he] with z hz
  exact (mask_in (F := F) (h.into z) (u (e z))).trans hz

theorem induce_kernel (P : System B E) (L : X → E →ₗ[F] V) :
    ((P.trim S).kernel L).induce e = (P.induce e).kernel (L ∘ e) := by
  apply System.ext
  intro y g w
  rw [System.mem_induce,System.mem_kernel]
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨ha,hb⟩ := System.mem_kernel.mp hu
    refine ⟨by rw [← h.induce_trim P]; exact ⟨_,ha,he⟩,?_⟩
    filter_upwards [he,(B.tendsto_along e y).eventually hb] with z hz hz'
    exact (congrArg (L (e z)) hz).symm.trans hz'
  rintro ⟨hw,hh⟩
  obtain ⟨u,hu,he⟩ := System.mem_induce.mp hw
  refine ⟨_,System.mem_kernel.mpr ⟨System.trim_mem hu,?_⟩,?_⟩
  · have ha : (System.act L u) ∘ e =ᶠ[(B.along e).near y] (0 : X → V) ∘ e := by
      filter_upwards [he,hh] with z hz hz'
      exact (congrArg (L (e z)) hz).trans hz'
    filter_upwards [h.germ ha] with t ht
    by_cases ht' : t ∈ S
    · rw [System.act_apply,System.act_apply,mask_in ht']
      exact ht ht'
    rw [System.act_apply,System.act_apply,mask_out ht',map_zero,Pi.zero_apply]
  filter_upwards [he] with z hz
  exact (mask_in (F := F) (h.into z) (u (e z))).trans hz

end Region

end
end OctonionRank.RankTwenty.Hilbert
