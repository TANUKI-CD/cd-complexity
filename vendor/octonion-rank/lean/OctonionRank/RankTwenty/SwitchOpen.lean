module

public import OctonionRank.RankTwenty.RegionTransfer

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
namespace Triality
open Cone Board
namespace Tower

open CyclicTest
variable {a b c : Factors F}
variable {t s r : Node F}

theorem full_of_family {A : Three → Vec 8 F} (ha : BasisOn (W t.1) A)
    (hi : LinearIndependent F (linear t ∘ A)) : Full t := by
  have hd := (flag_pair t.1).dim
  have he : finrank F ((W t.1).map (linear t)) = 3 := by
    rw [← ha.span hd,Submodule.map_span,← Set.range_comp]
    exact finrank_span_eq_card hi
  have hv := sub_rank (linear t) (W t.1)
  rw [he,hd] at hv
  have hz : W t.1 ⊓ (linear t).ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  intro l hl m hm h
  exact sub_eq_zero.mp (hz.le ⟨Submodule.sub_mem _ hl hm,LinearMap.mem_ker.mpr
    (by rw [map_sub,h,sub_self])⟩)

theorem full_near {X : Type*} {f : X → Node F} (hf : ∀ o, Good (f o)) (o : X) (ht : Full (f o)) :
    ∀ᶠ y in ((nodes F).along f).near o, Full (f y) := by
  have h := volume_at f
  obtain ⟨A,hA,he⟩ := h.filtered.adapt o
  have hm := linear_at hf
  have hr : RegularColumns ((nodes F).along f) o
      (fun i => triple (baseLine u) (baseLine v) (baseLine w) i + activeD)
      (transported A (linear ∘ f)) := by
    intro i
    exact hm ⟨hA i,he.mono fun y hy => ((h.basis y).move hy).mem i⟩
  have ho := Cone.at_point he
  have ha := (h.basis o).move ho
  have hi : LinearIndependent F (linear (f o) ∘ A o) := by
    apply ha.independent.map_injOn
    rw [ha.span (h.flag o).dim]
    exact ht
  obtain ⟨_,_,hh⟩ := hr.dual hi
  filter_upwards [he,hh] with y hy hy'
  exact full_of_family ((h.basis y).move hy) hy'.independent

abbrev maximal (S : Set (Node F)) := {t : Node F // t ∈ S ∧ Full t}

theorem region_full {S : Set (Node F)} (hs : ∀ t ∈ S, Good t) :
    Region (nodes F) S (Subtype.val : maximal S → Node F) := by
  refine ⟨fun y => y.2.1,Subtype.val_injective,?_⟩
  intro y
  let z : S := ⟨y.1,y.2.1⟩
  have hh := full_near (f := Subtype.val) (fun t : S => hs t t.2) z y.2.2
  have hg := Cone.eventually_along.mp hh
  filter_upwards [hg] with t ht he
  exact ⟨⟨t,he,ht ⟨t,he⟩ rfl⟩,rfl⟩

abbrev sourceMap (F : Type*) [Field F] : Source F → Node F := Subtype.val
abbrev targetMap (a b c : Factors F) : Target a b c → Node F := Subtype.val

theorem source_region (F : Type*) [Field F] : Region (nodes F) (pos F) (sourceMap F) :=
  region_full fun _ h => (mem_pos.mp h).1

theorem target_region (hl : Law a b c) : Region (nodes F) (neg a b c) (targetMap a b c) :=
  region_full fun _ h => ((mem_neg hl).mp h).1

theorem forward_chart (h₂ : (2:F) ≠ 0) (hl : Law a b c) :
    Charted (nodes F) (nodes F) (targetMap a b c) (sourceMap F) (correspondence h₂ hl) rotation :=
  regular_nodes rotates (fun y => (forward_spec h₂ hl y).1)
    (Or.inl ⟨rot_x,funext fun y => (forward_spec h₂ hl y).2⟩)

theorem backward_chart (h₂ : (2:F) ≠ 0) (hl : Law a b c) :
    Charted (nodes F) (nodes F) (sourceMap F) (targetMap a b c)
      (correspondence h₂ hl).symm rotation.symm :=
  regular_nodes rotates.symm (fun y => (backward_spec h₂ hl y).1)
    (Or.inr ⟨rotation.symm_apply_eq.mpr rot_x.symm,funext fun y => (backward_spec h₂ hl y).2⟩)

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
