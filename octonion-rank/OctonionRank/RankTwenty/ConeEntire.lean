module

public import OctonionRank.RankTwenty.ConeBlock

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {X Y ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {φ : Y → X} {v : Y → E} {o : Y}
  {U : X → Submodule F E} {r : ℕ}

namespace Cone

abbrev Punctured (E : Type*) [Zero E] := {x : E // x ≠ 0}

def entire (B : Cone F (Degrees ι) X σ) (a : Basis α F E) :
    Cone F (Degrees (More ι)) (X × Punctured E) (σ ⊕ α) :=
  B.extend a Prod.fst (fun y => (y.2 : E))

theorem old_ne_new (g : Degrees ι) : baseDeg ι g ≠ fiberDeg ι := by
  intro h
  have ht := congrFun h (.inr ())
  exact zero_ne_one (α := ℤ) ht

theorem old_injective (ι : Type*) : Function.Injective (baseDeg ι) :=
  fun _ _ h => funext fun i => congrFun h (.inl i)

variable [DecidableEq ι]

theorem extend_complete [Finite α] (hb : B.Complete) (a : Basis α F E)
    (hv : ∀ y, v y ≠ 0) (hs : ∀ x u, u ≠ (0:E) → ∃ y, φ y = x ∧ v y = u) :
    (B.extend a φ v).Complete := by
  refine ⟨extend_standard hb a φ v,extend_visible hb a φ hv,?_⟩
  intro t hvis ht
  have ht' : ∀ i, ∃ j, B.deg j = axis i ∧ (t ∘ Sum.inl) j ≠ 0 := by
    intro i
    obtain ⟨j,hj,he⟩ := hvis (.inl i)
    rw [← base_axis] at hj
    cases j with
    | inl j => exact ⟨j,old_injective ι hj,he⟩
    | inr j => exact absurd hj.symm (old_ne_new _)
  obtain ⟨x,hx⟩ := hb.closed (t ∘ Sum.inl) ht'
    ((B.extend_base a φ v).lift_zero t ht)
  · obtain ⟨u,hu⟩ := a.equivFun.surjective (t ∘ Sum.inr)
    have hu' (j : α) : a.coord j u = t (.inr j) := by
      rw [Basis.equivFun_apply] at hu
      exact congrFun hu j
    have hn : u ≠ 0 := by
      intro hz
      obtain ⟨j,hj,hne⟩ := hvis (.inr ())
      rw [← fiber_axis] at hj
      cases j with
      | inl j => exact old_ne_new (B.deg j) hj
      | inr j => exact hne (by rw [← hu',hz,map_zero])
    obtain ⟨y,hy,hy'⟩ := hs x u hn
    refine ⟨y,?_⟩
    funext i
    cases i with
    | inl i =>
      change B.coord i (φ y) = _
      rw [hy]
      exact congrFun hx i
    | inr i =>
      change a.coord i (v y) = _
      rw [hy',hu']

theorem entire_complete [Finite α] (hb : B.Complete) (a : Basis α F E) :
    (B.entire a).Complete := by
  exact extend_complete hb a (fun y : X × Punctured E => y.2.property)
    (fun x u hu => ⟨(x,⟨u,hu⟩),rfl,rfl⟩)

end Cone

end
end OctonionRank.RankTwenty.Hilbert
