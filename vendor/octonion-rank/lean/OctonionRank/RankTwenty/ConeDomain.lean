module

public import OctonionRank.RankTwenty.ConeWide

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

variable {g : Degrees ι} {u : X → E} {x : X} {S : Set X}

variable {h : Degrees ι} {q p : X → F} {y : X}

variable {n : ℤ} {D : Degrees (More ι)} {H : X × E → F} {f : Cone.Above U → F}

namespace Cone

theorem spread_nonzero [FiniteDimensional F E] (hu : Family B U r)
    (hf : f ∈ (B.over a U).forms D) {t : Above U} (ht : f t ≠ 0) :
    ∀ᶠ x in B.near (base t), ∃ y, base y = x ∧ f y ≠ 0 := by
  obtain ⟨H,hH,rfl⟩ := widen hf
  obtain ⟨u,hv,he⟩ := hu.gen (base t) _ (vec_mem t)
  have hn : u (base t) ≠ 0 := he ▸ vec_ne t
  have hh : H (base t,u (base t)) ≠ 0 := by rw [he]; exact ht
  filter_upwards [hv.1.nonzero hn,hv.2,(section_reg hH hv.1).nonzero hh] with x hx hx' hy
  exact ⟨⟨(x,⟨_,hx⟩),hx'⟩,rfl,hy⟩

theorem powers_meet_ne [Infinite F] [FiniteDimensional F E] {f k : E → F} {m : ℤ}
    {b c : E} (hf : f ∈ powers F E n) (hk : k ∈ powers F E m)
    (hb : f b ≠ 0) (hc : k c ≠ 0) (hn : b ≠ 0) :
    ∃ v, v ≠ 0 ∧ f v ≠ 0 ∧ k v ≠ 0 := by
  obtain ⟨i,hi⟩ := coord_ne (finBasis F E) hn
  obtain ⟨v,hv,hu⟩ := powers_meet (powers_mul (powers_linear ((finBasis F E).coord i)) hf)
    hk (mul_ne_zero hi hb) hc
  have h₁ : (finBasis F E).coord i v * f v ≠ 0 := hv
  exact ⟨v,fun he => left_ne_zero_of_mul h₁ (by rw [he,map_zero]),right_ne_zero_of_mul h₁,hu⟩

theorem fiber_meet [Infinite F] [FiniteDimensional F E] {G : X × E → F} {D' : Degrees (More ι)}
    (hH : H ∈ (B.wide a).forms D) (hG : G ∈ (B.wide a).forms D')
    {v w : E} (hv : v ∈ U x) (hw : w ∈ U x) (hn : v ≠ 0)
    (h : H (x,v) ≠ 0) (k : G (x,w) ≠ 0) :
    ∃ t : Above U, H (location t) ≠ 0 ∧ G (location t) ≠ 0 := by
  have hf := powers_pull (fiber_form hH x) (U x).subtype
  have hg := powers_pull (fiber_form hG x) (U x).subtype
  obtain ⟨l,hl,h₁,h₂⟩ := powers_meet_ne hf hg (b := (⟨v,hv⟩ : U x)) (c := (⟨w,hw⟩ : U x))
    h k (fun ht => hn (congrArg Subtype.val ht))
  exact ⟨⟨(x,⟨l,fun he => hl (Subtype.ext he)⟩),l.property⟩,h₁,h₂⟩

theorem Irred.over [Infinite F] [FiniteDimensional F E] (hi : B.Irred) (a : Basis α F E)
    (hu : Family B U r) (hr : 0 < r) : (B.over a U).Irred := by
  obtain ⟨x⟩ := hi.point
  obtain ⟨b,hb,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot_of_dim hr (hu.dim x))
  have : Nonempty (Above U) := ⟨⟨(x,⟨b,hn⟩),hb⟩⟩
  apply irred_of_form
  intro s t g h f k hf hk hs ht
  obtain ⟨y,⟨p,hp,hp'⟩,⟨q,hq,hq'⟩⟩ :=
    hi.meet (spread_nonzero hu hf hs) (spread_nonzero hu hk ht)
  obtain ⟨H,hH,rfl⟩ := widen hf
  obtain ⟨G,hG,rfl⟩ := widen hk
  rw [← hp] at hq
  exact fiber_meet hH hG (vec_mem p) (hq ▸ vec_mem q) (vec_ne p) hp' (by
    rw [← hq]; exact hq')

end Cone

end
end OctonionRank.RankTwenty.Hilbert
