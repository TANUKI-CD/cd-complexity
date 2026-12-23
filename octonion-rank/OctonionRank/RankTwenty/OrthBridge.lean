module

public import OctonionRank.RankTwenty.OrthSplit

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
variable {X ι : Type*} {B : Cone F (Degrees ι) X σ}
    {U R P : X → Submodule F E} {Q S Y : X → Submodule F V}
    {K : X → E →ₗ[F] V →ₗ[F] F}
    {f : X → Module.Dual F E} {m : X → Module.Dual F V}
    {d k : Degrees ι} {l : List (Degrees ι)} {r n : ℕ}

def Bundled (B : Cone F Γ X σ) (U : X → Submodule F E) := ∃ n, Family B U n
theorem Family.bundled (hu : Family B U n) : Bundled B U := ⟨_,hu⟩
theorem Bundled.gen (hu : Bundled B U) : ∀ t, GeneratedAt B U t := hu.choose_spec.gen
theorem CutLine.bundled [FiniteDimensional F E] (h : CutLine B U P d f)
    (hu : Bundled B U) : Bundled B P := (h.family hu.choose_spec).bundled

/-- Each step releases one variable on the left and kills one on the right.
The list runs from the large left space down to its radical. -/
inductive Bridge (B : Cone F (Degrees ι) X σ) (K : X → E →ₗ[F] V →ₗ[F] F)
    (k : Degrees ι) (R : X → Submodule F E) (Q : X → Submodule F V) :
    (X → Submodule F E) → (X → Submodule F V) → List (Degrees ι) → Prop
  | done (hr : Bundled B R) (hq : Bundled B Q)
      (hz : ∀ t, VanishOn (R t) (Q t) (K t)) : Bridge B K k R Q R Q []
  | step {U P : X → Submodule F E} {S Y : X → Submodule F V}
      {f : X → Module.Dual F E} {m : X → Module.Dual F V} {d : Degrees ι} {l : List (Degrees ι)}
      (hu : Bundled B U) (hy : Bundled B Y) (hf : CutLine B U P d f)
      (hm : CutLine B Y S (-d-k) m) (he : FactorsThrough K U Y f m)
      (tail : Bridge B K k R Q P Y l) : Bridge B K k R Q U S (d::l)

namespace Bridge
variable [FiniteDimensional F E] [FiniteDimensional F V]

omit [FiniteDimensional F E] in
theorem ends (h : Bridge B K k R Q U S l) :
    Bundled B U ∧ Bundled B S ∧ ∀ t, VanishOn (U t) (S t) (K t) := by
  cases h with
  | done hr hq hz => exact ⟨hr,hq,hz⟩
  | @step _ _ _ _ f m d _ hu hy hf hm he _ =>
    refine ⟨hu,hm.bundled hy,fun t a ha b hb => ?_⟩
    rw [he t a ha b (hm.le t hb)]
    rw [← hm.ker] at hb
    rw [LinearMap.mem_ker.mp hb.2,mul_zero]

theorem of_exact (h : ExactCuts B U R l) (hu : Bundled B U) (hq : Bundled B Q)
    (hk : PairRegular B K U Q k)
    (hr : ∀ t, perpendicular (K t).flip (Q t) (U t) = R t) :
    Bridge B K k R Q U (orth K U Q) l := by
  induction l generalizing U with
  | nil =>
    obtain rfl := ExactCuts.nil_iff.mp h
    have hz (t : X) : VanishOn (U t) (Q t) (K t) :=
      fun a ha b hb => (mem_perpendicular.mp ((hr t).ge ha)).2 b hb
    have he : orth K U Q = Q := by
      funext t
      exact le_antisymm inf_le_left (fun b hb => mem_perpendicular.mpr
        ⟨hb,fun a ha => hz _ _ ha _ hb⟩)
    rw [he]
    exact .done hu hq hz
  | cons d l ih =>
    obtain ⟨f,hf,ht,hc⟩ := h.head
    have hl : CutLine B U (nulls U f) d f := ⟨hf,ht,rfl⟩
    have hp := hl.bundled hu
    have hr' (t : X) : perpendicular (K t).flip (Q t) (U t) ≤ nulls U f t :=
      (hr t).le.trans (hc.cuts.le t)
    have hb := ih hc hp (hk.subspaces hl.le (fun _ => le_rfl))
      (fun t => (perpendicular_cut (hl.le t) (hr' t)).trans (hr t))
    obtain ⟨m,he,hm⟩ := hl.dual hu.gen hk hr'
    exact .step hu hb.ends.2.1 hl hm he hb

end Bridge

end
end OctonionRank.RankTwenty.Hilbert
