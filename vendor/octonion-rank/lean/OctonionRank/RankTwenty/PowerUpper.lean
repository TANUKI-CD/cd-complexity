module

public import OctonionRank.RankTwenty.PowerChart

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

theorem ker_compare {H : Type*} [AddCommGroup H] [Module F H]
    [FiniteDimensional F E] [FiniteDimensional F H] (l : E →ₗ[F] V)
    (p : E →ₗ[F] H) (hs : Function.Surjective l) (hk : p.ker ≤ l.ker) :
    finrank F V ≤ finrank F H := by
  have he := l.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hs,finrank_top] at he
  have hh := p.finrank_range_add_finrank_ker
  have := Submodule.finrank_mono hk
  have := p.range.finrank_le
  omega

theorem finrank_points (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (s : ℕ) :
    finrank F (Fin s → V) = s * finrank F V := by
  rw [Module.finrank_pi_fintype]
  simp


def fromWide (B : Cone F (Degrees ι) X σ) (a : Basis α F E) (U : X → Submodule F E)
    (D : Degrees (More ι)) : (B.wide a).forms D →ₗ[F] (B.over a U).forms D where
  toFun H := ⟨H.1 ∘ location, by rw [over_wide]; exact form_along _ H.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fromWide_onto : Function.Surjective (fromWide B a U D) := by
  intro f
  obtain ⟨H,hH,he⟩ := widen f.2
  exact ⟨⟨_,hH⟩,Subtype.ext he⟩

def sampleMap (a : Basis α F E) {L : X → (Fin r → F) →ₗ[F] E}
    (hL : ∀ w, FormV B h (fun t => L t w)) (g : Degrees ι) (n : ℤ)
    {s : ℕ} (e : Fin s → Fin r → F) :
    (B.wide a).forms (enlarge ι (g,n)) →ₗ[F] (Fin s → B.forms (g+n • h)) where
  toFun H i := ⟨fun y => H.1 (y,L y (e i)), by
    have hh := section_form (B := B) (a := a) (D := enlarge ι (g,n)) H.2 (hL (e i))
    rw [replace_grow] at hh
    exact hh⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sample_ker [FiniteDimensional F E] (hi : B.Irred) (hu : Family B U r)
    (a : Basis α F E) {L : X → (Fin r → F) →ₗ[F] E}
    (hL : ∀ w, FormV B h (fun t => L t w)) (hx : ∀ᶠ t in B.near x, (L t).range = U t)
    {s : ℕ} {e : Fin s → Fin r → F}
    (he : ∀ f ∈ powers F (Fin r → F) n, (∀ i, f (e i) = 0) → f = 0) (g : Degrees ι) :
    (sampleMap a hL g n e).ker ≤ (fromWide B a U (enlarge ι (g,n))).ker := by
  intro H hH
  have hz' := LinearMap.mem_ker.mp hH
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  apply vanish_along (x := x) (B := B) (a := a) (D := enlarge ι (g,n)) hi hu
    (fromWide B a U (enlarge ι (g,n)) H).2
  filter_upwards [hx] with y hy t ht
  have hl : vec t ∈ (L y).range := by rw [hy,← ht]; exact vec_mem t
  obtain ⟨w,hw⟩ := hl
  have hf : (fun u => H.1 (y,L y u)) ∈ powers F (Fin r → F) n := by
    have h := powers_pull (fiber_form (B := B) (a := a) H.2 y) (L y)
    exact h
  have hz := he _ hf fun i => congrFun (congrArg Subtype.val (congrFun hz' i)) y
  change H.1 (base t,vec t) = 0
  rw [ht,← hw]
  exact congrFun hz w


variable [FiniteDimensional F E] [Finite ι] [DecidableEq ι] [Finite σ] [Finite α]

theorem dim_forms (hb : B.Complete) (g : Degrees ι) : FiniteDimensional F (B.forms g) :=
  B.forms_fg.dim (Standard.positive hb.standard) g

omit [FiniteDimensional F E] in
theorem dim_wide (hb : B.Complete) (a : Basis α F E) (D : Degrees (More ι)) :
    FiniteDimensional F ((B.wide a).forms D) :=
  (B.wide a).forms_fg.dim (Standard.positive
    (extend_standard hb a (Prod.fst : X × E → X) Prod.snd)) D

/-- A polynomial parametrization of a dense open in the fibers gives
a uniform upper bound with a shift in the base degrees. -/
theorem power_upper (hb : B.Complete) (hi : B.Irred) (hu : Family B U r)
    (a : Basis α F E) : ∃ h : Degrees ι, ∀ (n : ℤ) (g : Degrees ι),
      finrank F ((B.over a U).forms (enlarge ι (g,n))) ≤
        powerSize F r n * finrank F (B.forms (g+n • h)) := by
  obtain ⟨x⟩ := hi.point
  obtain ⟨h,L,hL,hx⟩ := parametrization hu x
  refine ⟨h,fun n g => ?_⟩
  have : FiniteDimensional F ((B.wide a).forms (enlarge ι (g,n))) := dim_wide hb a _
  have : FiniteDimensional F (B.forms (g+n • h)) := dim_forms hb _
  obtain ⟨e,he⟩ := sample_points _ (powers F (Fin r → F) n) (r := powerSize F r n) rfl
  rw [← finrank_points]
  exact ker_compare _ _ fromWide_onto (sample_ker hi hu a hL hx he g)

end Cone

end
end OctonionRank.RankTwenty.Hilbert
