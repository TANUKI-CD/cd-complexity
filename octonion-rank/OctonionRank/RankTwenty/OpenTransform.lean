module

public import OctonionRank.RankTwenty.OpenChart

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {X Y I J ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ]
  {B : Cone F (Degrees ι) X σ} {C : Cone F (Degrees κ) Y τ}
  {P Q : System B E} {R U : System C V}
  {S : Set X} {H : Set Y} {K : Degrees ι ≃+ Degrees κ}
  {f : I → X} {j : J → Y} {k : J ≃ I}
  {g : Degrees ι} {d : Degrees κ} {u : X → E} {v : Y → V}

def transform {F E V X Y : Type*} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup V] [Module F V] (k : Y ≃ X) (L : Y → E →ₗ[F] V) :
    (X → E) →ₗ[F] (Y → V) :=
  (System.act L).comp (onPart F k)

def Carries (k : Y ≃ X) (K : Degrees ι ≃+ Degrees κ) (L : Y → E →ₗ[F] V)
    (P : System B E) (R : System C V) :=
  ∀ ⦃g u⦄, P.Everywhere g u → R.Everywhere (K g) (transform k L u)

structure Identifies (k : Y ≃ X) (K : Degrees ι ≃+ Degrees κ)
    (P Q : System B E) (R U : System C V) where
  go : Y → E →ₗ[F] V
  back : X → V →ₗ[F] E
  top : Carries k K go P R
  bot : Carries k K go Q U
  top' : Carries k.symm K.symm back R P
  bot' : Carries k.symm K.symm back U Q
  id : ∀ ⦃g u⦄, P.Everywhere g u → transform k.symm back (transform k go u) = u
  id' : ∀ ⦃d v⦄, R.Everywhere d v → transform k go (transform k.symm back v) = v

variable (o : OpenPart B (B.along f) f) (p : OpenPart C (C.along j) j)
  (h : Charted B C f j k K) (r : Charted C B j f k.symm K.symm)
  (i : Identifies k K (P.induce f) (Q.induce f) (R.induce j) (U.induce j))

def extended (f : I → X) (j : J → Y) (k : J ≃ I) (L : J → E →ₗ[F] V) :=
  (spread j).comp ((transform k L).comp (onPart F f))

omit [DecidableEq κ] in
theorem extended_eval (p : OpenPart C (C.along j) j) (L : J → E →ₗ[F] V) (y : J) :
    extended f j k L u (j y) = L y (u (f (k y))) :=
  spread_apply (F := F) p.inj (transform k L (u ∘ f)) y

include o p i in
omit [DecidableEq ι] [DecidableEq κ] in
theorem extended_maps (hu : Along P (Set.range f) g u) :
    Along R (Set.range j) (K g) (extended f j k i.go u) := by
  rw [along_open p,show extended f j k i.go u ∘ j = transform k i.go (u ∘ f)
    from funext fun _ => extended_eval p _ _]
  exact i.top ((along_open o).mp hu)

include o p i in
omit [DecidableEq ι] [DecidableEq κ] in
theorem extended_lower (hu : Along P (Set.range f) g u) :
    Along Q (Set.range f) g u ↔ Along U (Set.range j) (K g) (extended f j k i.go u) := by
  rw [along_open o,along_open p,show extended f j k i.go u ∘ j = transform k i.go (u ∘ f)
    from funext fun _ => extended_eval p _ _]
  refine ⟨fun hu => i.bot hu,fun hv => ?_⟩
  have hh := i.bot' hv
  rwa [K.symm_apply_apply,i.id ((along_open o).mp hu)] at hh

include o p i in
omit [DecidableEq ι] [DecidableEq κ] in
theorem extended_lift (hv : Along R (Set.range j) d v) :
    ∃ u, Along P (Set.range f) (K.symm d) u ∧
      ∀ y ∈ Set.range j, extended f j k i.go u =ᶠ[C.near y] v := by
  have hh := (along_open p).mp hv
  obtain ⟨u,hu⟩ := o.lift (transform k.symm i.back (v ∘ j))
  refine ⟨u,(along_open o).mpr (hu.symm ▸ i.top' hh),p.close ?_⟩
  rw [show extended f j k i.go u ∘ j = transform k i.go (u ∘ f)
    from funext fun _ => extended_eval p _ _,hu,i.id' hh]

end
end OctonionRank.RankTwenty.Hilbert
