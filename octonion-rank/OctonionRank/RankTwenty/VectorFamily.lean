module

public import OctonionRank.RankTwenty.VectorSections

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
variable {Y H ρ : Type*} [AddCommGroup H] [Module F H] {φ : Y → X} {w : X → V}

variable {U W : X → Submodule F E} {A : X → Submodule F V} {r : ℕ}

variable {p : X → E →ₗ[F] V} {d : Γ}
open Hilbert.System

def GeneratedAt (B : Cone F Γ X σ) (U : X → Submodule F E) (x : X) :=
  ∀ a ∈ U x, ∃ u ∈ fibers B U x 0, u x = a

structure Family (B : Cone F Γ X σ) (U : X → Submodule F E) (r : ℕ) : Prop where
  dim : ∀ x, finrank F (U x) = r
  gen : ∀ x, GeneratedAt B U x

theorem family_const (B : Cone F Γ X σ) (W : Submodule F E) :
    Family B (fun _ => W) (finrank F W) :=
  ⟨fun _ => rfl,fun _ a ha =>
    ⟨_,⟨RegV.const a,Eventually.of_forall fun _ => ha⟩,rfl⟩⟩

theorem family_flat [FiniteDimensional F E] (B : Cone F Γ X σ) :
    Family B (fun _ => (⊤ : Submodule F E)) (finrank F E) := by
  simpa using family_const B (⊤ : Submodule F E)

theorem Family.along (hu : Family B U r) (φ : Y → X) :
    Family (B.along φ) (U ∘ φ) r := by
  refine ⟨fun y => hu.dim _,fun y a ha => ?_⟩
  obtain ⟨u,h,h'⟩ := hu.gen (φ y) a ha
  exact ⟨u ∘ φ,⟨h.1.along,(B.tendsto_along φ y).eventually h.2⟩,h'⟩

theorem independent_basis [FiniteDimensional F E] (P : Submodule F E) (hp : finrank F P = r) :
    ∃ e : Fin r → E, LinearIndependent F e ∧ ∀ j, e j ∈ P := by
  let b := finBasisOfFinrankEq F P hp
  exact ⟨_,b.linearIndependent.map' P.subtype (Submodule.ker_subtype _),fun i => (b i).2⟩

theorem span_of_rank [FiniteDimensional F E] {P : Submodule F E} {e : Fin r → E}
    (he : LinearIndependent F e) (hp : ∀ j, e j ∈ P) (hd : finrank F P ≤ r) :
    Submodule.span F (Set.range e) = P := by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨j,rfl⟩
    exact hp _
  rwa [finrank_span_eq_card he,Fintype.card_fin]

theorem Family.local_basis [FiniteDimensional F E] (hu : Family B U r) (x : X) :
    ∃ e : X → Fin r → E, RegularColumns B x (fun _ => 0) e ∧ LinearIndependent F (e x) ∧
      ∀ᶠ y in B.near x, Submodule.span F (Set.range (e y)) = U y := by
  obtain ⟨b,hb,he⟩ := independent_basis _ (hu.dim x)
  choose f hf ht using fun j => hu.gen x _ (he j)
  let e := fun y j => f j y
  have hc : RegularColumns B x (fun _ => 0) e := fun j => (hf j).1
  have hi : LinearIndependent F (e x) := by rwa [show e x = b from funext ht]
  refine ⟨e,hc,hi,?_⟩
  have hz : ∀ᶠ y in B.near x, ∀ j, e y j ∈ U y := eventually_all.mpr fun j => (hf j).2
  filter_upwards [hc.independent hi,hz] with y hy hy'
  exact span_of_rank hy hy' (hu.dim _).le

theorem Family.coordinates [FiniteDimensional F E] (hu : Family B U r) (x : X) :
    ∃ e : X → Fin r → E, RegularColumns B x (fun _ => 0) e ∧
      ∃ l : X → E →ₗ[F] (Fin r → F), RegularDual B x (fun _ => 0) l ∧
      ∀ᶠ y in B.near x, DualTo (l y) (e y) ∧ Submodule.span F (Set.range (e y)) = U y := by
  obtain ⟨e,he,hi,h⟩ := hu.local_basis x
  obtain ⟨l,hl,hh⟩ := he.dual hi
  exact ⟨e,he,l,hl,hh.and h⟩

end
end OctonionRank.RankTwenty.Hilbert
