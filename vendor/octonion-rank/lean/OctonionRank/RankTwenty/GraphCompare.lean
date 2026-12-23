module

public import OctonionRank.RankTwenty.GraphSlice

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ]
  {A : Action F (Degrees ι) E σ} {D : Action F (Degrees κ) E τ}
  {M N L : Pieces F (Degrees ι × Degrees κ) E} {g : Degrees ι} {h : Degrees κ}
  {u : E} {c : Together A D}

open Numerical Filter

variable {X : Type*} {B : Cone F (Degrees ι) X σ}
  {S : Set X} {P Q : System B V}
  {L' : Degrees κ →+ Degrees ι} {π : E →ₗ[F] (X → V)}

variable {Y W : Type*} [AddCommGroup W] [Module F W] 
  {C : Cone F (Degrees κ) Y τ} {H : Set Y} {R U : System C W}
  {K' : Degrees ι →+ Degrees κ} {ρ : E →ₗ[F] (Y → W)}

namespace View
variable (v : View A D B S L' π) (w : View D A C H K' ρ)

omit [DecidableEq ι] in
theorem covers_of_span {G : Set (Degrees ι × (X → V))} (hm : Stable c.both M)
    (he : P = System.span B G)
    (hg : ∀ p ∈ G, ∃ u, u ∈ M (p.1,0) ∧ π u = p.2) : v.Covers M P := by
  subst P
  exact ⟨_,System.hull_models _,generated_le ((hm.slice 0).push v.main) hg⟩

include v in
theorem standard (hb : B.Complete) : Standard A := by
  intro i
  rw [v.main.same]
  exact hb.standard i

theorem compare [Finite σ] [Finite τ] [Finite ι] [Finite κ] [IsAlgClosed F]
    (hm : FinGen c.both M) (hb : B.Complete) (hd : C.Complete)
    (hp : P.Coherent) (hq : Q.Coherent) (hl : Q ≤ P) (hs : P.Supported Q S)
    (hr : R.Coherent) (hu : U.Coherent) (hl' : U ≤ R) (hs' : R.Supported U H)
    (hc : v.Covers M P) (hg : v.Good M P)
    (hc' : w.Covers (flipGrade M) R) (hg' : w.Good (flipGrade M) R)
    (ht : ∀ g h u, u ∈ M (g,h) →
      ((∀ x ∈ S, π u ∈ Q x (g + L' h)) ↔ ∀ y ∈ H, ρ u ∈ U y (h + K' g))) :
    P.delta Q = subst K' (R.delta U) := by
  have he : flipGrade (v.test M Q) = w.test (flipGrade M) U := by
    funext a
    obtain ⟨h,g⟩ := a
    apply Submodule.ext
    intro u
    change u ∈ v.test M Q (g,h) ↔ _
    rw [v.mem_test,w.mem_test]
    exact and_congr_right (ht g h u)
  have ha := v.standard hb
  have hd' := w.standard hd
  apply (v.fraction hm Q).compare (L := L') ha hd' (System.delta_poly hp hq hb)
    (System.delta_poly hr hu hd)
  · exact (eventually_ge_atTop 0).mono fun _ hh => v.extension hm ha hd' hb hc hg hp hq hl hs hh
  rw [he]
  exact (eventually_ge_atTop 0).mono fun _ hh => w.extension hm.flip hd' ha hd hc' hg' hr hu hl' hs' hh

end View

end
end OctonionRank.RankTwenty.Hilbert
