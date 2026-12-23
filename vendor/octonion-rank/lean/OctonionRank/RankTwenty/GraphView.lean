module

public import OctonionRank.RankTwenty.SectionDetect

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {ι κ τ : Type*} [DecidableEq κ]
  {A : Action F (Degrees ι) E σ} {D : Action F (Degrees κ) E τ}
  {M N L : Pieces F (Degrees ι × Degrees κ) E} {g : Degrees ι} {h : Degrees κ}
  {u : E} {c : Together A D}

open Numerical Filter

variable {X : Type*} {B : Cone F (Degrees ι) X σ}
  {S : Set X} {P Q : System B V}
  {L' : Degrees κ →+ Degrees ι} {π : E →ₗ[F] (X → V)}

/-- One projection of a module with two groups of weights. The second
group need only act by regular scalars along the prescribed set S. -/
structure View (A : Action F (Degrees ι) E σ) (D : Action F (Degrees κ) E τ)
    (B : Cone F (Degrees ι) X σ) (S : Set X) (L : Degrees κ →+ Degrees ι)
    (π : E →ₗ[F] (X → V)) where
  main : Intertwine A (B.action V) π
  coord : τ → X → F
  other : ∀ j u, π (D.op j u) = coord j • π u
  scale : ∀ x ∈ S, ∀ j, Reg B x (L (D.weight j)) (coord j)
  visible : ∀ x ∈ S, ∀ k, ∃ j, D.weight j = axis k ∧ coord j x ≠ 0

namespace View
variable (v : View A D B S L' π)

def Good (_v : View A D B S L' π) (M : Pieces F (Degrees ι × Degrees κ) E) (P : System B V) :=
  ∀ g h u, u ∈ M (g,h) → ∀ x ∈ S, π u ∈ P x (g+L' h)

def Covers (_v : View A D B S L' π) (M : Pieces F (Degrees ι × Degrees κ) E) (P : System B V) :=
  ∃ K, P.models K ∧ K ≤ push π (slice M 0)

def test (_v : View A D B S L' π) (M : Pieces F (Degrees ι × Degrees κ) E) (Q : System B V) :
    Pieces F (Degrees ι × Degrees κ) E :=
  fun a => M a ⊓ (⨅ x ∈ S, Q x (a.1 + L' a.2)).comap π

theorem mem_test : u ∈ v.test M Q (g,h) ↔ u ∈ M (g,h) ∧ ∀ x ∈ S, π u ∈ Q x (g + L' h) := by
  simp [test,Submodule.mem_iInf]

theorem fraction (hm : FinGen c.both M) (Q : System B V) :
    Fraction c.both M (v.test M Q) := by
  refine ⟨hm,fun _ => inf_le_left,stable_both ?_ ?_⟩
  · intro g h u hu i
    obtain ⟨ha,ht⟩ := (v.mem_test).mp hu
    refine (v.mem_test).mpr ⟨hm.stable.left ha i,fun x hx => ?_⟩
    rw [v.main.comm,add_right_comm,v.main.same]
    exact Q.stable x i _ _ (ht x hx)
  intro g h u hu j
  obtain ⟨ha,ht⟩ := (v.mem_test).mp hu
  refine (v.mem_test).mpr ⟨hm.stable.right ha j,fun x hx => ?_⟩
  rw [v.other,map_add,← add_assoc]
  exact Q.scale (v.scale x hx j) (ht x hx)

theorem slice_test (M : Pieces F (Degrees ι × Degrees κ) E) (Q : System B V) (h : Degrees κ) :
    push π (slice (v.test M Q) h) =
      (Q.shift (-L' h)).detected S (push π (slice M h)) := by
  funext g
  apply Submodule.ext
  intro w
  rw [System.mem_detected]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨hu,hh⟩ := (v.mem_test).mp hu
    exact ⟨⟨_,hu,rfl⟩,by simpa using hh⟩
  rintro ⟨⟨u,hu,rfl⟩,hh⟩
  exact ⟨_,(v.mem_test).mpr ⟨hu,by simpa using hh⟩,rfl⟩

theorem slice_index [DecidableEq ι] [Finite σ] [Finite τ] [Finite ι] [Finite κ]
    (hm : FinGen c.both M) (ha : Standard A) (hd : Standard D)
    (Q : System B V) (h : Degrees κ) :
    index (slice M h) (slice (v.test M Q) h) =
    index (push π (slice M h)) (push π (slice (v.test M Q) h)) := by
  have he : null π (slice (v.test M Q) h) = null π (slice M h) := by
    funext g
    apply Submodule.ext
    intro u
    constructor
    · exact fun hu => ⟨hu.1.1,hu.2⟩
    intro hu
    exact ⟨(v.mem_test).mpr ⟨hu.1,fun x _ => by rw [show π u = 0 from hu.2]; simp⟩,hu.2⟩
  funext g
  have ht := (hm.slice hd.positive h).rank ha.positive π g
  have hk := ((v.fraction hm Q).base.slice hd.positive h).rank ha.positive π g
  rw [he] at hk
  unfold index
  omega

end View

end
end OctonionRank.RankTwenty.Hilbert
