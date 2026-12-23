module

public import OctonionRank.RankTwenty.SectionShift

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace System
variable {P Q R : System B E} {T : System B V} 

open Filter
variable {φ : X → E →ₗ[F] V} {w : X → V}

variable {K : Pieces F Γ (X → V)} {U : System B V}

theorem mem_pre : u ∈ T.pre φ x g ↔ act φ u ∈ T x g := Iff.rfl

theorem models.pre (hp : P.models M) (ht : T.models K) (hm : Stable (B.action E) M)
    (hk : Stable (B.action V) K) (φ : X → E →ₗ[F] V) :
    (P ⊓ T.pre φ).models (M ⊓ pull (act φ) K) := by
  intro x g u
  constructor
  · intro hu
    obtain ⟨a,p,hp',he,hp⟩ := (hp x g u).mp hu.1
    obtain ⟨b,q,hq',he',hq⟩ := (ht x g _).mp (mem_pre.mp hu.2)
    refine ⟨_,_,Cone.mul hp' hq',mul_ne_zero he he',?_,?_⟩
    · rw [mul_comm,mul_smul,← add_assoc]
      exact hm.homogeneous hq' hp
    change act φ ((p*q) • u) ∈ K (g+(a+b))
    rw [act_scale,mul_smul,add_comm a,← add_assoc]
    exact hk.homogeneous hp' hq
  rintro ⟨a,p,hp',he,h⟩
  have hh : act φ (p • u) ∈ K (g+a) := h.2
  rw [act_scale] at hh
  exact ⟨(hp _ _ _).mpr ⟨_,_,hp',he,h.1⟩,mem_pre.mpr ((ht _ _ _).mpr ⟨_,_,hp',he,hh⟩)⟩

theorem Coherent.pre [Finite σ] (hp : P.Coherent) (ht : T.Coherent)
    (φ : X → E →ₗ[F] V) : (P ⊓ T.pre φ).Coherent := by
  obtain ⟨M,hm,he⟩ := hp
  obtain ⟨K,hk,hf⟩ := ht
  exact ⟨_,hm.inf (hk.stable.pull (intertwine B φ)),he.pre hf hm.stable hk.stable φ⟩

theorem range_inf (P : System B E) (φ : X → E →ₗ[F] V) (T : System B V) :
    P.range φ ⊓ T = (P ⊓ T.pre φ).range φ := by
  ext x g w
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := mem_range.mp h.1
    exact mem_range.mpr ⟨_,⟨hu,T.germ h.2 he.symm⟩,he⟩
  intro h
  obtain ⟨u,hu,he⟩ := mem_range.mp h
  exact ⟨mem_range.mpr ⟨_,hu.1,he⟩,T.germ hu.2 he⟩

theorem pre_kernel (P : System B E) (φ : X → E →ₗ[F] V) (T : System B V) :
    (P ⊓ T.pre φ).kernel φ = P.kernel φ := by
  ext x g u
  rw [mem_kernel,mem_kernel]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,T.germ_zero h.2⟩,h.2⟩⟩

/-- A comparison of two quotients at a point. All conditions refer to
germs. The ambient map on functions need only work on the support. -/
structure Comparison (P Q : System B E) (T U : System B V)
    (φ : X → E →ₗ[F] V) (x : X) : Prop where
  maps : ∀ g u, u ∈ P x g → act φ u ∈ T x g
  injects : ∀ g u, u ∈ P x g → (act φ u ∈ U x g ↔ u ∈ Q x g)
  onto : ∀ g w, w ∈ T x g → ∃ u, u ∈ P x g ∧ w - act φ u ∈ U x g

def Supported (P Q : System B E) (S : Set X) := ∀ x ∉ S, P x = Q x

variable {S : Set X}

theorem Supported.mono (hp : P.Supported Q S) {D : Set X} (h : S ⊆ D) : P.Supported Q D :=
  fun x hx => hp x fun hs => hx (h hs)

theorem Supported.shift (hp : P.Supported Q S) (d : Γ) :
    (P.shift d).Supported (Q.shift d) S := by
  intro x hx
  funext g
  rw [shift_apply,shift_apply,hp x hx]

end System

end
end OctonionRank.RankTwenty.Hilbert
