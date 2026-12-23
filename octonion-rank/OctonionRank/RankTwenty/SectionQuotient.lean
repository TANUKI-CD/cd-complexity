module

public import OctonionRank.RankTwenty.SectionPre

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace System
variable {P Q R : System B E} {T : System B V}

variable {U : System B V} {S : Set X} {φ : X → E →ₗ[F] V}
  [Finite ι] [Finite σ] [IsAlgClosed F]

def delta (P Q : System B E) := P.chi - Q.chi

theorem delta_poly (hp : P.Coherent) (hq : Q.Coherent) (hb : B.Complete) :
    Poly (P.delta Q) := (hp.poly hb).sub (hq.poly hb)

theorem delta_integral (hp : P.Coherent) (hq : Q.Coherent) (hb : B.Complete)
    (g : Degrees ι) : Numerical.IntegralValue (value (P.delta Q) g) :=
  int_sub (hp.integral hb g) (hq.integral hb g)

theorem delta_shift (hp : P.Coherent) (hq : Q.Coherent) (hb : B.Complete) (d : Degrees ι) :
    (P.shift d).delta (Q.shift d) = twist (t d) (P.delta Q) := by
  rw [delta,hp.chi_shift hb,hq.chi_shift hb]
  rfl

theorem delta_lattice (hp : P.Coherent) (hq : Q.Coherent) (hb : B.Complete) :
    (P ⊔ Q).delta Q = P.delta (P ⊓ Q) := by
  rw [delta,delta,sub_eq_sub_iff_add_eq_add]
  exact hp.lattice hq hb

theorem delta_image (hp : P.Coherent) (hu : U.Coherent) (hb : B.Complete)
    (φ : X → E →ₗ[F] V) : (P.range φ ⊔ U).delta U = P.delta (P ⊓ U.pre φ) := by
  rw [delta_lattice (hp.range φ) hu hb,range_inf,delta,delta,
    ← hp.rank hb φ,← (hp.pre hu φ).rank hb φ,pre_kernel,add_sub_add_right_eq_sub]

/-- Local comparison of quotients, allowing arbitrary behaviour of φ
off their common support. In particular a birational change of frames
does not have to extend to an isomorphism on the whole ambient space. -/
theorem comparison (hp : P.Coherent) (hq : Q.Coherent) (ht : T.Coherent) (hu : U.Coherent)
    (hb : B.Complete) (hl : Q ≤ P) (hl' : U ≤ T)
    (hs : P.Supported Q S) (hs' : T.Supported U S)
    (he : ∀ x ∈ S, Comparison P Q T U φ x) : P.delta Q = T.delta U := by
  let C := P ⊓ T.pre φ
  have hc := hp.pre ht φ
  have heq : C ⊔ Q = P := by
    refine le_antisymm (sup_le inf_le_left hl) ?_
    intro x g u hu
    by_cases hx : x ∈ S
    · exact Submodule.mem_sup_left (show u ∈ C x g from ⟨hu,(he x hx).maps g u hu⟩)
    rw [hs x hx] at hu
    exact Submodule.mem_sup_right hu
  have heq' : C ⊓ Q = C ⊓ U.pre φ := by
    ext x g u
    by_cases hx : x ∈ S
    · exact ⟨fun h => ⟨h.1,((he x hx).injects g u h.1.1).mpr h.2⟩,
        fun h => ⟨h.1,((he x hx).injects g u h.1.1).mp h.2⟩⟩
    have a := hs x hx
    have b := hs' x hx
    exact ⟨fun h => ⟨h.1,mem_pre.mpr (by rw [← b]; exact h.1.2)⟩,
      fun h => ⟨h.1,by rw [← a]; exact h.1.1⟩⟩
  have heq'' : C.range φ ⊔ U = T := by
    refine le_antisymm (sup_le (range_le.mpr fun _ _ _ h => h.2) hl') ?_
    intro x g w hw
    by_cases hx : x ∈ S
    · obtain ⟨u,hu,he'⟩ := (he x hx).onto g w hw
      exact Submodule.mem_sup.mpr ⟨_,C.range_maps φ x g u ⟨hu,(he x hx).maps g u hu⟩,
        _,he',add_sub_cancel _ _⟩
    rw [hs' x hx] at hw
    exact Submodule.mem_sup_right hw
  calc
    P.delta Q = (C ⊔ Q).delta Q := by rw [heq]
    _ = C.delta (C ⊓ Q) := delta_lattice hc hq hb
    _ = T.delta U := by rw [heq',← delta_image hc hu hb,heq'']

end System

end
end OctonionRank.RankTwenty.Hilbert
