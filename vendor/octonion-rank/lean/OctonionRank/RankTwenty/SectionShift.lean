module

public import OctonionRank.RankTwenty.SectionIndex

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

section General
variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace System
variable {P Q R : System B E} {T : System B V} 

def shift (P : System B E) (d : Γ) : System B E where
  atGrade x := move d (P x)
  scale := by
    intro x g h f u hf hu
    rw [Hilbert.move,show g+h-d = g-d+h by abel]
    exact P.scale hf hu
  germ := fun hu he => P.germ hu he

@[simp] theorem shift_apply (P : System B E) (d : Γ) (x : X) (g : Γ) :
    P.shift d x g = P x (g-d) := rfl

@[simp] theorem shift_zero (P : System B E) : P.shift 0 = P := by ext; simp

@[simp] theorem shift_shift (P : System B E) (d d' : Γ) : (P.shift d).shift d' = P.shift (d+d') := by
  ext x g u
  simp only [shift_apply,show g-d'-d = g-(d+d') by abel]

theorem models.shift (hp : P.models M) (d : Γ) : (P.shift d).models (move d M) := by
  intro x g u
  rw [shift_apply,hp]
  simp only [LocalAt,move,show ∀ a : Γ, g+a-d = g-d+a by intro; abel]

theorem Coherent.shift (hp : P.Coherent) (d : Γ) : (P.shift d).Coherent := by
  obtain ⟨M,hm,he⟩ := hp
  exact ⟨_,hm.move d,he.shift d⟩

theorem range_shift (P : System B E) (φ : X → E →ₗ[F] V) (d : Γ) :
    (P.range φ).shift d = (P.shift d).range φ := by
  ext x g u
  simp only [shift_apply,mem_range]

theorem kernel_shift (P : System B E) (φ : X → E →ₗ[F] V) (d : Γ) :
    (P.kernel φ).shift d = (P.shift d).kernel φ := by
  ext x g u
  simp only [shift_apply,mem_kernel]

theorem mem_shift {d : Γ} : u ∈ P.shift d x (g+d) ↔ u ∈ P x g := by simp

end System

end General
variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace System
variable {P Q R : System B E} {T : System B V}

open Filter
variable [Finite ι] [Finite σ] [IsAlgClosed F]

theorem Coherent.chi_shift (hp : P.Coherent) (hb : B.Complete) (d : Degrees ι) :
    (P.shift d).chi = twist (t d) P.chi := by
  obtain ⟨M,hm,he⟩ := hp
  have hd := (he.shift d).extension hb (hm.move d)
  have hi := he.extension hb hm
  apply hd.poly.unique (hi.poly.twist _)
  unfold TailZero
  filter_upwards [hd.agree,tail_subst hi.agree d] with a ha ha'
  change value (P.shift d).chi a - value (twist (t d) P.chi) a = 0
  rw [value_shift,ha,ha',series_value,series_value]
  exact sub_self _

end System

end
end OctonionRank.RankTwenty.Hilbert
