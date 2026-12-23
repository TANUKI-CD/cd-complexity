module

public import OctonionRank.RankTwenty.TripleClass

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X Y ι ρ : Type*} {B : Cone F (Degrees ι) X σ}
  {p q r : X → Vec 8 F} {W U V : X → Space F}
  {x y z u v w d : Degrees ι} {o : X}

variable {A : X → Three → Vec 8 F} {L M : X → Map8 F} {e : Degrees ι}
open CyclicTest

open Initial
variable {a b c : Factors F}

structure Full (W : Space F) (L M : Map8 F) (a b c : Factors F) : Prop where
  ab : Parallel W LinearMap.id L a b
  bc : Parallel W L M b c
  ca : Parallel W M LinearMap.id c a

theorem Full.triangle {W : Space F} {L M : Map8 F} {p q : Vec 8 F}
    (h : Full W L M a b c) (hl : Law a b c) (hm : Floor a b c 10) (n : NullFlag W p q)
    (hL : ∃ v ∈ W, L v ≠ 0) (hM : ∃ v ∈ W, M v ≠ 0) : Triangle W LinearMap.id L M := by
  have hi : Injects W LinearMap.id := fun _ _ _ _ he => he
  have hs : Singular (W.map LinearMap.id) := by simpa using n.sing
  exact ⟨n.dim,hi,h.ab.injects hl hm hs hi hL,h.ca.injects_left hl hm hs hi hM,
    h.ab.aligned hl,h.bc.aligned hl.rot,h.ca.aligned hl.rot.rot⟩

def SixGenerate (x z u v d e : Γ) : Prop :=
  difIdeal Γ ≤ Ideal.span {gap x,gap z,gap u,gap v,gap d,gap e}

variable [Finite ι] [DecidableEq ι] [Finite σ] [IsAlgClosed F]

theorem Joint.order (h : Joint B W A p q r L M x z y u v w d e) (hb : B.Complete)
    (h₂ : (2:F) ≠ 0) (hg : SixGenerate x z u v d e) : Order B.polyIndex 5 := by
  let T := B.polyIndex
  have hh := h.roots hb h₂
  have he := Ideal.map_mono (f := project T) hg
  simp only [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,project_gap] at he
  obtain ⟨hd,he',_,hz⟩ := h.shifts hb
  dsimp [T] at he
  rw [hd,he',hz,show loss (1 : (Output B.polyIndex)ˣ) = 0 from sub_self _] at he
  apply project_order.mp
  apply eq_bot_iff.mpr
  rw [← hh.nil]
  apply pow_le_pow_left'
  apply he.trans
  apply Ideal.span_le.mpr
  obtain ⟨hx,hu,hv⟩ := joint_members (loss (bundle T x)) (loss (bundle T u)) (loss (bundle T v))
  intro t ht
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hx
  · exact hx
  · exact hu
  · exact hv
  · exact Ideal.zero_mem _
  exact Ideal.zero_mem _

theorem Volume.full_order (h : Volume B W A p q x z u v w) (hb : B.Complete)
    (h₂ : (2:F) ≠ 0) (hg : SixGenerate x z u v d e)
    (hl : Law a b c) (hm : Floor a b c 10)
    (hL : RegularMap B W d L) (hM : RegularMap B W e M)
    (hn : ∀ t, ∃ v ∈ W t, L t v ≠ 0) (hn' : ∀ t, ∃ v ∈ W t, M t v ≠ 0)
    (ht : ∀ t, Full (W t) (L t) (M t) a b c) : Order B.polyIndex 5 :=
  (h.joint h₂ hL hM (fun t => (ht t).triangle hl hm (h.flag t) (hn t) (hn' t))).order hb h₂ hg

end Triality

end
end OctonionRank.RankTwenty.Hilbert
