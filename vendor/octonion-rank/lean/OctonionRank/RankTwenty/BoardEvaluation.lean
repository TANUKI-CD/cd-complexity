module

public import OctonionRank.RankTwenty.VolumeSupport

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Numerical Filter Cone

namespace Board

variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {x : X} {g h : Degrees ι} {b c : ℤ}
  {M : Pieces F (Degrees (More (More ι))) ((X × E) × E → V)}
  {P Q : System ((B.wide a).wide a) V}
variable {U W R Y : X → Submodule F E} {f m : X → Module.Dual F E}
  {S D : Set (Site X E)} {k : Grid ι} {l : Site X E → F}

open Hilbert.System

variable {L K : List (Degrees ι)}


open Leading

theorem line_fixed {S : Index (Degrees ι)} {t : Twists (Degrees ι)} {q : ℚ}
    (h : Fixed (twist t S) q) (d : Degrees ι) :
    Fixed (twist (send (Edge.incl _) t) (subst (evaluateLine d) S)) q := by
  rintro ⟨g,n⟩
  have he : (send (evaluateLine d)).comp (send (Edge.incl _)) =
      AlgHom.id ℚ (Twists (Degrees ι)) := by
    apply AlgHom.ext
    intro a
    refine twists_induction (P := fun r =>
      ((send (evaluateLine d)).comp (send (Edge.incl _))) r =
        AlgHom.id ℚ (Twists (Degrees ι)) r) a ?_ ?_ ?_
    · intro r
      simp only [AlgHom.comp_apply,send_t,AlgHom.id_apply]
      change Hilbert.t (r-(0:ℤ) • d) = _
      rw [zero_smul,sub_zero]
    · intro r s hr hs
      rw [map_add,map_add,hr,hs]
    intro c r hr
    rw [map_smul,map_smul,hr]
  rw [value,twist_apply,subst_apply,map_mul,← AlgHom.comp_apply,he,AlgHom.id_apply,
    send_t,map_neg]
  exact h _


variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

theorem aligned_poly (hp : P.Coherent) (hb : B.Complete) (d : Degrees ι) :
    Poly (alignedIndex d P) :=
  (records hp hb d).poly (corner hp hb d).choose_spec (lower hp hb d)
    (((full_coherent hp).poly (full_complete hb a)).subst _)

variable [FiniteDimensional F E] {x₀ z u v w : Degrees ι}

theorem vanish (hb : B.Complete) (a : Basis α F E) (d : Degrees ι)
    (h : ExactCuts B U (fun _ => ⊥) L) (hu : Bundled B U)
    (k : ExactCuts B W (fun _ => ⊥) K) (hw : Bundled B W) :
    twist (leftCuts d L * rightCuts K) (alignedIndex d (free B a U W)) = 0 := by
  rw [prune hb a d h hu k hw,no_variables hb]
  rfl

theorem evaluate_last (hb : B.Complete) (a : Basis α F E) (d : Degrees ι)
    (h : ExactCuts B U (fun _ => ⊥) (L++[g])) (hu : Bundled B U)
    (k : ExactCuts B W (fun _ => ⊥) K) (hw : Bundled B W)
    (hk : K.length = 24) (ht : Fixed (twist (pointTest x₀ z u v) B.polyIndex) 2) :
    alignedIndex d (free B a U W) (basePoint x₀ z u v * (leftCuts d L * rightCuts K)) = 2 := by
  obtain ⟨R,hr,f,hf⟩ := split_last h
  have hh := adjust_fixed (line_fixed ht (g+d)) K
  rw [hk] at hh
  norm_num at hh
  have he := hh 0
  rw [value,neg_zero,t_zero,point_send] at he
  rw [mul_comm,← twist_apply,prune hb a d hr hu k hw,one_variable hb hf (bundled_end hr hu)]
  rwa [← twist_mul,mul_comm,twist_mul,twist_apply,mul_one] at he

theorem evaluate_free (hb : B.Complete) (a : Basis α F E) (d : Degrees ι)
    (h : ExactCuts B U (fun _ => ⊥) L) (hu : Bundled B U)
    (k : ExactCuts B W (fun _ => ⊥) K) (hw : Bundled B W)
    (hl : L.length = 9) (hk : K.length = 24)
    (ht : Fixed (twist (pointTest x₀ z u v) B.polyIndex) 2)
    (hg : Generates x₀ z u v) (hs : OnBase (alignedIndex d (free B a U W)) x₀ z u v w) :
    alignedIndex d (free B a U W)
      (basePoint x₀ z u v * remove (x₀,0) (z,0) (u,0) (v,0) (w,0) (0,1)) = 2 := by
  have hd : ∃ l g, L = l++[g] := by
    have he := List.reverse_reverse L
    generalize L.reverse = z' at he
    cases z' with
    | nil => simp at he; subst L; simp at hl
    | cons i l => exact ⟨l.reverse,i,by simpa using he.symm⟩
  obtain ⟨L,g,rfl⟩ := hd
  rw [List.length_append,List.length_singleton] at hl
  rw [← point_rest (L := L) (K := K) hs (aligned_poly (free_coherent _ _ _ _) hb _) hg d (by omega)]
  exact evaluate_last hb a d h hu k hw hk ht

end Board

end
end OctonionRank.RankTwenty.Hilbert
