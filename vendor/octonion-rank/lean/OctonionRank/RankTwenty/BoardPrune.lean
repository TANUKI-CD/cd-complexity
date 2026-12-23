module

public import OctonionRank.RankTwenty.BoardEndpoint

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


def leftCuts (d : Γ) (L : List Γ) :=
  (L.map (fun i => gap (d+i,(1:ℤ)))).prod

def rightCuts (K : List Γ) :=
  (K.map (fun i => gap (-i,(1:ℤ)))).prod

def adjust (K : List Γ) :=
  (K.map (fun i => -t (-i,(1:ℤ)))).prod

theorem left_step (d g : Γ) (L : List Γ) :
    leftCuts d (g::L) = leftCuts d L * gap (g+d,1) := by
  rw [leftCuts,leftCuts,List.map_cons,List.prod_cons,add_comm g,mul_comm]

theorem right_step (g : Γ) (K : List Γ) :
    rightCuts (g::K) = -t (-g,1) * (rightCuts K * gap (g,-1)) := by
  have h : (-g,(1:ℤ)) = -(g,(-1:ℤ)) := by simp
  rw [rightCuts,rightCuts,List.map_cons,List.prod_cons,h,gap_neg]
  ac_rfl

theorem nil_cuts (hn : ExactCuts B U R []) : U = R := by
  have hh := hn.cuts
  cases hh
  rfl

theorem split_last [FiniteDimensional F E] (h : ExactCuts B U R (L++[g])) :
    ∃ W, ExactCuts B U W L ∧ ∃ f, CutLine B W R g f := by
  induction L generalizing U with
  | nil =>
    obtain ⟨f,hf,ho,hh⟩ := h.head
    exact ⟨U,⟨.nil _,by simp⟩,f,hf,ho,nil_cuts hh⟩
  | cons i L ih =>
    obtain ⟨p,hp,ho,ht⟩ := h.head
    obtain ⟨W,hw,f,hf⟩ := ih ht
    refine ⟨W,⟨.cons hp hw.cuts,?_⟩,f,hf⟩
    intro x
    rw [h.dim,List.length_append,List.length_singleton,List.length_cons,hf.dim]
    omega

variable [FiniteDimensional F E]

theorem bundled_end (h : ExactCuts B U R L) (hu : Bundled B U) : Bundled B R := by
  induction L generalizing U with
  | nil => rw [← nil_cuts h]; exact hu
  | cons i L ih =>
    obtain ⟨p,hp,ho,ht⟩ := h.head
    exact ih ht ((show CutLine B U _ i p from ⟨hp,ho,rfl⟩).bundled hu)

variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

theorem prune_left (hb : B.Complete) (a : Basis α F E) (d : Degrees ι)
    (h : ExactCuts B U R L) (hu : Bundled B U) (W : X → Submodule F E) :
    twist (leftCuts d L) (alignedIndex d (free B a U W)) = alignedIndex d (free B a R W) := by
  induction L generalizing U with
  | nil => rw [nil_cuts h]; simp [leftCuts]
  | cons i L ih =>
    obtain ⟨p,hp,ho,ht⟩ := h.head
    have hf : CutLine B U (nulls U p) i p := ⟨hp,ho,rfl⟩
    rw [left_step,twist_mul,free,delete_first (regular_coherent _) (regular_free _) hb hf hu]
    exact ih ht (hf.bundled hu)

theorem prune_right (hb : B.Complete) (a : Basis α F E) (d : Degrees ι)
    (h : ExactCuts B W Y K) (hw : Bundled B W) (U : X → Submodule F E) :
    twist (rightCuts K) (alignedIndex d (free B a U W)) =
      twist (adjust K) (alignedIndex d (free B a U Y)) := by
  induction K generalizing W with
  | nil => rw [nil_cuts h]; simp [rightCuts,adjust]
  | cons i K ih =>
    obtain ⟨p,hp,ho,ht⟩ := h.head
    have hf : CutLine B W (nulls W p) i p := ⟨hp,ho,rfl⟩
    rw [right_step,twist_mul,twist_mul,free,delete_second (regular_coherent _) (regular_free _)
      hb hf hw,show adjust (i::K) = -t (-i,1)*adjust K from rfl,twist_mul]
    exact congrArg _ (ih ht (hf.bundled hw))

theorem prune (hb : B.Complete) (a : Basis α F E) (d : Degrees ι)
    (h : ExactCuts B U R L) (hu : Bundled B U) (k : ExactCuts B W Y K) (hw : Bundled B W) :
    twist (leftCuts d L * rightCuts K) (alignedIndex d (free B a U W)) =
      twist (adjust K) (alignedIndex d (free B a R Y)) := by
  rw [mul_comm,twist_mul,prune_left hb a d h hu,prune_right hb a d k hw]

end Board

end
end OctonionRank.RankTwenty.Hilbert
