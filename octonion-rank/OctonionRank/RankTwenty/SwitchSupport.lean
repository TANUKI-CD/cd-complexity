module

public import OctonionRank.RankTwenty.BoardConfined

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
namespace Triality
open Cone Board
namespace Tower

open CyclicTest
variable {a b c : Factors F}
variable {t s r : Node F}

abbrev front (F : Type*) [Field F] := leftSide (W (F := F)) frame
abbrev rear (a b c : Factors F) := rightSide frame a b c

def sourceSupport (a b c : Factors F) := support W frame c a b (front F)
def targetSupport (a b c : Factors F) := support W frame a b c (rear a b c)

theorem source_complete (h₂ : (2:F) ≠ 0) :
    ((nodes F).sectionAtSet (pos F)).Complete := by
  have ht := entire_section (E := Maps F) (flag_closed h₂) (mapBasis F)
    ((oriented F).radical_family (flag_closed h₂) h₂).bundled
  exact ht

theorem target_complete (h₂ : (2:F) ≠ 0) (hl : Law a b c) :
    ((nodes F).sectionAtSet (neg a b c)).Complete := by
  have ht := entire_section (E := Maps F) (flag_closed h₂) (mapBasis F)
    ((oriented F).right_family (flag_closed h₂) h₂ hl).bundled
  exact ht

theorem source_range (hl : Law a b c) (hm : Floor a b c 10) :
    start ⁻¹' sourceSupport a b c ⊆ Set.range (sourceMap F) := by
  intro t ht
  have he := match_start (W := W) (a := c) (b := a) (c := b) (left_sub W frame) ht
  have hh := (oriented F).active_injects hl.rot.rot hm.rot.rot he
  exact ⟨⟨t,ht.1.1,hh⟩,rfl⟩

theorem target_range (hl : Law a b c) (hm : Floor a b c 10) :
    finish ⁻¹' targetSupport a b c ⊆ Set.range (targetMap a b c) := by
  intro t ht
  have he := match_finish (W := W) (a := a) (b := b) (c := c) (right_sub frame a b c) ht
  have hh := he.2.injects_left hl hm (by simpa using (flag_pair t.1).sing)
    (fun _ _ _ _ e => e) (((frame_spec t.1).1.nonzero he.1).mp t.2.2)
  exact ⟨⟨t,ht.1.2,hh⟩,rfl⟩

variable {P Q R S : System (BaseBoard F) E}

def plusPart (P : System (BaseBoard F) E) (d : ℤ) :=
  ((P.fixed (d-19)).live.shift (rawShift d)).induce (sourceMap F)

def minusPart (a b c : Factors F) (R : System (BaseBoard F) E) (d : ℤ) :=
  ((mirror R).fixed d).live.induce (targetMap a b c)

def FixedComparison (h₂ : (2:F) ≠ 0) (hl : Law a b c)
    (R S P Q : System (BaseBoard F) E) :=
  ∀ d : ℤ, Nonempty (Identifies (correspondence h₂ hl) rotation
    (minusPart a b c R d) (minusPart a b c S d) (plusPart P d) (plusPart Q d))

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
