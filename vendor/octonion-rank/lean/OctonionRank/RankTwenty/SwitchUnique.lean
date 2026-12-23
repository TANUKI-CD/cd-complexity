module

public import OctonionRank.RankTwenty.SwitchBuild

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

namespace Switch
variable (h : Switch t s)
include h

theorem flag : NullFlag ((W t.1).map (linear t)) (p s.1) (q s.1) :=
  h.image.symm ▸ flag_pair s.1

theorem turns : turn (p s.1) (linear t ∘ frame t.1) = q s.1 := by
  have ha := image_basis h.full
  rw [← turn_triangle h.flag.sing (ha.mem _) (ha.mem _) h.tri]
  exact (frame_spec s.1).2.2.2

theorem unique (k : Switch t r) (hp : p s.1 = p r.1) : s = r := by
  have hq : q s.1 = q r.1 := by rw [← h.turns,← k.turns,hp]
  have hf : s.1 = r.1 := ext_flag hp hq
    ((triangle.mp h.tri).1.trans (triangle.mp k.tri).1.symm)
    ((plucker_move h.tri).trans (plucker_move k.tri).symm)
  apply Prod.ext hf
  apply Subtype.ext
  change activeMap s = activeMap r
  have hs : pack (frame s.1) (linear s) = activeMap s :=
    collection_at (frame_spec s.1).1.independent h.toGood
  have hr : pack (frame r.1) (linear r) = activeMap r :=
    collection_at (frame_spec r.1).1.independent k.toGood
  rw [← hs,← hr,← hf]
  apply (frame_spec s.1).1.pack_congr
  intro v hv
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp (h.image.ge hv)
  rw [h.back _ hu,k.back _ hu]

theorem unique_q (k : Switch t r) (hq : q s.1 = q r.1) : s = r := by
  apply h.unique k
  have hn := h.flag
  have he := h.turns
  rw [hq] at hn he
  exact reverse_unique hn k.flag (image_basis h.full) he k.turns

end Switch

abbrev Source (F : Type*) [Field F] := {t : Node F // t ∈ pos F ∧ Full t}
abbrev Target (a b c : Factors F) := {t : Node F // t ∈ neg a b c ∧ Full t}

def correspondence (h₂ : (2:F) ≠ 0) (hl : Law a b c) : Source F ≃ Target a b c where
  toFun t :=
    let h := switch_forwards h₂ t.2.1 t.2.2
    ⟨h.choose,h.choose_spec.1.negative hl t.2.1,h.choose_spec.1.symm.full⟩
  invFun s :=
    let h := switch_backwards h₂ hl s.2.1 s.2.2
    ⟨h.choose,h.choose_spec.1.positive hl s.2.1,h.choose_spec.1.symm.full⟩
  left_inv t := by
    have h := (switch_forwards h₂ t.2.1 t.2.2).choose_spec
    have k := (switch_backwards h₂ hl (h.1.negative hl t.2.1) h.1.symm.full).choose_spec
    exact Subtype.ext (k.1.unique_q h.1.symm (k.2.trans h.2))
  right_inv s := by
    have h := (switch_backwards h₂ hl s.2.1 s.2.2).choose_spec
    have k := (switch_forwards h₂ (h.1.positive hl s.2.1) h.1.symm.full).choose_spec
    exact Subtype.ext (k.1.unique h.1.symm (k.2.trans h.2))

theorem forward_spec (h₂ : (2:F) ≠ 0) (hl : Law a b c) (t : Source F) :
    Switch t.1 (correspondence h₂ hl t).1 ∧ p (correspondence h₂ hl t).1.1 = q t.1.1 :=
  (switch_forwards h₂ t.2.1 t.2.2).choose_spec

theorem backward_spec (h₂ : (2:F) ≠ 0) (hl : Law a b c) (s : Target a b c) :
    Switch s.1 ((correspondence h₂ hl).symm s).1 ∧ q ((correspondence h₂ hl).symm s).1.1 = p s.1.1 :=
  (switch_backwards h₂ hl s.2.1 s.2.2).choose_spec

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
