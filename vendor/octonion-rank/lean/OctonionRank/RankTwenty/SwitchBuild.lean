module

public import OctonionRank.RankTwenty.TowerSwitch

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

theorem image_basis (ht : Full t) :
    BasisOn ((W t.1).map (linear t)) (linear t ∘ frame t.1) := by
  have ha := (frame_spec t.1).1
  refine ⟨fun i => Submodule.mem_map_of_mem (ha.mem i),ha.independent.map_injOn (linear t) ?_⟩
  rw [ha.span (flag_pair t.1).dim]
  exact ht

theorem switch_of_flag {l m : Vec 8 F} (hg : Good t) (ht : Full t)
    (hn : NullFlag ((W t.1).map (linear t)) l m) (he : turn l (linear t ∘ frame t.1) = m) :
    ∃ s, Switch t s ∧ p s.1 = l ∧ q s.1 = m := by
  obtain ⟨f,hp,hq,hw,hd⟩ := realize hn (image_basis ht) he
  obtain ⟨M,hM⟩ := extend_inverse (S := W t.1) ht
  have ha := (frame_spec f).1
  have hN (l) (hl : l ∈ W t.1) : linear t l ∈ W f :=
    hw.ge (Submodule.mem_map_of_mem hl)
  have hne : pack (frame f) M ≠ 0 := by
    apply (ha.nonzero (pack_mem _ _)).mpr
    have hi := (frame_spec t.1).1
    refine ⟨_,hN _ (hi.mem 0),?_⟩
    rw [ha.unpack_pack (flag_pair f).dim M _ (hN _ (hi.mem 0)),hM _ (hi.mem 0)]
    exact hi.independent.ne_zero _
  let s : Node F := (f,⟨pack (frame f) M,hne⟩)
  refine ⟨s,⟨hg,pack_mem _ _,hw.symm,?_,hd⟩,hp,hq⟩
  intro v hv
  exact (ha.unpack_pack (flag_pair f).dim M _ (hN v hv)).trans (hM v hv)

theorem switch_forwards (h₂ : (2:F) ≠ 0) (hg : t ∈ pos F) (ht : Full t) :
    ∃ s, Switch t s ∧ p s.1 = q t.1 := by
  obtain ⟨hm,ha⟩ := mem_pos.mp hg
  have hf := flag_pair t.1
  have hl := ha.right h₂ (x := p t.1) (z := q t.1) (by simpa using hf)
  obtain ⟨s,hs,hp,_⟩ := switch_of_flag hm ht
    (turn_setup hf.last (image_basis ht) hl ((Injects.dim ht).trans hf.dim)) rfl
  exact ⟨s,hs,hp⟩

theorem switch_backwards (h₂ : (2:F) ≠ 0) (hl : Law a b c) (hg : t ∈ neg a b c) (ht : Full t) :
    ∃ s, Switch t s ∧ q s.1 = p t.1 := by
  obtain ⟨hm,ha⟩ := (mem_neg hl).mp hg
  have hf := flag_pair t.1
  have he := ha.left h₂ (x := p t.1) (z := q t.1) (by simpa using hf)
  obtain ⟨l,hn,hu⟩ := reverse_turn hf.first (image_basis ht) he ((Injects.dim ht).trans hf.dim)
  obtain ⟨s,hs,_,hq⟩ := switch_of_flag hm ht hn hu
  exact ⟨s,hs,hq⟩

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
