module

public import OctonionRank.RankTwenty.TowerLift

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

abbrev Node (F : Type*) [Field F] := ActivePoint (Flag F) F
def linear (t : Node F) : Map8 F := unpack (frame t.1) (activeMap t)
def Good (t : Node F) := activeMap t ∈ collection (Vec 8 F) (frame t.1)
def Full (t : Node F) := Injects (W t.1) (linear t)
def pos (F : Type*) [Field F] : Set (Node F) := aboveSet (F := F) (E := Maps F) (X := Flag F) (radicals W frame)
def neg (a b c : Factors F) : Set (Node F) := aboveSet (F := F) (E := Maps F) (X := Flag F) (rightRad frame a b c)

variable {t s r : Node F}

theorem mem_pos : t ∈ pos F ↔ Good t ∧ Aligned (W t.1) LinearMap.id (linear t) := Iff.rfl

theorem mem_neg (hl : Law a b c) :
    t ∈ neg a b c ↔ Good t ∧ Aligned (W t.1) (linear t) LinearMap.id := by
  exact (mem_perpendicular (E := Maps F) (V := Maps F)
    (k := kappa (frame t.1) a b c) (P := collection (Vec 8 F) (frame t.1))
    (Q := collection (Vec 8 F) (frame t.1)) (v := activeMap t)).trans
    (and_congr_right fun _ => kappa_other_zero hl (frame_spec t.1).1 (flag_pair t.1).dim)

structure Switch (t s : Node F) : Prop where
  fromGood : Good t
  toGood : Good s
  image : (W t.1).map (linear t) = W s.1
  back : ∀ l ∈ W t.1, linear s (linear t l) = l
  tri : Triangular F steps (linear t ∘ frame t.1) (frame s.1)

namespace Switch
variable (h : Switch t s)
include h

theorem into {l : Vec 8 F} (hl : l ∈ W t.1) : linear t l ∈ W s.1 :=
  h.image.le (Submodule.mem_map_of_mem hl)

theorem full : Full t := by
  intro l hl m hm e
  rw [← h.back l hl,e,h.back _ hm]

theorem symm : Switch s t := by
  have he : ∀ l ∈ W s.1, ∃ m ∈ W t.1, linear t m = l := fun _ hl => h.image.ge hl
  refine ⟨h.toGood,h.fromGood,le_antisymm ?_ ?_,?_,?_⟩
  · rintro _ ⟨l,hl,rfl⟩
    obtain ⟨m,hm,rfl⟩ := he l hl
    rwa [h.back _ hm]
  · exact fun l hl => ⟨_,h.into hl,h.back _ hl⟩
  · intro l hl
    obtain ⟨m,hm,rfl⟩ := he l hl
    rw [h.back _ hm]
  have hh := triangle_linear (linear s) h.tri.symm
  rwa [show linear s ∘ (linear t ∘ frame t.1) = frame t.1 from
    funext fun i => h.back _ ((frame_spec t.1).1.mem i)] at hh

theorem negative (hl : Law a b c) (ht : t ∈ pos F) : s ∈ neg a b c := by
  refine (mem_neg hl).mpr ⟨h.toGood,?_⟩
  intro i j hi hj
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp (h.image.ge hi)
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp (h.image.ge hj)
  rw [h.back _ hu,h.back _ hv]
  exact (mem_pos.mp ht).2 hu hv

theorem positive (hl : Law a b c) (ht : t ∈ neg a b c) : s ∈ pos F := by
  refine mem_pos.mpr ⟨h.toGood,?_⟩
  intro i j hi hj
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp (h.image.ge hi)
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp (h.image.ge hj)
  rw [h.back _ hu,h.back _ hv]
  exact ((mem_neg hl).mp ht).2 hu hv

end Switch

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
