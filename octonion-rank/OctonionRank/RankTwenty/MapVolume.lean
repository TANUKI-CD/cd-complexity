module

public import OctonionRank.RankTwenty.MapFrame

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

variable {T : X → Pack F E} {H : X → Vec 8 F →ₗ[F] E} {g : Degrees ι}

namespace Volume
variable (h : Volume B W A p q x z u v w)
include h

theorem total_eq : total (triple u v w) = x+z := h.weight

theorem adapted (o : X) : Adapted B o W A (triple u v w) :=
  ⟨Eventually.of_forall fun y => ⟨h.basis y,(h.flag y).dim⟩,h.filtered.adapt o⟩

theorem all_family [Finite ι] [DecidableEq ι] [FiniteDimensional F E] (hb : B.Complete) :
    Family B (allMaps E A) (3 * finrank F E) :=
  ⟨fun t => collection_dim (h.basis t).independent,
    fun t => (h.adapted t).generated E (fun d => hb.unit t d)⟩

theorem maps_family [Finite ι] [DecidableEq ι] (hb : B.Complete) :
    Family B (allMaps (Vec 8 F) A) 24 := by
  have hh := h.all_family (E := Vec 8 F) hb
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  exact hh

theorem read (ht : T ∈ fibers B (allMaps E A) o g) :
    AtMap B o W (g-(x+z)) (readMap A T) := by
  have hh := (h.adapted o).from_section ht
  rwa [h.total_eq] at hh

theorem write (hl : AtMap B o W g H) :
    writeMap A H ∈ fibers B (allMaps E A) o (x+z+g) := by
  have hh := (h.adapted o).to_section hl
  rwa [h.total_eq] at hh

theorem decode (ht : ∀ t, T t ∈ allMaps E A t)
    (hr : ∀ t, RegV B t g T) : RegularMap B W (g-(x+z)) (readMap A T) :=
  fun t _ _ hu => h.read ⟨hr t,Eventually.of_forall ht⟩ hu

theorem decode_ne (ht : T o ∈ allMaps E A o) :
    T o ≠ 0 ↔ ∃ v ∈ W o, readMap A T o v ≠ 0 :=
  (h.basis o).nonzero ht

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
