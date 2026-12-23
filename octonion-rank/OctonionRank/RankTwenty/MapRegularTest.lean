module

public import OctonionRank.RankTwenty.MapTest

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

variable {H : Type*} [AddCommGroup H] [Module F H]
  {Y : X → Submodule F (Maps F)} {Z : X → Submodule F H}
  {G : X → Vec 8 F →ₗ[F] H →ₗ[F] F} {k : Degrees ι}

def intoBundle (W : X → Space F) (A : X → Three → Vec 8 F) (U : X → Space F) :=
  fun t => intoSpace (W t) (A t) (U t)

def radicals (W : X → Space F) (A : X → Three → Vec 8 F) :=
  fun t => radicalB (W t) (A t)

def mapPair (A : X → Three → Vec 8 F) (G : X → Vec 8 F →ₗ[F] H →ₗ[F] F)
    (t : X) : Maps F →ₗ[F] Vec 8 F →ₗ[F] H →ₗ[F] F :=
  (LinearMap.llcomp F (Vec 8 F) (Vec 8 F) (H →ₗ[F] F) (G t)).comp (unpack (A t))

theorem mapPair_apply (t : X) (T : Maps F) (a : Vec 8 F) (b : H) :
    mapPair A G t T a b = G t (unpack (A t) T a) b := rfl

namespace Volume
variable (h : Volume B W A p q x z u v w)
include h

theorem test (hy : ∀ t, Y t ≤ intoBundle W A U t) (hg : PairRegular B G U Z k) :
    RegularTest (E := Maps F) B Y W Z (-(x+z)-k) (mapPair A G) := by
  intro t i j l T a b hT ha hb
  have hh := h.read (T := T) (g := i)
    ⟨hT.1,hT.2.mono fun y he => (hy y he).1⟩ ha
  have hm : act (readMap A T) a ∈ fibers B U t (j+(i-(x+z))) :=
    ⟨hh,(hT.2.and ha.2).mono fun y he => (hy y he.1).2 _ he.2⟩
  rw [show i + (j+l+ (-(x+z)-k)) = j+(i-(x+z))+l-k by abel]
  exact hg hm hb

theorem polar_test (V : X → Space F) :
    RegularTest (E := Maps F) B (allMaps (Vec 8 F) A) W V (-(x+z))
      (mapPair A (fun _ => zornPolarForm)) := by
  have hh := h.test (Y := allMaps (Vec 8 F) A)
    (U := fun _ => ⊤) (fun _ _ h => ⟨h,fun _ _ => trivial⟩)
    (constant_pair B _ V zornPolarForm)
  rwa [sub_zero] at hh

theorem right_test :
    RegularTest (E := Maps F) B (intoBundle W A (prevKernel ∘ q)) W W (-(x+z)-z)
      (mapPair A (beta ∘ q)) := by
  refine h.test (fun t => le_rfl) ?_
  intro t g l a b ha hb
  exact regular_beta h.geometry.qPoint (h.rq t) ha
    (on_sub (V := nextKernel ∘ q) (fun y => (h.flag y).right) hb)

theorem radical_le (h₂ : (2:F) ≠ 0) (t : X) :
    radicals W A t ≤ intoBundle W A (prevKernel ∘ q) t :=
  fun _ ht => ⟨ht.1,((align_iff (h.flag t) h₂).mp ht.2).1⟩

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
