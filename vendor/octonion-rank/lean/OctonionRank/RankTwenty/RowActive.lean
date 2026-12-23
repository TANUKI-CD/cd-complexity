module

public import OctonionRank.RankTwenty.RowPlane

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

open Board Hilbert.System Initial
variable {a b c : Factors F}

open TwoStep
variable {R H : X → Submodule F (Maps F)} {S : Set (Site X (Maps F))}


abbrev ActivePoint (X F : Type*) [Field F] := X × Cone.Punctured (Maps F)
def activeMap (t : ActivePoint X F) := t.2.1

def leftMatch (W : X → Space F) (A : X → Three → Vec 8 F) (a b : Factors F) :
    Set (ActivePoint X F) :=
  {t | activeMap t ∈ allMaps (Vec 8 F) A t.1 ∧
    Parallel (W t.1) LinearMap.id (unpack (A t.1) (activeMap t)) a b}

def rightMatch (W : X → Space F) (A : X → Three → Vec 8 F) (c a : Factors F) :
    Set (ActivePoint X F) :=
  {t | activeMap t ∈ allMaps (Vec 8 F) A t.1 ∧
    Parallel (W t.1) (unpack (A t.1) (activeMap t)) LinearMap.id c a}

theorem match_start (hs : S ⊆ allPairs A) :
    (start (E := Maps F)) ⁻¹' support W A a b c S ⊆ leftMatch W A a b :=
  fun _ h => ⟨(hs h.1).1,h.2.ab⟩

theorem match_finish (hs : S ⊆ allPairs A) :
    (finish (E := Maps F)) ⁻¹' support W A a b c S ⊆ rightMatch W A c a :=
  fun _ h => ⟨(hs h.1).2,h.2.ca⟩

theorem plus_base (d g : Degrees ι) :
    Board.plus d (g,0) = baseDeg ι g := by
  change enlarge ι (g-(0:ℤ) • d,0) = _
  rw [zero_smul,sub_zero]
  rfl

def mapDeg (d : Degrees ι) := fiberDeg ι - baseDeg ι d

theorem plus_one (d : Degrees ι) : Board.plus d (0,1) = mapDeg d := by
  change enlarge ι (0-(1:ℤ) • d,1) = enlarge ι (0,1) - enlarge ι (d,0)
  rw [← map_sub,Prod.mk_sub_mk,sub_zero,one_smul]

set_option maxHeartbeats 60000 in
theorem active_regular (B : Cone F (Degrees ι) X σ) (o : ActivePoint X F) :
    RegV (activeCone B) o (fiberDeg ι) activeMap := by
  have hh := B.extend_vector (E := Maps F) (mapBasis F)
    (Prod.fst : ActivePoint X F → X) activeMap o
  exact hh

namespace Volume
variable (h : Volume B W A p q x z u v w)
include h

theorem active_flag : Volume (activeCone B) (W ∘ Prod.fst) (A ∘ Prod.fst)
    (p ∘ Prod.fst) (q ∘ Prod.fst) (baseDeg ι x) (baseDeg ι z)
    (baseDeg ι u) (baseDeg ι v) (baseDeg ι w) := by
  have he := h.pull (B.extend_base (E := Maps F) (mapBasis F)
    (Prod.fst : ActivePoint X F → X) activeMap)
  exact he

theorem active_injects (hl : Law a b c) (hm : Floor a b c 10)
    {t : ActivePoint X F} (ht : t ∈ leftMatch W A a b) :
    Injects (W t.1) (unpack (A t.1) (activeMap t)) := by
  exact ht.2.injects hl hm (by simpa using (h.flag t.1).sing) (fun _ _ _ _ e => e)
    (((h.basis t.1).nonzero ht.1).mp t.2.2)

theorem active_image (h₂ : (2:F) ≠ 0) (hl : Law a b c)
    {t : ActivePoint X F} (ht : t ∈ leftMatch W A a b) :
    (W t.1).map (unpack (A t.1) (activeMap t)) ≤ prevKernel (q t.1) :=
  (ht.2.aligned hl).right h₂ (x := p t.1) (by simpa using h.flag t.1)

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
