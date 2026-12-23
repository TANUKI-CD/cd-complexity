module

public import OctonionRank.RankTwenty.ConeFamily

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {X Y ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {φ : Y → X} {v : Y → E} {o : Y}
  {U : X → Submodule F E} {r : ℕ}

variable {g : Degrees ι} {u : X → E} {x : X} {S : Set X}

theorem Family.image [Finite ι] [DecidableEq ι] {s : ℕ} {p : X → E →ₗ[F] V}
    (h : Family B U r) (hb : B.Complete) (hp : RegularMap B U g p)
    (hd : ∀ x, finrank F (images U p x) = s) : Family B (images U p) s := by
  refine ⟨hd,fun x => ?_⟩
  obtain ⟨f,hf,he⟩ := hb.unit x (-g)
  exact hp.gen_image h.gen x hf he

namespace Cone

def bare (F : Type*) [Field F] : Cone F (Degrees Unit) (Punctured (Vec 8 F)) (Fin 8) :=
  ⟨fun _ => axis (), fun j x => x.1 j⟩

theorem bare_complete (F : Type*) [Field F] : (bare F).Complete := by
  refine ⟨fun _ => ⟨(),rfl⟩,fun x i => ?_,?_⟩
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp x.property
    exact ⟨j,rfl,hj⟩
  intro a hv _
  obtain ⟨j,_,hj⟩ := hv ()
  exact ⟨⟨a,fun he => hj (congrFun he j)⟩,rfl⟩

theorem bare_regular (x : Punctured (Vec 8 F)) :
    RegV (bare F) x (axis ()) Subtype.val :=
  RegV.pi.mpr fun i => reg_coord (bare F) x i

def quadricSet (F : Type*) [Field F] : Set (Punctured (Vec 8 F)) :=
  {x | zornNorm x.1 = 0}

abbrev Quadric (F : Type*) [Field F] := ↥(quadricSet F)

def quadric (F : Type*) [Field F] := (bare F).sectionAtSet (quadricSet F)

def tip (x : Quadric F) := x.1.1

theorem tip_point (x : Quadric F) : Point (tip x) := ⟨x.1.property,x.property⟩

theorem tip_reg (x : Quadric F) : RegV (quadric F) x (axis ()) tip :=
  (bare_regular x.1).along (φ := Subtype.val)

theorem quadric_complete (h₂ : (2:F) ≠ 0) : (quadric F).Complete := by
  have hc : (bare F).Closed (quadricSet F) := by
    have he : quadricSet F = {x : Punctured (Vec 8 F) | zornPolarForm x.1 x.1 = 0} := by
      ext x
      change zornNorm x.1 = 0 ↔ zornPolar x.1 x.1 = 0
      rw [zornPolar_self,mul_eq_zero,or_iff_right h₂]
    rw [he]
    exact closed_zero fun x => (bare_regular x).bilinear (bare_regular x) zornPolarForm
  exact hc.complete (bare_complete F)

end Cone

end
end OctonionRank.RankTwenty.Hilbert
