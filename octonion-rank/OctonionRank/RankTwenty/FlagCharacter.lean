module

public import OctonionRank.RankTwenty.FlagImage

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter Hilbert.System
variable {Y H ρ : Type*} [AddCommGroup H] [Module F H] {φ : Y → X} {w : X → V}
variable {U W : X → Submodule F E} {A : X → Submodule F V} {r s : ℕ}


variable {τ : Type*} {q : ρ → ℤ} {D : ρ → Degrees ι} {a b : X → ρ → E} {G : Finset ρ} {j : ρ}
variable [Finite ι] [Finite σ] [IsAlgClosed F] [FiniteDimensional F E]

namespace HasLines
variable [Fintype ρ] [Fintype τ] {D' : τ → Degrees ι}
    (hU : HasLines B U D) (hb : B.Complete)
include hU

omit [Finite ι] [Finite σ] [IsAlgClosed F] [FiniteDimensional F E] [DecidableEq ι] in
theorem dim (x : X) : finrank F (U x) = Fintype.card ρ := by
  obtain ⟨_,_,h,rfl⟩ := hU
  exact h.dim _

omit [Finite σ] [IsAlgClosed F] [FiniteDimensional F E] in
theorem family (h : B.Complete) : Family B U (Fintype.card ρ) := by
  obtain ⟨_,_,hp,rfl⟩ := hU
  exact hp.family h

include hb

theorem chi : (fibers B U).chi = twist (∑ j, t (D j)) B.polyIndex := by
  obtain ⟨_,_,hp,rfl⟩ := hU
  exact hp.chi hb

theorem same (hU' : HasLines B U D') :
    ∑ j, project B.polyIndex (t (D j)) = ∑ j, project B.polyIndex (t (D' j)) := by
  rw [← map_sum,← map_sum,project_twist,← hU.chi hb,← hU'.chi hb]

theorem constant (P : Submodule F E) (he : ∀ y, U y = P) (hd : finrank F P = r) :
    ∑ j, project B.polyIndex (t (D j)) = r := by
  obtain ⟨_,_,hp,rfl⟩ := hU
  rw [← map_sum]
  exact hp.constant hb P he hd

theorem square (he : finrank F E = Fintype.card ρ) :
    ∑ j, (project B.polyIndex (t (D j)))^2 = Fintype.card ρ := by
  classical
  let _ := LinearOrder.lift' (Fintype.equivFin ρ) (Fintype.equivFin ρ).injective
  obtain ⟨_,_,hp,rfl⟩ := hU
  exact hp.squares hb he

omit hU in
theorem line_eq {l l' : Degrees ι} (h : HasLines B (ray F u) (fun _ : Unit => l))
    (h' : HasLines B (ray F u) (fun _ : Unit => l')) :
    bundle B.polyIndex l = bundle B.polyIndex l' := by
  apply Units.ext
  simpa [project_t] using h.same hb h'

end HasLines

end
end OctonionRank.RankTwenty.Hilbert
