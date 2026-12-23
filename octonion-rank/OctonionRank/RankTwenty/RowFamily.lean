module

public import OctonionRank.RankTwenty.TwoCharacter

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ} {S : Set X} {o : X}
  {g h k r e : Γ} {d : Three → Γ} {j : Three}
  {P Q : System B (Vec 3 F)} {s : X → Cols F} {u v w z : X → Vec 3 F}

variable {A : X → Three → Vec 8 F} {Y : X → Space F} {m : Three → Γ}
  {T : X → Maps F}


theorem row_lines (hf : HasLines B (allMaps F A) (pairDegree m))
    (ha : ∀ y, LinearIndependent F (A y)) :
    LineFactors (rowSystem B A) (pairDegree m) :=
  hf.local_factors (z := fun y => assemble (A y)) (fun y => values_assemble (ha y))
    (fun _ v => ⟨v,rfl⟩) (fun y _ hv => assemble_values (ha y) hv)

theorem row_coherent [Finite σ] (B : Cone F Γ X σ) (A : X → Three → Vec 8 F) :
    (rowSystem B A).Coherent :=
  by
    have h := (fibers_coherent (E := Row F) B (allMaps F A)).range (fun y => values (A y))
    exact h

theorem diagram_nice [Finite σ] (hf : LineFactors (rowSystem B A) (pairDegree m))
    (d : Three → Γ) (r : Γ) (s : X → Cols F) :
    (diagram (rowSystem B A) d r s).Nice :=
  ⟨diagonal_coherent _ _,(row_coherent B A).shift r,
    (diagonal_factors _ _).free,(hf.shift r).free⟩

theorem on_fibers [FiniteDimensional F E] {U : X → Submodule F E} {v : X → E}
    (hu : Bundled B U) (hv : RegV B o g v) (hs : ∀ y ∈ S, v y ∈ U y) :
    (fibers B U).OnSet S o g v := by
  obtain ⟨L,hL,he⟩ := hu.retraction o
  have hr := hL.eval hv
  rw [zero_add] at hr
  exact ⟨_,⟨hr,he.mono fun _ h => h.1 _⟩,he.mono fun y h hy => h.2 _ (hs y hy)⟩

theorem on_pushed (hu : Bundled B (allMaps (Vec 8 F) A)) (ht : RegV B o g T)
    (hs : ∀ y ∈ S, T y ∈ allMaps (Vec 8 F) A y) (l : Form F) :
    (rowSystem B A).OnSet S o g (fun y => values (A y) (pushPack l (T y))) := by
  obtain ⟨v,hv,he⟩ := on_fibers (E := Maps F) hu ht hs
  have hp : (fun y => pushPack l (v y)) ∈ fibers B (allMaps F A) o g :=
    ⟨hv.1.linear (pushPack l),hv.2.mono fun _ h => push_mem _ h⟩
  refine ⟨_,System.mem_range.mpr ⟨_,hp,EventuallyEq.rfl⟩,?_⟩
  filter_upwards [he] with y hy hi
  rw [act_apply,hy hi]

theorem Adapted.diagram_contracts (ha : Adapted B o Y A m)
    (hs : OnCols (rowSystem B A) S o d s) (hn : ¬ Short (s o)) (r : Γ) :
    (diagram (rowSystem B A) d r s).Contracts S o 0 (total d-(total m+total m)) := by
  unfold Short at hn
  push Not at hn
  obtain ⟨i,z,hn⟩ := hn
  obtain ⟨v,hv,rfl⟩ := ha.can_replace z
  exact hs.contracts ha.detGrade (OnSet.of_mem hv) hn r

end Triality

end
end OctonionRank.RankTwenty.Hilbert
