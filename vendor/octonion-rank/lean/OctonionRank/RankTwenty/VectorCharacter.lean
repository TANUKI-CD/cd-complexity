module

public import OctonionRank.RankTwenty.VectorFlag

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

theorem regular_chi (hb : B.Complete) : (regular B).chi = B.polyIndex :=
  models.chi_eq (P := regular B) (fun _ _ _ => Iff.rfl) hb B.forms_fg

theorem twist_left_add (a b : Twists Γ) (T : Index Γ) :
    twist (a+b) T = twist a T + twist b T := by
  apply LinearMap.ext
  intro r
  rw [twist_apply,add_mul,map_add]
  rfl

theorem twist_left_zero (T : Index Γ) : twist 0 T = 0 := by
  apply LinearMap.ext
  intro r
  rw [twist_apply,zero_mul,map_zero]
  rfl

namespace Filtered
variable [Fintype ρ] (p : Filtered B q D a)
include p

theorem step [DecidableEq ρ] (hb : B.Complete) (hs : Down q G)
    (hj : j ∈ G) (hm : ∀ k ∈ G, q k ≤ q j) :
    (fibers B (subflag F a G)).chi = twist (t (D j)) B.polyIndex +
      (fibers B (subflag F a (G.erase j))).chi := by
  obtain ⟨l,hl⟩ := p.coordinates
  let φ := fun y => (LinearMap.proj j).comp (l y)
  have h : (fibers B (subflag F a G)).kernel φ =
      fibers B (subflag F a (G.erase j)) := by
    ext x g u
    rw [mem_kernel,mem_fibers,mem_fibers]
    constructor
    · rintro ⟨⟨hu,he⟩,hh⟩
      exact ⟨hu,(he.and hh).mono fun y h => ((hl y).erase h.1).mpr h.2⟩
    rintro ⟨hu,he⟩
    have hk : (↑(G.erase j) : Set ρ) ⊆ G := Finset.coe_subset.mpr (Finset.erase_subset _ _)
    exact ⟨⟨hu,he.mono fun _ h => part_mono hk h⟩,he.mono fun y h =>
      ((hl y).erase (part_mono hk h)).mp h⟩
  have hh := (fibers_coherent B (subflag F a G)).rank hb φ
  rw [h,show (fibers B (subflag F a G)).range φ = _ from p.quotient hl hs hm hj,
    (regular_coherent B).chi_shift hb,regular_chi hb] at hh
  exact hh.symm

theorem part_chi (hb : B.Complete) (hs : Down q G) :
    (fibers B (subflag F a G)).chi = twist (∑ j ∈ G, t (D j)) B.polyIndex := by
  classical
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    rcases G.eq_empty_or_nonempty with rfl|h
    · have he : subflag F a ∅ = fun _ => ⊥ := by
        funext y
        simp [subflag,part]
      rw [Finset.coe_empty,he,fibers_bot,chi_zero hb,Finset.sum_empty,twist_left_zero]
    obtain ⟨j,hj,hm⟩ := G.exists_max_image q h
    rw [p.step hb hs hj hm,ih (G.erase j) (Finset.erase_ssubset hj) (hs.erase hm),
      ← twist_left_add,Finset.add_sum_erase G (fun j => t (D j)) hj]

theorem chi (hb : B.Complete) :
    (fibers B (totalSpace F a)).chi = twist (∑ j, t (D j)) B.polyIndex := by
  have he : subflag F a Set.univ = totalSpace F a :=
    funext fun y => part_univ _ _
  simpa only [Finset.coe_univ,he] using
    p.part_chi hb (G := Finset.univ) (by rw [Finset.coe_univ]; exact down_univ _)

end Filtered

end
end OctonionRank.RankTwenty.Hilbert
