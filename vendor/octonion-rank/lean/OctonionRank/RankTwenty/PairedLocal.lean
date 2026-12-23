module

public import OctonionRank.RankTwenty.PairedOrder

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter
variable {Y H ρ : Type*} [AddCommGroup H] [Module F H] {φ : Y → X} {w : X → V}

open Hilbert.System
variable {τ : Type*} {r : ρ → ℤ} {d : ρ → Γ} {a b : X → ρ → E} {s : Set ρ} {j : ρ}

variable {p : X → E →ₗ[F] V →ₗ[F] F} {U : X → Submodule F E} {P Q : X → Submodule F V}
  {k : Γ} {c : X → τ → V}

def PairRegular (B : Cone F Γ X σ) (p : X → E →ₗ[F] V →ₗ[F] F)
    (U : X → Submodule F E) (P : X → Submodule F V) (k : Γ) :=
  ∀ ⦃x g h u v⦄, u ∈ fibers B U x g → v ∈ fibers B P x h →
    Reg B x (g+h-k) (fun y => p y (u y) (v y))

theorem sum_single [Fintype ρ] [DecidableEq ρ] (u : ρ → F) :
    ∑ j, u j • Pi.single j (1:F) = u := by
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem sum_on_dual [Fintype ρ] [DecidableEq ρ] (u : ρ → F) (l : (ρ → F) →ₗ[F] (ρ → F))
    (i : ρ) : ∑ j, l (Pi.single j 1) i * u j = l u i := by
  have h := congrArg (fun v => l v i) (sum_single u)
  simpa only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm] using h

variable [Fintype ρ] [DecidableEq ρ]

theorem regular_pair_lifts {v : X → ρ → V}
    (hp : PairRegular B p U P k) (ha : ∀ j, (fun y => a y j) ∈ fibers B U x (d j))
    (hv : ∀ j, (fun y => v y j) ∈ fibers B P x 0)
    (he : PairedBasis (p x) (P x) (a x) (v x)) :
    ∃ w : X → ρ → V, RegularColumns B x (fun i => k-d i) w ∧
      ∀ᶠ y in B.near x, PairedBasis (p y) (P y) (a y) (w y) := by
  let m : X → ρ → ρ → F := fun y i j => p y (a y i) (v y j)
  have hm : RegularColumns B x (fun i => d i-k) m := by
    intro i
    apply RegV.pi.mpr
    intro j
    simpa only [add_zero] using hp (ha i) (hv j)
  have hi : DualTo (LinearMap.id (R := F) (M := ρ → F)) (m x) := by
    intro i
    ext j
    rw [id_apply,Pi.single_apply]
    exact (he.single i j).trans (by split_ifs <;> first | rfl | grind)
  obtain ⟨l,hl,hf⟩ := hm.dual hi.independent
  let w := fun y i => ∑ j, l y (Pi.single j 1) i • v y j
  have hc : RegularColumns B x (fun i => k-d i) w := by
    intro i
    apply RegV.sum_fn
    intro j _
    have hh := RegV.smul (hl (RegV.const (Pi.single j 1)) i) (hv j).1
    simp only [zero_sub,neg_sub,add_zero] at hh
    exact hh
  have hv' : ∀ᶠ y in B.near x, ∀ j, v y j ∈ P y := eventually_all.mpr fun j => (hv j).2
  refine ⟨w,hc,?_⟩
  filter_upwards [hf,hv'] with y hy hy'
  refine ⟨fun i => Submodule.sum_mem _ fun j _ => (P y).smul_mem _ (hy' j),?_⟩
  intro i
  ext j
  rw [pairMap_apply]
  dsimp only [w]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  rw [sum_on_dual (m y j) (l y) i,hy.single,Pi.single_apply]
  split_ifs <;> first | rfl | grind

theorem PairRegular.local_pair [FiniteDimensional F V] (hp : PairRegular B p U P k)
    (hn : ∀ x, PerfectMod (p x) (U x) (P x) (Q x)) (hg : ∀ y, GeneratedAt B P y)
    (ha : RegularColumns B x d a) (hi : LinearIndependent F (a x))
    (hs : ∀ᶠ y in B.near x, Submodule.span F (Set.range (a y)) = U y) :
    ∃ w : X → ρ → V, RegularColumns B x (fun i => k-d i) w ∧
      ∀ᶠ y in B.near x, PairedBasis (p y) (P y) (a y) (w y) := by
  have hx := Cone.at_point hs
  obtain ⟨b,hb⟩ := (hn x).basis hx hi
  choose v hv he using fun i => hg x _ (hb.mem i)
  refine regular_pair_lifts (a := a) (v := fun y i => v i y) hp (fun i => ⟨ha i,?_⟩) hv ?_
  · filter_upwards [hs] with y hy
    rw [← hy]
    exact Submodule.subset_span (Set.mem_range_self _)
  rwa [funext he]

end
end OctonionRank.RankTwenty.Hilbert
