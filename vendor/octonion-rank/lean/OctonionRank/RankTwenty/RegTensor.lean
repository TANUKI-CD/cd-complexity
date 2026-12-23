module

public import OctonionRank.RankTwenty.RegVector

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

theorem Reg.sum_fn {s : Finset ρ} {p : X → ρ → F}
    (hp : ∀ j ∈ s, Reg B x g (fun y => p y j)) :
    Reg B x g (fun y => ∑ j ∈ s, p y j) := by
  have h := Reg.sum hp
  exact h.congr (EventuallyEq.of_eq (funext fun y => Finset.sum_apply _ _ _))

theorem Reg.prod_fn {s : Finset ρ} {p : X → ρ → F} {d : ρ → Γ}
    (hp : ∀ j ∈ s, Reg B x (d j) (fun y => p y j)) :
    Reg B x (∑ j ∈ s, d j) (fun y => ∏ j ∈ s, p y j) := by
  have h := Reg.prod hp
  exact h.congr (EventuallyEq.of_eq (funext fun y => Finset.prod_apply _ _ _))

namespace RegV

theorem sum_fn {s : Finset ρ} {p : X → ρ → E} (hp : ∀ j ∈ s, RegV B x g (fun y => p y j)) :
    RegV B x g (fun y => ∑ j ∈ s, p y j) := by
  have h := sum hp
  exact h.congr (EventuallyEq.of_eq (funext fun y => Finset.sum_apply _ _ _))

theorem basis {α : Type*} [Fintype α] (e : Basis α F E)
    (h : ∀ i, Reg B x g (fun y => e.coord i (u y))) : RegV B x g u := by
  have he : u = ∑ i, (fun y => e.coord i (u y)) • (fun _ : X => e i) := by
    funext y
    rw [Finset.sum_apply]
    exact (e.sum_repr _).symm
  rw [he]
  apply sum
  intro i _
  simpa only [add_zero] using smul (h i) (const (e i))

theorem pi {α : Type*} [Finite α] {v : X → α → F} :
    RegV B x g v ↔ ∀ i, Reg B x g (fun y => v y i) := by
  classical
  let _ := Fintype.ofFinite α
  refine ⟨fun h i => h (LinearMap.proj i),fun h => ?_⟩
  apply basis (Pi.basisFun F α)
  simpa using h

theorem bilinear [FiniteDimensional F E] (hu : RegV B x g u)
    (hw : RegV B x h w) (l : E →ₗ[F] V →ₗ[F] H) :
    RegV B x (g+h) (fun y => l (u y) (w y)) := by
  let e := finBasis F E
  have he : (fun y => l (u y) (w y)) =
      ∑ i, (fun y => e.coord i (u y)) • (fun y => l (e i) (w y)) := by
    funext y
    rw [Finset.sum_apply]
    calc
      l (u y) (w y) = l (∑ i, e.repr (u y) i • e i) (w y) := by rw [e.sum_repr]
      _ = _ := by rw [map_sum,LinearMap.sum_apply]; simp only [map_smul]; rfl
  rw [he]
  exact sum (fun i _ => smul (hu (e.coord i)) (hw.linear _))

theorem apply [FiniteDimensional F V] {p : X → V →ₗ[F] H}
    (hp : ∀ v, RegV B x g (fun y => p y v)) (hw : RegV B x h w) :
    RegV B x (g+h) (fun y => p y (w y)) := by
  let e := finBasis F V
  have he : (fun y => p y (w y)) =
      ∑ i, (fun y => e.coord i (w y)) • (fun y => p y (e i)) := by
    funext y
    rw [Finset.sum_apply]
    calc
      p y (w y) = p y (∑ i, e.repr (w y) i • e i) := by rw [e.sum_repr]
      _ = _ := by rw [map_sum]; simp only [map_smul]; rfl
  rw [he,add_comm]
  exact sum (fun i _ => smul (hw (e.coord i)) (hp _))
end RegV

end
end OctonionRank.RankTwenty.Hilbert
