module

public import OctonionRank.RankTwenty.TripleOrder

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
variable {X ι ρ τ : Type*} {B : Cone F Γ X σ} {r s : ℕ} {x : X}
  {U W : X → Submodule F E} {P : X → Submodule F V} {g d e : Γ}
  {H : Type*} [AddCommGroup H] [Module F H]
  {p : X → E →ₗ[F] V} {q : X → V →ₗ[F] H}

def columnMap (l : Module.Dual F E) : V →ₗ[F] E →ₗ[F] V :=
  LinearMap.mk₂ F (fun v a => l a • v)
    (fun _ _ _ => smul_add ..) (fun _ _ _ => smul_comm ..)
    (fun _ _ _ => by rw [map_add,add_smul]) (fun _ _ _ => by rw [map_smul,smul_assoc])

theorem RegV.operator [FiniteDimensional F E]
    (h : ∀ a : E, RegV B x g (fun y => p y a)) : RegV B x g p := by
  let b := finBasis F E
  have he : p = ∑ j, fun y => columnMap (b.coord j) (p y (b j)) := by
    funext y
    ext a
    rw [Finset.sum_apply,LinearMap.sum_apply]
    exact (show p y a = ∑ j, b.repr a j • p y (b j) from by
      conv_lhs => rw [← b.sum_repr a]
      rw [map_sum]; simp only [map_smul])
  rw [he]
  exact RegV.sum (fun j _ => (h _).linear _)

theorem RegV.eval [FiniteDimensional F E] {u : X → E}
    (hp : RegV B x d p) (hu : RegV B x g u) :
    RegV B x (d+g) (fun y => p y (u y)) :=
  RegV.apply (fun a => hp.linear (LinearMap.applyₗ a)) hu

theorem RegV.pair_eval [FiniteDimensional F E] [FiniteDimensional F V]
    {f : X → E →ₗ[F] V →ₗ[F] H} {u : X → E} {v : X → V}
    (hf : RegV B x d f) (hu : RegV B x g u) (hv : RegV B x e v) :
    RegV B x (d+g+e) (fun y => f y (u y) (v y)) := (hf.eval hu).eval hv

def AtMap (B : Cone F Γ X σ) (x : X) (U : X → Submodule F E) (d : Γ) (p : X → E →ₗ[F] V) :=
  ∀ ⦃g u⦄, u ∈ fibers B U x g → RegV B x (g+d) (act p u)

theorem RegularMap.atPoint (hp : RegularMap B U d p) (x : X) :
    AtMap B x U d p := fun _ _ hu => hp hu

theorem AtMap.congr {p' : X → E →ₗ[F] V} (hp : AtMap B x U d p)
    (h : ∀ᶠ y in B.near x, ∀ v ∈ U y, p y v = p' y v) : AtMap B x U d p' := by
  intro k v hv
  exact (hp hv).congr ((h.and hv.2).mono fun y hy => hy.1 _ hy.2)

end
end OctonionRank.RankTwenty.Hilbert
