module

public import OctonionRank.RankTwenty.NineteenAcross

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Board
variable {I J ι κ τ : Type*} {W : I → Submodule F E} {U : J → Submodule F E}
  {B : Cone F (Degrees ι) I σ} {C : Cone F (Degrees κ) J τ}
  {k : J ≃ I} {K : Degrees ι ≃+ Degrees κ}
  {P Q : System B (E → V)} {R S : System C (E → V)}
  {φ : Total U → Total W} {ψ : Total W → Total U}
  {L : Total U → Module.End F V} {N : Total W → Module.End F V}

structure Over (k : J ≃ I) (φ : Total U → Total W) : Prop where
  base : ∀ z, (φ z).1.1 = k z.1.1
  zero : ∀ y, φ (originAt U y) = originAt W (k y)

def onFiber (φ : Total U → Total W) (L : Total U → Module.End F V)
    (y : J) : Module.End F (E → V) := by
  classical
  exact {
    toFun w v := if h : v ∈ U y then L ⟨(y,v),h⟩ (w (φ ⟨(y,v),h⟩).1.2) else 0
    map_add' w u := by
      funext v
      simp only [Pi.add_apply,map_add]
      split
      · rfl
      exact (zero_add _).symm
    map_smul' r w := by
      funext v
      simp only [Pi.smul_apply,map_smul,RingHom.id_apply]
      split
      · rfl
      exact (smul_zero _).symm }

theorem onFiber_in (φ : Total U → Total W) (L : Total U → Module.End F V)
    (w : E → V) {y : J} {v : E} (h : v ∈ U y) :
    onFiber φ L y w v = L ⟨(y,v),h⟩ (w (φ ⟨(y,v),h⟩).1.2) := by
  classical
  exact dite_eq_left h

theorem onFiber_out (φ : Total U → Total W) (L : Total U → Module.End F V)
    (w : E → V) {y : J} {v : E} (h : v ∉ U y) : onFiber φ L y w v = 0 := by
  classical
  exact dite_eq_right h

theorem Over.eval (ho : Over k φ) (L : Total U → Module.End F V) (w : I → E → V) (z : Total U) :
    transform k (onFiber φ L) w z.1.1 z.1.2 = L z (restrictFiber W w (φ z)) := by
  change onFiber φ L z.1.1 (w (k z.1.1)) z.1.2 = _
  rw [onFiber_in _ _ _ z.2,restrictFiber,ho.base]

theorem Over.restrict (ho : Over k φ) (L : Total U → Module.End F V) (w : I → E → V) :
    restrictFiber U (transform k (onFiber φ L) w) = across φ L (restrictFiber W w) :=
  funext (ho.eval L w)

theorem Over.cancel (ho : Over k φ) (hp : Over k.symm ψ)
    (hi : Function.LeftInverse ψ φ) (hc : ∀ z v, L z (N (φ z) v) = v)
    (u : J → E → V) (hu : ∀ y v, v ∉ U y → u y v = 0) :
    transform k (onFiber φ L) (transform k.symm (onFiber ψ N) u) = u := by
  funext y v
  by_cases h : v ∈ U y
  · let z : Total U := ⟨(y,v),h⟩
    exact (ho.eval _ _ z).trans (by rw [hp.restrict,across_apply,hi z,hc]; rfl)
  exact (onFiber_out _ _ _ h).trans (hu y v h).symm

end Board

end
end OctonionRank.RankTwenty.Hilbert
