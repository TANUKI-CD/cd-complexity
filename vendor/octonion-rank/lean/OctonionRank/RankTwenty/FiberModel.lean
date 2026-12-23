module

public import OctonionRank.RankTwenty.FiberTransform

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

variable {Δ α β : Type*} [AddCommGroup Δ]
  {D : Cone F Γ (Total W) α} {T : Cone F Δ (Total U) β}
  {p q : System D V} {r s : System T V}
  {m : Degrees ι → Γ} {n : Degrees κ → Δ} {d : Δ} {b : Γ} {A : Γ →+ Δ} {A' : Δ →+ Γ}

def Represents (P : System B (E → V)) (p : System D V) (m : Degrees ι → Γ) :=
  ∀ ⦃i g u⦄, u ∈ P i g ↔ Vanishes B W i u ∧ restrictFiber W u ∈ p (originAt W i) (m g)

theorem Represents.vanishes (hp : Represents P p m) {g : Degrees ι} {u : I → E → V}
    (hu : P.Everywhere g u) : ∀ y v, v ∉ W y → u y v = 0 :=
  fun y => Cone.at_point (hp.mp (hu y)).1

theorem Represents.carries (hp : Represents P p m) (hr : Represents R r n)
    (ho : Over k φ) (he : ∀ g, A (m g) - d = n (K g)) (ha : Pulls φ A d L p r) :
    Carries k K (onFiber φ L) P R := by
  intro g u hu j
  apply (hr (i := j) (g := K g) (u := transform k (onFiber φ L) u)).mpr
  refine ⟨Eventually.of_forall fun y v h => onFiber_out _ _ _ h,?_⟩
  have hh : restrictFiber W u ∈ p (φ (originAt U j)) (m g) := by
    rw [ho.zero]
    exact (hp.mp (hu _)).2
  rw [ho.restrict,← he]
  exact ha hh

def identification (hp : Represents P p m) (hq : Represents Q q m)
    (hr : Represents R r n) (hs : Represents S s n) (ho : Over k φ) (ht : Over k.symm ψ)
    (hi : Function.LeftInverse ψ φ) (hi' : Function.LeftInverse φ ψ)
    (he : ∀ g, A (m g) - d = n (K g)) (he' : ∀ g, A' (n g) - b = m (K.symm g))
    (ha : Pulls φ A d L p r) (hb : Pulls φ A d L q s)
    (ha' : Pulls ψ A' b N r p) (hb' : Pulls ψ A' b N s q)
    (hc : ∀ z v, L z (N (φ z) v) = v) (hc' : ∀ t v, N t (L (ψ t) v) = v) :
    Identifies k K P Q R S where
  go := onFiber φ L
  back := onFiber ψ N
  top := hp.carries hr ho he ha
  bot := hq.carries hs ho he hb
  top' := hr.carries hp ht he' ha'
  bot' := hs.carries hq ht he' hb'
  id := fun _ u hu => ht.cancel ho hi' hc' u (hp.vanishes hu)
  id' := fun _ u hu => ho.cancel ht hi hc u (hr.vanishes hu)

end Board

end
end OctonionRank.RankTwenty.Hilbert
