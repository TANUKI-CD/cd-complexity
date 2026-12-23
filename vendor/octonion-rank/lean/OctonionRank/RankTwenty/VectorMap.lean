module

public import OctonionRank.RankTwenty.VectorFamily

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

variable {U W : X → Submodule F E} {A : X → Submodule F V} {r : ℕ}

variable {p : X → E →ₗ[F] V} {d : Γ}
open Hilbert.System

def RegularMap (B : Cone F Γ X σ) (U : X → Submodule F E) (d : Γ) (p : X → E →ₗ[F] V) :=
  ∀ ⦃x g u⦄, u ∈ fibers B U x g → RegV B x (g+d) (act p u)

def images (U : X → Submodule F E) (p : X → E →ₗ[F] V) :=
  fun y => (U y).map (p y)

def nulls (U : X → Submodule F E) (p : X → E →ₗ[F] V) :=
  fun y => U y ⊓ (p y).ker

theorem regularMap_of_const [FiniteDimensional F E]
    (hp : ∀ x a, RegV B x d (fun y => p y a)) (U : X → Submodule F E) :
    RegularMap B U d p := by
  intro x g u hu
  rw [add_comm]
  exact RegV.apply (hp x) hu.1

theorem regularMap_const (B : Cone F Γ X σ) (U : X → Submodule F E) (l : E →ₗ[F] V) :
    RegularMap B U 0 (fun _ => l) := by
  intro x g u hu
  rw [add_zero]
  exact hu.1.linear l

namespace RegularMap
variable (hp : RegularMap B U d p)
include hp

theorem local_basis [FiniteDimensional F V] (hu : ∀ y, GeneratedAt B U y)
    (hd : ∀ y, finrank F (images U p y) = r) (x : X) :
    ∃ e : X → Fin r → E, RegularColumns B x (fun _ => 0) e ∧
      RegularColumns B x (fun _ => d) (fun y j => p y (e y j)) ∧
      LinearIndependent F (fun j => p x (e x j)) ∧
      ∀ᶠ y in B.near x, (∀ j, e y j ∈ U y) ∧
        Submodule.span F (Set.range fun j => p y (e y j)) = images U p y := by
  obtain ⟨a,hi,ha⟩ := independent_basis _ (hd x)
  have ht (j : Fin r) : ∃ u ∈ fibers B U x 0, p x (u x) = a j := by
    obtain ⟨b,hb,h⟩ := ha j
    obtain ⟨u,hu,rfl⟩ := hu x b hb
    exact ⟨u,hu,h⟩
  choose f hf he using ht
  let e := fun y j => f j y
  let l := fun y j => p y (e y j)
  have h : RegularColumns B x (fun _ => d) l := by
    intro j
    have h := hp (hf j)
    rw [zero_add] at h
    exact h
  have hli : LinearIndependent F (l x) := by rwa [show l x = a from funext he]
  have hl : ∀ᶠ y in B.near x, ∀ j, e y j ∈ U y := eventually_all.mpr fun j => (hf j).2
  refine ⟨e,fun j => (hf j).1,h,hli,?_⟩
  filter_upwards [hl,h.independent hli] with y hy hy'
  exact ⟨hy,span_of_rank hy' (fun j => ⟨_,hy j,rfl⟩) (hd _).le⟩

theorem lift [FiniteDimensional F V] (hu : ∀ y, GeneratedAt B U y)
    (hd : ∀ y, finrank F (images U p y) = r) (hw : w ∈ fibers B (images U p) x g) :
    ∃ u ∈ fibers B U x (g-d), act p u =ᶠ[B.near x] w ∧ (w x = 0 → u x = 0) := by
  obtain ⟨e,he,hl,hi,ht⟩ := hp.local_basis hu hd x
  obtain ⟨c,hc,h⟩ := hl.decompose hi hw.1
    ((ht.and hw.2).mono fun _ h => h.1.2.symm ▸ h.2)
  let a := fun y => ∑ j, c y j • e y j
  have ha : RegV B x (g-d) a :=
    he.lincomb (b := c) (by simpa using hc)
  have hm : ∀ᶠ y in B.near x, a y ∈ U y :=
    ht.mono fun y hy => Submodule.sum_mem _ fun j _ => (U y).smul_mem _ (hy.1 j)
  refine ⟨a,⟨ha,hm⟩,?_,?_⟩
  · filter_upwards [h] with y hy
    change p y (∑ j, c y j • e y j) = _
    simp only [map_sum,map_smul,hy]
  intro hn
  have heq := Cone.at_point h
  rw [hn] at heq
  have hz := Fintype.linearIndependent_iff.mp hi (c x) heq
  simp [a,hz]

end RegularMap

end
end OctonionRank.RankTwenty.Hilbert
