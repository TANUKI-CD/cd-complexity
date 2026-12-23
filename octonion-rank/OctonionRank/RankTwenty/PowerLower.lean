module

public import OctonionRank.RankTwenty.PowerUpper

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

variable {h : Degrees ι} {q p : X → F} {y : X}

variable {n : ℤ} {D : Degrees (More ι)} {H : X × E → F} {f : Cone.Above U → F}

namespace Cone

variable [Finite α]

theorem power_on_block (B : Cone F (Degrees ι) X σ) (a : Basis α F E)
    (U : X → Submodule F E) {f : E → F} (hf : f ∈ powers F E n) :
    (fun y => f (vec y)) ∈ (B.over a U).forms (n • fiberDeg ι) :=
  (FormV.extend B a (base (U := U)) vec).eval hf

theorem power_pair (a : Basis α F E) (U : X → Submodule F E)
    (hp : p ∈ B.forms g) {f : E → F} (hf : f ∈ powers F E n) :
    (fun y => p (base y) * f (vec y)) ∈ (B.over a U).forms (enlarge ι (g,n)) := by
  rw [grow_deg]
  exact Cone.mul ((B.over_base a U).form hp) (power_on_block B a U hf)

variable {s : ℕ} {d : Fin s → (Fin r → F) → F} {L : E →ₗ[F] (Fin r → F)}

def expandMap (B : Cone F (Degrees ι) X σ) (a : Basis α F E) (U : X → Submodule F E)
    (L : E →ₗ[F] (Fin r → F)) (hd : ∀ i, d i ∈ powers F (Fin r → F) n) (g : Degrees ι) :
    (Fin s → B.forms g) →ₗ[F] (B.over a U).forms (enlarge ι (g,n)) where
  toFun c := ⟨∑ i, fun y => (c i).1 (base y) * d i (L (vec y)),
    Submodule.sum_mem _ (fun i _ => power_pair a U (c i).2 (powers_pull (hd i) L))⟩
  map_add' c b := by ext; simp [Finset.sum_apply,add_mul,Finset.sum_add_distrib]
  map_smul' r c := by ext; simp [Finset.sum_apply,Finset.mul_sum,mul_assoc]

theorem expand_inj (a : Basis α F E) (hi : B.Irred)
    (hl : ∀ᶠ y in B.near x, (U y).map L = ⊤)
    (hd : ∀ i, d i ∈ powers F (Fin r → F) n) (hd' : LinearIndependent F d)
    (g : Degrees ι) (hn : n ≠ 0) : Function.Injective (expandMap B a U L hd g) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro c hc
  have hz (t : Above U) : ∑ i, (c i).1 (base t) * d i (L (vec t)) = 0 := by
    rw [← Finset.sum_apply (g := fun i (t : Above U) => (c i).1 (base t) * d i (L (vec t)))]
    exact congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hc)) t
  change c = 0
  funext i
  apply Subtype.ext
  apply hi.detect (x := x) (c i).2
  filter_upwards [hl] with y hy
  refine Fintype.linearIndependent_iff.mp hd' (fun j => (c j).1 y) ?_ i
  funext w
  rw [Finset.sum_apply]
  have hm : w ∈ (U y).map L := by rw [hy]; trivial
  obtain ⟨v,hv,rfl⟩ := hm
  by_cases he : v = 0
  · simp [he,fun i => powers_at_zero (hd i) hn]
  exact hz ⟨(y,⟨v,he⟩),hv⟩

theorem power_lower [FiniteDimensional F E] [Finite ι] [DecidableEq ι] [Finite σ]
    (hb : B.Complete) (hi : B.Irred) (hu : Family B U r) (a : Basis α F E)
    (g : Degrees ι) (hn : n ≠ 0) :
    powerSize F r n * finrank F (B.forms g) ≤
      finrank F ((B.over a U).forms (enlarge ι (g,n))) := by
  have : FiniteDimensional F (B.forms g) := dim_forms hb _
  have : FiniteDimensional F ((B.over a U).forms (enlarge ι (g,n))) :=
    dim_forms (over_complete hb a hu) _
  obtain ⟨x⟩ := hi.point
  obtain ⟨L,hL⟩ := projection hu x
  let P := powers F (Fin r → F) n
  let b := finBasis F P
  have hd := b.linearIndependent.map' P.subtype (Submodule.ker_subtype _)
  have hk := expand_inj a hi hL (d := P.subtype ∘ b) (fun i => (b i).2) hd g hn
  rw [← finrank_points]
  exact LinearMap.finrank_le_finrank_of_injective hk

end Cone

end
end OctonionRank.RankTwenty.Hilbert
