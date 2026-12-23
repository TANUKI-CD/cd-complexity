module

public import OctonionRank.RankTwenty.QuadSweep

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

theorem powers_meet [Infinite F] {f k : E → F} {n m : ℤ} {a b : E}
    (hf : f ∈ powers F E n) (hk : k ∈ powers F E m) (ha : f a ≠ 0) (hb : k b ≠ 0) :
    ∃ v, f v ≠ 0 ∧ k v ≠ 0 := by
  by_contra! h
  exact hb (powers_cancel hf hk ha h b)

namespace Cone

structure Irred (B : Cone F (Degrees ι) X σ) : Prop where
  point : Nonempty X
  meet : ∀ ⦃x y : X⦄ ⦃P Q : X → Prop⦄, (∀ᶠ t in B.near x, P t) →
    (∀ᶠ t in B.near y, Q t) → ∃ t, P t ∧ Q t

theorem irred_of_form [Nonempty X] (hm : ∀ ⦃x y g h p q⦄, p ∈ B.forms g → q ∈ B.forms h →
    p x ≠ 0 → q y ≠ 0 → ∃ t, p t ≠ 0 ∧ q t ≠ 0) : Irred B := by
  refine ⟨inferInstance,?_⟩
  intro x y P Q hp hq
  obtain ⟨_,_,hu,hx,he⟩ := hp
  obtain ⟨_,_,hv,hy,hf⟩ := hq
  obtain ⟨t,h₁,h₂⟩ := hm hu hv hx hy
  exact ⟨t,he _ h₁,hf _ h₂⟩

theorem Irred.detect (hi : B.Irred) (hp : p ∈ B.forms g)
    (he : ∀ᶠ t in B.near x, p t = 0) : p = 0 := by
  funext y
  by_contra hn
  obtain ⟨_,h₁,h₂⟩ := hi.meet he (near_nonzero hp hn)
  exact h₂ h₁

theorem quadric_extend {p : Quadric F → F} {g : Degrees Unit}
    (hp : p ∈ (quadric F).forms g) :
    ∃ f ∈ powers F (Vec 8 F) (g ()), ∀ x, p x = f (tip x) := by
  refine generated_induction (A := (quadric F).action F) (S := {(0,1)}) (g := g) (x := p)
    (P := fun g p => ∃ f ∈ powers F (Vec 8 F) (g ()),
    ∀ x, p x = f (tip x)) hp ?_ (fun _ => ⟨0,Submodule.zero_mem _,fun _ => rfl⟩) ?_ ?_ ?_
  · intro g a ha
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp ha)
    exact ⟨_,powers_one,fun _ => rfl⟩
  · rintro g p q ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    exact ⟨_,Submodule.add_mem _ hu hv,fun x => by rw [Pi.add_apply,he,hf]; rfl⟩
  · rintro g r p ⟨u,hu,he⟩
    exact ⟨_,Submodule.smul_mem _ r hu,fun x => by rw [Pi.smul_apply,he]; rfl⟩
  rintro i g p ⟨u,hu,he⟩
  have hh : (quadric F).deg i () = 1 := by
    change (axis () : Degrees Unit) () = 1
    simp [axis]
  rw [Pi.add_apply,Cone.weight,hh,Cone.op,smul_eq_mul,mul_comm]
  exact ⟨_,powers_mul hu (powers_linear (E := Vec 8 F) (LinearMap.proj i)),fun x => by
    rw [Pi.mul_apply,he]; rfl⟩

end Cone

namespace Quad
open Cone

theorem swept [IsAlgClosed F] {e x : Vec 8 F} (hx : Point x) (he : zornPolar e x ≠ 0) :
    ∃ v, sweep e v = x := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (zornPolar e x)⁻¹ (by decide : 0 < 2)
  refine ⟨t • x,?_⟩
  rw [sweep,zornNorm_smul,hx.2,mul_zero,neg_zero,zero_smul,add_zero,zornPolar_smul_right,smul_smul,
    mul_right_comm t,← sq,ht,inv_mul_cancel₀ he,one_smul]

theorem irreducible (F : Type*) [Field F] [IsAlgClosed F] : (quadric F).Irred := by
  let z : Vec 8 F := ![1,0,0,0,0,0,0,0]
  have ne : Nonempty (Quadric F) := ⟨⟨⟨z,fun h => one_ne_zero (congrFun h 0)⟩,
    by change zornNorm z = 0; simp [z,zornNorm]⟩⟩
  apply irred_of_form
  intro x y g h p q hp hq hx hy
  obtain ⟨e,he,h₁,h₂⟩ := common_tip (tip_point x) (tip_point y)
  obtain ⟨v,hv⟩ := swept (tip_point x) h₁
  obtain ⟨w,hw⟩ := swept (tip_point y) h₂
  obtain ⟨f,hf,ht⟩ := quadric_extend hp
  obtain ⟨k,hk,hs⟩ := quadric_extend hq
  have ha : (f ∘ sweep e) ∈ powers F (Vec 8 F) (g () • (2:ℤ)) := (sweep_form e).eval hf
  have hb : (k ∘ sweep e) ∈ powers F (Vec 8 F) (h () • (2:ℤ)) := (sweep_form e).eval hk
  have hl := powers_mul ha hb
  obtain ⟨u,hu,hk'⟩ := powers_meet ha hb (a := v) (b := w)
    (by rwa [Function.comp_apply,hv,← ht]) (by rwa [Function.comp_apply,hw,← hs])
  obtain ⟨t,ht',hn⟩ := powers_meet hl (show (fun s => zornPolar e (sweep e s)) ∈ powers F (Vec 8 F) 2 from sweep_form e (zornPolarForm e))
    (a := u) (b := v) (mul_ne_zero hu hk') (by
      rw [hv]
      exact h₁)
  have hn' : sweep e t ≠ 0 := fun hh => hn (by change zornPolarForm e (sweep e t) = 0; rw [hh,map_zero])
  let b : Quadric F := ⟨⟨sweep e t,hn'⟩,sweep_norm he t⟩
  refine ⟨b,?_,?_⟩
  · rw [ht]; exact left_ne_zero_of_mul ht'
  rw [hs]; exact right_ne_zero_of_mul ht'

end Quad

end
end OctonionRank.RankTwenty.Hilbert
