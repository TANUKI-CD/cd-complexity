module

public import OctonionRank.RankTwenty.BladeImage

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {X Y Δ τ ι κ α : Type*} [AddCommGroup Δ] {B : Cone F Γ X σ} {C : Cone F Δ Y τ}
  {φ : Y → X} {j : σ → τ} {e : Γ →+ Δ}
  {g : Γ} {y : Y} {f : X → F} {u : X → E}

namespace Cone
open MvPolynomial

structure Projection (B : Cone F Γ X σ) (C : Cone F Δ Y τ)
    (φ : Y → X) (j : σ → τ) (e : Γ →+ Δ) : Prop where
  degree : ∀ i, C.deg (j i) = e (B.deg i)
  coord : ∀ i, C.coord (j i) = B.coord i ∘ φ

namespace Projection
variable (h : Projection B C φ j e)
include h

theorem form (hf : f ∈ B.forms g) : f ∘ φ ∈ C.forms (e g) := by
  refine generated_induction (P := fun g f => f ∘ φ ∈ C.forms (e g)) hf ?_
    (fun _ => Submodule.zero_mem _) (fun _ _ _ a b => Submodule.add_mem _ a b)
    (fun _ r _ a => Submodule.smul_mem _ r a) ?_
  · intro a v hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hv)
    rw [map_zero]
    exact C.one
  intro i b v hv
  have hs := C.forms_fg.stable (j i) _ _ hv
  rw [op,h.coord,weight,h.degree,← map_add] at hs
  exact hs

theorem tendsto (y : Y) : Tendsto φ (C.near y) (B.near (φ y)) := by
  intro s hs
  obtain ⟨g,f,hf,hz,he⟩ := hs
  exact ⟨_,_,h.form hf,hz,fun _ hy => he _ hy⟩

theorem reg (hf : Reg B (φ y) g f) : Reg C y (e g) (f ∘ φ) := by
  obtain ⟨a,p,hp,hz,he⟩ := hf
  refine ⟨_,_,h.form hp,hz,?_⟩
  rw [← map_add]
  exact h.form he

theorem vector (hu : RegV B (φ y) g u) : RegV C y (e g) (u ∘ φ) := fun l => h.reg (hu l)

theorem family {U : X → Submodule F E} {r : ℕ} (hu : Family B U r) :
    Family C (U ∘ φ) r := by
  refine ⟨fun _ => hu.dim _,fun y a ha => ?_⟩
  obtain ⟨u,hv,he⟩ := hu.gen (φ y) _ ha
  refine ⟨u ∘ φ,⟨?_,(h.tendsto y).eventually hv.2⟩,he⟩
  simpa only [map_zero] using h.vector (y := y) hv.1

theorem filtered {r : α → ℤ} {d : α → Γ} {a : X → α → E} (ha : Filtered B r d a) :
    Filtered C r (e ∘ d) (a ∘ φ) := by
  refine ⟨fun _ => ha.independent _,fun y => ?_⟩
  obtain ⟨b,hb,he⟩ := ha.adapt (φ y)
  exact ⟨b ∘ φ,fun i => h.vector (hb i),(h.tendsto y).eventually he⟩

theorem rename_eval (p : MvPolynomial σ F) :
    C.evalGraded (rename j p) =
      AddMonoidAlgebra.mapDomainAlgHom F (Y → F) e ((B.along φ).evalGraded p) := by
  have ht : C.evalGraded.comp (rename j) =
      (AddMonoidAlgebra.mapDomainAlgHom F (Y → F) e).comp (B.along φ).evalGraded := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,rename_X,eval_var,eval_var,h.coord,h.degree,
      AddMonoidAlgebra.mapDomainAlgHom_apply,AddMonoidAlgebra.mapDomain_single]
    rfl
  exact DFunLike.congr_fun ht p

theorem lift_zero (a : τ → F) (ha : ∀ p, C.evalGraded p = 0 → aeval a p = 0)
    (p : MvPolynomial σ F) (hp : B.evalGraded p = 0) :
    aeval (a ∘ j) p = 0 := by
  rw [← aeval_rename]
  exact ha _ (by rw [h.rename_eval,eval_zero_along _ hp,map_zero])

end Projection
end Cone

end
end OctonionRank.RankTwenty.Hilbert
