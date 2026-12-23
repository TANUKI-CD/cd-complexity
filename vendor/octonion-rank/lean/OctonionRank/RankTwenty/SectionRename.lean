module

public import OctonionRank.RankTwenty.AffineLive

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Numerical Filter
variable {X Y ι κ τ : Type*} {B : Cone F (Degrees ι) X σ}
  {C : Cone F (Degrees κ) Y τ} {φ : Y ≃ X} {k : Degrees ι ≃+ Degrees κ}
  {g h : Degrees ι} {P Q : System B E}
  {M : Pieces F (Degrees ι) (X → E)}

theorem FinGen.reindex {A : Action F Γ E σ} {D : Action F Γ E τ} {M : Pieces F Γ E}
    (hm : FinGen A M) (e : σ ≃ τ)
    (hw : ∀ i, A.weight i = D.weight (e i)) (ho : ∀ i, A.op i = D.op (e i)) :
    FinGen D M := by
  have hd : Stable D M := by
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [← hw,← ho]
    exact hm.stable _
  obtain ⟨S,hs,hi,hl⟩ := hm.finite
  refine ⟨hd,S,hs,hi,hl.trans (generated_le ?_ (fun _ h => generated_of h))⟩
  intro i
  rw [hw,ho]
  exact generated_stable _ _ _

structure Rename (B : Cone F (Degrees ι) X σ) (C : Cone F (Degrees κ) Y τ)
    (φ : Y ≃ X) (k : Degrees ι ≃+ Degrees κ) (j : σ ≃ τ) : Prop where
  forward : Cone.Projection B C φ j k.toAddMonoidHom
  backward : Cone.Projection C B φ.symm j.symm k.symm.toAddMonoidHom

variable {j : σ ≃ τ}

def System.renamed (P : System B E) (r : Rename B C φ k j) : System C E where
  atGrade y d := (P (φ y) (k.symm d)).comap (onPart F φ.symm)
  scale := by
    intro y d e f u hf hu
    rw [Submodule.mem_comap,map_add]
    exact P.scale (r.backward.reg (y := φ y) (by simpa using hf)) hu
  germ := by
    intro y _ u v hu he
    exact P.germ hu ((r.backward.tendsto (φ y)).eventually (p := fun t => u t = v t) (by
      rw [Equiv.symm_apply_apply]; exact he))

def renameModel (φ : Y ≃ X) (k : Degrees ι ≃+ Degrees κ)
    (M : Pieces F (Degrees ι) (X → E)) :=
  push (onPart F φ) (changeGrade k M)

theorem mem_renameModel {v : Y → E} {d : Degrees κ} :
    v ∈ renameModel φ k M d ↔ v ∘ φ.symm ∈ M (k.symm d) := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    rwa [show onPart F φ u ∘ φ.symm = u by funext x; simp [onPart]]
  exact fun h => ⟨_,h,by funext y; simp [onPart]⟩

theorem size_renameModel (φ : Y ≃ X) (k : Degrees ι ≃+ Degrees κ)
    (M : Pieces F (Degrees ι) (X → E)) (d : Degrees κ) :
    size (renameModel φ k M) d = size M (k.symm d) := by
  have hi : Function.Injective (onPart (E := E) F φ) := by
    intro u v he
    funext x
    obtain ⟨y,rfl⟩ := φ.surjective x
    exact congrFun he y
  exact congrArg Nat.cast (Submodule.equivMapOfInjective _ hi (M (k.symm d))).finrank_eq.symm

theorem FinGen.renameModel (hm : FinGen (B.action E) M) (r : Rename B C φ k j) :
    FinGen (C.action E) (renameModel φ k M) := by
  let D : Action F (Degrees κ) (Y → E) σ := {
    weight := C.deg ∘ j, op := (C.action E).op ∘ j, comm := fun i l => (C.action E).comm _ _ }
  have hi : Intertwine ((B.action E).regrade k) D (onPart F φ) := by
    refine ⟨fun i => (r.forward.degree i).symm,fun i u => ?_⟩
    change _ = C.coord (j i) • (u ∘ φ)
    rw [r.forward.coord]
    rfl
  exact ((hm.changeGrade k).push hi).reindex j (fun _ => rfl) (fun _ => rfl)

theorem System.models.renamed (hp : P.models M) (r : Rename B C φ k j) :
    (P.renamed r).models (renameModel φ k M) := by
  intro y d v
  change v ∘ φ.symm ∈ P (φ y) (k.symm d) ↔ _
  rw [hp]
  constructor
  · rintro ⟨g,f,hf,hy,hv⟩
    refine ⟨_,_,r.forward.form hf,hy,mem_renameModel.mpr ?_⟩
    rw [map_add,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply]
    rwa [show (f ∘ φ • v) ∘ φ.symm = f • (v ∘ φ.symm) by funext x; simp]
  rintro ⟨e,f,hf,hy,hv⟩
  refine ⟨_,_,r.backward.form hf,by simpa using hy,?_⟩
  have h := mem_renameModel.mp hv
  rw [map_add] at h
  exact h

theorem System.Coherent.renamed (hp : P.Coherent) (r : Rename B C φ k j) :
    (P.renamed r).Coherent := by
  obtain ⟨M,hm,he⟩ := hp
  exact ⟨_,hm.renameModel r,he.renamed r⟩

end
end OctonionRank.RankTwenty.Hilbert
