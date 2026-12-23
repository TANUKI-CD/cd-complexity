module

public import OctonionRank.RankTwenty.GraphCompare

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {X Y ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ]
  {B : Cone F (Degrees ι) X σ} {C : Cone F (Degrees κ) Y τ}
  {P Q : System B E} {R U : System C V}
  {S : Set X} {H : Set Y} {K : Degrees ι ≃+ Degrees κ}
  {g : Degrees ι} {h : Degrees κ}
  {u : X → E} {v : Y → V}

/-- Expressions for the projective coordinates of B in the system C,
on an open neighbourhood of H. -/
structure Chart (B : Cone F (Degrees ι) X σ) (C : Cone F (Degrees κ) Y τ)
    (H : Set Y) (K : Degrees ι ≃+ Degrees κ) where
  coords : σ → Y → F
  reg : ∀ y ∈ H, ∀ i, Reg C y (K (B.deg i)) (coords i)
  visible : ∀ y ∈ H, ∀ j, ∃ i, B.deg i = axis j ∧ coords i y ≠ 0

namespace Chart
variable (a : Chart B C H K) (b : Chart C B S K.symm)

def first (a : Chart B C H K) : Action F (Degrees ι) ((X → E) × (Y → V)) σ where
  weight := B.deg
  op i := {
    toFun := fun p => (B.coord i • p.1,a.coords i • p.2)
    map_add' := by intro _ _; simp [smul_add]
    map_smul' := fun _ _ => Prod.ext (smul_comm _ _ _) (smul_comm _ _ _) }
  comm := by
    intro i j p
    exact Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)

def last (b : Chart C B S K.symm) : Action F (Degrees κ) ((X → E) × (Y → V)) τ where
  weight := C.deg
  op j := {
    toFun := fun p => (b.coords j • p.1,C.coord j • p.2)
    map_add' := by intro _ _; simp [smul_add]
    map_smul' := fun _ _ => Prod.ext (smul_comm _ _ _) (smul_comm _ _ _) }
  comm := by
    intro i j p
    exact Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)

theorem commute : Together (a.first (E := E) (V := V)) b.last :=
  fun _ _ _ => Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)

def leftView : View a.first b.last B S K.symm.toAddMonoidHom
    (LinearMap.fst F (X → E) (Y → V)) where
  main := ⟨fun _ => rfl,fun _ _ => rfl⟩
  coord := b.coords
  other _ _ := rfl
  scale := b.reg
  visible := b.visible

def rightView : View b.last a.first C H K.toAddMonoidHom
    (LinearMap.snd F (X → E) (Y → V)) where
  main := ⟨fun _ => rfl,fun _ _ => rfl⟩
  coord := a.coords
  other _ _ := rfl
  scale := a.reg
  visible := a.visible

end Chart

end
end OctonionRank.RankTwenty.Hilbert
