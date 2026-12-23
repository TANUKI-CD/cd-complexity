module

public import OctonionRank.RankTwenty.GradedPieces

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {A : Action F Γ E σ} {M N L : Pieces F Γ E} {g h : Γ} {x y : E} {i : σ}


namespace Action

def shift (A : Action F Γ E σ) (i : σ) : Module.End F (Γ → E) where
  toFun f g := A.op i (f (g - A.weight i))
  map_add' f g := by ext; simp
  map_smul' r f := by ext; simp

theorem shift_comm (A : Action F Γ E σ) (i j : σ) : Commute (A.shift i) (A.shift j) := by
  change A.shift i * A.shift j = A.shift j * A.shift i
  ext f g
  change A.op i (A.op j (f (g - A.weight i - A.weight j))) =
    A.op j (A.op i (f (g - A.weight j - A.weight i)))
  rw [A.comm,sub_right_comm]

def ring (A : Action F Γ E σ) := Algebra.adjoin F (Set.range A.shift)

instance (A : Action F Γ E σ) : IsMulCommutative A.ring :=
  Algebra.isMulCommutative_adjoin F <| by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact A.shift_comm i j

def variableOp (A : Action F Γ E σ) (i : σ) : A.ring :=
  ⟨A.shift i,Algebra.subset_adjoin (Set.mem_range_self _)⟩

theorem ring_induct (A : Action F Γ E σ) {P : A.ring → Prop} (x : A.ring)
    (seed : ∀ i, P (A.variableOp i))
    (scalar : ∀ r, P (algebraMap F A.ring r))
    (add : ∀ r s, P r → P s → P (r+s))
    (mul : ∀ r s, P r → P s → P (r*s)) : P x := by
  exact Algebra.adjoin_induction (p := fun r hr => P ⟨r,hr⟩)
    (by rintro _ ⟨i,rfl⟩; exact seed i) scalar
    (fun r s hr hs => add ⟨r,hr⟩ ⟨s,hs⟩)
    (fun r s hr hs => mul ⟨r,hr⟩ ⟨s,hs⟩) x.2

instance (A : Action F Γ E σ) [Finite σ] : Algebra.FiniteType F A.ring := by
  apply Algebra.FiniteType.mk
  apply Subalgebra.fg_def.mpr
  refine ⟨_,Set.finite_range A.variableOp,top_unique ?_⟩
  intro x _
  exact A.ring_induct x (fun i => Algebra.subset_adjoin (Set.mem_range_self _))
    (fun r => Subalgebra.algebraMap_mem _ r)
    (fun _ _ => Subalgebra.add_mem _) (fun _ _ => Subalgebra.mul_mem _)

instance (A : Action F Γ E σ) [Finite σ] : IsNoetherianRing A.ring :=
  by
    let : CommRing A.ring := { (inferInstance : Ring A.ring) with
      mul_comm := fun a b => by
        apply Subtype.ext
        exact setLike_mul_comm a.2 b.2 }
    exact Algebra.FiniteType.isNoetherianRing F A.ring

theorem stable_action (hm : Stable A M) (r : A.ring) (f : Γ → E) (hf : ∀ g, f g ∈ M g) :
    ∀ g, (r • f) g ∈ M g := by
  apply A.ring_induct (P := fun r => ∀ f : Γ → E, (∀ g, f g ∈ M g) → ∀ g, (r • f) g ∈ M g)
    r _ _ _ _ f hf
  · intro i v hv a
    change A.op i (v (a - A.weight i)) ∈ M a
    simpa using hm i _ _ (hv (a - A.weight i))
  · intro c v hv a
    change c • v a ∈ M a
    exact (M a).smul_mem c (hv a)
  · intro p q hp hq v hv a
    rw [add_smul,Pi.add_apply]
    exact (M a).add_mem (hp v hv a) (hq v hv a)
  · intro p q hp hq v hv a
    rw [mul_smul]
    exact hp _ (hq _ hv) a

end Action

end
end OctonionRank.RankTwenty.Hilbert
