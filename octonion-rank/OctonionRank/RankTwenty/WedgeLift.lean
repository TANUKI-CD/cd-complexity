module

public import OctonionRank.RankTwenty.VectorSplit

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {ρ : Type*} {a b : ρ → E} {r : ρ → ℤ}

abbrev TensorSquare (F E : Type*) [Field F] [AddCommGroup E] [Module F E] :=
  Module.Dual F E →ₗ[F] E

def outer (F : Type*) [Field F] [Module F E] : E →ₗ[F] E →ₗ[F] TensorSquare F E :=
  LinearMap.mk₂ F (fun a b => ((Module.Dual.eval F E) a).smulRight b)
    (by intros; ext; simp [add_smul])
    (by intros; ext; simp [mul_smul])
    (by intros; ext; simp [smul_add])
    (by intros; ext; simp; exact smul_comm _ _ _)

def wedge (F : Type*) [Field F] [Module F E] : E →ₗ[F] E →ₗ[F] TensorSquare F E :=
  outer F - (outer F).flip

theorem wedge_apply (u v : E) (l : Module.Dual F E) :
    wedge F u v l = l u • v - l v • u := rfl

theorem wedge_flip (F : Type*) [Field F] [Module F E] (u v : E) :
    wedge F u v = -wedge F v u := by
  ext
  rw [LinearMap.neg_apply,wedge_apply,wedge_apply,neg_sub]

@[simp] theorem wedge_same (F : Type*) [Field F] [Module F E] (u : E) :
    wedge F u u = 0 := sub_self _

abbrev PairLT (ρ : Type*) [LT ρ] := {p : ρ × ρ // p.1 < p.2}

def wedgeFrame [LT ρ] (F : Type*) [Field F] [Module F E] (a : ρ → E) (j : PairLT ρ) :=
  wedge F (a j.1.1) (a j.1.2)

def coeff₂ (l m : Module.Dual F E) : TensorSquare F E →ₗ[F] F :=
  m.comp (LinearMap.applyₗ l)

theorem coeff₂_apply (u v : E) (l m : Module.Dual F E) :
    coeff₂ l m (wedge F u v) = l u * m v - l v * m u := by
  change m (wedge F u v l) = _
  rw [wedge_apply,map_sub,map_smul,map_smul]
  rfl

variable [LinearOrder ρ]

theorem DualTo.wedge_eq {l : E →ₗ[F] (ρ → F)} (h : DualTo l a) (i j : PairLT ρ) :
    coeff₂ ((LinearMap.proj i.1.1).comp l) ((LinearMap.proj i.1.2).comp l) (wedgeFrame F a j) =
      if i = j then 1 else 0 := by
  rw [wedgeFrame,coeff₂_apply]
  simp only [LinearMap.comp_apply,LinearMap.proj_apply,h.single]
  by_cases he : i = j
  · subst j
    simp [i.2.ne,i.2.ne']
  have h₁ : i.1.1 = j.1.1 → i.1.2 ≠ j.1.2 :=
    fun e e' => he (Subtype.ext (Prod.ext e e'))
  have h₂ : i.1.1 = j.1.2 → i.1.2 ≠ j.1.1 := by
    intro h h'
    have := i.2
    rw [h,h'] at this
    exact (not_lt.mpr j.2.le) this
  simp [he]
  split_ifs <;> simp_all

theorem wedge_independent [Fintype ρ] (h : LinearIndependent F a) :
    LinearIndependent F (wedgeFrame F a) := by
  obtain ⟨l,hl⟩ := exists_dualTo h
  refine Fintype.linearIndependent_iff.mpr fun f hf i => ?_
  have he := congrArg (coeff₂ ((LinearMap.proj i.1.1).comp l)
    ((LinearMap.proj i.1.2).comp l)) hf
  simpa [map_sum,hl.wedge_eq] using he

end
end OctonionRank.RankTwenty.Hilbert
