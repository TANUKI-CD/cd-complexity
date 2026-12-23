module

public import OctonionRank.RankTwenty.GradedVariable

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {A : Action F Γ E σ} {M N L : Pieces F Γ E} {g h : Γ} {x y : E} {i : σ}


/-- Backward differences, one per variable of the polynomial ring. -/
def diff (g : Γ) (f : Γ → ℤ) : Γ → ℤ := fun x => f x - f (x-g)

def diffs : List Γ → (Γ → ℤ) → Γ → ℤ
  | [], f => f
  | g::w, f => diffs w (diff g f)

theorem diffs_sub (w : List Γ) (f f' : Γ → ℤ) :
    diffs w (f-f') = diffs w f - diffs w f' := by
  induction w generalizing f f' with
  | nil => rfl
  | cons g w ih =>
    have he : diff g (f-f') = diff g f - diff g f' := by ext; simp [diff]; ring
    rw [diffs,he,ih]
    rfl

theorem diffs_shift (w : List Γ) (f : Γ → ℤ) (g : Γ) :
    diffs w (fun x => f (x-g)) = fun x => diffs w f (x-g) := by
  induction w generalizing f with
  | nil => rfl
  | cons h w ih =>
    have he : diff h (fun x => f (x-g)) = fun x => diff h f (x-g) := by
      ext x
      simp only [diff,sub_right_comm x g h]
    rw [diffs,he,ih]
    rfl

theorem Fraction.no_variables (h : Fraction A M N) (hs : ∀ i, Silent A M N i) :
    (Function.support (index M N)).Finite := by
  obtain ⟨S,hS,hi,he⟩ := h.top.finite
  refine (hS.image Prod.fst).subset ?_
  intro a ha
  by_contra hn
  have hh : M a ≤ N a := by
    intro x hx
    have hm : ∀ g y, y ∈ Generated A S g → y ∈ M g ∧ (g = a → y ∈ N g) := by
      intro g y hy
      refine generated_induction (P := fun g y => y ∈ M g ∧ (g = a → y ∈ N g)) hy
        ?_ ?_ ?_ ?_ ?_
      · intro u v huv
        exact ⟨hi _ huv,fun e => (hn ⟨(u,v),huv,e⟩).elim⟩
      · exact fun _ => ⟨Submodule.zero_mem _,fun _ => Submodule.zero_mem _⟩
      · exact fun _ _ _ h₁ h₂ => ⟨Submodule.add_mem _ h₁.1 h₂.1,
          fun e => Submodule.add_mem _ (h₁.2 e) (h₂.2 e)⟩
      · exact fun _ r _ h₁ => ⟨Submodule.smul_mem _ r h₁.1,
          fun e => Submodule.smul_mem _ r (h₁.2 e)⟩
      exact fun i _ _ h₁ => ⟨h.top.stable i _ _ h₁.1,fun _ => hs i _ _ h₁.1⟩
    exact (hm _ _ (he a hx)).2 rfl
  apply ha
  unfold index size
  rw [le_antisymm hh (h.sub a),sub_self]

theorem Fraction.hilbert [Finite σ] (h : Fraction A M N) (hp : Positive A)
    (w : List σ) (hs : ∀ i, i ∉ w → Silent A M N i) :
    (Function.support (diffs (w.map A.weight) (index M N))).Finite := by
  induction w generalizing M N with
  | nil => exact h.no_variables fun i => hs i (by simp)
  | cons i w ih =>
    have hc := ih (h.cokernel i) (by
      intro j hj
      by_cases hji : j = i
      · subst j; exact silent_image _ _ _ _
      exact fun g x hx => Submodule.mem_sup_left (hs j (by simp [hji,hj]) g x hx))
    have hk := ih (h.kernel i) (by
      intro j hj
      by_cases hji : j = i
      · subst j; exact silent_inverse _ _ _ _
      exact fun g x hx => hs j (by simp [hji,hj]) g x hx.1)
    have he : diff (A.weight i) (index M N) =
        index M (N ⊔ image A M i) - (fun g => index (M ⊓ inverse A N i) N (g-A.weight i)) :=
      funext (h.difference hp i)
    rw [List.map_cons,diffs,he,diffs_sub,diffs_shift]
    refine (hc.union (hk.image (fun x => x+A.weight i))).subset ?_
    intro g hg
    by_cases hh : diffs (w.map A.weight) (index M (N ⊔ image A M i)) g = 0
    · right
      refine ⟨g-A.weight i,?_,sub_add_cancel _ _⟩
      intro h'
      exact hg (by rw [Pi.sub_apply,hh,h',sub_zero])
    exact Or.inl hh

end
end OctonionRank.RankTwenty.Hilbert
