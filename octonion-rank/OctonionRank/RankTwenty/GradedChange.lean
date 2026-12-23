module

public import OctonionRank.RankTwenty.SectionQuotient

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {A : Action F Γ E σ} {M N L : Pieces F Γ E} {g h : Γ} {x y : E} {i : σ}


open Numerical
variable {Δ : Type*} [AddCommGroup Δ]
  {T : Index Γ} {r : Twists Δ} {n : ℕ}

def subst (f : Δ →+ Γ) (T : Index Γ) : Index Δ := T ∘ₗ (send f).toLinearMap

@[simp] theorem subst_apply (f : Δ →+ Γ) (T : Index Γ) (p : Twists Δ) :
    subst f T p = T (send f p) := rfl

@[simp] theorem value_subst (f : Δ →+ Γ) (T : Index Γ) (a : Δ) :
    value (subst f T) a = value T (f a) := by simp [value]

theorem kills_subst (h : Kills (difIdeal Γ) T n) (f : Δ →+ Γ) :
    Kills (difIdeal Δ) (subst f T) n := by
  intro p hp
  apply h
  have he := Ideal.mem_map_of_mem (send f) hp
  rw [Ideal.map_pow] at he
  have hh : (Ideal.map (send f) (difIdeal Δ))^n ≤ difIdeal Γ ^ n := by
    gcongr
    exact send_ideal f
  exact hh he

theorem Poly.subst (h : Poly T) (f : Δ →+ Γ) : Poly (subst f T) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,kills_subst hn f⟩

def Action.regrade (A : Action F Γ E σ) (e : Γ ≃+ Δ) : Action F Δ E σ where
  weight i := e (A.weight i)
  op := A.op
  comm := A.comm

def changeGrade (e : Γ ≃+ Δ) (M : Pieces F Γ E) : Pieces F Δ E := fun a => M (e.symm a)

theorem Stable.changeGrade (hm : Stable A M) (e : Γ ≃+ Δ) :
    Stable (A.regrade e) (changeGrade e M) := by
  intro i g x hx
  change A.op i x ∈ M (e.symm (g+e (A.weight i)))
  rw [map_add,AddEquiv.symm_apply_apply]
  exact hm _ _ _ hx

theorem FinGen.changeGrade (hm : FinGen A M) (e : Γ ≃+ Δ) :
    FinGen (A.regrade e) (changeGrade e M) := by
  obtain ⟨S,hs,hi,hl⟩ := hm.finite
  let f : Γ × E → Δ × E := fun p => (e p.1,p.2)
  refine ⟨hm.stable.changeGrade e,f '' S,hs.image _,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    simpa [f,Hilbert.changeGrade] using hi p hp
  let P := Generated (A.regrade e) (f '' S)
  have hp := generated_stable (A.regrade e) (f '' S)
  have hh : M ≤ fun g => P (e g) := by
    refine hl.trans (generated_le ?_ ?_)
    · intro i g u hu
      dsimp only
      rw [map_add]
      exact hp i _ u hu
    exact fun _ h => generated_of (Set.mem_image_of_mem _ h)
  intro h u hu
  have h' : u ∈ P (e (e.symm h)) := hh (e.symm h) hu
  rwa [AddEquiv.apply_symm_apply] at h'

end
end OctonionRank.RankTwenty.Hilbert
