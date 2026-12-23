module

public import OctonionRank.RankTwenty.MapRegularTest

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
variable {X ρ τ : Type*} {B : Cone F Γ X σ}
    {U W P : X → Submodule F E} {d : Γ} {l k : List Γ} {n : ℕ}
    {p : X → Module.Dual F E}

variable {H κ : Type*} [AddCommGroup H] [Module F H]
  {Y : X → Submodule F V} {Z : X → Submodule F H}
  {R : X → E →ₗ[F] V →ₗ[F] H →ₗ[F] F}
  {r : ρ → ℤ} {s : τ → ℤ} {D : ρ → Γ} {G : τ → Γ}
  {a : X → ρ → V} {b : X → τ → H} {j : κ → ρ × τ}

def antisym (S : X → E →ₗ[F] V →ₗ[F] V →ₗ[F] F) (t : X) : E →ₗ[F] V →ₗ[F] V →ₗ[F] F where
  toFun u := S t u - (S t u).flip
  map_add' := by intros; ext; simp; abel
  map_smul' := by intros; ext; simp [mul_sub]

variable {S : X → E →ₗ[F] V →ₗ[F] V →ₗ[F] F}

theorem antisym_apply (t : X) (u : E) (v w : V) :
    antisym S t u v w = S t u v w - S t u w v := rfl

theorem RegularTest.restrict (h : RegularTest B U Y Z d R) (hle : ∀ t, W t ≤ U t) :
    RegularTest B W Y Z d R := by
  intro x g l k u v w hu hv hw
  exact h ⟨hu.1,hu.2.mono fun y he => hle y he⟩ hv hw

theorem RegularTest.antisymmetric (h : RegularTest B U Y Y d S) :
    RegularTest B U Y Y d (antisym S) := by
  intro x g l k u v w hu hv hw
  have he := h hu hw hv
  rw [add_comm k l] at he
  exact (h hu hv hw).sub he

variable [Fintype ρ] [LinearOrder ρ]

theorem RegularTest.alternating (h : RegularTest B U Y Y d S) (ha : HasLines B Y D)
    (hw : ∀ t u, u ∈ W t ↔ u ∈ U t ∧
      ∀ v ∈ Y t, ∀ w ∈ Y t, S t u v w = S t u w v) :
    ∃ l, Enumerates l (fun i : PairLT ρ => D i.1.1+D i.1.2+d) ∧ Cuts B U W l := by
  obtain ⟨r,a,ha,rfl⟩ := ha
  apply h.antisymmetric.cuts (j := Subtype.val (p := fun i : ρ × ρ => i.1 < i.2)) ha ha
  · apply sufficient_alt
    · intros; rw [antisym_apply,antisym_apply,neg_sub]
    intros; rw [antisym_apply,sub_self]
  intro t u
  simp only [hw,VanishOn,antisym_apply,sub_eq_zero]

theorem RegularTest.symmetric (h : RegularTest B U Y Y d S) (ha : HasLines B Y D)
    (hs : ∀ t u, u ∈ U t → ∀ v ∈ Y t, ∀ w ∈ Y t, S t u v w = S t u w v)
    (hw : ∀ t u, u ∈ W t ↔ u ∈ U t ∧ VanishOn (Y t) (Y t) (S t u)) :
    ∃ l, Enumerates l (fun i : PairLE ρ => D i.1.1+D i.1.2+d) ∧ Cuts B U W l := by
  obtain ⟨r,a,ha,rfl⟩ := ha
  apply h.cuts (j := Subtype.val (p := fun i : ρ × ρ => i.1 ≤ i.2)) ha ha _ hw
  exact sufficient_symm fun t u hu i k => hs _ _ hu _
    (Submodule.subset_span (Set.mem_range_self _)) _ (Submodule.subset_span (Set.mem_range_self _))

end
end OctonionRank.RankTwenty.Hilbert
