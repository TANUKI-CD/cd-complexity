module

public import OctonionRank.RankTwenty.TestPair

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

def VanishOn (Y : Submodule F V) (Z : Submodule F H) (p : V →ₗ[F] H →ₗ[F] F) :=
  ∀ v ∈ Y, ∀ w ∈ Z, p v w = 0

theorem RegularTest.cuts [Fintype κ] (h : RegularTest B U (totalSpace F a) (totalSpace F b) d R)
    (ha : Filtered B r D a) (hb : Filtered B s G b)
    (hk : Sufficient U R a b r s j)
    (hw : ∀ t u, u ∈ W t ↔ u ∈ U t ∧
      VanishOn (totalSpace F a t) (totalSpace F b t) (R t u)) :
    ∃ l, Enumerates l (fun i => D (j i).1+G (j i).2+d) ∧ Cuts B U W l := by
  obtain ⟨l,he,hc⟩ := (h.in_order ha hb hk).all
  refine ⟨_,he,?_⟩
  suffices W = testKernels U (sampled R a b j) Set.univ by rwa [this]
  funext t
  ext u
  rw [hw,mem_test]
  apply and_congr_right
  intro hu
  constructor
  · intro hz i _
    exact hz _ (Submodule.subset_span (Set.mem_range_self _))
      _ (Submodule.subset_span (Set.mem_range_self _))
  intro hz v hv w hw
  rw [totalSpace,← part_univ] at hv hw
  exact (show R t u v w ∈ (⊥ : Submodule F F) from
    bilinear_part hv hw (fun i _ k _ => hk hu i k (fun l _ => hz _ trivial)))

theorem RegularTest.rectangle [Fintype ρ] [Fintype τ] (h : RegularTest B U Y Z d R)
    (ha : HasLines B Y D) (hb : HasLines B Z G)
    (hw : ∀ t u, u ∈ W t ↔ u ∈ U t ∧ VanishOn (Y t) (Z t) (R t u)) :
    ∃ l, Enumerates l (fun i : ρ × τ => D i.1+G i.2+d) ∧ Cuts B U W l := by
  obtain ⟨r,a,ha,rfl⟩ := ha
  obtain ⟨s,b,hb,rfl⟩ := hb
  exact h.cuts (j := id) ha hb (fun _ _ _ i l he => he (i,l) rfl) hw

abbrev PairLE (ρ : Type*) [LE ρ] := {p : ρ × ρ // p.1 ≤ p.2}

variable [LinearOrder ρ] {S : X → E →ₗ[F] V →ₗ[F] V →ₗ[F] F}

theorem sufficient_symm (hs : ∀ t u, u ∈ U t → ∀ i k,
    S t u (a t i) (a t k) = S t u (a t k) (a t i)) :
    Sufficient U S a a r r (Subtype.val : PairLE ρ → ρ × ρ) := by
  intro t u hu i k he
  rcases le_total i k with h|h
  · exact he ⟨(i,k),h⟩ rfl
  rw [hs _ _ hu]
  exact he ⟨(k,i),h⟩ (add_comm _ _)

theorem sufficient_alt (hs : ∀ t u, u ∈ U t → ∀ i k,
    S t u (a t i) (a t k) = -S t u (a t k) (a t i))
    (ha : ∀ t u, u ∈ U t → ∀ i, S t u (a t i) (a t i) = 0) :
    Sufficient U S a a r r (Subtype.val : PairLT ρ → ρ × ρ) := by
  intro t u hu i k he
  rcases lt_trichotomy i k with h|rfl|h
  · exact he ⟨(i,k),h⟩ rfl
  · exact ha _ _ hu _
  rw [hs _ _ hu]
  exact neg_eq_zero.mpr (he ⟨(k,i),h⟩ (add_comm _ _))

end
end OctonionRank.RankTwenty.Hilbert
