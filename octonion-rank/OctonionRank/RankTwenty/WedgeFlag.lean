module

public import OctonionRank.RankTwenty.WedgeLift

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {ρ : Type*} {a b : ρ → E} {r : ρ → ℤ}

theorem bilinear_part {τ H : Type*} [AddCommGroup H] [Module F H]
    {l : E →ₗ[F] V →ₗ[F] H} {b : τ → V} {s : Set ρ} {t : Set τ} {u : E} {v : V}
    {P : Submodule F H} (hs : u ∈ part F a s) (ht : v ∈ part F b t)
    (hp : ∀ i ∈ s, ∀ j ∈ t, l (a i) (b j) ∈ P) : l u v ∈ P := by
  have h : part F a s ≤ P.comap (l.flip v) := by
    apply part_le.mpr
    intro i hi
    exact (part_le.mpr (hp i hi) : part F b t ≤ P.comap (l (a i))) ht
  exact h hs

variable [LinearOrder ρ]

def pairOrder (r : ρ → ℤ) (i : PairLT ρ) := r i.1.1 + r i.1.2
def pairDegree (d : ρ → Γ) (i : PairLT ρ) := d i.1.1 + d i.1.2

theorem wedge_part {P : Submodule F (TensorSquare F E)} {i j : ρ}
    (s : Set (PairLT ρ))
    (hp : part F (wedgeFrame F a) s ≤ P)
    (hs : ∀ k : PairLT ρ, k.1 = (i,j) ∨ k.1 = (j,i) → k ∈ s) :
    wedge F (a i) (a j) ∈ P := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact hp (part_mem F (wedgeFrame F a) (i := (⟨(i,j),h⟩ : PairLT ρ)) (hs ⟨(i,j),h⟩ (Or.inl rfl)))
  · rw [wedge_same]; exact P.zero_mem
  rw [wedge_flip]
  exact P.neg_mem (hp (part_mem F (wedgeFrame F a) (i := (⟨(j,i),h⟩ : PairLT ρ)) (hs ⟨(j,i),h⟩ (Or.inr rfl))))

theorem wedge_lower {u v : E} {s t : Set ρ} {k : PairLT ρ}
    (hu : u ∈ part F a s) (hv : v ∈ part F a t)
    (hl : ∀ i ∈ s, ∀ j ∈ t, r i + r j < pairOrder r k) :
    wedge F u v ∈ part F (wedgeFrame F a) (before (pairOrder r) k) := by
  apply bilinear_part hu hv
  intro i hi j hj
  apply wedge_part _ le_rfl
  intro p hp
  change r p.1.1 + r p.1.2 < pairOrder r k
  rcases hp with h|h
  · rw [h]; exact hl i hi j hj
  rw [h,add_comm]; exact hl i hi j hj

theorem Triangular.wedge (h : Triangular F r a b) :
    Triangular F (pairOrder r) (wedgeFrame F a) (wedgeFrame F b) := by
  intro k
  let i := k.1.1
  let j := k.1.2
  have hi : b i ∈ part F a {l | r l ≤ r i} :=
    h.mem (fun _ _ h h' => (h'.trans_le h).le) (le_refl (r i))
  have ha := wedge_lower (r := r) (k := k) hi (h j) (fun _ h _ h' => add_lt_add_of_le_of_lt h h')
  have hb := wedge_lower (r := r) (k := k) (h i) (part_mem F a (Set.mem_singleton j))
    (by rintro _ h l rfl; exact add_lt_add_left h _)
  rw [map_sub] at ha
  rw [map_sub,LinearMap.sub_apply] at hb
  have ht := Submodule.add_mem _ ha hb
  rw [sub_add_sub_cancel] at ht
  exact ht

theorem Filtered.wedge {X : Type*} {B : Cone F Γ X σ} {a : X → ρ → E}
    {d : ρ → Γ} [Fintype ρ] [FiniteDimensional F E] (h : Filtered B r d a) :
    Filtered B (pairOrder r) (pairDegree d) (fun x => wedgeFrame F (a x)) := by
  refine ⟨fun x => wedge_independent (h.independent x),fun x => ?_⟩
  obtain ⟨b,hb,he⟩ := h.adapt x
  exact ⟨fun y => wedgeFrame F (b y),fun k => (hb k.1.1).bilinear (hb k.1.2) _,
    he.mono fun _ h => h.wedge⟩

end
end OctonionRank.RankTwenty.Hilbert
