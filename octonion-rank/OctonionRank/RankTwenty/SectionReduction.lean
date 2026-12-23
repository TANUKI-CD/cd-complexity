module

public import OctonionRank.RankTwenty.SectionInduction

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace System
variable {P Q R : System B E} {T : System B V}

variable {J K : System B F} {S : Set X}
open MvPolynomial

variable [Finite ι] [Finite σ] [IsAlgClosed F]
    {D : Index (Degrees ι) → Prop}

/-- Filter a coherent quotient by the images of homogeneous generators.
Each successive quotient is cyclic, so the scalar induction applies.
This retains multiplicities and does not assume reduced support. -/
theorem reduce (hb : B.Complete) (hd : AdditiveTest D)
    (hs : ∀ A : Set X, A ⊆ S → B.Closed A → D (B.sectionAtSet A).polyIndex)
    (hp : P.Coherent) (hq : Q.Coherent) (hl : Q ≤ P) (ht : P.Supported Q S) :
    D (P.delta Q) := by
  obtain ⟨G,hg,he⟩ := hp.span
  have hg' : span B G ⊔ Q = P := by rw [← he,sup_eq_left.mpr hl]
  clear he
  induction G,hg using Set.Finite.induction_on generalizing Q with
  | empty =>
    have h : span B ∅ ≤ Q := span_le.mpr fun x _ h => h.elim
    rw [sup_eq_right.mpr h] at hg'
    rw [delta,hg',sub_self]
    exact hd.zero
  | @insert p G _ _ ih =>
    obtain ⟨g,u⟩ := p
    have le : span B (insert (g,u) G) ≤ P := hg' ▸ le_sup_left
    have hu : ∀ x, u ∈ P x g := fun x => le x _ (span_mem (Set.mem_insert _ _) x)
    have hl' := enlarge_le hl hu
    have he : span B G ⊔ Q.enlarge g u = P := by
      apply le_antisymm
      · exact sup_le (span_le.mpr fun x p hx => le x _ (span_mem (Set.mem_insert_of_mem _ hx) x)) hl'
      rw [← hg']
      apply sup_le _ (le_trans (le_enlarge _ _ _) le_sup_right)
      apply span_le.mpr
      rintro x p (rfl|h)
      · exact Submodule.mem_sup_right (in_enlarge _ _ _ _)
      exact Submodule.mem_sup_left (span_mem h x)
    rw [delta_enlarge hb hq _ g u]
    exact hd.add (ih (hq.enlarge g u) hl' (ht.enlarge hl hu) he)
      (hd.shift (scalar_induction hb hd hs (hq.colon _ _) (colon_le _ _ _) (ht.colon hu)) _)

theorem order_of_support (hb : B.Complete) (n : ℕ)
    (hs : ∀ A : Set X, A ⊆ S → B.Closed A → Order (B.sectionAtSet A).polyIndex n)
    (hp : P.Coherent) (hq : Q.Coherent) (hl : Q ≤ P) (ht : P.Supported Q S) :
    Order (P.delta Q) n :=
  reduce hb (D := fun T => Order T n)
    ⟨Order.zero _,fun h g => h.add g,fun h _ => h.twist _⟩ hs hp hq hl ht

theorem twist_of_support (hb : B.Complete) (r : Twists (Degrees ι))
    (hs : ∀ A : Set X, A ⊆ S → B.Closed A → twist r (B.sectionAtSet A).polyIndex = 0)
    (hp : P.Coherent) (hq : Q.Coherent) (hl : Q ≤ P) (ht : P.Supported Q S) :
    twist r (P.delta Q) = 0 := by
  refine reduce hb (D := fun T => twist r T = 0) ⟨rfl,?_,?_⟩ hs hp hq hl ht
  · intro T S h h'
    rw [twist_add,h,h',add_zero]
  intro T h g
  rw [← twist_mul,mul_comm,twist_mul,h]
  rfl

end System

end
end OctonionRank.RankTwenty.Hilbert
