module

public import OctonionRank.RankTwenty.GradedWords

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {A : Action F Γ E σ} {M N L : Pieces F Γ E} {g h : Γ} {x y : E} {i : σ}


def Positive (A : Action F Γ E σ) : Prop := ∃ l : Γ →+ ℤ, ∀ i, 0 < l (A.weight i)

theorem Action.word_lower {l : Γ →+ ℤ} (hl : ∀ i, 0 < l (A.weight i)) (w : List σ) :
    (w.length : ℤ) ≤ l (A.count w) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.length_cons,Nat.cast_succ,Action.count_cons,map_add]
    have := hl i
    omega

theorem Positive.finite [Finite σ] {S : Set (Γ × E)} (hp : Positive A)
    (hs : S.Finite) (g : Γ) : (A.seeds S g).Finite := by
  obtain ⟨l,hl⟩ := hp
  obtain ⟨b,hb⟩ := (hs.image (fun p => l p.1)).bddBelow
  refine ((hs.prod (finite_lists (σ := σ) (l g - b).toNat)).image
    (fun p => A.word p.2 p.1.2)).subset ?_
  rintro _ ⟨p,hp,w,rfl,rfl⟩
  refine ⟨(p,w),⟨hp,?_⟩,rfl⟩
  have hb' : b ≤ l p.1 := hb (Set.mem_image_of_mem _ hp)
  have hw := Action.word_lower hl w
  change w.length ≤ (l (p.1 + A.count w) - b).toNat
  rw [map_add]
  omega

theorem FinGen.dim [Finite σ] (hm : FinGen A M) (hp : Positive A) (g : Γ) :
    FiniteDimensional F (M g) := by
  obtain ⟨S,hs,hi,he⟩ := hm.finite
  rw [show M = Generated A S from le_antisymm he (generated_le hm.stable hi),pieces_span]
  exact Module.Finite.span_of_finite F (hp.finite hs g)

theorem FinGen.lower (hm : FinGen A M) {l : Γ →+ ℤ} (hl : ∀ i, 0 ≤ l (A.weight i)) :
    ∃ b, ∀ g, l g < b → M g = ⊥ := by
  obtain ⟨S,hs,_,he⟩ := hm.finite
  obtain ⟨b,hb⟩ := (hs.image (fun p => l p.1)).bddBelow
  refine ⟨b,fun g hg => eq_bot_iff.mpr ?_⟩
  intro x hx
  change x = 0
  have hh : l g < b → x = 0 := by
    apply generated_induction (P := fun a x => l a < b → x = 0) (he g hx)
    · intro a u ha hlu
      exact (not_le.mpr hlu (hb (Set.mem_image_of_mem _ ha))).elim
    · exact fun _ _ => rfl
    · intro a u v hu hv h
      rw [hu h,hv h,add_zero]
    · intro a r u hu h
      rw [hu h,smul_zero]
    intro i a u hu h
    rw [map_add] at h
    have := hl i
    rw [hu (by omega),map_zero]
  exact hh hg

def size (M : Pieces F Γ E) (g : Γ) : ℤ := finrank F (M g)

def index (M N : Pieces F Γ E) (g : Γ) : ℤ := size M g - size N g

structure Fraction (A : Action F Γ E σ) (M N : Pieces F Γ E) : Prop where
  top : FinGen A M
  sub : N ≤ M
  stable : Stable A N

theorem Fraction.base [Finite σ] (h : Fraction A M N) : FinGen A N :=
  h.top.sub h.stable h.sub

end
end OctonionRank.RankTwenty.Hilbert
