module

public import OctonionRank.RankTwenty.Slice

@[expose] public section

/-! Existence and limits of the global minimum over the three modes.
We arrange by cyclic symmetry that a minimizing input lies in the first
mode. No preliminary lower bound for the original tensor is used. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F ι : Type*} [Field F] [Fintype ι] {m n d : ℕ}
variable {a b c : ι → Form F} {W : Space F} {x : Vec 8 F}

def Point (x : Vec 8 F) : Prop := x ≠ 0 ∧ zornNorm x = 0

def Lower (a : ι → Form F) (m : ℕ) : Prop := ∀ v, Point v → m ≤ (supp a v).card

structure Floor (a b c : ι → Form F) (m : ℕ) : Prop where
  first : Lower a m
  second : Lower b m
  third : Lower c m

theorem Lower.weaken (h : Lower a m) (hle : n ≤ m) : Lower a n :=
  fun v hv => hle.trans (h v hv)

theorem Lower.conj (h : Lower a m) : Lower (pull a conjEquiv) m := by
  intro x hx
  rw [supp_pull]
  exact h _ ⟨conjEquiv.map_ne_zero_iff.mpr hx.1, (zornNorm_conjugate _).trans hx.2⟩

theorem Floor.rot (h : Floor a b c m) : Floor b c a m := ⟨h.second,h.third,h.first⟩
theorem Floor.rev (h : Floor a b c m) :
    Floor (pull a conjEquiv) (pull c conjEquiv) (pull b conjEquiv) m :=
  ⟨h.first.conj,h.third.conj,h.second.conj⟩

theorem Floor.weaken (h : Floor a b c m) (hle : n ≤ m) : Floor a b c n :=
  ⟨h.first.weaken hle,h.second.weaken hle,h.third.weaken hle⟩

theorem Lower.all (hm : Lower a m) (h : Law a b c) (h8 : m ≤ 8) (hx : x ≠ 0) :
    m ≤ (supp a x).card := by
  by_cases hn : zornNorm x = 0
  · exact hm _ ⟨hx,hn⟩
  exact h8.trans (h.eight hn)

theorem Lower.cut (hm : Lower a m) (h : Law a b c) (hW : Singular W)
    (hd : d + 1 ≤ finrank F W) : m + d ≤ (used a W).card := by
  classical
  induction d generalizing W with
  | zero =>
    have hw : W ≠ ⊥ := fun he => by rw [he,finrank_bot] at hd; omega
    obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
    exact (hm _ ⟨hv',hW _ hv⟩).trans (Finset.card_le_card (supp_subset hv))
  | succ d ih =>
    have hw : W ≠ ⊥ := fun he => by rw [he,finrank_bot] at hd; omega
    obtain ⟨i,hi⟩ := h.nonempty hw
    obtain ⟨U,hu,hdu,hz⟩ := cut_space W hd (a i)
    have hle : used a U ⊆ (used a W).erase i := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_,used_mono hu hj⟩
      intro he
      subst j
      exact notMem_used.mpr hz hj
    have hh := (ih (hW.restrict hu) hdu.ge).trans (Finset.card_le_card hle)
    rw [Finset.card_erase_of_mem hi] at hh
    have := Finset.card_pos.mpr (h.nonempty hw)
    omega

omit [Fintype ι] in
theorem localRank_add8 (a : ι → Form F) (s : Finset ι) :
    localRank a s + finrank F (evaluate a s).ker = 8 :=
  (localRank_add _ _).trans (by simp [Vec])

omit [Fintype ι] in
theorem localRank_le8 (a : ι → Form F) (s : Finset ι) : localRank a s ≤ 8 :=
  (localRank_le_dim _ _).trans_eq (by simp [Vec])

theorem null_support_le_thirteen [IsAlgClosed F] (a : Fin 19 → Form F) :
    ∃ x, Point x ∧ (supp a x).card ≤ 13 := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (show 6 ≤ (Finset.univ : Finset (Fin 19)).card by simp)
  have h₁ := localRank_le a s
  have h₂ := localRank_add8 a s
  obtain ⟨x,hx,hx',hn⟩ := zorn_exists_null_of_finrank_ge_two (evaluate a s).ker (by omega)
  have hu := supp_ker_bound hx
  rw [Fintype.card_fin] at hu
  exact ⟨x,⟨hx',hn⟩, by omega⟩

abbrev Labels := Fin 19
abbrev Factors (F : Type*) [Field F] := Labels → Form F

/-- A hypothetical nineteen-term law, cyclically reordered so the first
factor has a point attaining the global minimum. -/
def AtMinimum (F : Type*) [Field F] (m : ℕ) : Prop :=
  ∃ a b c : Factors F, Law a b c ∧ Floor a b c m ∧
    ∃ x, Point x ∧ (supp a x).card = m

theorem law_minimum [IsAlgClosed F] {a b c : Factors F} (h : Law a b c) :
    ∃ m, 4 ≤ m ∧ m ≤ 13 ∧ AtMinimum F m := by
  classical
  let p (m : ℕ) : Prop := ∃ x, Point x ∧
    ((supp a x).card = m ∨ (supp b x).card = m ∨ (supp c x).card = m)
  obtain ⟨v,hv,hcard⟩ := null_support_le_thirteen a
  have hex : ∃ k, p k := ⟨_,v,hv,Or.inl rfl⟩
  let k := Nat.find hex
  have hk : k ≤ 13 := (Nat.find_min' hex (show p (supp a v).card from
    ⟨v,hv,Or.inl rfl⟩)).trans hcard
  have hf : Floor a b c k := {
    first := fun x hx => Nat.find_min' hex ⟨x,hx,Or.inl rfl⟩
    second := fun x hx => Nat.find_min' hex ⟨x,hx,Or.inr (Or.inl rfl)⟩
    third := fun x hx => Nat.find_min' hex ⟨x,hx,Or.inr (Or.inr rfl)⟩ }
  obtain ⟨x,hx,h₁|h₂|h₃⟩ := Nat.find_spec hex
  · exact ⟨k,(h.four hx.1 hx.2).trans_eq h₁,hk,a,b,c,h,hf,x,hx,h₁⟩
  · exact ⟨k,(h.rot.four hx.1 hx.2).trans_eq h₂,hk,b,c,a,h.rot,hf.rot,x,hx,h₂⟩
  · exact ⟨k,(h.rot.rot.four hx.1 hx.2).trans_eq h₃,hk,c,a,b,h.rot.rot,hf.rot.rot,x,hx,h₃⟩

theorem rank_twenty_of_minima (h2 : (2 : F) ≠ 0)
    (h : (2 : AlgebraicClosure F) ≠ 0 → ∀ m, 4 ≤ m → m ≤ 13 →
      ¬ AtMinimum (AlgebraicClosure F) m) :
    20 ≤ tensorRank (zornTensor : Tensor 8 8 8 F) := by
  apply rank_twenty_of_exclusion h2
  intro h₂ a b c hl
  obtain ⟨m,hm₁,hm₂,hmin⟩ := law_minimum hl
  exact h h₂ m hm₁ hm₂ hmin

end
end OctonionRank.RankTwenty
