module

public import OctonionRank.RankTwenty.OnSpace

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}

theorem choose_space (P : Submodule F V) (hd : d ≤ finrank F P) :
    ∃ W : Submodule F V, W ≤ P ∧ finrank F W = d := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hd
  let Q := Submodule.span F (Set.range v)
  refine ⟨Q.map P.subtype, P.map_subtype_le Q, ?_⟩
  rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hv, Fintype.card_fin]

theorem cut_space [FiniteDimensional F V] (P : Submodule F V) (hd : d + 1 ≤ finrank F P)
    (a : Dual F V) : ∃ W : Submodule F V, W ≤ P ∧ finrank F W = d ∧ ∀ x ∈ W, a x = 0 := by
  let f := a.domRestrict P
  have h := f.finrank_range_add_finrank_ker
  have h₁ : finrank F f.range ≤ 1 := f.range.finrank_le.trans_eq (finrank_self F)
  have h₂ : d ≤ finrank F f.ker := by omega
  obtain ⟨Q,hQ,hq⟩ := choose_space f.ker h₂
  refine ⟨Q.map P.subtype, P.map_subtype_le Q,
    (Submodule.finrank_map_subtype_eq P Q).trans hq, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hQ hx

def evaluate (a : ι → Dual F V) (s : Finset ι) : V →ₗ[F] (s → F) :=
  LinearMap.pi fun i => a i.val

theorem evaluate_apply (a : ι → Dual F V) (s : Finset ι) (v : V) (i : s) :
    evaluate a s v i = a i v := rfl

theorem evaluate_zero {a : ι → Dual F V} {s : Finset ι} {v : V} :
    evaluate a s v = 0 ↔ ∀ i ∈ s, a i v = 0 := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  · intro h
    funext i
    exact h i i.property

def localRank (a : ι → Dual F V) (s : Finset ι) : ℕ := finrank F (evaluate a s).range

theorem localRank_le (a : ι → Dual F V) (s : Finset ι) : localRank a s ≤ s.card := by
  simpa only [localRank, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
    (evaluate a s).range.finrank_le

theorem localRank_le_dim [FiniteDimensional F V] (a : ι → Dual F V) (s : Finset ι) :
    localRank a s ≤ finrank F V := (evaluate a s).finrank_range_le

theorem localRank_add [FiniteDimensional F V] (a : ι → Dual F V) (s : Finset ι) :
    localRank a s + finrank F (evaluate a s).ker = finrank F V :=
  (evaluate a s).finrank_range_add_finrank_ker

theorem singleton_surjective {a : ι → Dual F V} {s : Finset ι}
    (h : ∀ i ∈ s, ∃ v, a i v ≠ 0 ∧ ∀ j ∈ s, j ≠ i → a j v = 0) :
    Function.Surjective (evaluate a s) := by
  classical
  have he (i : s) : ∃ v, a i v ≠ 0 ∧ ∀ j : s, j ≠ i → a j v = 0 := by
    obtain ⟨v,hv,hh⟩ := h i i.property
    exact ⟨v,hv,fun j hj => hh j j.property (fun eq => hj (Subtype.ext eq))⟩
  choose v hv hzero using he
  intro w
  refine ⟨∑ i : s, (w i / a i (v i)) • v i, ?_⟩
  funext j
  rw [map_sum,Finset.sum_apply, Finset.sum_eq_single j]
  · rw [evaluate_apply, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hv j)]
  · intro i _ hij
    rw [evaluate_apply, map_smul, hzero i j (Ne.symm hij), smul_zero]
  · simp

theorem singleton_bound [FiniteDimensional F V] {a : ι → Dual F V} {s : Finset ι}
    (h : ∀ i ∈ s, ∃ v, a i v ≠ 0 ∧ ∀ j ∈ s, j ≠ i → a j v = 0) :
    s.card ≤ finrank F V := by
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
    finrank_le_finrank_of_surjective (singleton_surjective h)

end
end OctonionRank.RankTwenty
