module

public import OctonionRank.RankTwenty.LinearTools

@[expose] public section

/-! Every totally singular four-space needs thirteen terms, even when the
decomposition is given only on that four-space. The singleton argument
occurs before any use of an ambient nineteen-term hypothesis. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {ι : Type*}
variable {P W : Space F} {s : Finset ι} {a b c : ι → Form F}

theorem OnSpace.rank_le (h : OnSpace P s a b c) : tensorRank (zornRestriction P) ≤ s.card := by
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let U := (restrictionMatrix P rfl).mulVecLin
  refine tensorRank_le (Decomposition.ofEval (fun i => coeff U (a (e i)))
    (fun i j => b (e i) (Pi.single j 1)) (fun i k => c (e i) (Pi.single k 1)) ?_)
  intro x y
  funext j
  have hu : U x ∈ P := (restrictionMatrix_range P rfl).le (mem_range_self U x)
  have hh := h _ hu y (Pi.single j 1)
  rw [tri, dot_single] at hh
  rw [zornRestriction, eval_restrictTensor, eval_zornTensor, ← Matrix.mulVecLin_apply, hh]
  let f (i : ι) := a i (U x) * b i y * c i (Pi.single j 1)
  refine (Finset.sum_coe_sort s f).symm.trans ((e.sum_comp (fun i => f i)).symm.trans ?_)
  apply Finset.sum_congr rfl
  intro i _
  dsimp [f]
  rw [dot_coeff, ← linear_apply_eq_dot]

theorem Singular.restrict (h : Singular P) (hle : W ≤ P) : Singular W := fun x hx => h x (hle hx)

theorem Singular.rank_le (hP : Singular P) (hW : Singular W) (hd : finrank F P = finrank F W) :
    tensorRank (zornRestriction P) ≤ tensorRank (zornRestriction W) := by
  apply zorn_singular_restriction_rank_le (restrictionMatrix P rfl) (restrictionMatrix W rfl)
  · intro x
    exact hP _ ((restrictionMatrix_range P rfl).le (mem_range_self _ x))
  · intro x
    exact hW _ ((restrictionMatrix_range W rfl).le (mem_range_self _ x))
  · rw [restrictionMatrix_range, restrictionMatrix_range, hd]

def SeparatesC (P : Space F) : Prop := ∀ z, (∀ x ∈ P, ∀ y, tri x y z = 0) → z = 0

theorem OnSpace.separatesC (h : OnSpace P s a b c) (hp : SeparatesC P) :
    Function.Injective (evaluate c s) := by
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro z hz
  apply hp
  intro x hx y
  rw [h x hx]
  exact Finset.sum_eq_zero (fun i hi => by rw [evaluate_zero.mp hz i hi, mul_zero])

theorem OnSpace.thirteen_of_separates [Infinite F] (h : OnSpace P s a b c)
    (h2 : (2 : F) ≠ 0) (hP : Singular P) (hd : finrank F P = 4)
    (hp : SeparatesC P) : 13 ≤ s.card := by
  classical
  obtain ⟨W,hw,hdw⟩ := choose_space (d := 3) P (by omega)
  have h₁ := (h.mono hw).eleven h2 (hP.restrict hw) hdw
  by_contra! hlt
  have hh (i : ι) (hi : i ∈ s) : ∃ v, c i v ≠ 0 ∧ ∀ j ∈ s, j ≠ i → c j v = 0 := by
    obtain ⟨U,hu,hdu,hz⟩ := cut_space (d := 3) P (by omega) (a i)
    have hr := h.erase hu i hz
    have hr' := hr.eleven h2 (hP.restrict hu) hdu
    have he : (s.erase i).card = 11 := by
      have := Finset.card_erase_of_mem hi
      omega
    obtain ⟨_,v,_,hv,hs⟩ := hr.silent_lines h2 (hP.restrict hu) hdu he
    have hsil (j : ι) (hj : j ∈ s) (hne : j ≠ i) : c j v = 0 :=
      (hs j (Finset.mem_erase.mpr ⟨hne,hj⟩)).2
    refine ⟨v,fun hzero => hv (h.separatesC hp ?_),hsil⟩
    rw [map_zero, evaluate_zero]
    intro j hj
    by_cases hij : j = i
    · rwa [hij]
    exact hsil j hj hij
  have h₂ : s.card ≤ 8 := (singleton_bound hh).trans_eq (by simp [Vec])
  omega

def pSlot : Vec 4 F →ₗ[F] Vec 8 F where
  toFun v := ![v 0,v 1,v 2,0,0,0,v 3,0]
  map_add' u v := by funext i; fin_cases i <;> simp
  map_smul' r v := by funext i; fin_cases i <;> simp

def pSpace (F : Type*) [Field F] := (pSlot (F := F)).range

theorem pSlot_inj : Function.Injective (pSlot (F := F)) := by
  have h : Function.LeftInverse (fun x : Vec 8 F => ![x 0,x 1,x 2,x 6]) pSlot := by
    intro v
    funext j
    fin_cases j <;> rfl
  exact h.injective

theorem pSpace_dim (F : Type*) [Field F] : finrank F (pSpace F) = 4 := by
  rw [pSpace, finrank_range_of_inj pSlot_inj]
  simp [Vec]

theorem pSpace_singular (F : Type*) [Field F] : Singular (pSpace F) := by
  rintro _ ⟨x,rfl⟩
  simp [pSlot,zornNorm]

theorem pSpace_separates (F : Type*) [Field F] : SeparatesC (pSpace F) := by
  intro z hz
  have h (i : Fin 4) (j : Fin 8) :=
    hz _ (mem_range_self pSlot (Pi.single i 1)) (Pi.single j 1)
  funext j
  fin_cases j
  · simpa [tri,pSlot,zorn,dot,Fin.sum_univ_succ,Pi.single_apply] using h 0 0
  · simpa [tri,pSlot,zorn,dot,Fin.sum_univ_succ,Pi.single_apply] using h 0 1
  · simpa [tri,pSlot,zorn,dot,Fin.sum_univ_succ,Pi.single_apply] using h 0 2
  · simpa [tri,pSlot,zorn,dot,Fin.sum_univ_succ,Pi.single_apply] using h 0 3
  · simpa [tri,pSlot,zorn,dot,Fin.sum_univ_succ,Pi.single_apply] using h 2 3
  · simpa [tri,pSlot,zorn,dot,Fin.sum_univ_succ,Pi.single_apply] using h 1 3
  · simpa [tri,pSlot,zorn,dot,Fin.sum_univ_succ,Pi.single_apply] using h 1 2
  · simpa [tri,pSlot,zorn,dot,Fin.sum_univ_succ,Pi.single_apply] using h 3 3

theorem zornRestriction_four [Infinite F] (h2 : (2 : F) ≠ 0) (hP : Singular P)
    (hd : finrank F P = 4) : 13 ≤ tensorRank (zornRestriction P) := by
  apply le_trans _ ((pSpace_singular F).rank_le hP ((pSpace_dim F).trans hd.symm))
  obtain ⟨d⟩ := rank_hasDecomposition (zornRestriction (pSpace F))
  obtain ⟨a,ha⟩ := onSpace_restriction d
  simpa using ha.thirteen_of_separates h2 (pSpace_singular F) (pSpace_dim F) (pSpace_separates F)

theorem OnSpace.thirteen [Infinite F] (h : OnSpace P s a b c)
    (h2 : (2 : F) ≠ 0) (hP : Singular P) (hd : finrank F P = 4) : 13 ≤ s.card :=
  (zornRestriction_four h2 hP hd).trans h.rank_le

end
end OctonionRank.RankTwenty
