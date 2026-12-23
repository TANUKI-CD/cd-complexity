module

public import OctonionRank.RankTwenty.FreeArrows

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


theorem identity_trace {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (d : ι → V) (f : ι → Dual F V)
    (he : ∀ v, ∑ i, f i v • d i = v) :
    ∑ i, f i (d i) = (finrank F V : F) := by
  let B := Module.finBasis F V
  have h₁ (i) : f i (d i) = ∑ j, f i (B j) * B.coord j (d i) := by
    have hh := congrArg (f i) (B.sum_repr (d i))
    rw [map_sum] at hh
    rw [← hh]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,Basis.coord_apply,mul_comm]
  have h₂ (j) : ∑ i, f i (B j) * B.coord j (d i) = 1 := by
    have hh := congrArg (B.coord j) (he (B j))
    rw [map_sum] at hh
    simpa only [map_smul,smul_eq_mul,Basis.coord_apply,Basis.repr_self_apply,ite_true] using hh
  rw [Finset.sum_congr rfl (fun i _ => h₁ i),Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun j _ => h₂ j)]
  simp

namespace Four
variable (h : Four a b c x I)
include h

variable [IsAlgClosed F]


theorem dual_row (hg : zornPolar x u = 1) (hi : i ∈ I)
    (he : ¬FreeAt a c x I i) :
    ∃ q : nextKernel x, c i q = 0 ∧ ∀ w ∈ prevKernel x, cyc w u q = a i w := by
  obtain ⟨z,m⟩ := h.mark hi
  have hh : c i z = 0 := by
    by_contra hn
    exact he ⟨hi,fun _ e hi' => hn (mem_evaluate_ker.mp (e.on_mark m hi') _ hi')⟩
  obtain ⟨t,ht⟩ := form_proportional (W := prevKernel x) (p := a i) (q := cycForm u z)
    (fun w hw hz => (m.test w hw).mp ((pair_zero h.base hw m.mem hg).mp
      ((cyc_rot w u z).trans hz)))
  refine ⟨⟨t • z,(nextKernel x).smul_mem _ m.mem⟩,?_,?_⟩
  · change c i (t • z) = _
    rw [map_smul,hh,smul_zero]
  intro w hw
  change cycForm w u (t • z) = _
  rw [map_smul,smul_eq_mul,cycForm_apply,cyc_rot,ht w hw,cycForm_apply]

omit [IsAlgClosed F] in
theorem dual_sum (hg : zornPolar x u = 1) (d : I → nextKernel x)
    (hd : ∀ i, ∀ w ∈ prevKernel x, cyc w u (d i) = a i w) (v : nextKernel x) :
    ∑ i : I, (b i u * c i v) • d i = v := by
  let t : nextKernel x := ∑ i : I, (b i u * c i v) • d i
  change t = v
  by_contra hn
  have ht : (t : Vec 8 F) - v ≠ 0 := sub_ne_zero.mpr (fun he => hn (Subtype.ext he))
  obtain ⟨w,hw,he⟩ := pair_nonzero_right h.base ((nextKernel x).sub_mem t.property v.property)
    ht hg
  apply he
  rw [cyc_sub_end,sub_eq_zero,h.law.trimC (h.C_supp v.property),← Finset.sum_coe_sort I]
  unfold t
  rw [Submodule.coe_sum,← cycForm_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Submodule.coe_smul_of_tower,map_smul,smul_eq_mul,cycForm_apply,hd i w hw]
  ring

theorem exists_free : ∃ i, FreeAt a c x I i := by
  by_contra! he
  obtain ⟨u,hg⟩ := exists_polar_eq_one h.base.1
  choose d hd hd' using fun i : I => h.dual_row hg i.property (he i)
  let f : I → Dual F (nextKernel x) := fun i => b i u • (c i).domRestrict (nextKernel x)
  have hh := identity_trace d f (h.dual_sum hg d hd')
  have hf (i) : f i (d i) = 0 := by
    change b i u * c i (d i) = _
    rw [hd,mul_zero]
  rw [next_dim h.base,Finset.sum_eq_zero (fun i _ => hf i)] at hh
  have hn := mul_ne_zero h.two h.two
  apply hn
  push_cast at hh
  rw [show (2:F) * 2 = 4 by ring,← hh]

end Four

end
end OctonionRank.RankTwenty
