module

public import OctonionRank.RankTwenty.Pencil

@[expose] public section

/-! The two six-dimensional spaces belonging to a singular pencil. -/
namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {W P : Space F} {x y z u v : Vec 8 F}

def fanN (W : Space F) := perp (commonN W)
def fanP (W : Space F) := perp (commonP W)

theorem Pencil.fanN_dim (h : Pencil W) : finrank F (fanN W) = 6 := by
  rw [fanN,perp_dim,h.next.dim]

theorem Pencil.fanP_dim (h : Pencil W) : finrank F (fanP W) = 6 := by
  rw [fanP,perp_dim,h.prev.dim]

theorem Pencil.in_fanN (h : Pencil W) : commonN W ≤ fanN W := h.next.sing.le_perp
theorem Pencil.in_fanP (h : Pencil W) : commonP W ≤ fanP W := h.prev.sing.le_perp

theorem next_le_fan (hx : x ∈ W) (hn : x ≠ 0) : nextKernel x ≤ fanN W :=
  (next_singular hn).le_perp.trans (perp_anti (commonN_le hx))

theorem prev_le_fan (hx : x ∈ W) (hn : x ≠ 0) : prevKernel x ≤ fanP W :=
  (prev_singular hn).le_perp.trans (perp_anti (commonP_le hx))

theorem span_grow {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {S : Submodule F V} {v : V} (hv : v ∉ S) :
    finrank F ↥(S ⊔ Submodule.span F {v}) = finrank F S + 1 := by
  have hlt : S < S ⊔ Submodule.span F {v} := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro he
    exact hv ((Submodule.span_singleton_le_iff_mem _ _).mp (le_sup_right.trans he.ge))
  have hh := Submodule.finrank_lt_finrank_of_lt hlt
  have hu := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span F {v})
  have hn : v ≠ 0 := by intro he; exact hv (he.symm ▸ S.zero_mem)
  rw [finrank_span_singleton hn] at hu
  omega

theorem Pencil.extend (h : Pencil W) (hu : u ∈ W) (hn : u ≠ 0) :
    ∃ v ∈ W, v ≠ 0 ∧ W = Submodule.span F {u} ⊔ Submodule.span F {v} := by
  let L := Submodule.span F {u}
  have hl : L ≤ W := (Submodule.span_singleton_le_iff_mem _ _).mpr hu
  have hd : finrank F L = 1 := finrank_span_singleton hn
  have ht : L < W := lt_of_le_of_ne hl (fun he => by rw [he,h.dim] at hd; omega)
  obtain ⟨v,hv,hv'⟩ := IsConcreteLE.exists_of_lt ht
  refine ⟨v,hv,fun he => hv' (he.symm ▸ L.zero_mem),Eq.symm
    (Submodule.eq_of_le_of_finrank_le (sup_le hl ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)) ?_)⟩
  rw [span_grow hv',hd,h.dim]

theorem Pencil.next_sum (h : Pencil W) (hu : u ∈ W) (hn : u ≠ 0)
    (hv : v ∈ W) (hn' : v ≠ 0) (he : W = Submodule.span F {u} ⊔ Submodule.span F {v}) :
    fanN W = nextKernel u ⊔ nextKernel v := by
  have hi : nextKernel u ⊓ nextKernel v = commonN W := by
    refine le_antisymm ?_ (le_inf (commonN_le hu) (commonN_le hv))
    intro b hb
    apply mem_N_iff.mpr
    rw [he,sup_le_iff,Submodule.span_singleton_le_iff_mem,Submodule.span_singleton_le_iff_mem]
    exact hb
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (nextKernel u) (nextKernel v)
  rw [hi,h.next.dim,next_dim ⟨hn,h.sing _ hu⟩,next_dim ⟨hn',h.sing _ hv⟩] at hd
  exact (Submodule.eq_of_le_of_finrank_le (sup_le (next_le_fan hu hn) (next_le_fan hv hn'))
    (by rw [h.fanN_dim]; omega)).symm

theorem Pencil.prev_sum (h : Pencil W) (hu : u ∈ W) (hn : u ≠ 0)
    (hv : v ∈ W) (hn' : v ≠ 0) (he : W = Submodule.span F {u} ⊔ Submodule.span F {v}) :
    fanP W = prevKernel u ⊔ prevKernel v := by
  have hi : prevKernel u ⊓ prevKernel v = commonP W := by
    refine le_antisymm ?_ (le_inf (commonP_le hu) (commonP_le hv))
    intro b hb
    apply mem_P_iff.mpr
    rw [he,sup_le_iff,Submodule.span_singleton_le_iff_mem,Submodule.span_singleton_le_iff_mem]
    exact hb
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (prevKernel u) (prevKernel v)
  rw [hi,h.prev.dim,prev_dim ⟨hn,h.sing _ hu⟩,prev_dim ⟨hn',h.sing _ hv⟩] at hd
  exact (Submodule.eq_of_le_of_finrank_le (sup_le (prev_le_fan hu hn) (prev_le_fan hv hn'))
    (by rw [h.fanP_dim]; omega)).symm

theorem Pencil.vanish (h : Pencil W) (hx : x ∈ W) (hy : y ∈ fanN W) (hz : z ∈ fanP W) :
    cyc x y z = 0 := by
  by_cases hn : x = 0
  · rw [hn,cyc_zero_left]
  obtain ⟨v,hv,hnv,he⟩ := h.extend hx hn
  rw [h.next_sum hx hn hv hnv he] at hy
  rw [h.prev_sum hx hn hv hnv he] at hz
  obtain ⟨y₁,h₁,y₂,h₂,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨z₁,h₃,z₂,h₄,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨g,hg⟩ := exists_polar_eq_one hnv
  have hzero : cyc z₂ x y₂ = 0 := by
    rw [pair_scalar ⟨hnv,h.sing _ hv⟩ h₄ h₂ hg,h.sing.ortho hv hx,zero_mul]
  rw [cyc_add_mid,(cyc_zero_iff x y₁).mpr h₁,zero_add,← cyc_rot (z₁+z₂),
    cyc_add_left,(cyc_zero_iff z₁ x).mpr h₃,zero_add,hzero]

theorem Pencil.otherN {Y Z : Space F} (hy : Pencil Y) (hz : Pencil Z)
    (he : commonP Y = commonN Z) : ∀ y ∈ Y, ∀ z ∈ Z, zorn y z = 0 := by
  have h₁ : commonN (commonP Y) = Y := hy.NP
  have h₂ : commonP (commonP Y) = Z := by rw [he,hz.PN]
  intro y hyy z hzz
  exact hy.prev.incident (h₁.ge hyy) (h₂.ge hzz)

theorem Pencil.fan_ne {Y Z : Space F} (hy : Pencil Y) (hz : Pencil Z)
    {y z : Vec 8 F} (hyy : y ∈ Y) (hzz : z ∈ Z) (hn : zorn y z ≠ 0) :
    fanP Y ≠ fanN Z := fun he => hn (hy.otherN hz (perp_inj he) _ hyy _ hzz)

theorem Pencil.fan_not_le {Y Z : Space F} (hy : Pencil Y) (hz : Pencil Z)
    {y z : Vec 8 F} (hyy : y ∈ Y) (hzz : z ∈ Z) (hn : zorn y z ≠ 0) :
    ¬fanP Y ≤ fanN Z := fun h =>
  hy.fan_ne hz hyy hzz hn (Submodule.eq_of_le_of_finrank_le h (by rw [hy.fanP_dim,hz.fanN_dim]))

end
end OctonionRank.RankTwenty
