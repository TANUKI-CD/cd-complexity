module

public import OctonionRank.RankTwenty.CrossCount

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


theorem perp_flip {U V : Space F} (h : U ≤ perp V) : V ≤ perp U := by
  exact fun _ hv => mem_perp.mpr fun u hu => (zornPolar_symm _ _).trans (mem_perp.mp (h hu) _ hv)

theorem Singular.sum (h : Singular W) (hp : Singular P) (hle : P ≤ perp W) :
    Singular (W ⊔ P) := by
  intro w hw
  obtain ⟨v,hv,u,hu,rfl⟩ := Submodule.mem_sup.mp hw
  rw [zornNorm_add,h _ hv,hp _ hu,mem_perp.mp (hle hu) v hv,zero_add,zero_add]

theorem dim_pos_mem (hx : x ∈ W) (hn : x ≠ 0) : 0 < finrank F W := by
  have := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton hn] at this

theorem Pencil.inf_line (hw : Pencil W) (hx : x ∈ W) (hn : x ≠ 0)
    (hp : x ∈ P) (hlt : ¬W ≤ P) : W ⊓ P = Submodule.span F {x} := by
  have hh : W ⊓ P < W := lt_of_le_of_ne inf_le_left (fun he => hlt (he.ge.trans inf_le_right))
  have hb := Submodule.finrank_lt_finrank_of_lt hh
  rw [hw.dim] at hb
  symm
  apply Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show x ∈ W ⊓ P from ⟨hx,hp⟩))
  rw [finrank_span_singleton hn]
  omega

theorem line_eq_of_one (hx : x ∈ W) (hn : x ≠ 0) (hd : finrank F W = 1) :
    W = Submodule.span F {x} :=
  (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    (by rw [hd,finrank_span_singleton hn])).symm

theorem line_le_of_one (hx : x ∈ W) (hn : x ≠ 0) (hd : finrank F W = 1)
    (hp : x ∈ P) : W ≤ P := by
  rw [line_eq_of_one hx hn hd]
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr hp

theorem Pencil.common_point (hw : Pencil W) (hp : Pencil P) (hx : x ∈ W) (hn : x ≠ 0)
    (hx' : x ∈ P) (hle : P ≤ perp W) :
    ∃ y ∈ commonN W, y ∈ commonN P ∧ y ≠ 0 := by
  have hi := dim_pos_mem (show x ∈ W ⊓ P from ⟨hx,hx'⟩) hn
  have hd := Submodule.finrank_sup_add_finrank_inf_eq W P
  rw [hw.dim,hp.dim] at hd
  obtain ⟨U,hu,hs,hdu⟩ := (hw.sing.sum hp.sing hle).extend (d := 3) (by omega) (by decide)
  obtain ⟨e⟩ := frame_exists U hs hdu
  exact ⟨e.X,mem_N_iff.mpr ((sup_le_iff.mp hu).1.trans e.X_common),
    mem_N_iff.mpr ((sup_le_iff.mp hu).2.trans e.X_common),e.X_ne⟩

/-- The two nonzero off-diagonal entries of the kernel pairing force
the two common pencils through x to be nonorthogonal. -/
theorem not_orthogonal (hy : Pencil Y) (hz : Pencil Z)
    (hxY : x ∈ commonP Y) (hxZ : x ∈ commonN Z) (hn : x ≠ 0)
    (hyy : y ∈ Y) (hy' : y ≠ 0) (hzz : z ∈ Z)
    (he : zorn y z = 0) (hd₁ : y ∉ commonP Z) (hd₂ : z ∉ commonN Y) :
    ¬commonN Z ≤ fanP Y := by
  intro ho
  obtain ⟨t,ht,ht',htn⟩ := hy.prev.common_point hz.next hxY hn hxZ ho
  rw [hy.NP] at ht
  rw [hz.NN] at ht'
  have hs : ¬Y ≤ prevKernel z := fun h => hd₂ (mem_N_iff.mpr h)
  have hh : t ∈ Y ⊓ prevKernel z := ⟨ht,commonP_le hzz ht'⟩
  rw [hy.inf_line hyy hy' (mem_prev.mpr he) hs] at hh
  apply hd₁
  have hx' : t ∈ Submodule.span F {y} := hh
  have := line_le_of_one hx' htn (finrank_span_singleton hy') ht'
  exact this (Submodule.mem_span_singleton_self _)

theorem opposite_fans (hy : Pencil Y) (hz : Pencil Z) (hx : Point x)
    (hxY : x ∈ commonP Y) (hxZ : x ∈ commonN Z) :
    Z ≤ fanN Y ∧ Y ≤ fanP Z := by
  obtain ⟨g,hg⟩ := exists_polar_eq_one hx.1
  constructor
  · intro z hzz
    obtain ⟨U,hu,hd,he⟩ := cut_space (d := 1) Y hy.dim.ge (cycForm z g)
    obtain ⟨y,hm,hn⟩ := exists_nonzero_of_dim (W := U) (by omega)
    have hyy := hu hm
    apply next_le_fan hyy hn
    exact (pair_zero hx (mem_N_iff.mp hxZ hzz) (mem_P_iff.mp hxY hyy) hg).mp (he _ hm)
  · intro y hyy
    obtain ⟨U,hu,hd,he⟩ := cut_space (d := 1) Z hz.dim.ge (cycForm g y)
    obtain ⟨z,hm,hn⟩ := exists_nonzero_of_dim (W := U) (by omega)
    have hzz := hu hm
    apply prev_le_fan hzz hn
    apply (pair_zero hx (mem_N_iff.mp hxZ hzz) (mem_P_iff.mp hxY hyy) hg).mp
    rw [cyc_rot]
    exact he _ hm

end
end OctonionRank.RankTwenty
