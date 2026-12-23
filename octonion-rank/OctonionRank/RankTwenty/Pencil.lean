module

public import OctonionRank.RankTwenty.Pairing

@[expose] public section

/-! The three incident pencils at a singular two-space. The argument
uses the kernel pairing and works over an arbitrary field. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {W P Q : Space F} {x y z : Vec 8 F}

theorem Singular.extend (h : Singular W) {d : ℕ} (hd : finrank F W ≤ d) (hu : d ≤ 4) :
    ∃ P : Space F, W ≤ P ∧ Singular P ∧ finrank F P = d := by
  obtain ⟨T,ht,hdt⟩ := choose_space (d := d) (pSpace F) (by rw [pSpace_dim]; exact hu)
  obtain ⟨S,hs,hds⟩ := choose_space T (hdt.ge.trans' hd)
  have hreg : ZornPolarRegular (⊤ : Space F) := by
    intro v _ hv
    obtain ⟨w,hw⟩ := exists_polar_eq_one hv
    exact ⟨w,Submodule.mem_top,hw⟩
  obtain ⟨l,hl,he⟩ := zorn_reflectionProduct_maps_singular_subspaces ⊤ S W hreg le_top le_top
    ((pSpace_singular F).restrict (hs.trans ht)) h hds
  have hn : ∀ v ∈ l, zornNorm v ≠ 0 := fun _ hv => (hl _ hv).2
  refine ⟨T.map (zornReflectionProductLinear l),he.ge.trans (Submodule.map_mono hs),?_,
    (dim_map _ (zornReflectionProductLinear_injective _ hn) _).trans hdt⟩
  rintro _ ⟨v,hv,rfl⟩
  rw [zornReflectionProductLinear_apply,reflectionProduct_norm l _ hn]
  exact pSpace_singular F _ (ht hv)

def commonN (W : Space F) : Space F where
  carrier := {y | ∀ x ∈ W, zorn x y = 0}
  zero_mem' := fun _ _ => zorn_zero_right _
  add_mem' := fun hu hv x hx => by rw [zorn_add_right,hu x hx,hv x hx,zero_add]
  smul_mem' := fun c _ hv x hx => by rw [zorn_smul_right,hv x hx,smul_zero]

def commonP (W : Space F) : Space F where
  carrier := {y | ∀ x ∈ W, zorn y x = 0}
  zero_mem' := fun x _ => map_zero (zornRight x)
  add_mem' := fun hu hv x hx => by rw [zorn_add_left,hu x hx,hv x hx,zero_add]
  smul_mem' := fun c _ hv x hx => by rw [zorn_smul_left,hv x hx,smul_zero]

theorem mem_N : y ∈ commonN W ↔ ∀ x ∈ W, zorn x y = 0 := Iff.rfl
theorem mem_P : y ∈ commonP W ↔ ∀ x ∈ W, zorn y x = 0 := Iff.rfl
theorem mem_N_iff : y ∈ commonN W ↔ W ≤ prevKernel y :=
  ⟨fun h _ hx => mem_N.mp h _ hx,fun h => mem_N.mpr fun _ hx => h hx⟩
theorem mem_P_iff : y ∈ commonP W ↔ W ≤ nextKernel y :=
  ⟨fun h _ hx => mem_P.mp h _ hx,fun h => mem_P.mpr fun _ hx => h hx⟩

theorem commonN_le (hx : x ∈ W) : commonN W ≤ nextKernel x :=
  fun _ hy => mem_N.mp hy _ hx
theorem commonP_le (hx : x ∈ W) : commonP W ≤ prevKernel x :=
  fun _ hy => mem_P.mp hy _ hx

theorem commonN_anti (h : W ≤ P) : commonN P ≤ commonN W :=
  fun _ hy => mem_N.mpr fun _ hx => mem_N.mp hy _ (h hx)
theorem commonP_anti (h : W ≤ P) : commonP P ≤ commonP W :=
  fun _ hy => mem_P.mpr fun _ hx => mem_P.mp hy _ (h hx)

theorem le_NP (W : Space F) : W ≤ commonN (commonP W) :=
  fun _ hx => mem_N.mpr fun _ hy => mem_P.mp hy _ hx
theorem le_PN (W : Space F) : W ≤ commonP (commonN W) :=
  fun _ hx => mem_P.mpr fun _ hy => mem_N.mp hy _ hx

theorem singular_N (h : W ≠ ⊥) : Singular (commonN W) := by
  obtain ⟨_,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact (next_singular hn).restrict (commonN_le hx)

theorem singular_P (h : W ≠ ⊥) : Singular (commonP W) := by
  obtain ⟨_,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact (prev_singular hn).restrict (commonP_le hx)

theorem Frame.commonN_eq (e : Frame W) : commonN W = Submodule.span F {e.X} :=
  le_antisymm (fun _ hx => e.common_B (mem_N_iff.mp hx))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_N_iff.mpr e.X_common))

theorem Frame.commonP_eq (e : Frame W) : commonP W = Submodule.span F {e.Z} :=
  le_antisymm (fun _ hz => e.common_C (mem_P_iff.mp hz))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_P_iff.mpr e.Z_common))

structure Pencil (W : Space F) : Prop where
  sing : Singular W
  dim : finrank F W = 2

theorem Pencil.ne (h : Pencil W) : W ≠ ⊥ := ne_bot_of_dim (by decide) h.dim

theorem Pencil.upper_N (h : Pencil W) : finrank F (commonN W) ≤ 2 := by
  by_contra! hh
  obtain ⟨U,hu,hdu⟩ := choose_space (d := 3) (commonN W) hh
  obtain ⟨e⟩ := frame_exists U ((singular_N h.ne).restrict hu) hdu
  have := Submodule.finrank_mono ((le_PN W).trans (commonP_anti hu))
  rw [h.dim,e.commonP_eq,finrank_span_singleton e.Z_ne] at this
  omega

theorem Pencil.upper_P (h : Pencil W) : finrank F (commonP W) ≤ 2 := by
  by_contra! hh
  obtain ⟨U,hu,hdu⟩ := choose_space (d := 3) (commonP W) hh
  obtain ⟨e⟩ := frame_exists U ((singular_P h.ne).restrict hu) hdu
  have := Submodule.finrank_mono ((le_NP W).trans (commonN_anti hu))
  rw [h.dim,e.commonN_eq,finrank_span_singleton e.X_ne] at this
  omega

def fixedMiddle (W : Space F) (g : Vec 8 F) : Vec 8 F →ₗ[F] Dual F W :=
  LinearMap.mk₂ F (fun v u => cyc g v u.val)
    (by intros; rw [cyc_add_mid]) (by intros; rw [cyc_smul_mid]; rfl)
    (by intros; exact map_add (cycForm _ _) _ _) (by intros; exact map_smul (cycForm _ _) _ _)

theorem Pencil.exact_P (h : Pencil W) (hx : x ∈ commonN W) (hx' : x ≠ 0) :
    finrank F (commonP W) = 2 ∧ commonP W ≤ nextKernel x := by
  have hpt : Point x := ⟨hx',singular_N h.ne _ hx⟩
  obtain ⟨g,hg⟩ := exists_polar_eq_one hx'
  let f := fixedMiddle W g
  let U := nextKernel x ⊓ f.ker
  have hU : U ≤ commonP W := by
    intro v hv
    apply mem_P.mpr
    intro u hu
    apply (pair_zero hpt (mem_N_iff.mp hx hu) hv.1 hg).mp
    rw [cyc_rot]
    exact DFunLike.congr_fun (mem_ker.mp hv.2) (⟨u,hu⟩ : W)
  have hr := (dim_map_le_range f (nextKernel x)).trans f.range.finrank_le
  rw [Subspace.dual_finrank_eq,h.dim] at hr
  have hu : 2 ≤ finrank F U := by
    have h₁ := dim_map_inf f (nextKernel x)
    rw [next_dim hpt] at h₁
    unfold U
    omega
  have he := Submodule.eq_of_le_of_finrank_le hU (h.upper_P.trans hu)
  exact ⟨le_antisymm h.upper_P (hu.trans (Submodule.finrank_mono hU)),he.ge.trans inf_le_left⟩

def fixedLast (W : Space F) (g : Vec 8 F) : Vec 8 F →ₗ[F] Dual F W :=
  LinearMap.mk₂ F (fun v u => cyc g u.val v)
    (by intros; exact map_add (cycForm _ _) _ _) (by intros; exact map_smul (cycForm _ _) _ _)
    (by intros; exact cyc_add_mid _ _ _ _) (by intros; exact cyc_smul_mid _ _ _ _)

theorem Pencil.exact_N (h : Pencil W) (hz : z ∈ commonP W) (hz' : z ≠ 0) :
    finrank F (commonN W) = 2 ∧ commonN W ≤ prevKernel z := by
  have hpt : Point z := ⟨hz',singular_P h.ne _ hz⟩
  obtain ⟨g,hg⟩ := exists_polar_eq_one hz'
  let f := fixedLast W g
  let U := prevKernel z ⊓ f.ker
  have hU : U ≤ commonN W := by
    intro v hv
    apply mem_N.mpr
    intro u hu
    apply (pair_zero hpt hv.1 (mem_P_iff.mp hz hu) hg).mp
    rw [cyc_rot]
    exact DFunLike.congr_fun (mem_ker.mp hv.2) (⟨u,hu⟩ : W)
  have hr := (dim_map_le_range f (prevKernel z)).trans f.range.finrank_le
  rw [Subspace.dual_finrank_eq,h.dim] at hr
  have hu : 2 ≤ finrank F U := by
    have h₁ := dim_map_inf f (prevKernel z)
    rw [prev_dim hpt] at h₁
    unfold U
    omega
  have he := Submodule.eq_of_le_of_finrank_le hU (h.upper_N.trans hu)
  exact ⟨le_antisymm h.upper_N (hu.trans (Submodule.finrank_mono hU)),he.ge.trans inf_le_left⟩

theorem Pencil.others (h : Pencil W) : Pencil (commonN W) ∧ Pencil (commonP W) := by
  obtain ⟨U,hu,hs,hd⟩ := h.sing.extend (d := 3) (by rw [h.dim]; decide) (by decide)
  obtain ⟨e⟩ := frame_exists U hs hd
  exact ⟨⟨singular_N h.ne,(h.exact_N (mem_P_iff.mpr (hu.trans e.Z_common)) e.Z_ne).1⟩,
    ⟨singular_P h.ne,(h.exact_P (mem_N_iff.mpr (hu.trans e.X_common)) e.X_ne).1⟩⟩

theorem Pencil.next (h : Pencil W) : Pencil (commonN W) := h.others.1
theorem Pencil.prev (h : Pencil W) : Pencil (commonP W) := h.others.2

theorem Pencil.incident (h : Pencil W) (hy : y ∈ commonN W) (hz : z ∈ commonP W) :
    zorn y z = 0 := by
  by_cases hn : y = 0
  · rw [hn]; exact map_zero (zornRight z)
  exact (h.exact_P hy hn).2 hz

theorem Pencil.PN (h : Pencil W) : commonP (commonN W) = W :=
  (Submodule.eq_of_le_of_finrank_le (le_PN _) (by rw [h.next.prev.dim,h.dim])).symm

theorem Pencil.NP (h : Pencil W) : commonN (commonP W) = W :=
  (Submodule.eq_of_le_of_finrank_le (le_NP _) (by rw [h.prev.next.dim,h.dim])).symm

theorem Pencil.NN (h : Pencil W) : commonN (commonN W) = commonP W :=
  (Submodule.eq_of_le_of_finrank_le
    (show commonP W ≤ commonN (commonN W) from
      fun _ hz => mem_N.mpr fun _ hy => h.incident hy hz)
    (by rw [h.next.next.dim,h.prev.dim])).symm

theorem Pencil.PP (h : Pencil W) : commonP (commonP W) = commonN W :=
  (Submodule.eq_of_le_of_finrank_le
    (show commonN W ≤ commonP (commonP W) from
      fun _ hy => mem_P.mpr fun _ hz => h.incident hy hz)
    (by rw [h.prev.prev.dim,h.next.dim])).symm

end
end OctonionRank.RankTwenty
