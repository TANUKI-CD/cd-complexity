module

public import OctonionRank.RankTwenty.RankTools

@[expose] public section

/-! The common kernels of a singular three-space in cyclic coordinates,
and the two four-spaces which contain every match image. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F ι : Type*} [Field F] {W : Space F} {x y z : Vec 8 F}

def nextKernel (x : Vec 8 F) : Space F := (zornLeft x).ker
def prevKernel (x : Vec 8 F) : Space F := (zornRight x).ker

theorem mem_next : y ∈ nextKernel x ↔ zorn x y = 0 := Iff.rfl
theorem mem_prev : y ∈ prevKernel x ↔ zorn y x = 0 := Iff.rfl

theorem next_singular (hx : x ≠ 0) : Singular (nextKernel x) :=
  fun _ hy => zornNorm_eq_zero_of_mul_eq_zero_right hx (mem_next.mp hy)

theorem prev_singular (hx : x ≠ 0) : Singular (prevKernel x) :=
  fun _ hy => zero_product_left hx (mem_prev.mp hy)

theorem next_dim (hx : Point x) : finrank F (nextKernel x) = 4 := by
  have h := (zornLeft x).finrank_range_add_finrank_ker
  rw [zornLeft_four_at_null hx.1 hx.2, finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  unfold nextKernel
  omega

theorem prev_dim (hx : Point x) : finrank F (prevKernel x) = 4 := by
  have h : (prevKernel x).map conjEquiv.toLinearMap = nextKernel (conjEquiv x) := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      change zorn (zornConjugate x) (zornConjugate u) = 0
      rw [← zorn_conjugate_product,mem_prev.mp hu]
      exact map_zero zornConjugateLinear
    · intro hy
      refine ⟨conjEquiv y, ?_,by change zornConjugate (zornConjugate y) = y; rw [zornConjugate_involutive]⟩
      have hz : zorn (zornConjugate x) y = 0 := hy
      change zorn (zornConjugate y) x = 0
      have he := congrArg zornConjugate hz
      rw [zorn_conjugate_product, zornConjugate_involutive] at he
      exact he.trans (map_zero zornConjugateLinear)
  rw [← dim_map conjEquiv.toLinearMap conjEquiv.injective,h]
  exact next_dim ⟨conjEquiv.map_ne_zero_iff.mpr hx.1,(zornNorm_conjugate _).trans hx.2⟩

def four : Space F where
  carrier := {v | IsFour v}
  add_mem' := by
    rintro x y ⟨h₁,h₂,h₃,h₄⟩ ⟨g₁,g₂,g₃,g₄⟩
    simp [IsFour,h₁,h₂,h₃,h₄,g₁,g₂,g₃,g₄]
  zero_mem' := by simp [IsFour]
  smul_mem' := by
    rintro a v ⟨h₁,h₂,h₃,h₄⟩
    simp [IsFour,h₁,h₂,h₃,h₄]

theorem mem_four (x : Vec 8 F) : x ∈ four ↔ IsFour x := Iff.rfl

def fourSlot : Vec 4 F →ₗ[F] Vec 8 F where
  toFun v := ![v 0,v 1,v 2,0,0,0,0,v 3]
  map_add' u v := by funext i; fin_cases i <;> simp
  map_smul' r v := by funext i; fin_cases i <;> simp

theorem four_dim (F : Type*) [Field F] : finrank F (four (F := F)) = 4 := by
  let f (v : Vec 8 F) := ![v 0,v 1,v 2,v 7]
  have hl : Function.LeftInverse f fourSlot := by
    intro v
    funext j
    fin_cases j <;> rfl
  have he : (fourSlot (F := F)).range = four := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨rfl,rfl,rfl,rfl⟩
    · rintro ⟨h₃,h₄,h₅,h₆⟩
      refine ⟨f x, ?_⟩
      funext i
      fin_cases i <;> simp [fourSlot,f,h₃,h₄,h₅,h₆]
  rw [← he, finrank_range_of_inj hl.injective]
  simp

theorem center_mem_four (F : Type*) [Field F] : center F ∈ four := by
  simp [mem_four,IsFour,center]

theorem four_prod (u x y : Vec 8 F) (hx : IsFour x) (hy : IsFour y) :
    tri u (secondSlot x) (thirdSlot y) =
      (u 7 * (x 1*y 2-x 2*y 1) - u 4 * (x 2*y 0-x 0*y 2) -
        u 5 * (x 0*y 1-x 1*y 0)) := by
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hx
  obtain ⟨g₃,g₄,g₅,g₆⟩ := hy
  simp [tri,secondSlot,thirdSlot,zorn,dot,Fin.sum_univ_succ,h₃,h₄,h₅,h₆,g₃,g₄,g₅,g₆]
  ring

namespace Frame
variable (e : Frame W)

def C' := e.C.trans trEquiv
def X := e.B (center F)
def Z := e.C' (center F)

theorem X_ne : e.X ≠ 0 := e.B.map_ne_zero_iff.mpr (center_ne_zero _)
theorem Z_ne : e.Z ≠ 0 := e.C'.map_ne_zero_iff.mpr (center_ne_zero _)

theorem cyc_law (w : Vec 3 F) (v u : Vec 8 F) :
    cyc (e.A w) (e.B v) (e.C' u) = dot w (slices v u) := by
  change tri _ _ (traceDual (traceDual (e.C u))) = _
  rw [traceDual_invol,e.law]

theorem cyc_full (w v u : Vec 8 F) :
    cyc (e.fullA w) (e.B v) (e.C' u) = tri w (secondSlot v) (thirdSlot u) := by
  change tri _ _ (traceDual (traceDual (e.C u))) = _
  rw [traceDual_invol,e.full_law]

theorem mem_A (w : Vec 3 F) : e.A w ∈ W := e.image.le (mem_range_self _ _)
theorem obtain_A {v : Vec 8 F} (hv : v ∈ W) : ∃ w, e.A w = v := e.image.ge hv

theorem X_common : W ≤ prevKernel e.X := by
  intro w hw
  obtain ⟨v,rfl⟩ := e.obtain_A hw
  apply (cyc_zero_iff _ _).mp
  intro u
  obtain ⟨y,rfl⟩ := e.C'.surjective u
  rw [X,e.cyc_law]
  have he : slices (center F) y = 0 := by funext i; fin_cases i <;> simp [slices,center]
  simp [he,dot]

theorem Z_common : W ≤ nextKernel e.Z := by
  intro w hw
  obtain ⟨v,rfl⟩ := e.obtain_A hw
  apply (cyc_zero_iff _ _).mp
  intro u
  obtain ⟨y,rfl⟩ := e.B.surjective u
  rw [cyc_rot,Z,e.cyc_law]
  have he : slices y (center F) = 0 := by funext i; fin_cases i <;> simp [slices,center]
  simp [he,dot]

theorem common_B {v : Vec 8 F} (hv : W ≤ prevKernel v) : v ∈ Submodule.span F {e.X} := by
  obtain ⟨y,rfl⟩ := e.B.surjective v
  have hy : y = y 7 • center F := by
    apply slices_center
    intro j z
    have he := (cyc_zero_iff _ _).mpr (mem_prev.mp (hv (e.mem_A (Pi.single j 1)))) (e.C' z)
    rwa [e.cyc_law,single_dot] at he
  exact Submodule.mem_span_singleton.mpr ⟨y 7,(map_smul e.B _ _).symm.trans
    (congrArg e.B hy.symm)⟩

theorem common_C {v : Vec 8 F} (hv : W ≤ nextKernel v) : v ∈ Submodule.span F {e.Z} := by
  obtain ⟨z,rfl⟩ := e.C'.surjective v
  have hz : z = z 7 • center F := by
    apply slices_center
    intro j y
    have he := (cyc_zero_iff _ _).mpr (mem_next.mp (hv (e.mem_A (Pi.single j 1)))) (e.B y)
    rw [cyc_rot,e.cyc_law,single_dot,slices_skew,Pi.neg_apply,neg_eq_zero] at he
    exact he
  exact Submodule.mem_span_singleton.mpr ⟨z 7,(map_smul e.C' _ _).symm.trans
    (congrArg e.C' hz.symm)⟩

theorem four_B : four.map e.B.toLinearMap ≤ prevKernel e.Z := by
  rintro _ ⟨v,hv,rfl⟩
  apply (cyc_zero_iff _ _).mp
  intro a
  obtain ⟨w,rfl⟩ := e.fullA.surjective a
  change cyc (e.B v) (e.C' (center F)) (e.fullA w) = 0
  rw [← cyc_rot (e.fullA w),e.cyc_full,four_prod _ _ _ hv (center_mem_four _)]
  simp [center]

theorem four_C : four.map e.C'.toLinearMap ≤ nextKernel e.X := by
  rintro _ ⟨v,hv,rfl⟩
  apply (cyc_zero_iff _ _).mp
  intro a
  obtain ⟨w,rfl⟩ := e.fullA.surjective a
  change cyc (e.B (center F)) (e.C' v) (e.fullA w) = 0
  rw [← cyc_rot (e.fullA w),e.cyc_full,four_prod _ _ _ (center_mem_four _) hv]
  simp [center]

theorem incident : zorn e.X e.Z = 0 := e.four_B (Submodule.mem_map_of_mem (center_mem_four F))
theorem X_point : Point e.X := ⟨e.X_ne,zero_product_left e.Z_ne e.incident⟩
theorem Z_point : Point e.Z := ⟨e.Z_ne,zornNorm_eq_zero_of_mul_eq_zero_right e.X_ne e.incident⟩

theorem four_B_eq : four.map e.B.toLinearMap = prevKernel e.Z :=
  Submodule.eq_of_le_of_finrank_le e.four_B (by
    rw [prev_dim e.Z_point,dim_map _ e.B.injective,four_dim])

theorem four_C_eq : four.map e.C'.toLinearMap = nextKernel e.X :=
  Submodule.eq_of_le_of_finrank_le e.four_C (by
    rw [next_dim e.X_point,dim_map _ e.C'.injective,four_dim])

end Frame
end
end OctonionRank.RankTwenty
