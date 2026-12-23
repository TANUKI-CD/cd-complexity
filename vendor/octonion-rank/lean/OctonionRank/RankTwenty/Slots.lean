module

public import OctonionRank.RankTwenty.MatchBound
public import OctonionRank.RankTwenty.Transport

@[expose] public section

/-! Transport the three input maps, including the contragredient action on
the *dual* of the output. The frame records a tensor identity and thus also
controls evaluations at either of the common kernel lines. -/

namespace OctonionRank.RankTwenty
open Module LinearMap

noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

def tri (x y z : Vec 8 F) : F := dot (zorn x y) z

theorem dot_symm (x y : Vec n F) : dot x y = dot y x := by
  apply Finset.sum_congr rfl
  exact fun _ _ => mul_comm _ _

@[simp] theorem dot_single (x : Vec n F) (j : Fin n) : dot x (Pi.single j 1) = x j := by
  simp [dot, Pi.single_apply]

@[simp] theorem single_dot (x : Vec n F) (j : Fin n) : dot (Pi.single j 1) x = x j :=
  (dot_symm _ _).trans (dot_single _ _)

def firstSlotLin : Vec 3 F →ₗ[F] Vec 8 F where
  toFun := firstSlot
  map_add' u v := by funext i; fin_cases i <;> simp [firstSlot]
  map_smul' r v := by funext i; fin_cases i <;> simp [firstSlot]

theorem firstSlotLin_inj : Function.Injective (firstSlotLin (F := F)) := by
  have h : Function.LeftInverse leading (firstSlotLin (F := F)) := by
    intro v
    funext i
    fin_cases i <;> rfl
  exact h.injective

def secondSlotLin : Vec 8 F →ₗ[F] Vec 8 F where
  toFun := secondSlot
  map_add' u v := by funext i; fin_cases i <;> simp [secondSlot, add_comm]
  map_smul' r v := by funext i; fin_cases i <;> simp [secondSlot]

theorem secondSlotLin_inj : Function.Injective (secondSlotLin (F := F)) := by
  let f (x : Vec 8 F) := ![x 0,x 4,x 5,-x 7,x 1,x 2,x 3,x 6]
  have h : Function.LeftInverse f (secondSlotLin (F := F)) := by
    intro v
    funext i
    fin_cases i <;> simp [f, secondSlotLin, secondSlot]
  exact h.injective

def thirdSlotLin : Vec 8 F →ₗ[F] Vec 8 F where
  toFun := thirdSlot
  map_add' u v := by funext i; fin_cases i <;> simp [thirdSlot, add_comm]
  map_smul' r v := by funext i; fin_cases i <;> simp [thirdSlot]

theorem thirdSlotLin_inj : Function.Injective (thirdSlotLin (F := F)) := by
  let f (x : Vec 8 F) := ![x 3,-x 5,x 4,x 6,-x 2,x 1,-x 0,x 7]
  have h : Function.LeftInverse f (thirdSlotLin (F := F)) := by
    intro v
    funext i
    fin_cases i <;> simp [f, thirdSlotLin, thirdSlot]
  exact h.injective

def asEquiv (e : Vec n F →ₗ[F] Vec n F) (he : Function.Injective e) :
    Vec n F ≃ₗ[F] Vec n F := LinearEquiv.ofBijective e ⟨he, injective_iff_surjective.mp he⟩

def transposePush (e : Vec n F ≃ₗ[F] Vec n F) : Vec n F →ₗ[F] Vec n F where
  toFun z i := dot (e.symm (Pi.single i 1)) z
  map_add' u v := by funext i; exact map_add (dotLinear _) u v
  map_smul' s v := by funext i; exact map_smul (dotLinear _) s v

theorem dot_transposePush (e : Vec n F ≃ₗ[F] Vec n F) (x z : Vec n F) :
    dot (e x) (transposePush e z) = dot x z := by
  let f := (dotLinear z).comp e.symm.toLinearMap
  have h : transposePush e z = fun i => f (Pi.single i 1) := by
    funext i
    exact dot_symm _ _
  rw [h, dot_symm, ← linear_apply_eq_dot, dot_symm x]
  change dot z (e.symm (e x)) = dot z x
  rw [e.symm_apply_apply]

theorem transposePush_inj (e : Vec n F ≃ₗ[F] Vec n F) :
    Function.Injective (transposePush e) := by
  intro x y h
  funext i
  have he := congrArg (dot (e (Pi.single i 1))) h
  simpa only [dot_transposePush, single_dot] using he

structure Frame (W : Submodule F (Vec 8 F)) where
  A : Vec 3 F →ₗ[F] Vec 8 F
  B : Vec 8 F ≃ₗ[F] Vec 8 F
  C : Vec 8 F ≃ₗ[F] Vec 8 F
  inj : Function.Injective A
  image : A.range = W
  law : ∀ w x y, tri (A w) (B x) (C y) = dot w (slices x y)
  fullA : Vec 8 F ≃ₗ[F] Vec 8 F
  agrees : ∀ w, fullA (firstSlot w) = A w
  full_law : ∀ a x y, tri (fullA a) (B x) (C y) = tri a (secondSlot x) (thirdSlot y)

theorem frame_of_autotopy {W : Submodule F (Vec 8 F)} (g : ZornAutotopy F)
    (h : (firstSlotLin (F := F)).range.map g.first.toLinearMap = W) :
    Nonempty (Frame W) := by
  refine ⟨⟨g.first.toLinearMap.comp firstSlotLin,
    (asEquiv secondSlotLin secondSlotLin_inj).trans g.second,
    (asEquiv thirdSlotLin thirdSlotLin_inj).trans
      (asEquiv (transposePush g.output) (transposePush_inj _)),
    g.first.injective.comp firstSlotLin_inj, (range_comp _ _).trans h, ?_, g.first, fun _ => rfl, ?_⟩⟩
  · intro w x y
    change dot (zorn (g.first (firstSlot w)) (g.second (secondSlot x)))
      (transposePush g.output (thirdSlot y)) = _
    rw [g.law, dot_transposePush, slices_eq_zorn]
  · intro a x y
    change dot (zorn (g.first a) (g.second (secondSlot x)))
      (transposePush g.output (thirdSlot y)) = _
    rw [g.law, dot_transposePush]
    rfl

theorem frame_exists (W : Submodule F (Vec 8 F)) (hW : ∀ x ∈ W, zornNorm x = 0)
    (hd : finrank F W = 3) : Nonempty (Frame W) := by
  let S := (firstSlotLin (F := F)).range
  have hS : ∀ x ∈ S, zornNorm x = 0 := by
    rintro _ ⟨x, rfl⟩
    simp [firstSlotLin, firstSlot, zornNorm]
  have hs : finrank F S = finrank F W := by
    rw [hd, finrank_range_of_inj firstSlotLin_inj]
    simp [Vec]
  have hReg : ZornPolarRegular (⊤ : Submodule F (Vec 8 F)) := by
    intro x _ hx
    obtain ⟨y, hy⟩ := exists_polar_eq_one hx
    exact ⟨y, Submodule.mem_top, hy⟩
  obtain ⟨l, hl, hlm⟩ := zorn_reflectionProduct_maps_singular_subspaces
    ⊤ S W hReg le_top le_top hS hW hs
  have he : ∃ g : ZornAutotopy F, ∀ x ∈ S, g.first x = zornReflectionProduct l x := by
    by_cases hEven : l.length % 2 = 0
    · obtain ⟨g,hg⟩ := zorn_autotopy_of_even_reflectionProduct l
        (fun a ha => (hl a ha).2) hEven
      exact ⟨g, fun x _ => hg x⟩
    let v : Vec 8 F := ![0,0,0,1,0,0,1,0]
    have hv : zornNorm v ≠ 0 := by simp [v, zornNorm]
    have hf (x : Vec 8 F) (hx : x ∈ S) : zornReflection v x = x := by
      apply zornReflection_fixes
      obtain ⟨y,rfl⟩ := hx
      simp [v, firstSlotLin, firstSlot, zornPolar]
    obtain ⟨g,hg⟩ := zorn_autotopy_of_even_reflectionProduct (v :: l)
      (by intro a ha; rcases List.mem_cons.mp ha with rfl | ha; exact hv; exact (hl a ha).2)
      (by rw [List.length_cons]; omega)
    refine ⟨g, fun x hx => ?_⟩
    rw [hg]
    change zornReflectionProduct l (zornReflection v x) = _
    rw [hf x hx]
  obtain ⟨g,hg⟩ := he
  apply frame_of_autotopy g
  rw [← hlm]
  change S.map g.first.toLinearMap = _
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,(zornReflectionProductLinear_apply l x).trans (hg x hx).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,(hg x hx).trans (zornReflectionProductLinear_apply l x).symm⟩

end
end OctonionRank.RankTwenty
