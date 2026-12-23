module

public import OctonionRank.RankTwenty.VectorKernel

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter Hilbert.System
variable {Y H ρ : Type*} [AddCommGroup H] [Module F H] {φ : Y → X} {w : X → V}
variable {U W : X → Submodule F E} {A : X → Submodule F V} {r s : ℕ}
variable {p : X → E →ₗ[F] V} {d : Degrees ι}

def HasUnit (B : Cone F (Degrees ι) X σ) (x : X) (d : Degrees ι) :=
  ∃ f : X → F, Reg B x d f ∧ f x = 1

omit [DecidableEq ι] in
theorem HasUnit.add (h₁ : HasUnit B x g) (h₂ : HasUnit B x h) : HasUnit B x (g+h) := by
  obtain ⟨f,hf,he⟩ := h₁
  obtain ⟨k,hk,hh⟩ := h₂
  exact ⟨_,hf.mul hk,by rw [Pi.mul_apply,he,hh,one_mul]⟩

omit [DecidableEq ι] in
theorem HasUnit.zero (B : Cone F (Degrees ι) X σ) (x : X) : HasUnit B x 0 :=
  ⟨_,reg_one,rfl⟩

omit [DecidableEq ι] in
theorem HasUnit.zsmul (hu : HasUnit B x g) (n : ℤ) : HasUnit B x (n • g) := by
  induction n using Int.induction_on with
  | zero => rw [zero_smul]; exact .zero _ _
  | succ n ih =>
    rw [add_smul,one_smul]
    exact ih.add hu
  | pred n ih =>
    rw [sub_smul,one_smul,sub_eq_add_neg]
    obtain ⟨f,hf,he⟩ := hu
    exact ih.add ⟨_,hf.inv (by rw [he]; exact one_ne_zero),by simp [he]⟩

theorem Cone.Complete.unit [Finite ι] (hb : B.Complete) (x : X) (g : Degrees ι) :
    HasUnit B x g := by
  let _ := Fintype.ofFinite ι
  have h (i : ι) : HasUnit B x (axis i) := by
    obtain ⟨j,hj,he⟩ := hb.visible x i
    rw [← hj]
    exact ⟨_,(reg_coord B x j).scale (B.coord j x)⁻¹,inv_mul_cancel₀ he⟩
  rw [← axis_sum g]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h i).zsmul _).add ih

section
variable [FiniteDimensional F E] [FiniteDimensional F V]

omit [DecidableEq ι] in
theorem Family.kernel (hu : Family B U r) (hp : RegularMap B U d p)
    (hd : ∀ y, finrank F (nulls U p y) = s) : Family B (nulls U p) s := by
  refine ⟨hd,hp.gen_kernel (r := r-s) hu.gen ?_⟩
  intro y
  have he := sub_rank (p y) (U y)
  change finrank F (images U p y) + finrank F (nulls U p y) = _ at he
  rw [hd,hu.dim] at he
  omega

omit [DecidableEq ι] in
theorem family_kernel (hp : ∀ x a, RegV B x d (fun y => p y a))
    (hd : ∀ y, finrank F (p y).ker = r) : Family B (fun y => (p y).ker) r := by
  have he : nulls (fun _ => ⊤) p = fun y => (p y).ker := by
    funext y
    exact inf_eq_right.mpr le_top
  rw [← he]
  exact (family_flat (E := E) B).kernel (regularMap_of_const hp _) (s := r) (by rwa [he])

variable [Finite ι] [Finite σ] [IsAlgClosed F]

theorem Family.rank (hu : Family B U r) (hb : B.Complete) (hp : RegularMap B U d p)
    (hd : ∀ y, finrank F (images U p y) = s) :
    twist (t (-d)) (fibers B (images U p)).chi + (fibers B (nulls U p)).chi =
      (fibers B U).chi := by
  have hh := (fibers_coherent B U).rank hb p
  rwa [fibers_image_kernel,hp.range hu.gen hd,(fibers_coherent _ _).chi_shift hb] at hh

theorem Family.rank_surjective (hu : Family B U r) (hb : B.Complete) (hp : RegularMap B U d p)
    (hm : ∀ y, images U p y = A y) (hA : ∀ y, finrank F (A y) = s)
    (hk : ∀ y, nulls U p y = W y) :
    twist (t (-d)) (fibers B A).chi + (fibers B W).chi = (fibers B U).chi := by
  have h := hu.rank hb hp (s := s) (fun y => by rw [hm,hA])
  rwa [funext hm,funext hk] at h

end

end
end OctonionRank.RankTwenty.Hilbert
