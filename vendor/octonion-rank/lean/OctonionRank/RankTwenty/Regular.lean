module

public import OctonionRank.RankTwenty.ConeLocal

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter

theorem reg_form (hf : f ∈ B.forms g) : Reg B x g f := local_of_mem hf
theorem reg_coord (B : Cone F Γ X σ) (x : X) (i : σ) : Reg B x (B.deg i) (B.coord i) :=
  reg_form (B.variable_mem i)
theorem reg_const (r : F) : Reg B x 0 (fun _ => r) := reg_form (B.constant r)
theorem reg_one : Reg B x 0 1 := reg_form B.one
theorem reg_zero : Reg B x g 0 := reg_form (Submodule.zero_mem _)

namespace Reg

theorem congr (hf : Reg B x g f) (he : f =ᶠ[B.near x] f') : Reg B x g f' :=
  LocalAt.congr hf B.forms_fg.stable he

theorem nonzero (hf : Reg B x g f) (he : f x ≠ 0) : ∀ᶠ y in B.near x, f y ≠ 0 := by
  obtain ⟨_,p,_,hp,hq⟩ := hf
  exact (Cone.near_nonzero hq (mul_ne_zero hp he)).mono fun y hy => right_ne_zero_of_mul hy

theorem add (hf : Reg B x g f) (hf' : Reg B x g f') : Reg B x g (f+f') :=
  LocalAt.add hf hf' B.forms_fg.stable

theorem neg (hf : Reg B x g f) : Reg B x g (-f) := by
  obtain ⟨k,p,hp,hx,hf⟩ := hf
  exact ⟨k,p,hp,hx,by rw [smul_neg]; exact Submodule.neg_mem _ hf⟩

theorem sub (hf : Reg B x g f) (hf' : Reg B x g f') : Reg B x g (f-f') := by
  rw [sub_eq_add_neg]; exact hf.add hf'.neg

theorem mul (hf : Reg B x g f) (hf' : Reg B x h f') : Reg B x (g+h) (f*f') := by
  rw [add_comm]
  exact hf.smul hf' B.forms_fg.stable

theorem scale (hf : Reg B x g f) (r : F) : Reg B x g (r • f) := by
  simpa [Pi.smul_def,Pi.mul_def] using (reg_const r).mul hf

theorem inv (hf : Reg B x g f) (he : f x ≠ 0) : Reg B x (-g) f⁻¹ := by
  obtain ⟨k,p,hp,hx,hf⟩ := hf
  change p*f ∈ B.forms (g+k) at hf
  refine ⟨_,_,Cone.mul hf hf,mul_ne_zero
    (mul_ne_zero hx he) (mul_ne_zero hx he),?_⟩
  rw [show -g + (g+k + (g+k)) = k+(g+k) by abel,
    show ((p*f)*(p*f)) • f⁻¹ = p*(p*f) by
      funext y
      by_cases h : f y = 0
      · simp [h]
      simp [smul_eq_mul]
      field_simp]
  exact Cone.mul hp hf

theorem div (hf : Reg B x g f) (hf' : Reg B x h f') (he : f' x ≠ 0) :
    Reg B x (g-h) (f/f') := by
  rw [sub_eq_add_neg,div_eq_mul_inv]
  exact hf.mul (hf'.inv he)

theorem sum {s : Finset ι} {p : ι → X → F} (hf : ∀ i ∈ s, Reg B x g (p i)) :
    Reg B x g (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (reg_zero (B := B) (x := x) (g := g))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih (fun j hj => hf j (by simp [hj])))

theorem prod {s : Finset ι} {p : ι → X → F} {w : ι → Γ}
    (hf : ∀ i ∈ s, Reg B x (w i) (p i)) :
    Reg B x (∑ i ∈ s, w i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (reg_one (B := B) (x := x))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (hf i (by simp)).mul (ih (fun j hj => hf j (by simp [hj])))

end Reg

end
end OctonionRank.RankTwenty.Hilbert
