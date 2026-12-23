module

public import OctonionRank.RankTwenty.BoardDelete

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Hilbert.System Filter
variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ} {a : Basis α F E} {x : X}
  {g : Degrees (More ι)} {d : Degrees ι} {S : Set X}
  {U W : X → Submodule F E} {f l : X → Module.Dual F E} {v : X → E}
  {u : X × E → F}

theorem reg_fiber (hu : Reg (B.wide a) (x,0) g u) :
    ∀ᶠ y in B.near x, (fun v => u (y,v)) ∈ powers F E (Cone.vertical ι g) := by
  obtain ⟨k,p,hp,hx,he⟩ := hu
  obtain ⟨r,q,hq,hy,rfl,rfl⟩ := Cone.zero_denominator hp hx
  filter_upwards [Cone.near_nonzero hq hy] with y hh
  have hw := Cone.fiber_form he y
  rw [map_add,show Cone.vertical ι (baseDeg ι r) = 0 from rfl,add_zero] at hw
  have hr := Submodule.smul_mem _ (q y)⁻¹ hw
  simpa only [smul_eq_mul,Pi.mul_apply,Function.comp_apply,Pi.smul_def,
    inv_mul_cancel_left₀ hh] using hr

theorem reg_constant_term {h : Degrees ι} {n : ℤ}
    (hu : Reg (B.wide a) (x,0) (enlarge ι (h,n)) u) :
    Reg B x h (fun t => u (t,0)) := by
  have he : (B.wide a).RegularAt B (fun t => (t,0)) (Cone.replace 0) x := by
    rintro (j|j)
    · change Reg B x (Cone.replace 0 (baseDeg ι (B.deg j))) (B.coord j)
      rw [Cone.replace_base]; exact reg_coord _ _ _
    change Reg B x (Cone.replace 0 (fiberDeg ι)) (fun _ => a.coord j 0)
    rw [Cone.replace_fiber]; exact reg_const _
  have h' := he.reg hu
  rw [Cone.replace_grow,smul_zero,add_zero] at h'
  exact h'

theorem reg_degree_zero {h : Degrees ι} (hu : Reg (B.wide a) (x,0) (enlarge ι (h,0)) u) :
    ∀ᶠ y in B.near x, ∀ v w, u (y,v) = u (y,w) :=
  (reg_fiber hu).mono fun _ hy => powers_degree_zero hy

end
end OctonionRank.RankTwenty.Hilbert
