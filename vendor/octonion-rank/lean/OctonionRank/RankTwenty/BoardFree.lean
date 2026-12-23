module

public import OctonionRank.RankTwenty.AffineConstant

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Numerical Filter Cone

namespace Board

variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {x : X} {g h : Degrees ι} {b c : ℤ}
  {M : Pieces F (Degrees (More (More ι))) ((X × E) × E → V)}
  {P Q : System ((B.wide a).wide a) V}
variable {U W R Y : X → Submodule F E} {f m : X → Module.Dual F E}
  {S D : Set (Site X E)} {k : Grid ι} {l : Site X E → F}

open Hilbert.System

def free (B : Cone F (Degrees ι) X σ) (a : Basis α F E) (U W : X → Submodule F E) :=
  (regular ((B.wide a).wide a)).trim (domain U W)

theorem free_coherent (B : Cone F (Degrees ι) X σ) (a : Basis α F E)
    (U W : X → Submodule F E) : (free B a U W).Coherent :=
  (regular_coherent _).trim _

theorem absent_right (hc : c ≠ 0) :
    center (free B a U (fun _ => ⊥)) b c = zero B (E → E → F) := by
  apply le_antisymm _ (System.zero_le _)
  intro x g u hu
  rw [mem_center,free,mem_trim] at hu
  obtain ⟨⟨v,hv,he⟩,ho⟩ := hu
  have hz := reg_fiber (show Reg ((B.wide a).wide a) ((x,0),0) (place g b c) v from hv)
  apply (center_eq (B := B) (x := x) (a := a) (u := flatFn u) (v := 0)).mp
  filter_upwards [((B.wide a).extend_base a Prod.fst Prod.snd).tendsto _ |>.eventually hz,
    he,ho] with y hy hh ht
  by_cases hi : y ∈ domain U (fun _ => ⊥)
  · change u y.1.1 y.1.2 y.2 = 0
    rw [← hh hi,show y = (y.1,(0:E)) from Prod.ext rfl (show y.2 = 0 from by simpa using hi.2)]
    exact powers_at_zero hy hc
  exact ht hi

def atZero (E : Type*) [Zero E] (F : Type*) [Field F] : (E → E → F) →ₗ[F] F :=
  { toFun := fun u => u 0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem constant_range :
    (center (free B a U W) 0 0).range (fun _ => atZero E F) = regular B := by
  apply System.ext
  intro x g f
  rw [System.mem_range]
  constructor
  · rintro ⟨u,hu,he⟩
    rw [mem_center,free,mem_trim] at hu
    obtain ⟨⟨v,hv,hh⟩,_⟩ := hu
    have h := reg_constant_term (reg_constant_term (show
      Reg ((B.wide a).wide a) ((x,0),0) (place g 0 0) v from hv))
    refine h.congr (EventuallyEq.trans ?_ he)
    rw [SameOn,Cone.near_zero_iff,Cone.near_zero_iff] at hh
    exact hh.mono fun _ hy => hy 0 0 ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  intro hf
  have h := ((B.wide a).extend_base a Prod.fst Prod.snd).reg (y := ((x,0),0))
    ((B.extend_base a Prod.fst Prod.snd).reg (y := (x,0)) (show Reg B x g f from hf))
  let u := act (mask (F := F) (domain U W) F) (fun p => f p.1.1)
  refine ⟨wrap u,mem_center.mpr (trim_mem (P := regular _) (g := place g 0 0) h),?_⟩
  exact Eventually.of_forall fun y => mask_in (F := F)
    (show ((y,(0:E)),(0:E)) ∈ domain U W from ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩) _

theorem constant_kernel :
    (center (free B a U W) 0 0).kernel (fun _ => atZero E F) = zero B (E → E → F) := by
  apply le_antisymm _ (System.zero_le _)
  intro x g u hu
  rw [mem_kernel] at hu
  obtain ⟨hu,he⟩ := hu
  rw [mem_center,free,mem_trim] at hu
  obtain ⟨⟨v,hv,hh⟩,ho⟩ := hu
  have h := show Reg ((B.wide a).wide a) ((x,0),0) (place g 0 0) v from hv
  have h₁ := reg_degree_zero (reg_constant_term h)
  have h₂ := reg_degree_zero h
  rw [SameOn,Cone.near_zero_iff,Cone.near_zero_iff] at hh
  rw [Off,Cone.near_zero_iff,Cone.near_zero_iff] at ho
  rw [Cone.near_zero_iff] at h₂
  change u =ᶠ[B.near x] 0
  filter_upwards [h₁,h₂,he,hh,ho] with y hy h' hz hi ht
  funext s t
  by_cases hs : ((y,s),t) ∈ domain U W
  · exact (hi s t hs).symm.trans ((h' s t 0).trans ((hy s 0).trans
      ((hi 0 0 ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩).trans hz)))
  exact ht s t hs

end Board

end
end OctonionRank.RankTwenty.Hilbert
