module

public import OctonionRank.RankTwenty.MapTriangle

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ} {o : X} {g h d : Γ}
  {a b : Three → Vec 8 F} {l m : Form F} {W : Space F}
  {f : Vec 8 F →ₗ[F] E} {i : Three}

variable {A C : X → Three → Vec 8 F} {D : X → Vec 8 F →ₗ[F] (Three → F)}
    {m : Three → Γ} {T : X → Pack F E} {Z : X → Three → E}
    {P : X → Space F} {L : X → Vec 8 F →ₗ[F] E} {p : Γ}

def total (m : Three → Γ) := m 0 + m 1 + m 2

theorem cyclic_total (m : Three → Γ) (i : Three) :
    m (i+1)+m (i+2)+m i = total m := by
  fin_cases i
  · change m 1+m 2+m 0=m 0+m 1+m 2
    abel
  · change m 2+m 0+m 1=m 0+m 1+m 2
    abel
  rfl

theorem regular_components (ha : RegularColumns B o m A) (l k : Form F) (i : Three) :
    Reg B o (total m-m i) (fun y => components (A y) l k i) := by
  rw [← cyclic_total m i,add_sub_cancel_right]
  have hh := ((ha (i+2)) l).mul ((ha (i+1)) k)
  rw [add_comm] at hh
  exact (((ha (i+1)) l).mul ((ha (i+2)) k)).sub hh

theorem regular_assembly (ha : RegularColumns B o m A)
    (hz : RegularColumns B o (fun i => m i + g) Z) :
    RegV B o (total m+g) (fun y => assemble (A y) (Z y)) := by
  apply RegV.operator
  intro l
  apply RegV.operator
  intro k
  simp only [assemble_apply]
  apply RegV.sum_fn
  intro i _
  have h := RegV.smul (regular_components ha l k i) (hz i)
  rw [← add_assoc,sub_add_cancel] at h
  exact h

theorem regular_probe (hd : RegularDual B o m D) (i : Three) :
    RegV B o (-m i) (fun y => probe (D y) i) := by
  apply RegV.operator
  intro v
  apply RegV.scalar.mpr
  have hh := hd (RegV.const v) i
  rw [zero_sub] at hh
  exact hh

theorem regular_extract (hd : RegularDual B o m D) (ht : RegV B o g T) (i : Three) :
    RegV B o (g-total m + m i) (fun y => extract (D y) i (T y)) := by
  rw [← cyclic_total m i,show g-(m (i+1)+m (i+2)+m i)+m i =
    g+ -m (i+1)+ -m (i+2) by abel]
  exact ht.pair_eval (regular_probe hd (i+1)) (regular_probe hd (i+2))

theorem regular_resolve (hd : RegularDual B o m D) (ht : RegV B o g T)
    {s : X → Vec 8 F} (hs : RegV B o h s) :
    RegV B o (h+(g-total m)) (fun y => resolve (D y) (T y) (s y)) := by
  simp only [resolve_apply]
  apply RegV.sum_fn
  intro i _
  have hh := RegV.smul (hd hs i) (regular_extract hd ht i)
  rw [show h-m i+(g-total m+m i)=h+(g-total m) by abel] at hh
  exact hh

end Triality

end
end OctonionRank.RankTwenty.Hilbert
