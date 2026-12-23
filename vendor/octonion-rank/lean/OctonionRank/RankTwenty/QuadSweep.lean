module

public import OctonionRank.RankTwenty.QuadSize

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Cone
namespace Quad

variable {x y e : Vec 8 F}

def sweep (e v : Vec 8 F) := zornPolar e v • v + (-zornNorm v) • e

theorem sweep_norm (he : zornNorm e = 0) (v : Vec 8 F) : zornNorm (sweep e v) = 0 := by
  rw [sweep,zornNorm_add,zornNorm_smul,zornNorm_smul,he,zornPolar_smul_left,
    zornPolar_smul_right,zornPolar_symm v e]
  ring

theorem sweep_form (e : Vec 8 F) : FormV (linearCone F (Vec 8 F)) 2 (sweep e) := by
  have m (i j : Fin 8) : (fun v : Vec 8 F => v i * v j) ∈ powers F (Vec 8 F) 2 := by
    have h := powers_mul (powers_linear (F := F) (E := Vec 8 F) (LinearMap.proj i))
      (powers_linear (LinearMap.proj j))
    exact h
  have hn : zornNorm ∈ powers F (Vec 8 F) 2 := by
    have h := Submodule.sub_mem _ (m 0 7) (Submodule.add_mem _
      (Submodule.add_mem _ (m 1 4) (m 2 5)) (m 3 6))
    exact h
  intro l
  have h := Submodule.sub_mem _ (powers_mul (powers_linear (zornPolarForm e))
    (powers_linear l)) (Submodule.smul_mem _ (l e) hn)
  have he : (fun v => l (sweep e v)) = (⇑(zornPolarForm e)) * (⇑l) - l e • zornNorm := by
    funext v
    unfold sweep
    change l (_ + _ : Vec 8 F) = zornPolar e v * l v - l e * zornNorm v
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,neg_mul,mul_comm (zornNorm v),sub_eq_add_neg]
  rw [he]
  exact h

theorem sweep_separates [Infinite F] (he : e ≠ 0) (hx : x ≠ 0) :
    ∃ v, zornPolar x (sweep e v) ≠ 0 := by
  by_contra! h
  have h₁ : zornPolar x e = 0 := by
    by_contra hn
    have hs : Singular (tangent e) := by
      intro v hv
      have hh := h v
      rw [sweep,zornPolar_add_right,zornPolar_smul_right,zornPolar_smul_right,
        mem_tangent.mp hv,zero_mul,zero_add] at hh
      exact neg_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn)
    have hh := hs.le_four
    rw [tangent_dim he] at hh
    omega
  obtain ⟨a,ha⟩ := exists_polar_eq_one he
  obtain ⟨b,hb⟩ := exists_polar_eq_one hx
  have ht := powers_cancel (powers_linear (zornPolarForm e)) (powers_linear (zornPolarForm x))
    (a := a) (ha.trans_ne one_ne_zero) (fun v hv => by
      have hh := h v
      rw [sweep,zornPolar_add_right,zornPolar_smul_right,zornPolar_smul_right,h₁,mul_zero,add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hv) b
  exact (hb.trans_ne one_ne_zero) ht

theorem common_tip [Infinite F] (hx : Point x) (hy : Point y) :
    ∃ e, zornNorm e = 0 ∧ zornPolar e x ≠ 0 ∧ zornPolar e y ≠ 0 := by
  obtain ⟨a,ha⟩ := sweep_separates hx.1 hx.1
  obtain ⟨b,hb⟩ := sweep_separates hx.1 hy.1
  by_contra! h
  have hh : ∀ v, zornPolar x (sweep x v) ≠ 0 → zornPolar y (sweep x v) = 0 := by
    intro v hv
    rw [zornPolar_symm]
    exact h _ (sweep_norm hx.2 v) (by rwa [zornPolar_symm])
  have ht := powers_cancel (f := fun v => zornPolar y (sweep x v))
    (k := fun v => zornPolar x (sweep x v)) (m := 2) (n := 2)
    (sweep_form x (zornPolarForm x)) (sweep_form x (zornPolarForm y)) ha hh b
  exact hb ht

end Quad

end
end OctonionRank.RankTwenty.Hilbert
