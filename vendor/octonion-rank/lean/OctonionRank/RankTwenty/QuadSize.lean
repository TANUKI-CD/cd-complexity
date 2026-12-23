module

public import OctonionRank.RankTwenty.QuadSplit

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Cone
namespace Quad

variable {n : ℤ} {f k : Quadric F → F}

def evalMap (F : Type*) [Field F] (n : ℤ) :
    powers F (Vec 7 F) n × powers F (Vec 7 F) (n-1) →ₗ[F] (Quadric F → F) where
  toFun a := fun y => a.1.1 (down y) + a.2.1 (down y) * level y
  map_add' a b := by ext; simp; ring
  map_smul' r a := by ext; simp; ring

theorem image_eval (h₂ : (2:F) ≠ 0) (n : ℤ) :
    (evalMap F n).range = (quadric F).forms (n • axis ()) := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    have h := Cone.mul ((down_form F).eval a.2.2) (level_form F)
    rw [sub_smul,one_smul,sub_add_cancel] at h
    exact Submodule.add_mem _ ((down_form F).eval a.1.2) h
  intro f hf
  have h := split_forms h₂ hf
  simp only [Pi.smul_apply,axis,Pi.single_eq_same,zsmul_eq_mul,Int.cast_id,mul_one] at h
  obtain ⟨g,hg,k,hk,he⟩ := h
  exact ⟨(⟨g,hg⟩,⟨k,hk⟩),funext fun y => (he y).symm⟩

theorem eval_injective [IsAlgClosed F] (h₂ : (2:F) ≠ 0) (n : ℤ) :
    Function.Injective (evalMap F n) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  rintro ⟨a,b⟩ h
  have hh (y : Quadric F) : a.1 (down y) + b.1 (down y) * level y = 0 :=
    congrFun (LinearMap.mem_ker.mp h) y
  have hz (u : Vec 7 F) (hu : branch u ≠ 0) : a.1 u = 0 ∧ b.1 u = 0 := by
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (branch u) (by decide : 0 < 2)
    have hn : s ≠ 0 := fun h => hu (by rw [← hs,h]; norm_num)
    obtain ⟨y,hy,he⟩ := fiber h₂ u s hs hn
    obtain ⟨z,hz,hf⟩ := fiber h₂ u (-s) ((neg_sq s).trans hs) (neg_ne_zero.mpr hn)
    have h₁ := hh y
    have h₂' := hh z
    rw [hy,he] at h₁
    rw [hz,hf] at h₂'
    constructor
    · apply (mul_eq_zero.mp (show 2 * a.1 u = 0 from by linear_combination h₁+h₂')).resolve_left h₂
    apply (mul_eq_zero.mp (show b.1 u * (2 * s) = 0 from by linear_combination h₁-h₂')).resolve_right
    exact mul_ne_zero h₂ hn
  exact Prod.ext
    (Subtype.ext (funext (powers_cancel (branch_form F) a.2 (branch_unit F) (fun u hu => (hz u hu).1))))
    (Subtype.ext (funext (powers_cancel (branch_form F) b.2 (branch_unit F) (fun u hu => (hz u hu).2))))

theorem dimension [IsAlgClosed F] (h₂ : (2:F) ≠ 0) (n : ℤ) :
    finrank F ((quadric F).forms (n • axis ())) =
      powerSize F 7 n + powerSize F 7 (n-1) := by
  rw [← image_eval h₂,finrank_range_of_inj (eval_injective h₂ n),finrank_prod]
  rfl

end Quad

end
end OctonionRank.RankTwenty.Hilbert
