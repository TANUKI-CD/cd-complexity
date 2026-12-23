module

public import OctonionRank.RankTwenty.PowerSize

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Cone
namespace Quad

def branch (u : Vec 7 F) := u 0 * u 0 + (u 1 * u 4 + u 2 * u 5 + u 3 * u 6)

def pack (u : Vec 7 F) (s : F) : Vec 8 F :=
  ![s+u 0,u 1,u 2,u 3,u 4,u 5,u 6,s-u 0]

def forget : Vec 8 F →ₗ[F] Vec 7 F where
  toFun v := ![(v 0-v 7)/2,v 1,v 2,v 3,v 4,v 5,v 6]
  map_add' v w := by funext i; fin_cases i <;> simp; ring
  map_smul' t v := by funext i; fin_cases i <;> simp; ring

def extra : Module.Dual F (Vec 8 F) where
  toFun v := (v 0 + v 7)/2
  map_add' u v := by simp; ring
  map_smul' t v := by simp; ring

def down (y : Quadric F) := forget (tip y)
def level (y : Quadric F) := extra (tip y)

theorem norm_pack (u : Vec 7 F) (s : F) : zornNorm (pack u s) = s^2 - branch u := by
  simp [zornNorm,pack,branch]; ring

theorem down_pack (h₂ : (2:F) ≠ 0) (u : Vec 7 F) (s : F) :
    forget (pack u s) = u := by
  funext i
  fin_cases i <;> simp [forget,pack]
  field_simp
  ring

theorem extra_pack (h₂ : (2:F) ≠ 0) (u : Vec 7 F) (s : F) :
    extra (pack u s) = s := by
  simp [extra,pack]
  field_simp
  ring

theorem pack_down (h₂ : (2:F) ≠ 0) (y : Quadric F) :
    pack (down y) (level y) = tip y := by
  funext i
  fin_cases i <;> simp [level,down,pack,extra,forget] <;> field_simp <;> ring

theorem level_sq (h₂ : (2:F) ≠ 0) (y : Quadric F) : level y ^ 2 = branch (down y) := by
  apply sub_eq_zero.mp
  rw [← norm_pack,pack_down h₂]
  exact (tip_point y).2

theorem fiber (h₂ : (2:F) ≠ 0) (u : Vec 7 F) (s : F) (hs : s^2 = branch u)
    (hn : s ≠ 0) : ∃ y : Quadric F, down y = u ∧ level y = s := by
  have ht : pack u s ≠ 0 := by
    intro h
    exact hn ((extra_pack h₂ u s).symm.trans (by rw [h,map_zero]))
  have he : zornNorm (pack u s) = 0 := by rw [norm_pack,hs,sub_self]
  exact ⟨⟨⟨_,ht⟩,he⟩,down_pack h₂ _ _,extra_pack h₂ _ _⟩

theorem branch_form (F : Type*) [Field F] : branch ∈ powers F (Vec 7 F) 2 := by
  have h (i j : Fin 7) : (fun u : Vec 7 F => u i * u j) ∈ powers F (Vec 7 F) 2 :=
    by
      have hp := powers_mul (powers_linear (F := F) (E := Vec 7 F) (LinearMap.proj i))
        (powers_linear (LinearMap.proj j))
      exact hp
  have hv := Submodule.add_mem _ (h 0 0) (Submodule.add_mem _
    (Submodule.add_mem _ (h 1 4) (h 2 5)) (h 3 6))
  exact hv

theorem branch_unit (F : Type*) [Field F] :
    branch (Pi.single 0 (1:F)) ≠ 0 := by norm_num [branch,Pi.single_apply]

theorem tip_form (F : Type*) [Field F] : FormV (quadric F) (axis ()) tip :=
  FormV.basis (Pi.basisFun F (Fin 8)) fun i => (quadric F).variable_mem i

theorem down_form (F : Type*) [Field F] : FormV (quadric F) (axis ()) down :=
  fun l => tip_form F (l.comp forget)

theorem level_form (F : Type*) [Field F] : level ∈ (quadric F).forms (axis ()) :=
  tip_form F extra

end Quad

end
end OctonionRank.RankTwenty.Hilbert
