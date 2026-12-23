module

public import OctonionRank.RankTwenty.ConePlane

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
namespace Triality
open Cone
namespace Tower


abbrev I₂ := More Unit
abbrev I₃ := More I₂
abbrev I₄ := More I₃
abbrev J₂ := Fin 8 ⊕ Fin 8
abbrev J₃ := J₂ ⊕ Fin 8
abbrev Square (F : Type*) [Field F] := TensorSquare F (Vec 8 F)
abbrev J₄ (F : Type*) [Field F] := J₃ ⊕ Fin (finrank F (Square F))

abbrev basis₈ (F : Type*) [Field F] := Pi.basisFun F (Fin 8)
abbrev basis₂ (F : Type*) [Field F] := finBasis F (Square F)

def prev (t : Quadric F) := prevKernel (tip t)
abbrev Pair (F : Type*) [Field F] := Above (prev (F := F))

def pairs (F : Type*) [Field F] : Cone F (Degrees I₂) (Pair F) J₂ :=
  (quadric F).over (basis₈ F) prev

def z₂ : Degrees I₂ := baseDeg Unit (axis ())
def x₂ : Degrees I₂ := fiberDeg Unit
def p₂ (t : Pair F) := vec t
def q₂ (t : Pair F) := tip (base t)
def W₂ (t : Pair F) := sectionAt (p₂ t) (q₂ t)

theorem prev_space (F : Type*) [Field F] : Family (quadric F) prev 4 :=
  prev_family tip_point tip_reg

theorem pair_closed (h₂ : (2:F) ≠ 0) : (pairs F).Complete :=
  over_complete (quadric_complete h₂) _ (prev_space F)

theorem p₂_reg (t : Pair F) : RegV (pairs F) t x₂ p₂ :=
  (quadric F).over_vec (basis₈ F) prev t

theorem q₂_reg (t : Pair F) : RegV (pairs F) t z₂ q₂ :=
  ((quadric F).over_base (basis₈ F) prev).vector (tip_reg (base t))

theorem pair_flag (t : Pair F) : NullFlag (W₂ t) (p₂ t) (q₂ t) := by
  have hz : Point (q₂ t) := tip_point (base t)
  have hx : p₂ t ∈ prevKernel (q₂ t) := vec_mem t
  have hn : p₂ t ≠ 0 := vec_ne t
  refine ⟨⟨hn,prev_singular hz.1 _ hx⟩,hz,inf_le_left,inf_le_right,?_⟩
  rw [W₂,sectionAt,inf_comm,pair_inter_next hz hx hn]

theorem section_space (F : Type*) [Field F] : Family (pairs F) W₂ 3 :=
  family_section pair_flag p₂_reg q₂_reg

abbrev Line (F : Type*) [Field F] := Above (W₂ (F := F))

def lines (F : Type*) [Field F] : Cone F (Degrees I₃) (Line F) J₃ :=
  (pairs F).over (basis₈ F) W₂

def W₃ (t : Line F) := W₂ (base t)
def a₃ (t : Line F) := vec t
def u₃ : Degrees I₃ := fiberDeg I₂
def planes (t : Line F) := (W₃ t).map (wedge F (a₃ t))

theorem line_closed (h₂ : (2:F) ≠ 0) : (lines F).Complete :=
  over_complete (pair_closed h₂) _ (section_space F)

theorem a₃_reg (t : Line F) : RegV (lines F) t u₃ a₃ :=
  (pairs F).over_vec (basis₈ F) W₂ t

theorem plane_space (h₂ : (2:F) ≠ 0) : Family (lines F) planes 2 := by
  have hu : Family (lines F) W₃ 3 :=
    ((pairs F).over_base (basis₈ F) W₂).family (section_space F)
  have hp : RegularMap (lines F) W₃ u₃ (fun t => wedge F (a₃ t)) :=
    regularMap_of_const (fun t b => (a₃_reg t).linear ((wedge F).flip b)) _
  exact hu.image (line_closed h₂) hp fun t => plane_dim (hu.dim t) (vec_ne t) (vec_mem t)

abbrev Flag (F : Type*) [Field F] := Above (planes (F := F))

def flags (F : Type*) [Field F] : Cone F (Degrees I₄) (Flag F) (J₄ F) :=
  (lines F).over (basis₂ F) planes

theorem flag_closed (h₂ : (2:F) ≠ 0) : (flags F).Complete :=
  over_complete (line_closed h₂) _ (plane_space h₂)

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
