module

public import OctonionRank.RankTwenty.SpinRest

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

def line (g : Γ) : (Twists Γ)ˣ := (t_unit g).unit

@[simp] theorem line_val (g : Γ) : ↑(line g) = t g := rfl
@[simp] theorem loss_line (g : Γ) : loss (line g) = gap g := rfl

theorem line_add (g h : Γ) : line (g+h) = line g * line h := Units.ext (t_add g h)
theorem line_sub (g h : Γ) : line (g-h) = line g / line h := by
  rw [eq_div_iff_mul_eq',← line_add,sub_add_cancel]

abbrev nullIdeal (T : Index Γ) := annih (difIdeal Γ) T 0
abbrev Output (T : Index Γ) := Twists Γ ⧸ nullIdeal T
def project (T : Index Γ) := Ideal.Quotient.mk (nullIdeal T)
def dif (T : Index Γ) := Ideal.map (project T) (difIdeal Γ)
def bundle (T : Index Γ) (g : Γ) : (Output T)ˣ := Units.map (project T).toMonoidHom (line g)

theorem project_eq : project T a = project T b ↔ ∀ r, T (a*r) = T (b*r) := by
  rw [project,Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  simp only [nullIdeal,mem_annih,pow_zero,Ideal.one_eq_top,Submodule.mem_top,true_implies,
    sub_mul,map_sub,sub_eq_zero]

theorem project_twist : project T a = project T b ↔ twist a T = twist b T := by
  rw [project_eq,LinearMap.ext_iff]
  rfl

theorem project_value (h : project T a = project T b) : T a = T b := by
  simpa using project_eq.mp h 1

theorem project_zero : project T a = 0 ↔ twist a T = 0 := by
  rw [← map_zero (project T),project_twist]
  simp [LinearMap.ext_iff]

theorem project_order : dif T ^ k = ⊥ ↔ Order T k := by
  rw [dif,← Ideal.map_pow,Ideal.map_eq_bot_iff_le_ker,project,Ideal.mk_ker]
  exact ⟨fun h _ hr => annih_zero (h hr),fun h => Kills.power h (le_refl _)⟩

theorem Poly.nil (h : Poly T) : ∃ k, dif T ^ k = ⊥ := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,project_order.mpr hk⟩

theorem proj_mem (T : Index Γ) (h : a ∈ difIdeal Γ ^ k) : project T a ∈ dif T ^ k := by
  rw [dif,← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem proj_drop {n : ℕ} (h : dif T^(k+n) = ⊥)
    (ha : project T a ∈ dif T^k) : Order (twist a T) n := by
  intro r hr
  have e := power_mul ha (proj_mem T hr)
  rw [h,Submodule.mem_bot,← map_mul] at e
  rw [twist_apply]
  exact annih_zero (Ideal.Quotient.eq_zero_iff_mem.mp e)

theorem bundle_add (T : Index Γ) (g h : Γ) :
    bundle T (g+h) = bundle T g * bundle T h := by rw [bundle,line_add,map_mul]; rfl

theorem bundle_sub (T : Index Γ) (g h : Γ) :
    bundle T (g-h) = bundle T g / bundle T h := by rw [bundle,line_sub,map_div]; rfl

theorem project_t (T : Index Γ) (g : Γ) : project T (t g) = ↑(bundle T g) := rfl

theorem project_gap (T : Index Γ) (g : Γ) : project T (gap g) = loss (bundle T g) := by
  rw [gap,map_sub,map_one,project_t,loss]

theorem bundle_mem (T : Index Γ) (g : Γ) : loss (bundle T g) ∈ dif T := by
  rw [← project_gap]
  exact Ideal.mem_map_of_mem _ (gap_mem _)

theorem bundle_det (T : Index Γ) (h : u+v+w = x+z) :
    bundle T u * bundle T v * bundle T w = bundle T x * bundle T z := by
  simp only [← bundle_add,h]

end
end OctonionRank.RankTwenty.Hilbert
