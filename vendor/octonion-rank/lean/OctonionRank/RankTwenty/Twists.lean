module

public import OctonionRank.RankTwenty.HilbertSeries
public import Mathlib.Algebra.MonoidAlgebra.Basic

@[expose] public section

namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

abbrev Twists (Γ : Type*) := AddMonoidAlgebra ℚ Γ
abbrev Index (Γ : Type*) := Twists Γ →ₗ[ℚ] ℚ

def t (a : Γ) : Twists Γ := AddMonoidAlgebra.single a 1
def gap (a : Γ) : Twists Γ := 1 - t a

theorem t_add (a b : Γ) : t (a+b) = t a * t b := by
  rw [t,t,t,AddMonoidAlgebra.single_mul_single,one_mul]

@[simp] theorem t_zero : t (0 : Γ) = 1 := rfl
@[simp] theorem gap_zero : gap (0 : Γ) = 0 := sub_self _

theorem t_unit (a : Γ) : IsUnit (t a) :=
  ⟨⟨t a,t (-a),by rw [← t_add,add_neg_cancel,t_zero],by rw [← t_add,neg_add_cancel,t_zero]⟩,rfl⟩

theorem gap_add (a b : Γ) : gap (a+b) = gap a + t a * gap b := by
  unfold gap
  rw [t_add]
  ring

theorem gap_neg (a : Γ) : gap (-a) = -t (-a)*gap a := by
  unfold gap
  rw [neg_mul,mul_sub,mul_one,← t_add,neg_add_cancel,t_zero,neg_sub]

theorem twists_induction {P : Twists Γ → Prop} (a : Twists Γ)
    (line : ∀ g, P (t g)) (add : ∀ r s, P r → P s → P (r+s))
    (scalar : ∀ (c : ℚ) r, P r → P (c • r)) : P a :=
  AddMonoidAlgebra.induction_on a line add scalar

def send (f : Γ →+ Δ) : Twists Γ →ₐ[ℚ] Twists Δ := AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ f

@[simp] theorem send_t (f : Γ →+ Δ) (a : Γ) : send f (t a) = t (f a) := by
  rw [t,send,AddMonoidAlgebra.mapDomainAlgHom_apply,AddMonoidAlgebra.mapDomain_single]
  rfl

@[simp] theorem send_gap (f : Γ →+ Δ) (a : Γ) : send f (gap a) = gap (f a) := by simp [gap]

theorem send_surjective {f : Γ →+ Δ} (hf : Function.Surjective f) :
    Function.Surjective (send f) := by
  intro a
  refine twists_induction (P := fun a => ∃ x, send f x = a) a ?_ ?_ ?_
  · intro g
    obtain ⟨b,rfl⟩ := hf g
    exact ⟨t b, send_t _ _⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,map_add _ _ _⟩
  rintro c _ ⟨a,rfl⟩
  exact ⟨c • a,map_smul _ _ _⟩

/-- Coefficient n of a functional is its value on the twist by -n. -/
def value (T : Index Γ) (a : Γ) := T (t (-a))

def ofFun (f : Γ → ℚ) : Index Γ := (AddMonoidAlgebra.basis Γ ℚ).constr ℚ (fun a => f (-a))

@[simp] theorem ofFun_t (f : Γ → ℚ) (a : Γ) : ofFun f (t a) = f (-a) := by
  rw [t,← AddMonoidAlgebra.basis_apply,ofFun,Basis.constr_basis]

@[simp] theorem value_ofFun (f : Γ → ℚ) (a : Γ) : value (ofFun f) a = f a := by simp [value]

theorem index_ext {T S : Index Γ} (h : ∀ a, value T a = value S a) : T = S := by
  apply (AddMonoidAlgebra.basis Γ ℚ).ext
  intro a
  simpa only [value,neg_neg,t,AddMonoidAlgebra.basis_apply] using h (-a)

def twist (p : Twists Γ) (T : Index Γ) : Index Γ where
  toFun r := T (p*r)
  map_add' a b := by simp only [mul_add,map_add]
  map_smul' c r := by simp only [RingHom.id_apply,mul_smul_comm,map_smul]

@[simp] theorem twist_apply (p : Twists Γ) (T : Index Γ) (r : Twists Γ) :
    twist p T r = T (p*r) := rfl

@[simp] theorem twist_one (T : Index Γ) : twist 1 T = T := by ext; simp

theorem twist_mul (p q : Twists Γ) (T : Index Γ) :
    twist (p*q) T = twist p (twist q T) := by
  apply LinearMap.ext
  intro r
  simp only [twist_apply]
  rw [mul_comm p,mul_assoc]

theorem value_shift (g : Γ) (T : Index Γ) (a : Γ) : value (twist (t g) T) a = value T (a-g) := by
  rw [value,value,twist_apply,← t_add,neg_sub,sub_eq_add_neg]

theorem value_gap (g : Γ) (T : Index Γ) (a : Γ) :
    value (twist (gap g) T) a = value T a - value T (a-g) := by
  rw [← value_shift g T a]
  simp only [value,twist_apply,gap,sub_mul,one_mul,map_sub]

end
end OctonionRank.RankTwenty.Hilbert
