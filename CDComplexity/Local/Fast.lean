import CDComplexity.Local.Term

/-!
# Families admitting the local algorithm

Each index h selects one zero-one matrix. A certificate splits it
into at most 4^p summands on 2^(p*r) copies. We track the larger
dimension for each factor separately.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open Classical
universe u

abbrev Family (H I J : Type) := H → I → J → Prop

variable {H I J H' I' J' : Type} {n p q r W V : ℕ}

def tensor (M : Family H I J) (N : Family H I' J') : Family H (I × I') (J × J') :=
  fun h x y => M h x.1 y.1 ∧ N h x.2 y.2

def flag (A : Type*) [CommRing A] (P : Prop) : A := if P then 1 else 0

section
variable {A : Type*} [CommRing A] {P Q : Prop}

@[simp] theorem flag_yes (h : P) : flag A P = 1 := ite_eq_left h
@[simp] theorem flag_no (h : ¬ P) : flag A P = 0 := ite_eq_right h

theorem flag_and (A : Type*) [CommRing A] (P Q : Prop) :
    flag A (P ∧ Q) = flag A P * flag A Q := by by_cases h : P <;> simp [h]

end

def rate (p r : ℕ) := p * (8*(r+1))

structure Fast (r p W : ℕ) (M : Family H I J) [Fintype I] [Fintype J] : Prop where
  input : Fintype.card I ≤ W
  output : Fintype.card J ≤ W
  split : ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra R A], IsUnit (2:R) →
    ∃ (C B : Type) (_ : Fintype C) (_ : Fintype B) (F : B → Term R A C H I J),
      Fintype.card C = 2^(p*r) ∧ Fintype.card B ≤ 4^p ∧
      (∀ b, (F b).Ok (rate p r) W) ∧
      ∀ (h : H) (s t : C) (i : I) (j : J),
        (∑ b, (F b).value h (s,i) (t,j)) = flag A (s=t ∧ M h i j)

namespace Fast
variable [Fintype I] [Fintype J] {M : Family H I J}

theorem mono (h : Fast.{u} r p W M) (hw : W ≤ V) : Fast.{u} r p V M := by
  refine ⟨h.input.trans hw,h.output.trans hw,?_⟩
  intro R A _ _ _ h2
  obtain ⟨C,B,iC,iB,F,hC,hB,hF,he⟩ := h.split R A h2
  exact ⟨C,B,iC,iB,F,hC,hB,fun b => (hF b).mono le_rfl hw,he⟩

theorem rekey (h : Fast.{u} r p W M) (k : H' → H) :
    Fast.{u} r p W (fun x => M (k x)) := by
  refine ⟨h.input,h.output,?_⟩
  intro R A _ _ _ h2
  obtain ⟨C,B,iC,iB,F,hC,hB,hF,he⟩ := h.split R A h2
  exact ⟨C,B,iC,iB,fun b => (F b).relabel k (Equiv.refl _) (Equiv.refl _),hC,hB,
    fun b => (hF b).relabel _ _ _,fun x s t i j => he (k x) s t i j⟩

theorem congr {N : Family H I J} (h : Fast.{u} r p W M) (hn : ∀ x i j, M x i j ↔ N x i j) :
    Fast.{u} r p W N := by
  rwa [show N = M from funext fun x => funext fun i => funext fun j => propext (hn x i j).symm]

variable [Fintype I'] [Fintype J']

theorem relabel (h : Fast.{u} r p W M) (e : I' ≃ I) (d : J' ≃ J) :
    Fast.{u} r p W (fun x i j => M x (e i) (d j)) := by
  refine ⟨(Fintype.card_congr e).trans_le h.input,(Fintype.card_congr d).trans_le h.output,?_⟩
  intro R A _ _ _ h2
  obtain ⟨C,B,iC,iB,F,hC,hB,hF,he⟩ := h.split R A h2
  exact ⟨C,B,iC,iB,fun b => (F b).relabel id e d,hC,hB,
    fun b => (hF b).relabel _ _ _,fun x s t i j => he x s t (e i) (d j)⟩

theorem prod {N : Family H I' J'} (h : Fast.{u} r p W M) (g : Fast.{u} r q V N) :
    Fast.{u} r (p+q) (W*V) (tensor M N) := by
  refine ⟨(Fintype.card_prod _ _).trans_le (Nat.mul_le_mul h.input g.input),
    (Fintype.card_prod _ _).trans_le (Nat.mul_le_mul h.output g.output),?_⟩
  intro R A _ _ _ h2
  obtain ⟨C,B,iC,iB,F,hC,hB,hF,he⟩ := h.split R A h2
  obtain ⟨D,E,iD,iE,G,hD,hE,hG,hf⟩ := g.split R A h2
  refine ⟨C × D,B × E,inferInstance,inferInstance,fun b => (F b.1).tensor (G b.2),
    ?_,?_,?_,?_⟩
  · rw [Fintype.card_prod,hC,hD,add_mul,pow_add]
  · rw [Fintype.card_prod,pow_add]
    exact Nat.mul_le_mul hB hE
  · intro b
    rw [show rate (p+q) r = rate p r + rate q r from add_mul ..]
    exact (hF b.1).tensor (hG b.2) h.output g.input
  · intro x s t i j
    rw [Fintype.sum_prod_type]
    simp only [Term.value_tensor,←Finset.mul_sum,←Finset.sum_mul,he,hf,←flag_and,tensor]
    congr 1
    exact propext (by rw [Prod.ext_iff];tauto)

end Fast
end CDComplexity.Local
