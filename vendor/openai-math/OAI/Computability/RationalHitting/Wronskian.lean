-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib

-- OAI/Computability/RationalHitting/Model.lean
section

namespace OAI

namespace RationalHitting

universe u

inductive Formula (n : ℕ) where
  | var : Fin n → Formula n
  | const : ℚ → Formula n
  | add : Formula n → Formula n → Formula n
  | mul : Formula n → Formula n → Formula n
  | inv : Formula n → Formula n
  deriving DecidableEq

namespace Formula

def size {n : ℕ} : Formula n → ℕ
  | .var _ | .const _ => 1
  | .add f g | .mul f g => f.size + g.size + 1
  | .inv f => f.size + 1

/-- Evaluation in any rational algebra; a unary inverse requires an actual
    two-sided inverse of the evaluated operand, not a totalized inverse. -/
inductive Eval {n : ℕ} {R : Type u} [Ring R]
    (c : ℚ →+* R) (X : Fin n → R) : Formula n → R → Prop where
  | var (i) : Eval c X (.var i) (X i)
  | const (a) : Eval c X (.const a) (c a)
  | add {f g a b} : Eval c X f a → Eval c X g b → Eval c X (.add f g) (a + b)
  | mul {f g a b} : Eval c X f a → Eval c X g b → Eval c X (.mul f g) (a * b)
  | inv {f a b} : Eval c X f a → a * b = 1 → b * a = 1 → Eval c X (.inv f) b

end Formula

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℚ
abbrev Tuple (n d : ℕ) := Fin n → Mat d

def Evaluates {n d : ℕ} (f : Formula n) (X : Tuple n d) (v : Mat d) : Prop :=
  f.Eval (algebraMap ℚ (Mat d)) X v

def Admissible {n : ℕ} (f : Formula n) : Prop :=
  ∃ d, 0 < d ∧ ∃ (X : Tuple n d), ∃ v, Evaluates f X v

def Nonzero {n : ℕ} (f : Formula n) : Prop :=
  ∃ d, 0 < d ∧ ∃ (X : Tuple n d), ∃ v, Evaluates f X v ∧ v ≠ 0

/-- All output tuples have one common positive dimension. -/
structure Output (n : ℕ) where
  dimension : ℕ
  dimension_pos : 0 < dimension
  tuples : List (Tuple n dimension)

/-- Little-endian unsigned binary, prefixed by a unary bit-length and a zero
    terminator. This is a self-delimiting binary encoding, including zero. -/
def encodeNat (a : ℕ) : List Bool :=
  let ds := (Nat.digits 2 a).map (fun b => b != 0)
  List.replicate ds.length true ++ [false] ++ ds

/-- Sign bit, binary numerator magnitude, and positive binary denominator.
    Rat.num and Rat.den are the canonical reduced numerator and denominator. -/
def encodeRat (a : ℚ) : List Bool :=
  [decide (a.num < 0)] ++ encodeNat a.num.natAbs ++ encodeNat a.den

def encodeTuple {n d : ℕ} (X : Tuple n d) : List Bool :=
  (List.finRange n).flatMap fun i =>
    (List.finRange d).flatMap fun j =>
      (List.finRange d).flatMap fun k => encodeRat (X i j k)

def encodeOutput {n : ℕ} (H : Output n) : List Bool :=
  encodeNat H.dimension ++ encodeNat H.tuples.length ++ H.tuples.flatMap encodeTuple

/-- 0 is blank, 1 and 2 are the two literal binary digits, 3 is work space.
    Fixed finite tape alphabet and finite state space; no advice or oracle. -/
abbrev Alphabet := Fin 4
abbrev Machine (m : ℕ) := Turing.TM0.Machine Alphabet (Fin (m + 1))
abbrev Config (m : ℕ) := Turing.TM0.Cfg Alphabet (Fin (m + 1))

def tapeBit (b : Bool) : Alphabet := if b then 2 else 1

def unaryInput (n s : ℕ) : List Alphabet :=
  List.replicate n 2 ++ [1] ++ List.replicate s 2

/-- Exactly t ordinary deterministic TM0 transitions. -/
def run {m : ℕ} (G : Machine m) : ℕ → Config m → Option (Config m)
  | 0, a => some a
  | t + 1, a => (Turing.TM0.step G a).bind (run G t)

def OutputsWithin {m n : ℕ} (G : Machine m) (s bound : ℕ) (H : Output n) : Prop :=
  ∃ t ≤ bound, ∃ a : Config m,
    run G t (Turing.TM0.init (unaryInput n s)) = some a ∧
    Turing.TM0.step G a = none ∧
    a.Tape.right₀ = Turing.ListBlank.mk ((encodeOutput H).map tapeBit)

def Hits {n : ℕ} (s : ℕ) (H : Output n) : Prop :=
  ∀ f : Formula n, f.size ≤ s → Admissible f → Nonzero f →
    ∃ X ∈ H.tuples, ∃ v, Evaluates f X v ∧ IsUnit v

/-- A fixed polynomial bound on bit time, full binary output length,
and common positive dimension. -/
def MainStatement : Prop :=
  ∃ (m : ℕ) (G : Machine m) (C k : ℕ), 0 < C ∧ 0 < k ∧
    ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → ∃ H : Output n,
      H.dimension ≤ C * (n + s + 1) ^ k ∧
      (encodeOutput H).length ≤ C * (n + s + 1) ^ k ∧
      OutputsWithin G s (C * (n + s + 1) ^ k) H ∧ Hits s H

end RationalHitting

end OAI

end

-- OAI/Computability/RationalHitting/Evaluation.lean
section

namespace OAI

namespace RationalHitting

namespace Formula
variable {n : ℕ} {R S : Type*} [Ring R] [Ring S]

lemma Eval.unique {c : ℚ →+* R} {X : Fin n → R} {h : Formula n} {a b : R}
    (ha : Eval c X h a) (hb : Eval c X h b) : a = b := by
  induction ha generalizing b with
  | var i => cases hb; rfl
  | const a => cases hb; rfl
  | add hf hg ihf ihg => cases hb with
    | add hf' hg' => rw [ihf hf', ihg hg']
  | mul hf hg ihf ihg => cases hb with
    | mul hf' hg' => rw [ihf hf', ihg hg']
  | @inv h a v ha hav hva ih =>
    cases hb with
    | @inv _ a' w ha' haw hwa =>
      have heq := ih ha'
      subst a'
      calc
        v = v * 1 := (mul_one _).symm
        _ = v * (a*b) := by rw [haw]
        _ = b := by rw [← mul_assoc, hva, one_mul]

lemma Eval.map {c : ℚ →+* R} {X : Fin n → R} {h : Formula n} {a : R}
    (ha : Eval c X h a) (f : R →+* S) :
    Eval (f.comp c) (fun i => f (X i)) h (f a) := by
  induction ha with
  | var i => exact .var i
  | const a => exact .const a
  | add _ _ ihf ihg => simpa only [map_add] using Eval.add ihf ihg
  | mul _ _ ihf ihg => simpa only [map_mul] using Eval.mul ihf ihg
  | inv ha hab hba ih =>
    exact .inv ih (by rw [← map_mul, hab, map_one]) (by rw [← map_mul, hba, map_one])

/-- Defined evaluations lift through a homomorphism reflecting units. In
particular this handles every inverse occurrence before considering the root. -/
lemma Eval.lift (f : R →+* S) (hf : ∀ x, IsUnit (f x) → IsUnit x)
    {c : ℚ →+* R} {X : Fin n → R} {h : Formula n} {a : S}
    (ha : Eval (f.comp c) (fun i => f (X i)) h a) :
    ∃ b : R, Eval c X h b ∧ f b = a := by
  induction ha with
  | var i => exact ⟨X i, .var i, rfl⟩
  | const a => exact ⟨c a, .const a, rfl⟩
  | add ha hb iha ihb =>
    obtain ⟨a',ha',ea⟩ := iha
    obtain ⟨b',hb',eb⟩ := ihb
    exact ⟨a'+b', .add ha' hb', by rw [map_add,ea,eb]⟩
  | mul ha hb iha ihb =>
    obtain ⟨a',ha',ea⟩ := iha
    obtain ⟨b',hb',eb⟩ := ihb
    exact ⟨a'*b', .mul ha' hb', by rw [map_mul,ea,eb]⟩
  | @inv h a b ha hab hba ih =>
    obtain ⟨a',ha',ea⟩ := ih
    have hau : IsUnit (f a') := ea ▸ ⟨⟨a,b,hab,hba⟩,rfl⟩
    obtain ⟨u,hu⟩ := hf a' hau
    have heval : Eval c X (.inv h) (↑u⁻¹ : R) :=
      .inv ha' (by rw [← hu]; exact u.mul_inv) (by rw [← hu]; exact u.inv_mul)
    refine ⟨_,heval,?_⟩
    exact (heval.map f).unique (.inv ha hab hba)

/-- Mapping a defined nonzero value out of a division ring makes it a unit.
This is used after the partial-specialization domain proof, not instead of it. -/
lemma Eval.unit_of_division_lift {D : Type*} [DivisionRing D] [Nontrivial R]
    (f : D →+* R) {c : ℚ →+* D} {X : Fin n → D} {h : Formula n} {a : R}
    (ha : Eval (f.comp c) (fun i => f (X i)) h a) (ha0 : a ≠ 0) : IsUnit a := by
  have hf : ∀ x, IsUnit (f x) → IsUnit x := by
    intro x hx
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    exact hx.ne_zero (by rw [hzero,map_zero])
  obtain ⟨b,hb,heq⟩ := ha.lift f hf
  have hb0 : b ≠ 0 := by intro h; apply ha0; rw [← heq,h,map_zero]
  exact heq ▸ (isUnit_iff_ne_zero.mpr hb0).map f

end Formula
end RationalHitting


namespace RationalHitting.NoncommBlocks
open Matrix
variable {R : Type*} [Ring R] {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

abbrev matMul {l m n : Type*} [Fintype m] (A : Matrix l m R) (B : Matrix m n R) :
    Matrix l n R := A * B

lemma upper_unit (B : Matrix ι κ R) : IsUnit (fromBlocks (1 : Matrix ι ι R) B 0 (1 : Matrix κ κ R)) := by
  apply isUnit_iff_exists.mpr
  refine ⟨fromBlocks 1 (-B) 0 1, ?_, ?_⟩ <;>
    simp [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul]

lemma lower_unit (C : Matrix κ ι R) : IsUnit (fromBlocks (1 : Matrix ι ι R) 0 C (1 : Matrix κ κ R)) := by
  apply isUnit_iff_exists.mpr
  refine ⟨fromBlocks 1 0 (-C) 1, ?_, ?_⟩ <;>
    simp [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul]

lemma diag_unit_iff (A : Matrix ι ι R) (D : Matrix κ κ R) :
    IsUnit (fromBlocks A 0 0 D) ↔ IsUnit A ∧ IsUnit D := by
  constructor
  · rintro ⟨u,hu⟩
    have hh := u.val_inv
    have hh' := u.inv_val
    rw [hu] at hh hh'
    refine ⟨isUnit_iff_exists.mpr ⟨(↑u⁻¹ : Matrix (ι ⊕ κ) (ι ⊕ κ) R).toBlocks₁₁, ?_, ?_⟩,
      isUnit_iff_exists.mpr ⟨(↑u⁻¹ : Matrix (ι ⊕ κ) (ι ⊕ κ) R).toBlocks₂₂, ?_, ?_⟩⟩
    · have h := congrArg Matrix.toBlocks₁₁ hh
      rw [← fromBlocks_toBlocks u.inv, fromBlocks_multiply] at h
      ext i j
      have hx := congrFun (congrFun h i) j
      simpa [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.submatrix, Matrix.one_apply] using hx
    · have h := congrArg Matrix.toBlocks₁₁ hh'
      rw [← fromBlocks_toBlocks u.inv, fromBlocks_multiply] at h
      ext i j
      have hx := congrFun (congrFun h i) j
      simpa [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.submatrix, Matrix.one_apply] using hx
    · have h := congrArg Matrix.toBlocks₂₂ hh
      rw [← fromBlocks_toBlocks u.inv, fromBlocks_multiply] at h
      ext i j
      have hx := congrFun (congrFun h i) j
      simpa [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.submatrix, Matrix.one_apply] using hx
    · have h := congrArg Matrix.toBlocks₂₂ hh'
      rw [← fromBlocks_toBlocks u.inv, fromBlocks_multiply] at h
      ext i j
      have hx := congrFun (congrFun h i) j
      simpa [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.submatrix, Matrix.one_apply] using hx
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    apply isUnit_iff_exists.mpr
    refine ⟨fromBlocks (↑u⁻¹) 0 0 (↑v⁻¹), ?_, ?_⟩ <;> simp [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul]

lemma schur_factor (A A' : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R)
    (hAA' : A * A' = 1) (hA'A : A' * A = 1) :
    fromBlocks A B C 0 =
      fromBlocks 1 0 (C * A') 1 * fromBlocks A 0 0 (-C * A' * B) *
      fromBlocks 1 (A' * B) 0 1 := by
  simp only [fromBlocks_multiply, add_zero, zero_add,
    one_mul, mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc A A' B, hAA', Matrix.one_mul, Matrix.mul_assoc C A' A, hA'A, Matrix.mul_one]
  simp [Matrix.mul_assoc, Matrix.neg_mul]

lemma schur_unit_iff (A A' : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R)
    (hAA' : A * A' = 1) (hA'A : A' * A = 1) :
    IsUnit (fromBlocks A B C 0) ↔ IsUnit (C * A' * B) := by
  rw [schur_factor A A' B C hAA' hA'A]
  obtain ⟨u,hu⟩ := upper_unit (A' * B)
  obtain ⟨v,hv⟩ := lower_unit (C * A')
  rw [← hu, ← hv, Units.isUnit_mul_units, Units.isUnit_units_mul]
  rw [diag_unit_iff]
  have hA : IsUnit A := isUnit_iff_exists.mpr ⟨A',hAA',hA'A⟩
  simp [hA, Matrix.neg_mul, IsUnit.neg_iff]


lemma schur_inverse (A A' : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R)
    (a b : Matrix κ κ R) (hAA' : A * A' = 1) (hA'A : A' * A = 1)
    (ha : C * A' * B = a) (hab : a*b=1) (hba : b*a=1) :
    ∃ M : Matrix (ι ⊕ κ) (ι ⊕ κ) R,
      fromBlocks A B C 0 * M = 1 ∧ M * fromBlocks A B C 0 = 1 ∧
      matMul (matMul (fromCols (0 : Matrix κ ι R) (-1)) M)
        (fromRows (0 : Matrix ι κ R) (1 : Matrix κ κ R)) = b := by
  let U : (Matrix (ι ⊕ κ) (ι ⊕ κ) R)ˣ :=
    ⟨fromBlocks 1 0 (C*A') 1, fromBlocks 1 0 (-(C*A')) 1,
      by simp [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul],
      by simp [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul]⟩
  let V : (Matrix (ι ⊕ κ) (ι ⊕ κ) R)ˣ :=
    ⟨fromBlocks 1 (A'*B) 0 1, fromBlocks 1 (-(A'*B)) 0 1,
      by simp [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul],
      by simp [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul]⟩
  let D : (Matrix (ι ⊕ κ) (ι ⊕ κ) R)ˣ :=
    ⟨fromBlocks A 0 0 (-a), fromBlocks A' 0 0 (-b),
      by simp [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,hAA',hab],
      by simp [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,hA'A,hba]⟩
  have hS : (↑(U*D*V) : Matrix (ι ⊕ κ) (ι ⊕ κ) R) = fromBlocks A B C 0 := by
    change fromBlocks 1 0 (C*A') 1 * fromBlocks A 0 0 (-a) *
      fromBlocks 1 (A'*B) 0 1 = _
    rw [← ha]
    simpa [Matrix.neg_mul] using (schur_factor A A' B C hAA' hA'A).symm
  refine ⟨↑(U*D*V)⁻¹, ?_, ?_, ?_⟩
  · rw [← hS]; exact (U*D*V).mul_inv
  · rw [← hS]; exact (U*D*V).inv_mul
  · change matMul (matMul (fromCols (0 : Matrix κ ι R) (-1))
      (V.inv * (D.inv * U.inv))) (fromRows (0 : Matrix ι κ R) (1 : Matrix κ κ R)) = b
    simp [matMul,V,D,U,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      Matrix.fromCols_mul_fromBlocks,fromCols_mul_fromRows,
      Matrix.mul_assoc,Matrix.neg_mul,Matrix.mul_neg]

end RationalHitting.NoncommBlocks

end OAI

end

-- OAI/Computability/RationalHitting/Affine.lean
section

namespace OAI


namespace RationalHitting
open Matrix
namespace Affine
variable {n : ℕ}
abbrev Form (n : ℕ) := ℚ × (Fin n → ℚ)
def constant (a : ℚ) : Form n := (a,0)
def varForm (i : Fin n) : Form n := (0,Pi.single i 1)
variable {R : Type*} [Ring R]
def eval (c : ℚ →+* R) (X : Fin n → R) : Form n →+ R where
  toFun := fun a => c a.1 + ∑ i, c (a.2 i) * X i
  map_zero' := by simp
  map_add' := by
    intro a b
    simp [map_add, add_mul, Finset.sum_add_distrib]
    abel
@[simp] lemma eval_constant (c : ℚ →+* R) (X : Fin n → R) (a : ℚ) :
    eval c X (constant a) = c a := by simp [eval,constant]
@[simp] lemma eval_variable (c : ℚ →+* R) (X : Fin n → R) (i : Fin n) :
    eval c X (varForm i) = X i := by
  simp [eval,varForm,Pi.single_apply, apply_ite]
def constMatrix {ι κ : Type*} (A : Matrix ι κ ℚ) : Matrix ι κ (Form n) := A.map constant
@[simp] lemma eval_constMatrix {ι κ : Type*} (c : ℚ →+* R) (X : Fin n → R)
    (A : Matrix ι κ ℚ) : (constMatrix A).map (eval c X) = A.map c := by
  ext i j
  exact eval_constant c X (A i j)
end Affine

namespace Formula
noncomputable section
variable {n : ℕ}

@[reducible] def Index : Formula n → Type
  | .var _ | .const _ => Unit ⊕ Unit
  | .add f g | .mul f g => Index f ⊕ Index g
  | .inv f => Index f ⊕ Unit

@[reducible] instance indexFintype : (h : Formula n) → Fintype (Index h)
  | .var _ | .const _ => inferInstanceAs (Fintype (Unit ⊕ Unit))
  | .add f g | .mul f g => letI := indexFintype f; letI := indexFintype g; inferInstanceAs (Fintype (Index f ⊕ Index g))
  | .inv f => letI := indexFintype f; inferInstanceAs (Fintype (Index f ⊕ Unit))

@[reducible] instance indexDecidableEq : (h : Formula n) → DecidableEq (Index h)
  | .var _ | .const _ => inferInstanceAs (DecidableEq (Unit ⊕ Unit))
  | .add f g | .mul f g => letI := indexDecidableEq f; letI := indexDecidableEq g; inferInstanceAs (DecidableEq (Index f ⊕ Index g))
  | .inv f => letI := indexDecidableEq f; inferInstanceAs (DecidableEq (Index f ⊕ Unit))

lemma card_index (f : Formula n) : Fintype.card f.Index = f.size + 1 := by
  induction f with
  | var i =>
    change Fintype.card (Unit ⊕ Unit) = 2
    exact (Fintype.card_sum (α := Unit) (β := Unit)).trans rfl
  | const a =>
    change Fintype.card (Unit ⊕ Unit) = 2
    exact (Fintype.card_sum (α := Unit) (β := Unit)).trans rfl
  | add f g ihf ihg =>
    change Fintype.card (Index f ⊕ Index g) = f.size + g.size + 1 + 1
    rw [Fintype.card_sum,ihf,ihg]
    omega
  | mul f g ihf ihg =>
    change Fintype.card (Index f ⊕ Index g) = f.size + g.size + 1 + 1
    rw [Fintype.card_sum,ihf,ihg]
    omega
  | inv f ih =>
    change Fintype.card (Index f ⊕ Unit) = f.size + 1 + 1
    rw [Fintype.card_sum,ih,Fintype.card_unique]

def row : (f : Formula n) → Matrix Unit f.Index ℚ
  | .var _ | .const _ => fromCols 1 0
  | .add f g => fromCols (row f) (row g)
  | .mul f _g => fromCols (row f) 0
  | .inv _f => fromCols 0 (-1)
def col : (f : Formula n) → Matrix f.Index Unit ℚ
  | .var _ | .const _ => fromRows 0 1
  | .add f g => fromRows (col f) (col g)
  | .mul _f g => fromRows 0 (col g)
  | .inv _f => fromRows 0 1

def pencil : (f : Formula n) → Matrix f.Index f.Index (Affine.Form n)
  | .var i => fromBlocks (Affine.constMatrix 1) (Matrix.of (fun _ _ => -Affine.varForm i)) 0 (Affine.constMatrix 1)
  | .const a => fromBlocks (Affine.constMatrix 1) (Matrix.of (fun _ _ => -Affine.constant a)) 0 (Affine.constMatrix 1)
  | .add f g => fromBlocks (pencil f) 0 0 (pencil g)
  | .mul f g => fromBlocks (pencil f) (-Affine.constMatrix (col f * row g)) 0 (pencil g)
  | .inv f => fromBlocks (pencil f) (Affine.constMatrix (col f)) (Affine.constMatrix (row f)) 0

variable {R : Type*} [Ring R] (c : ℚ →+* R) (X : Fin n → R)
abbrev realized (f : Formula n) := (pencil f).map (Affine.eval c X)
abbrev rowR (f : Formula n) := (row f).map c
abbrev colR (f : Formula n) := (col f).map c
abbrev scalar (a : R) : Matrix Unit Unit R := (Matrix.uniqueRingEquiv (m := Unit)).symm a

@[simp] lemma realized_add (f g : Formula n) : realized c X (.add f g) =
    fromBlocks (realized c X f) 0 0 (realized c X g) := by
  change (fromBlocks (pencil f) 0 0 (pencil g)).map (Affine.eval c X) = _
  rw [fromBlocks_map]
  simp
@[simp] lemma realized_mul (f g : Formula n) : realized c X (.mul f g) =
    fromBlocks (realized c X f) (-colR c f * rowR c g) 0 (realized c X g) := by
  change (fromBlocks (pencil f) (-Affine.constMatrix (col f * row g)) 0 (pencil g)).map (Affine.eval c X) = _
  rw [fromBlocks_map]
  rw [Matrix.map_neg _ (map_neg _)]
  simp [Matrix.map_mul,Matrix.neg_mul,rowR,colR]
@[simp] lemma realized_inv (f : Formula n) : realized c X (.inv f) =
    fromBlocks (realized c X f) (colR c f) (rowR c f) 0 := by
  change (fromBlocks (pencil f) (Affine.constMatrix (col f)) (Affine.constMatrix (row f)) 0).map (Affine.eval c X) = _
  rw [fromBlocks_map]
  simp [rowR,colR]

@[simp] lemma rowR_add (f g : Formula n) : rowR c (.add f g) = fromCols (rowR c f) (rowR c g) := by
  change (fromCols (row f) (row g)).map c = _
  exact fromCols_map _ _ _
@[simp] lemma colR_add (f g : Formula n) : colR c (.add f g) = fromRows (colR c f) (colR c g) := by
  change (fromRows (col f) (col g)).map c = _
  exact fromRows_map _ _ _
@[simp] lemma rowR_mul (f g : Formula n) : rowR c (.mul f g) = fromCols (rowR c f) 0 := by
  change (fromCols (row f) 0).map c = _
  rw [fromCols_map]
  simp
@[simp] lemma colR_mul (f g : Formula n) : colR c (.mul f g) = fromRows 0 (colR c g) := by
  change (fromRows 0 (col g)).map c = _
  rw [fromRows_map]
  simp
@[simp] lemma rowR_inv (f : Formula n) : rowR c (.inv f) = fromCols 0 (-1) := by
  change (fromCols (0 : Matrix Unit (Index f) ℚ) (-1)).map c = _
  rw [fromCols_map, Matrix.map_neg _ (map_neg _)]
  simp
@[simp] lemma colR_inv (f : Formula n) : colR c (.inv f) = fromRows 0 1 := by
  change (fromRows (0 : Matrix (Index f) Unit ℚ) 1).map c = _
  rw [fromRows_map]
  simp

lemma leaf_realization (a : R) :
    ∃ M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R,
      fromBlocks 1 (-scalar a) 0 1 * M = 1 ∧
      M * fromBlocks 1 (-scalar a) 0 1 = 1 ∧
      NoncommBlocks.matMul (NoncommBlocks.matMul (fromCols (1 : Matrix Unit Unit R) 0) M)
        (fromRows (0 : Matrix Unit Unit R) (1 : Matrix Unit Unit R)) = scalar a := by
  refine ⟨fromBlocks 1 (scalar a) 0 1, ?_, ?_, ?_⟩
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · dsimp only [NoncommBlocks.matMul]
    rw [fromCols_mul_fromBlocks,fromCols_mul_fromRows]
    simp

/-- Exact affine realization of every defined original subtree. -/
theorem Eval.realization {f : Formula n} {a : R} (ha : Eval c X f a) :
    ∃ M : Matrix f.Index f.Index R,
      realized c X f * M = 1 ∧ M * realized c X f = 1 ∧
      rowR c f * M * colR c f = scalar a := by
  induction ha with
  | var i =>
    have hL : realized c X (.var i) = fromBlocks 1 (-scalar (X i)) 0 1 := by
      change (fromBlocks (Affine.constMatrix (1 : Matrix Unit Unit ℚ))
        (Matrix.of (fun _ _ => -Affine.varForm i)) 0 (Affine.constMatrix 1)).map (Affine.eval c X) = _
      rw [fromBlocks_map]
      simp only [Affine.eval_constMatrix, Matrix.map_one c (map_zero c) (map_one c), Matrix.map_zero, map_zero]
      congr 1 ; ext i j ; simp [scalar,Matrix.map,Matrix.of_apply]
    have hu : rowR c (.var i) = fromCols 1 0 := by
      change (fromCols (1 : Matrix Unit Unit ℚ) 0).map c = _
      rw [fromCols_map]; simp
    have hv : colR c (.var i) = fromRows 0 1 := by
      change (fromRows 0 (1 : Matrix Unit Unit ℚ)).map c = _
      rw [fromRows_map]; simp
    rw [hL,hu,hv]
    exact leaf_realization (X i)
  | const a =>
    have hL : realized c X (.const a) = fromBlocks 1 (-scalar (c a)) 0 1 := by
      change (fromBlocks (Affine.constMatrix (1 : Matrix Unit Unit ℚ))
        (Matrix.of (fun _ _ => -Affine.constant a)) 0 (Affine.constMatrix 1)).map (Affine.eval c X) = _
      rw [fromBlocks_map]
      simp only [Affine.eval_constMatrix, Matrix.map_one c (map_zero c) (map_one c), Matrix.map_zero, map_zero]
      congr 1 ; ext i j ; simp [scalar,Matrix.map,Matrix.of_apply]
    have hu : rowR (n := n) c (.const a) = fromCols 1 0 := by
      change (fromCols (1 : Matrix Unit Unit ℚ) 0).map c = _
      rw [fromCols_map]; simp
    have hv : colR (n := n) c (.const a) = fromRows 0 1 := by
      change (fromRows 0 (1 : Matrix Unit Unit ℚ)).map c = _
      rw [fromRows_map]; simp
    rw [hL,hu,hv]
    exact leaf_realization (c a)
  | @add f g a b hf hg ihf ihg =>
    obtain ⟨Mf,hf1,hf2,hfr⟩ := ihf
    obtain ⟨Mg,hg1,hg2,hgr⟩ := ihg
    refine ⟨fromBlocks Mf 0 0 Mg, ?_, ?_, ?_⟩
    · rw [realized_add,fromBlocks_multiply]
      simp [hf1,hg1,Matrix.mul_zero,Matrix.zero_mul]
    · rw [realized_add,fromBlocks_multiply]
      simp [hf2,hg2,Matrix.mul_zero,Matrix.zero_mul]
    · rw [rowR_add,colR_add,fromCols_mul_fromBlocks,fromCols_mul_fromRows]
      simp only [Matrix.mul_zero,add_zero,zero_add,hfr,hgr]
      exact (map_add (Matrix.uniqueRingEquiv (m := Unit)).symm a b).symm
  | @mul f g a b hf hg ihf ihg =>
    obtain ⟨Mf,hf1,hf2,hfr⟩ := ihf
    obtain ⟨Mg,hg1,hg2,hgr⟩ := ihg
    let B := Mf * colR c f * rowR c g * Mg
    have hB1 : realized c X f * B = colR c f * rowR c g * Mg := by
      simp [B,← Matrix.mul_assoc,hf1,Matrix.one_mul]
    have hB2 : B * realized c X g = Mf * colR c f * rowR c g := by
      simp [B,Matrix.mul_assoc,hg2,Matrix.mul_one]
    refine ⟨fromBlocks Mf B 0 Mg, ?_, ?_, ?_⟩
    · rw [realized_mul,fromBlocks_multiply]
      simp [hf1,hg1,hB1,Matrix.mul_zero,Matrix.zero_mul,Matrix.neg_mul]
    · rw [realized_mul,fromBlocks_multiply]
      simp [hf2,hg2,hB2,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_neg,Matrix.neg_mul,← Matrix.mul_assoc]
    · rw [rowR_mul,colR_mul,fromCols_mul_fromBlocks,fromCols_mul_fromRows]
      simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]
      simp only [B]
      have hh : rowR c f * (Mf * colR c f * rowR c g * Mg) * colR c g =
          (rowR c f * Mf * colR c f) * (rowR c g * Mg * colR c g) := by
        simp only [Matrix.mul_assoc]
      rw [hh,hfr,hgr]
      exact (map_mul (Matrix.uniqueRingEquiv (m := Unit)).symm a b).symm
  | @inv f a b hf hab hba ih =>
    obtain ⟨Mf,hf1,hf2,hfr⟩ := ih
    rw [realized_inv,rowR_inv,colR_inv]
    exact NoncommBlocks.schur_inverse _ _ _ _ (scalar a) (scalar b)
      hf1 hf2 hfr (by rw [← map_mul,hab,map_one]) (by rw [← map_mul,hba,map_one])

end
end Formula
end RationalHitting

namespace RationalHitting.Formula
open Matrix
noncomputable section
variable {n : ℕ} {R : Type*} [Ring R]
variable (c : ℚ →+* R) (X : Fin n → R)

/-- The list retains occurrences, not just distinct subexpressions. -/
def inverseNodes : Formula n → List (Formula n)
  | .var _ | .const _ => []
  | .add f g | .mul f g => inverseNodes f ++ inverseNodes g
  | .inv f => .inv f :: inverseNodes f

/-- `.inv f` here denotes the root augmentation pencil, not a new counted gate. -/
def certificates (f : Formula n) := inverseNodes f ++ [.inv f]

lemma Eval.pencil_isUnit {f : Formula n} {a : R} (ha : Eval c X f a) :
    IsUnit (realized c X f) := by
  obtain ⟨M,hM,hM',_⟩ := ha.realization
  exact isUnit_iff_exists.mpr ⟨M,hM,hM'⟩

lemma Eval.augmented_isUnit_iff {f : Formula n} {a : R} (ha : Eval c X f a) :
    IsUnit (realized c X (.inv f)) ↔ IsUnit a := by
  obtain ⟨M,hM,hM',hr⟩ := ha.realization
  rw [realized_inv,NoncommBlocks.schur_unit_iff _ _ _ _ hM hM',hr]
  constructor
  · intro h; simpa using h.map (Matrix.uniqueRingEquiv (m := Unit))
  · intro h; exact h.map (Matrix.uniqueRingEquiv (m := Unit)).symm

lemma Eval.inverseNodes_units {f : Formula n} {a : R} (ha : Eval c X f a) :
    ∀ h ∈ inverseNodes f, IsUnit (realized c X h) := by
  induction ha with
  | var i => simp [inverseNodes]
  | const a => simp [inverseNodes]
  | add hf hg ihf ihg => simpa only [inverseNodes,List.mem_append,or_imp,forall_and] using And.intro ihf ihg
  | mul hf hg ihf ihg => simpa only [inverseNodes,List.mem_append,or_imp,forall_and] using And.intro ihf ihg
  | @inv f a b hf hab hba ih =>
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact (Eval.inv hf hab hba).pencil_isUnit
    · exact ih h hh

lemma eval_of_inverseNodes_units (f : Formula n)
    (hu : ∀ h ∈ inverseNodes f, IsUnit (realized c X h)) :
    ∃ a, Eval c X f a := by
  induction f with
  | var i => exact ⟨X i,.var i⟩
  | const a => exact ⟨c a,.const a⟩
  | add f g ihf ihg =>
    obtain ⟨a,ha⟩ := ihf (fun h hh => hu h (List.mem_append_left _ hh))
    obtain ⟨b,hb⟩ := ihg (fun h hh => hu h (List.mem_append_right _ hh))
    exact ⟨a+b,.add ha hb⟩
  | mul f g ihf ihg =>
    obtain ⟨a,ha⟩ := ihf (fun h hh => hu h (List.mem_append_left _ hh))
    obtain ⟨b,hb⟩ := ihg (fun h hh => hu h (List.mem_append_right _ hh))
    exact ⟨a*b,.mul ha hb⟩
  | inv f ih =>
    obtain ⟨a,ha⟩ := ih (fun h hh => hu h (List.mem_cons_of_mem _ hh))
    have hua := ha.augmented_isUnit_iff.mp (hu (.inv f) (List.mem_cons_self ..))
    obtain ⟨b,hab,hba⟩ := isUnit_iff_exists.mp hua
    exact ⟨b,.inv ha hab hba⟩

/-- Full original-tree definedness and invertible final value are equivalent to
all affine-pencil certificates. No rational cancellation is performed. -/
theorem certificates_iff (f : Formula n) :
    (∀ h ∈ certificates f, IsUnit (realized c X h)) ↔
      ∃ a, Eval c X f a ∧ IsUnit a := by
  constructor
  · intro hu
    obtain ⟨a,ha⟩ := eval_of_inverseNodes_units c X f
      (fun h hh => hu h (List.mem_append_left _ hh))
    exact ⟨a,ha,ha.augmented_isUnit_iff.mp (hu (.inv f) (by simp [certificates]))⟩
  · rintro ⟨a,ha,hua⟩ h hh
    rcases List.mem_append.mp hh with hh | hh
    · exact Eval.inverseNodes_units c X ha h hh
    · have heq : h = .inv f := by simpa using hh
      subst h
      exact ha.augmented_isUnit_iff.mpr hua

lemma inverseNodes_length (f : Formula n) : (inverseNodes f).length ≤ f.size := by
  induction f <;> simp_all [inverseNodes,size] <;> omega

lemma size_le_of_mem_inverseNodes {f h : Formula n} (hh : h ∈ inverseNodes f) :
    h.size ≤ f.size := by
  induction f with
  | var i => simp [inverseNodes] at hh
  | const a => simp [inverseNodes] at hh
  | add f g ihf ihg =>
    rcases List.mem_append.mp hh with hh | hh
    · have := ihf hh; simp only [size]; omega
    · have := ihg hh; simp only [size]; omega
  | mul f g ihf ihg =>
    rcases List.mem_append.mp hh with hh | hh
    · have := ihf hh; simp only [size]; omega
    · have := ihg hh; simp only [size]; omega
  | inv f ih =>
    rcases List.mem_cons.mp hh with rfl | hh
    · rfl
    · have := ih hh; simp only [size]; omega

lemma certificate_bounds (f : Formula n) (s : ℕ) (hs : 1 ≤ s) (hf : f.size ≤ s) :
    (certificates f).length ≤ s+1 ∧
      ∀ h ∈ certificates f, 0 < Fintype.card h.Index ∧ Fintype.card h.Index ≤ 2*s+1 := by
  refine ⟨?_,?_⟩
  · simp only [certificates,List.length_append,List.length_singleton]
    have := inverseNodes_length f
    omega
  · intro h hh
    rw [card_index]
    refine ⟨by omega,?_⟩
    rcases List.mem_append.mp hh with hh | hh
    · have := size_le_of_mem_inverseNodes hh
      omega
    · have heq : h = .inv f := by simpa using hh
      rw [heq,size]
      omega

end
end RationalHitting.Formula

namespace RationalHitting.Affine
open Matrix
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : Type*} [Ring R]

def coeff (a : Form n) : Fin (n+1) → ℚ := Fin.cases a.1 a.2

def homogeneous (c : ℚ →+* R) (Z : Fin (n+1) → R) (a : Form n) : R :=
  ∑ i, c (coeff a i) * Z i

lemma homogeneous_one (c : ℚ →+* R) (X : Fin n → R) (a : Form n) :
    homogeneous c (Fin.cases 1 X) a = eval c X a := by
  simp [homogeneous,coeff,Fin.sum_univ_succ,eval]

lemma normalized [Algebra ℚ R] (Z : Fin (n+1) → R) (u : R) (hu : Z 0*u=1)
    (a : Form n) :
    homogeneous (algebraMap ℚ R) Z a =
      Z 0 * eval (algebraMap ℚ R) (fun i => u * Z i.succ) a := by
  change (∑ i, (algebraMap ℚ R) (coeff a i) * Z i) =
    Z 0 * ((algebraMap ℚ R) a.1 + ∑ i, (algebraMap ℚ R) (a.2 i) * (u*Z i.succ))
  rw [Fin.sum_univ_succ]
  simp only [coeff,Fin.cases_zero,Fin.cases_succ,mul_add,Finset.mul_sum]
  congr 1
  · exact (Algebra.commutes a.1 (Z 0))
  · apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc,← (Algebra.commutes (a.2 i) (Z 0)),mul_assoc,
      ← mul_assoc (Z 0) u,hu,one_mul]

lemma normalized_pencil {ι : Type*} [Fintype ι] [DecidableEq ι] [Algebra ℚ R]
    (L : Matrix ι ι (Form n)) (Z : Fin (n+1) → R) (u : R) (hu : Z 0*u=1) :
    L.map (homogeneous (algebraMap ℚ R) Z) =
      Matrix.scalar ι (Z 0) * L.map (eval (algebraMap ℚ R) (fun i => u*Z i.succ)) := by
  funext i j
  change homogeneous (algebraMap ℚ R) Z (L i j) =
    (Matrix.diagonal (fun _ : ι => Z 0) * L.map (eval (algebraMap ℚ R) (fun i => u*Z i.succ)) : Matrix ι ι R) i j
  rw [Matrix.diagonal_mul]
  exact normalized Z u hu (L i j)

lemma normalized_pencil_unit {ι : Type*} [Fintype ι] [DecidableEq ι] [Algebra ℚ R]
    (L : Matrix ι ι (Form n)) (Z : Fin (n+1) → R) (z : Rˣ) (hz : (z : R)=Z 0)
    (hL : IsUnit (L.map (homogeneous (algebraMap ℚ R) Z))) :
    IsUnit (L.map (eval (algebraMap ℚ R) (fun i => (↑z⁻¹ : R)*Z i.succ))) := by
  have hu : Z 0*(↑z⁻¹ : R)=1 := by rw [← hz]; exact z.val_inv
  rw [normalized_pencil L Z (↑z⁻¹ : R) hu] at hL
  exact (z.isUnit.map (Matrix.scalar ι) |>.mul_left_iff).mp (by simpa [hz] using hL)

variable {K : Type*} [Field K] [CharZero K] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- Reindexing a pencil's coefficients does not alter its matrix evaluation. -/
lemma eval_reindex.{v_2, v_3, v_4, v_5} {n : ℕ} {K : Type v_2} [Field K]
  [CharZero K] {ι : Type v_3} {κ : Type v_4} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] (L : Matrix ι ι (RationalHitting.Affine.Form n)) (X : Fin n → Matrix κ κ K)
  {ι' : Type v_5} (e : ι ≃ ι') :
  ((Matrix.reindex e e) L).map ⇑(RationalHitting.Affine.eval (algebraMap ℚ (Matrix κ κ K)) X) =
    (Matrix.reindex e e) (L.map ⇑(RationalHitting.Affine.eval (algebraMap ℚ (Matrix κ κ K)) X)) := rfl

/-- Homogeneous affine coefficients give exactly the ordinary Kronecker pencil. -/
lemma homogeneous_flat.{v_2, v_3, v_4} {n : ℕ} {K : Type v_2} [Field K]
  [CharZero K] {ι : Type v_3} {κ : Type v_4} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] (L : Matrix ι ι (RationalHitting.Affine.Form n))
  (Z : Fin (n + 1) → Matrix κ κ K) :
  (Matrix.compRingEquiv ι κ K)
      (L.map (RationalHitting.Affine.homogeneous (algebraMap ℚ (Matrix κ κ K)) Z)) =
    fun a b => ∑ r, (algebraMap ℚ K) (RationalHitting.Affine.coeff (L a.1 b.1) r) * Z r a.2 b.2 := by
  funext ⟨i,a⟩ ⟨j,b⟩
  change (∑ r, (algebraMap ℚ (Matrix κ κ K)) (coeff (L i j) r) * Z r) a b = _
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  change (Matrix.diagonal (fun _ : κ => (algebraMap ℚ K) (coeff (L i j) r)) * Z r : Matrix κ κ K) a b = _
  rw [Matrix.diagonal_mul]

end
end RationalHitting.Affine

end OAI

end

-- OAI/Computability/RationalHitting/Wronskian.lean
section

namespace OAI

namespace RationalHitting.Expansion
open Polynomial Module
open scoped BigOperators Polynomial

noncomputable section

/-- The Wronskian with derivative orders 0, ..., h - 1. -/
def wronskian {K : Type*} [CommRing K] {h : ℕ} (f : Fin h → K[X]) : K[X] :=
  Matrix.det (Matrix.of fun i j : Fin h => derivative^[i.val] (f j))

lemma coeff_prod_sum_degrees {K ι : Type*} [CommSemiring K] (s : Finset ι)
    (f : ι → K[X]) (d : ι → ℕ) (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      coeff_mul_add_eq_of_natDegree_le (hd a (Finset.mem_insert_self _ _))]
    · rw [ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))]
    · exact (natDegree_prod_le s f).trans
        (Finset.sum_le_sum fun i hi => hd i (Finset.mem_insert_of_mem hi))

lemma coeff_det_column_degrees {K ι : Type*} [CommRing K]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K[X]) (d : ι → ℕ)
    (hd : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.coeff (∑ j, d j) = Matrix.det (Matrix.of fun i j => (A i j).coeff (d j)) := by
  simp only [Matrix.det_apply, finsetSum_coeff, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro g _
  rw [coeff_smul, coeff_prod_sum_degrees _ _ d (fun j _ => hd (g j) j)]

lemma natDegree_scaled_derivative_le {K : Type*} [CommRing K]
    (f : K[X]) (r : ℕ) :
    (X ^ r * derivative^[r] f).natDegree ≤ f.natDegree := by
  by_cases hr : r ≤ f.natDegree
  · calc
      (X ^ r * derivative^[r] f).natDegree
          ≤ (X ^ r : K[X]).natDegree + (derivative^[r] f).natDegree := natDegree_mul_le
      _ ≤ r + (f.natDegree - r) := Nat.add_le_add (natDegree_X_pow_le r)
        (natDegree_iterate_derivative f r)
      _ = f.natDegree := Nat.add_sub_of_le hr
  · rw [iterate_derivative_eq_zero (Nat.lt_of_not_ge hr), mul_zero, natDegree_zero]
    exact Nat.zero_le _

lemma coeff_scaled_derivative {K : Type*} [CommRing K]
    (f : K[X]) (r : ℕ) :
    (X ^ r * derivative^[r] f).coeff f.natDegree =
      (f.natDegree.descFactorial r : K) * f.leadingCoeff := by
  by_cases hr : r ≤ f.natDegree
  · rw [coeff_X_pow_mul', ite_eq_left hr, coeff_iterate_derivative,
      Nat.sub_add_cancel hr, nsmul_eq_mul, coeff_natDegree]
  · rw [iterate_derivative_eq_zero (Nat.lt_of_not_ge hr), mul_zero, coeff_zero,
      Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hr), Nat.cast_zero, zero_mul]

lemma wronskian_ne_zero_of_distinct_degrees {K : Type*} [Field K] [CharZero K]
    {h : ℕ} (f : Fin h → K[X]) (hf : ∀ j, f j ≠ 0)
    (hd : Function.Injective (fun j => (f j).natDegree)) :
    wronskian f ≠ 0 := by
  let A : Matrix (Fin h) (Fin h) K[X] :=
    Matrix.of fun i j => X ^ i.val * derivative^[i.val] (f j)
  have hcoeff : A.det.coeff (∑ j, (f j).natDegree) =
      Matrix.det (Matrix.of fun i j : Fin h => ((f j).natDegree.descFactorial i.val : K) *
        (f j).leadingCoeff) := by
    rw [coeff_det_column_degrees A (fun j => (f j).natDegree)
      (fun i j => natDegree_scaled_derivative_le (f j) i.val)]
    congr 1
    ext i j
    exact coeff_scaled_derivative (f j) i.val
  have hfall : Matrix.det (Matrix.of fun i j : Fin h => ((f j).natDegree.descFactorial i.val : K)) ≠ 0 := by
    let p : Fin h → K[X] := fun j => descPochhammer K j.val
    have hp := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun j : Fin h => ((f j).natDegree : K)) p
      (fun j => by simp [p]) (fun j => monic_descPochhammer K j.val)
    have he : (Matrix.of fun i j : Fin h => ((f j).natDegree.descFactorial i.val : K)) =
        (Matrix.of fun i j : Fin h => (p j).eval ((f i).natDegree : K)).transpose := by
      ext i j
      simp [p, descPochhammer_eval_eq_descFactorial]
    rw [he, Matrix.det_transpose, ← hp, Matrix.det_vandermonde_ne_zero_iff]
    exact (Nat.cast_injective (R := K)).comp hd
  have htop : A.det.coeff (∑ j, (f j).natDegree) ≠ 0 := by
    rw [hcoeff]
    have he : (Matrix.of fun i j : Fin h => ((f j).natDegree.descFactorial i.val : K) *
        (f j).leadingCoeff) =
        Matrix.of (fun i j : Fin h => (f j).leadingCoeff *
          ((f j).natDegree.descFactorial i.val : K)) := by
      ext i j
      exact mul_comm _ _
    rw [he]
    have hscale := Matrix.det_mul_row (fun j => (f j).leadingCoeff)
      (Matrix.of fun i j : Fin h => ((f j).natDegree.descFactorial i.val : K))
    simp only [Matrix.of_apply] at hscale
    rw [hscale]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => leadingCoeff_ne_zero.mpr (hf j)) hfall
  intro hw
  apply htop
  have hz : A.det = 0 := by
    change Matrix.det (Matrix.of fun i j : Fin h => (X : K[X]) ^ i.val * derivative^[i.val] (f j)) = 0
    have hscale := Matrix.det_mul_column (fun i : Fin h => (X : K[X]) ^ i.val)
      (Matrix.of fun i j : Fin h => derivative^[i.val] (f j))
    simp only [Matrix.of_apply] at hscale
    rw [hscale]
    change (∏ i : Fin h, (X : K[X]) ^ i.val) * wronskian f = 0
    rw [hw, mul_zero]
  rw [hz, coeff_zero]


/-- Factoring prescribed powers from the columns keeps track of the first
possible coefficient of a determinant. -/
lemma det_factor_column_orders {K ι : Type*} [CommRing K]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K[X]) (d : ι → ℕ)
    (hd : ∀ i j, X ^ d j ∣ A i j) :
    ∃ B : Matrix ι ι K[X],
      A.det = X ^ (∑ j, d j) * B.det ∧
      (∀ i j, (B i j).coeff 0 = (A i j).coeff (d j)) := by
  classical
  choose B hB using hd
  refine ⟨Matrix.of B, ?_, ?_⟩
  · have hA : A = Matrix.of (fun i j => X ^ d j * (Matrix.of B) i j) := by
      apply Matrix.ext
      intro i j
      exact hB i j
    rw [hA, Matrix.det_mul_row, ← Finset.prod_pow_eq_pow_sum]
  · intro i j
    simp only [Matrix.of_apply]
    rw [hB i j, coeff_X_pow_mul']
    simp

lemma coeff_scaled_derivative_at {K : Type*} [CommRing K]
    (f : K[X]) (r d : ℕ) :
    (X ^ r * derivative^[r] f).coeff d =
      (d.descFactorial r : K) * f.coeff d := by
  by_cases hr : r ≤ d
  · rw [coeff_X_pow_mul', ite_eq_left hr, coeff_iterate_derivative,
      Nat.sub_add_cancel hr, nsmul_eq_mul]
  · rw [coeff_X_pow_mul', ite_eq_right hr,
      Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hr), Nat.cast_zero, zero_mul]

lemma scaled_derivative_order {K : Type*} [CommRing K]
    (f : K[X]) (r : ℕ) : X ^ f.natTrailingDegree ∣ X ^ r * derivative^[r] f := by
  apply X_pow_dvd_iff.mpr
  intro a ha
  rw [coeff_scaled_derivative_at, coeff_eq_zero_of_lt_natTrailingDegree ha, mul_zero]

/-- The local order formula at zero, before translation to an arbitrary point.
The sum of the row numbers is C(h,2). -/
lemma wronskian_order_of_distinct_orders {K : Type*} [Field K] [CharZero K]
    {h : ℕ} (f : Fin h → K[X]) (hf : ∀ j, f j ≠ 0)
    (hd : Function.Injective (fun j => (f j).natTrailingDegree)) :
    wronskian f ≠ 0 ∧
      (wronskian f).natTrailingDegree + (∑ i : Fin h, i.val) =
        ∑ j, (f j).natTrailingDegree := by
  let A : Matrix (Fin h) (Fin h) K[X] :=
    Matrix.of fun i j => X ^ i.val * derivative^[i.val] (f j)
  obtain ⟨B, hdet, hB⟩ := det_factor_column_orders A
    (fun j => (f j).natTrailingDegree) (fun i j => scaled_derivative_order (f j) i.val)
  have hfall : Matrix.det (Matrix.of fun i j : Fin h =>
      ((f j).natTrailingDegree.descFactorial i.val : K)) ≠ 0 := by
    let p : Fin h → K[X] := fun j => descPochhammer K j.val
    have hp := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun j : Fin h => ((f j).natTrailingDegree : K)) p
      (fun j => by simp [p]) (fun j => monic_descPochhammer K j.val)
    have he : (Matrix.of fun i j : Fin h =>
        ((f j).natTrailingDegree.descFactorial i.val : K)) =
        (Matrix.of fun i j : Fin h => (p j).eval ((f i).natTrailingDegree : K)).transpose := by
      ext i j
      simp [p, descPochhammer_eval_eq_descFactorial]
    rw [he, Matrix.det_transpose, ← hp, Matrix.det_vandermonde_ne_zero_iff]
    exact (Nat.cast_injective (R := K)).comp hd
  have hBc : B.det.coeff 0 ≠ 0 := by
    have he : B.map (evalRingHom (0 : K)) =
        Matrix.of (fun i j : Fin h => (f j).trailingCoeff *
          ((f j).natTrailingDegree.descFactorial i.val : K)) := by
      ext i j
      change eval (0 : K) (B i j) = _
      rw [← coeff_zero_eq_eval_zero, hB i j]
      change (X ^ i.val * derivative^[i.val] (f j)).coeff (f j).natTrailingDegree = _
      rw [coeff_scaled_derivative_at]
      exact mul_comm _ _
    rw [coeff_zero_eq_eval_zero]
    change (evalRingHom (0 : K)) B.det ≠ 0
    rw [RingHom.map_det]
    change (B.map (evalRingHom (0 : K))).det ≠ 0
    rw [he]
    have hscale := Matrix.det_mul_row (fun j => (f j).trailingCoeff)
      (Matrix.of fun i j : Fin h => ((f j).natTrailingDegree.descFactorial i.val : K))
    simp only [Matrix.of_apply] at hscale
    rw [hscale]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ =>
      trailingCoeff_nonzero_iff_nonzero.mpr (hf j)) hfall
  have hB0 : B.det ≠ 0 := by intro hz; simp [hz] at hBc
  have hA0 : A.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hB0
  have hscale : A.det = X ^ (∑ i : Fin h, i.val) * wronskian f := by
    have he := Matrix.det_mul_column (fun i : Fin h => (X : K[X]) ^ i.val)
      (Matrix.of fun i j : Fin h => derivative^[i.val] (f j))
    simp only [Matrix.of_apply] at he
    change _ = _ * Matrix.det (Matrix.of fun i j : Fin h => derivative^[i.val] (f j))
    rw [← Finset.prod_pow_eq_pow_sum]
    exact he
  have hw : wronskian f ≠ 0 := by
    intro hz
    rw [hscale, hz, mul_zero] at hA0
    exact hA0 rfl
  refine ⟨hw, ?_⟩
  have ho : A.det.natTrailingDegree = ∑ j, (f j).natTrailingDegree := by
    rw [hdet, mul_comm, natTrailingDegree_mul_X_pow hB0,
      natTrailingDegree_eq_zero.mpr (Or.inr hBc), zero_add]
  rw [hscale, mul_comm, natTrailingDegree_mul_X_pow hw] at ho
  exact ho


/-- Polynomial row reduction, derived rather than assumed: every bounded-degree
subspace has a basis with distinct largest degrees. -/
lemma exists_degree_echelon_family {K : Type*} [Field K]
    (d : ℕ) (V : Submodule K K[X])
    (hV : ∀ f ∈ V, f ≠ 0 → f.natDegree < d) :
    ∃ (h : ℕ) (f : Fin h → K[X]), LinearIndependent K f ∧
      Submodule.span K (Set.range f) = V ∧
      Function.Injective (fun i => (f i).natDegree) := by
  classical
  induction d generalizing V with
  | zero =>
    have hzero : V = ⊥ := by
      apply le_antisymm _ bot_le
      intro f hf
      change f = 0
      by_contra hn
      exact Nat.not_lt_zero _ (hV f hf hn)
    refine ⟨0, Fin.elim0, linearIndependent_empty_type, ?_, ?_⟩
    · simp [hzero]
    · intro i; exact Fin.elim0 i
  | succ d ih =>
    by_cases hall : ∀ f ∈ V, f.coeff d = 0
    · apply ih V
      intro f hf hn
      have hl := hV f hf hn
      have hne : f.natDegree ≠ d := by
        intro he
        have hc := hall f hf
        rw [← he, coeff_natDegree] at hc
        exact (leadingCoeff_ne_zero.mpr hn) hc
      omega
    · push Not at hall
      obtain ⟨f, hfV, hfc⟩ := hall
      have hf0 : f ≠ 0 := by intro hz; simp [hz] at hfc
      have hfd : f.natDegree = d := by
        have hl := hV f hfV hf0
        have hr := le_natDegree_of_ne_zero hfc
        omega
      let W : Submodule K K[X] := V ⊓ LinearMap.ker (lcoeff K d)
      have hW : ∀ g ∈ W, g ≠ 0 → g.natDegree < d := by
        intro g hg hn
        have hl := hV g hg.1 hn
        have hc : g.coeff d = 0 := hg.2
        have hne : g.natDegree ≠ d := by
          intro he
          rw [← he, coeff_natDegree] at hc
          exact (leadingCoeff_ne_zero.mpr hn) hc
        omega
      obtain ⟨h, g, hgLI, hgspan, hgdeg⟩ := ih W hW
      have hgmem : ∀ j, g j ∈ W := by
        intro j
        rw [← hgspan]
        exact Submodule.subset_span ⟨j, rfl⟩
      have hnot : f ∉ Submodule.span K (Set.range g) := by
        rw [hgspan]
        exact fun hh => hfc hh.2
      refine ⟨h + 1, Fin.cons f g, hgLI.finCons hnot, ?_, ?_⟩
      · apply le_antisymm
        · apply Submodule.span_le.mpr
          rintro _ ⟨j, rfl⟩
          refine Fin.cases ?_ (fun i => ?_) j
          · exact hfV
          · exact (hgmem i).1
        · intro u hu
          let c : K := u.coeff d / f.coeff d
          have hr : u - c • f ∈ W := by
            refine ⟨V.sub_mem hu (V.smul_mem c hfV), ?_⟩
            change (u - c • f).coeff d = 0
            simp [c, coeff_sub, coeff_smul, div_mul_cancel₀ _ hfc]
          have hsub : W ≤ Submodule.span K (Set.range (Fin.cons f g)) := by
            rw [← hgspan]
            apply Submodule.span_mono
            rw [Fin.range_cons]
            exact Set.subset_insert f _
          have hfj : f ∈ Submodule.span K (Set.range (Fin.cons f g)) :=
            Submodule.subset_span ⟨0, by simp⟩
          have hh := (Submodule.span K (Set.range (Fin.cons f g))).add_mem
            (hsub hr) ((Submodule.span K (Set.range (Fin.cons f g))).smul_mem c hfj)
          simpa only [sub_add_cancel] using hh
      · have he : (fun i => ((Fin.cons f g : Fin (h + 1) → K[X]) i).natDegree) =
            Fin.cons f.natDegree (fun i => (g i).natDegree) := by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i
        rw [he]
        apply Fin.cons_injective_of_injective ?_ hgdeg
        rintro ⟨j, hj⟩
        change (g j).natDegree = f.natDegree at hj
        have hh := hW (g j) (hgmem j) (hgLI.ne_zero j)
        rw [hfd] at hj
        omega


/-- Fixed-length coefficient reversal is linear, unlike degree-dependent
polynomial reversal. -/
def reflectLinearEquiv (K : Type*) [Field K] (N : ℕ) : K[X] ≃ₗ[K] K[X] where
  toFun := reflect N
  invFun := reflect N
  left_inv := fun _ => reflect_reflect
  right_inv := fun _ => reflect_reflect
  map_add' := fun f g => reflect_add f g N
  map_smul' := by
    intro c f
    simpa only [smul_eq_C_mul, RingHom.id_apply] using reflect_C_mul f c N

lemma order_reflect {K : Type*} [Field K] (N : ℕ) (f : K[X])
    (hf : f ≠ 0) (hd : f.natDegree ≤ N) :
    (reflect N f).natTrailingDegree = N - f.natDegree := by
  apply le_antisymm
  · apply natTrailingDegree_le_of_ne_zero
    rw [coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf
  · apply le_natTrailingDegree (reflect_eq_zero_iff.not.mpr hf)
    intro j hj
    rw [coeff_reflect, revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma exists_order_echelon_family {K : Type*} [Field K]
    (d : ℕ) (V : Submodule K K[X])
    (hV : ∀ f ∈ V, f ≠ 0 → f.natDegree < d) :
    ∃ (h : ℕ) (f : Fin h → K[X]), LinearIndependent K f ∧
      Submodule.span K (Set.range f) = V ∧
      Function.Injective (fun i => (f i).natTrailingDegree) := by
  classical
  let e := reflectLinearEquiv K (d - 1)
  let W := V.map e.toLinearMap
  have hW : ∀ g ∈ W, g ≠ 0 → g.natDegree < d := by
    rintro g ⟨f, hfV, rfl⟩ hfn
    have hf : f ≠ 0 := by intro hz; simp [hz] at hfn
    have hd := hV f hfV hf
    have he := natDegree_reflect_le (N := d - 1) (p := f)
    change (reflect (d - 1) f).natDegree < d
    omega
  obtain ⟨h, g, hgLI, hgspan, hgdeg⟩ := exists_degree_echelon_family d W hW
  have hgW : ∀ i, g i ∈ W := by
    intro i
    rw [← hgspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨h, fun i => e.symm (g i), hgLI.map' e.symm.toLinearMap (by simp), ?_, ?_⟩
  · have hs : Submodule.span K (Set.range (fun i => e.symm (g i))) =
        (Submodule.span K (Set.range g)).map e.symm.toLinearMap := by
      rw [Submodule.map_span]
      congr 1
      exact Set.range_comp _ _
    rw [hs, hgspan, ← Submodule.map_comp]
    change (V.map (e.symm.toLinearMap.comp e.toLinearMap)) = V
    simp
  · intro i j hij
    change (reflect (d - 1) (g i)).natTrailingDegree =
      (reflect (d - 1) (g j)).natTrailingDegree at hij
    have hi := hW (g i) (hgW i) (hgLI.ne_zero i)
    have hj := hW (g j) (hgW j) (hgLI.ne_zero j)
    rw [order_reflect _ _ (hgLI.ne_zero i) (by omega),
      order_reflect _ _ (hgLI.ne_zero j) (by omega)] at hij
    apply hgdeg
    change (g i).natDegree = (g j).natDegree
    omega


lemma wronskian_linearCombination {K : Type*} [CommRing K] {h : ℕ}
    (f : Fin h → K[X]) (A : Matrix (Fin h) (Fin h) K) :
    wronskian (fun j => ∑ i, A i j • f i) = wronskian f * C A.det := by
  have he : (Matrix.of fun r j : Fin h =>
        derivative^[r.val] (∑ i, A i j • f i)) =
      (Matrix.of fun r i : Fin h => derivative^[r.val] (f i)) * A.map C := by
    apply Matrix.ext
    intro r j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
    calc
      derivative^[r.val] (∑ i, A i j • f i) =
          ∑ i, derivative^[r.val] (A i j • f i) := by
            simp only [← Module.End.pow_apply, map_sum]
      _ = _ := by
        simp only [iterate_derivative_smul]
        simp only [smul_eq_C_mul, mul_comm]
  unfold wronskian
  rw [he, Matrix.det_mul]
  congr 1
  exact (C.map_det A).symm

lemma basis_toMatrix_det_ne_zero {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] {h : ℕ} (b b' : Basis (Fin h) K M) :
    (b.toMatrix b').det ≠ 0 := by
  have hh := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip b')
  rw [Matrix.det_mul, Matrix.det_one] at hh
  exact left_ne_zero_of_mul_eq_one hh

lemma wronskian_basis_change {K : Type*} [Field K] {h : ℕ}
    {V : Submodule K K[X]} (b b' : Basis (Fin h) K V) :
    wronskian (fun j => (b' j : K[X])) =
      wronskian (fun j => (b j : K[X])) * C (b.toMatrix b').det := by
  have he : (fun j => (b' j : K[X])) =
      (fun j => ∑ i, b.toMatrix b' i j • (b i : K[X])) := by
    funext j
    have hh := congrArg (fun v : V => (v : K[X])) (b.sum_repr (b' j))
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Basis.toMatrix_apply] using hh.symm
  rw [he, wronskian_linearCombination]

lemma exists_order_echelon_basis {K : Type*} [Field K]
    (d : ℕ) (V : Submodule K K[X]) {h : ℕ} (b : Basis (Fin h) K V)
    (hV : ∀ f ∈ V, f ≠ 0 → f.natDegree < d) :
    ∃ b' : Basis (Fin h) K V,
      Function.Injective (fun j => (b' j : K[X]).natTrailingDegree) := by
  obtain ⟨k, f, hLI, hspan, hord⟩ := exists_order_echelon_family d V hV
  let b' : Basis (Fin k) K V := (Basis.span hLI).map (LinearEquiv.ofEq _ _ hspan)
  have hb' : ∀ j, (b' j : K[X]) = f j := by
    intro j
    simp only [b', Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]
  have hk : k = h := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 := Module.finrank_eq_card_basis b'
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst k
  exact ⟨b', by simpa only [hb'] using hord⟩

lemma wronskian_basis_ne_zero {K : Type*} [Field K] [CharZero K]
    (d : ℕ) {V : Submodule K K[X]} {h : ℕ} (b : Basis (Fin h) K V)
    (hV : ∀ f ∈ V, f ≠ 0 → f.natDegree < d) :
    wronskian (fun j => (b j : K[X])) ≠ 0 := by
  obtain ⟨b', hord⟩ := exists_order_echelon_basis d V b hV
  have hne : ∀ j, (b' j : K[X]) ≠ 0 := by
    intro j hz
    exact b'.ne_zero j (Subtype.ext hz)
  have hn := (wronskian_order_of_distinct_orders _ hne hord).1
  rw [wronskian_basis_change b b'] at hn
  exact (mul_ne_zero_iff.mp hn).1

lemma derivative_taylor {K : Type*} [CommRing K] (a : K) (f : K[X]) :
    derivative (taylor a f) = taylor a (derivative f) := by
  simp only [taylor_apply, derivative_comp, derivative_add, derivative_X,
    derivative_C, add_zero, one_mul]

lemma iterate_derivative_taylor {K : Type*} [CommRing K] (a : K)
    (f : K[X]) (r : ℕ) :
    derivative^[r] (taylor a f) = taylor a (derivative^[r] f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, derivative_taylor, Function.iterate_succ_apply']

lemma wronskian_taylor {K : Type*} [CommRing K] {h : ℕ}
    (a : K) (f : Fin h → K[X]) :
    wronskian (fun j => taylor a (f j)) = taylor a (wronskian f) := by
  unfold wronskian
  have he : (Matrix.of fun i j : Fin h => derivative^[i.val] (taylor a (f j))) =
      (Matrix.of fun i j : Fin h => derivative^[i.val] (f j)).map (taylorEquiv a) := by
    apply Matrix.ext
    intro i j
    exact iterate_derivative_taylor a (f j) i.val
  rw [he]
  exact ((taylorEquiv a).toRingHom.map_det _).symm

lemma natDegree_wronskian_le {K : Type*} [CommRing K] {h : ℕ}
    (f : Fin h → K[X]) (D : ℕ) (hd : ∀ j, (f j).natDegree ≤ D) :
    (wronskian f).natDegree ≤ h * D := by
  unfold wronskian
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro g _
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    ∑ j : Fin h, (derivative^[(g j).val] (f j)).natDegree
        ≤ ∑ _j : Fin h, D := Finset.sum_le_sum fun j _ =>
          (natDegree_iterate_derivative _ _).trans ((Nat.sub_le _ _).trans (hd j))
    _ = h * D := by simp

lemma sum_rootMultiplicity_le_natDegree {K : Type*} [Field K]
    (f : K[X]) (s : Finset K) :
    ∑ a ∈ s, f.rootMultiplicity a ≤ f.natDegree := by
  classical
  simp only [← count_roots]
  calc
    ∑ a ∈ s, f.roots.count a ≤ ∑ a ∈ s ∪ f.roots.toFinset, f.roots.count a :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = f.roots.card := Multiset.sum_count_eq_card (fun a ha =>
      Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ f.natDegree := card_roots' f


lemma wronskian_order_at {K : Type*} [Field K] [CharZero K] {h : ℕ}
    (a : K) (f : Fin h → K[X]) (hf : ∀ j, f j ≠ 0)
    (hd : Function.Injective (fun j => (f j).rootMultiplicity a)) :
    (wronskian f).rootMultiplicity a + (∑ i : Fin h, i.val) =
      ∑ j, (f j).rootMultiplicity a := by
  have hn : ∀ j, taylor a (f j) ≠ 0 := by
    intro j hz
    exact hf j ((taylorEquiv a).injective (by simpa using hz))
  have ho : Function.Injective (fun j => (taylor a (f j)).natTrailingDegree) := by
    simpa only [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply] using hd
  have hh := (wronskian_order_of_distinct_orders _ hn ho).2
  rw [wronskian_taylor] at hh
  simpa only [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply] using hh

lemma wronskian_basis_rootMultiplicity {K : Type*} [Field K] [CharZero K]
    (d : ℕ) {V : Submodule K K[X]} {h : ℕ}
    (b b' : Basis (Fin h) K V) (a : K)
    (hV : ∀ f ∈ V, f ≠ 0 → f.natDegree < d) :
    (wronskian (fun j => (b' j : K[X]))).rootMultiplicity a =
      (wronskian (fun j => (b j : K[X]))).rootMultiplicity a := by
  rw [wronskian_basis_change b b', rootMultiplicity_mul
    (mul_ne_zero (wronskian_basis_ne_zero d b hV)
      (C_ne_zero.mpr (basis_toMatrix_det_ne_zero b b'))), rootMultiplicity_C, add_zero]

/-- The Wronskian order bound for distinct points of a characteristic-zero
field and order-echelon bases. The triangular sum is exactly binom(h,2). -/

theorem wronskian_order_bound {K : Type*} [Field K] [CharZero K]
    (d : ℕ) {V : Submodule K K[X]} {h w : ℕ}
    (b : Basis (Fin h) K V) (a : Fin w → K) (ha : Function.Injective a)
    (e : Fin w → Basis (Fin h) K V)
    (hV : ∀ f ∈ V, f ≠ 0 → f.natDegree < d)
    (he : ∀ i, Function.Injective (fun j => (e i j : K[X]).rootMultiplicity (a i))) :
    ∑ i, ∑ j, (e i j : K[X]).rootMultiplicity (a i) ≤
      h * (d - 1) + w * (∑ j : Fin h, j.val) := by
  classical
  have localOrder : ∀ i, ∑ j, (e i j : K[X]).rootMultiplicity (a i) =
      (wronskian (fun j => (b j : K[X]))).rootMultiplicity (a i) +
        (∑ j : Fin h, j.val) := by
    intro i
    rw [← wronskian_order_at (a i) _ (fun j hz => (e i).ne_zero j (Subtype.ext hz)) (he i),
      wronskian_basis_rootMultiplicity d b (e i) (a i) hV]
  simp_rw [localOrder]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  apply Nat.add_le_add_right
  let W := wronskian (fun j => (b j : K[X]))
  have hsum : (∑ i, W.rootMultiplicity (a i)) =
      ∑ x ∈ Finset.univ.image a, W.rootMultiplicity x := by
    rw [Finset.sum_image]
    exact fun i _ j _ hij => ha hij
  rw [hsum]
  apply (sum_rootMultiplicity_le_natDegree W _).trans
  apply natDegree_wronskian_le
  intro j
  have hh := hV (b j) (b j).property (fun hz => b.ne_zero j (Subtype.ext hz))
  omega


lemma exists_echelon_basis_at {K : Type*} [Field K]
    (d : ℕ) (V : Submodule K K[X]) {h : ℕ} (b : Basis (Fin h) K V)
    (hV : ∀ f ∈ V, f ≠ 0 → f.natDegree < d) (a : K) :
    ∃ b' : Basis (Fin h) K V,
      Function.Injective (fun j => (b' j : K[X]).rootMultiplicity a) := by
  let e := (taylorEquiv a).toLinearEquiv
  let W := V.map e.toLinearMap
  let eV : V ≃ₗ[K] W := e.submoduleMap V
  have hW : ∀ f ∈ W, f ≠ 0 → f.natDegree < d := by
    rintro g ⟨f, hfV, rfl⟩ hne
    have hf : f ≠ 0 := by intro hz; simp [hz] at hne
    change (taylor a f).natDegree < d
    rw [natDegree_taylor]
    exact hV f hfV hf
  obtain ⟨c, hc⟩ := exists_order_echelon_basis d W (b.map eV) hW
  refine ⟨c.map eV.symm, ?_⟩
  have ht : ∀ j, taylor a ((c.map eV.symm) j : K[X]) = (c j : K[X]) := by
    intro j
    rw [Basis.map_apply]
    change e (e.symm (c j : K[X])) = (c j : K[X])
    exact e.apply_symm_apply _
  intro i j hij
  apply hc
  simpa only [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply, ht] using hij

/-- Distinct leading orders make vanishing conditions triangular; no linear
combination can cancel its first nonzero echelon term. -/
lemma low_coefficients_force_zero {K : Type*} [Field K] {h : ℕ}
    (f : Fin h → K[X]) (hf : ∀ j, f j ≠ 0)
    (hd : Function.Injective (fun j => (f j).natTrailingDegree))
    (c : Fin h → K) (r : ℕ)
    (hz : ∀ m < r, (∑ j, c j • f j).coeff m = 0) :
    ∀ j, (f j).natTrailingDegree < r → c j = 0 := by
  classical
  have hi : ∀ m, ∀ j, (f j).natTrailingDegree = m → m < r → c j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hj hmr
      have hs : (∑ k, c k • f k).coeff m = c j * (f j).coeff m := by
        simp only [finsetSum_coeff, coeff_smul, smul_eq_mul]
        apply Finset.sum_eq_single j
        · intro k _ hkj
          by_cases hk : (f k).natTrailingDegree < m
          · rw [ih _ hk k rfl (hk.trans hmr), zero_mul]
          · rw [coeff_eq_zero_of_lt_natTrailingDegree (show m < (f k).natTrailingDegree by
              have hn : (f k).natTrailingDegree ≠ m := by
                intro hh
                exact hkj (hd (hh.trans hj.symm))
              omega), mul_zero]
        · intro hh
          exact (hh (Finset.mem_univ j)).elim
      have htc : (f j).coeff m ≠ 0 := by
        rw [← hj]
        change (f j).trailingCoeff ≠ 0
        exact mt trailingCoeff_eq_zero.mp (hf j)
      exact (mul_eq_zero.mp ((hs.symm.trans (hz m hmr)))).resolve_right htc
  intro j hj
  exact hi _ j rfl hj


/-- The exact vanishing filtration, expressed by low Taylor coefficients. -/
def vanishingFiltration {K : Type*} [Field K] (V : Submodule K K[X])
    (a : K) (r : ℕ) : Submodule K K[X] where
  carrier := {f | f ∈ V ∧ ∀ m < r, (taylor a f).coeff m = 0}
  zero_mem' := ⟨V.zero_mem, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, hf0⟩ ⟨hg, hg0⟩
    refine ⟨V.add_mem hf hg, ?_⟩
    intro m hm
    simp [hf0 m hm, hg0 m hm]
  smul_mem' := by
    rintro c f ⟨hf, hf0⟩
    refine ⟨V.smul_mem c hf, ?_⟩
    intro m hm
    simp [hf0 m hm]

lemma mem_vanishingFiltration_iff_dvd {K : Type*} [Field K]
    (V : Submodule K K[X]) (a : K) (r : ℕ) (f : K[X]) :
    f ∈ vanishingFiltration V a r ↔ f ∈ V ∧ (X - C a)^r ∣ f := by
  change (f ∈ V ∧ ∀ m < r, (taylor a f).coeff m = 0) ↔ _
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  rfl

lemma vanishingFiltration_eq_span {K : Type*} [Field K]
    {V : Submodule K K[X]} {h : ℕ} (b : Basis (Fin h) K V)
    (a : K) (hb : Function.Injective (fun j => (b j : K[X]).rootMultiplicity a))
    (r : ℕ) :
    vanishingFiltration V a r = Submodule.span K
      (Set.range (fun j : {j : Fin h // r ≤ (b j : K[X]).rootMultiplicity a} =>
        (b j.val : K[X]))) := by
  classical
  apply le_antisymm
  · intro f hf
    let c := b.repr ⟨f, hf.1⟩
    have hs : ∑ j, c j • (b j : K[X]) = f := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg (fun x : V => (x : K[X])) (b.sum_repr ⟨f, hf.1⟩)
    have hne : ∀ j, taylor a (b j : K[X]) ≠ 0 := by
      intro j hz
      exact b.ne_zero j (Subtype.ext ((taylorEquiv a).injective (by simpa using hz)))
    have hinj : Function.Injective (fun j => (taylor a (b j : K[X])).natTrailingDegree) := by
      simpa only [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply] using hb
    have hz : ∀ m < r, (∑ j, c j • taylor a (b j : K[X])).coeff m = 0 := by
      intro m hm
      have ht := congrArg (taylor a) hs
      simp only [map_sum, map_smul] at ht
      rw [ht]
      exact hf.2 m hm
    have hc := low_coefficients_force_zero (fun j => taylor a (b j : K[X]))
      hne hinj c r hz
    apply (Submodule.mem_span_range_iff_exists_fun K).mpr
    refine ⟨fun j => c j.val, ?_⟩
    have hst := Finset.sum_subtype (F := inferInstance) (p := fun j => r ≤ (b j : K[X]).rootMultiplicity a)
      (Finset.univ.filter (fun j => r ≤ (b j : K[X]).rootMultiplicity a))
      (by simp) (fun j => c j • (b j : K[X]))
    rw [← hst]
    rw [Finset.sum_filter]
    calc
      ∑ j, (if r ≤ (b j : K[X]).rootMultiplicity a then c j • (b j : K[X]) else 0) =
          ∑ j, c j • (b j : K[X]) := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs with hj
        · rfl
        · have hj' : (taylor a (b j : K[X])).natTrailingDegree < r := by
            simpa only [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply] using
              (Nat.lt_of_not_ge hj)
          rw [hc j hj', zero_smul]
      _ = f := hs
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨(b j.val).property, ?_⟩
    intro m hm
    apply coeff_eq_zero_of_lt_natTrailingDegree
    apply hm.trans_le
    simpa only [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply] using j.property

/-- Row reduction exactly describes the whole vanishing filtration,
not only the basis vectors. -/
theorem finrank_vanishingFiltration {K : Type*} [Field K]
    {V : Submodule K K[X]} {h : ℕ} (b : Basis (Fin h) K V)
    (a : K) (hb : Function.Injective (fun j => (b j : K[X]).rootMultiplicity a))
    (r : ℕ) :
    finrank K (vanishingFiltration V a r) =
      Fintype.card {j : Fin h // r ≤ (b j : K[X]).rootMultiplicity a} := by
  rw [vanishingFiltration_eq_span b a hb]
  apply finrank_span_eq_card
  exact (b.linearIndependent.map' V.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).comp _ Subtype.val_injective

end
end RationalHitting.Expansion


/-! An integral frame records integral coordinate functionals, making
saturation explicit. -/

end OAI

end
