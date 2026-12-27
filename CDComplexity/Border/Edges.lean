import CDComplexity.Paths

/-!
# Internal edges in raw coordinates

An edge joins two internal nodes of the same depth. At its first
differing bit the two underlying words become complementary and stay
complementary. By Lemma 5.1 these are the directed edges of the Gray
cube at that depth. The common prefix is itself an internal node.
-/

set_option autoImplicit false
namespace CDComplexity
variable {n : ℕ}

namespace Node

def opp : {n : ℕ} → Node n → Node n
  | _, .root => .root
  | _, .down b p => .down (!b) p.opp

@[simp] theorem opp_opp (p : Node n) : p.opp.opp = p := by
  induction p <;> simp [opp, *]

@[simp] theorem depth_opp (p : Node n) : p.opp.depth = p.depth := by
  induction p <;> simp [opp, depth, *]

def opposite (n : ℕ) : Equiv.Perm (Node n) := ⟨opp, opp, opp_opp, opp_opp⟩

def common : {n : ℕ} → Node n → Node n → ℕ
  | _, .root, _ => 0
  | _, .down _ _, .root => 0
  | _, .down b p, .down c q => if b = c then common p q + 1 else 0

theorem common_self (p : Node n) : common p p = p.depth := by
  induction p <;> simp [common, depth, *]

theorem common_le (p q : Node n) : common p q ≤ q.depth := by
  induction p with
  | root => simp [common]
  | down _ _ ih =>
    cases q <;> simp [common, depth]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _

end Node

namespace Border

inductive Edge : ℕ → Type
  | fork {n : ℕ} (b : Bool) (p : Node n) : Edge (n+1)
  | inside {n : ℕ} (b : Bool) (e : Edge n) : Edge (n+1)
  deriving DecidableEq

namespace Edge

instance : IsEmpty (Edge 0) := ⟨fun e => nomatch e⟩

def split (n : ℕ) : (Bool × Node n) ⊕ (Bool × Edge n) ≃ Edge (n+1) where
  toFun
    | .inl (b,p) => .fork b p
    | .inr (b,e) => .inside b e
  invFun
    | .fork b p => .inl (b,p)
    | .inside b e => .inr (b,e)
  left_inv := by rintro (⟨_,_⟩|⟨_,_⟩) <;> rfl
  right_inv := by rintro (_|_) <;> rfl

instance finiteEdges : (n : ℕ) → Fintype (Edge n)
  | 0 => Fintype.ofIsEmpty
  | n+1 =>
    let _ := finiteEdges n
    Fintype.ofEquiv _ (split n)

theorem sum {A : Type*} [AddCommMonoid A] (f : Edge (n+1) → A) :
    ∑ e, f e = ((∑ p, f (.fork false p)) + ∑ p, f (.fork true p)) +
      ((∑ e, f (.inside false e)) + ∑ e, f (.inside true e)) := by
  rw [← Equiv.sum_comp (split n), Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  simp only [split, Equiv.coe_fn_mk, add_comm]

def src : {n : ℕ} → Edge n → Node n
  | _, .fork b p => .down b p
  | _, .inside b e => .down b e.src

def dst : {n : ℕ} → Edge n → Node n
  | _, .fork b p => .down (!b) p.opp
  | _, .inside b e => .down b e.dst

def tip : {n : ℕ} → Edge n → Node n
  | _, .fork _ _ => .root
  | _, .inside b e => .down b e.tip

def digit : {n : ℕ} → Edge n → Bool
  | _, .fork b _ => b
  | _, .inside _ e => e.digit

def opp : {n : ℕ} → Edge n → Edge n
  | _, .fork b p => .fork (!b) p.opp
  | _, .inside b e => .inside (!b) e.opp

@[simp] theorem opp_opp (e : Edge n) : e.opp.opp = e := by
  induction e <;> simp [opp, *]

def opposite (n : ℕ) : Equiv.Perm (Edge n) := ⟨opp, opp, opp_opp, opp_opp⟩

@[simp] theorem opp_src (e : Edge n) : e.opp.src = e.src.opp := by
  induction e <;> simp [opp, src, Node.opp, *]

@[simp] theorem opp_dst (e : Edge n) : e.opp.dst = e.dst.opp := by
  induction e <;> simp [opp, dst, Node.opp, *]

@[simp] theorem opp_tip (e : Edge n) : e.opp.tip = e.tip.opp := by
  induction e <;> simp [opp, tip, Node.opp, *]

@[simp] theorem common (e : Edge n) : e.src.common e.dst = e.tip.depth := by
  induction e with
  | fork b p => cases b <;> simp [src, dst, Node.common, tip, Node.depth]
  | inside _ _ ih => simp [src, dst, Node.common, tip, Node.depth, ih]

@[simp] theorem depth_dst (e : Edge n) : e.dst.depth = e.src.depth := by
  induction e <;> simp [src, dst, Node.depth, *]

theorem tip_lt (e : Edge n) : e.tip.depth < e.src.depth := by
  induction e <;> simp [src, tip, Node.depth, *]

/-- The strict inequality of orders used to exclude every other
node in Lemma 8.6. -/
theorem order_gap (e : Edge n) (q : Node n) (hq : q ≠ e.tip) :
    2 * e.src.common q + 2 * e.dst.common q < 3 * q.depth + e.tip.depth := by
  induction e with
  | fork b p =>
    cases q with
    | root => exact (hq rfl).elim
    | down c q =>
      have h₁ := Node.common_le p q
      have h₂ := Node.common_le p.opp q
      cases b <;> cases c <;> simp [src, dst, tip, Node.depth, Node.common] <;> omega
  | inside b e ih =>
    cases q with
    | root => simp [src, dst, tip, Node.depth, Node.common]
    | down c q =>
      by_cases h : b = c
      · subst c
        have hne : q ≠ e.tip := fun eq => hq (congrArg (Node.down b) eq)
        have hlt := ih q hne
        simp [src, dst, tip, Node.depth, Node.common]
        omega
      · simp [src, dst, tip, Node.depth, Node.common, h]

end Edge
end Border
end CDComplexity
