import CDComplexity.Mirror

/-!
# The Gray permutation and the indexing of a cut (Section 5)

A preceding bit is carried as a parameter because the Gray code of a
suffix starts with a difference across the cut. At the beginning of a
word the preceding bit is false.
-/

set_option autoImplicit false
namespace CDComplexity
open MachineProofs.LoopAlgebras
variable {n L m : ℕ}

/-- Complement only position i. -/
def toggle (x : Index n) (i : Fin n) : Index n := fun j => if j = i then !(x j) else x j

@[simp] theorem toggle_same (x : Index n) (i : Fin n) : toggle x i i = !(x i) := by simp [toggle]

@[simp] theorem toggle_twice (x : Index n) (i : Fin n) : toggle (toggle x i) i = x := by
  funext j
  by_cases e : j = i <;> simp [toggle, e]

theorem toggle_comm (x : Index n) (i j : Fin n) : toggle (toggle x i) j = toggle (toggle x j) i := by
  funext k
  by_cases h : k = i <;> by_cases h' : k = j <;> simp [toggle, h, h'] <;> simp_all

def toggleEquiv (i : Fin n) : Equiv.Perm (Index n) :=
  ⟨fun x => toggle x i, fun x => toggle x i, fun _ => toggle_twice _ _, fun _ => toggle_twice _ _⟩

@[simp] theorem toggle_cons_zero (b : Bool) (x : Index n) :
    toggle (Fin.cons b x) 0 = Fin.cons (!b) x := by
  funext i
  cases i using Fin.cases <;> simp [toggle]

@[simp] theorem toggle_cons_succ (b : Bool) (x : Index n) (i : Fin n) :
    toggle (Fin.cons b x) i.succ = Fin.cons b (toggle x i) := by
  funext j
  cases j using Fin.cases <;> simp [toggle, Ne.symm (Fin.succ_ne_zero i)]

def suffixFlip (x : Index n) (i : Fin n) : Index n := fun j => if i ≤ j then !(x j) else x j

@[simp] theorem suffixFlip_zero (x : Index (n+1)) : suffixFlip x 0 = flipWord x := by
  funext j
  simp [suffixFlip, flipWord]

@[simp] theorem suffixFlip_succ (b : Bool) (x : Index n) (i : Fin n) :
    suffixFlip (Fin.cons b x) i.succ = Fin.cons b (suffixFlip x i) := by
  funext j
  cases j using Fin.cases <;> simp [suffixFlip]

def encode : {n : ℕ} → Bool → Index n → Index n
  | 0, _, x => x
  | _+1, a, x => Fin.cons (a ^^ x 0) (encode (x 0) (Fin.tail x))

/-- Prefix xor, starting from a. -/
def decode : {n : ℕ} → Bool → Index n → Index n
  | 0, _, x => x
  | _+1, a, x => Fin.cons (a ^^ x 0) (decode (a ^^ x 0) (Fin.tail x))

@[simp] theorem encode_cons (a b : Bool) (x : Index n) :
    encode a (Fin.cons b x) = Fin.cons (a ^^ b) (encode b x) := by simp [encode]

@[simp] theorem decode_cons (a b : Bool) (x : Index n) :
    decode a (Fin.cons b x) = Fin.cons (a ^^ b) (decode (a ^^ b) x) := by simp [decode]

theorem encode_decode (a : Bool) (x : Index n) : encode a (decode a x) = x := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [decode, encode_cons]; simp [ih]

theorem decode_encode (a : Bool) (x : Index n) : decode a (encode a x) = x := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [encode, decode_cons]; simp [ih]

def grayFrom (a : Bool) (n : ℕ) : Equiv.Perm (Index n) :=
  ⟨encode a, decode a, decode_encode a, encode_decode a⟩

def gray (n : ℕ) := grayFrom false n

theorem encode_flip (a : Bool) (x : Index n) :
    encode (!a) (flipWord x) = encode a x := by
  induction n generalizing a with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨b,x,rfl⟩ : ∃ b y, x = Fin.cons b y := ⟨_,_,(Fin.cons_self_tail x).symm⟩
    rw [flip_cons, encode_cons, encode_cons, ih]
    cases a <;> cases b <;> rfl

/-- Complementing the whole suffix changes exactly one Gray digit. -/
theorem encode_suffix (a : Bool) (x : Index n) (i : Fin n) :
    encode a (suffixFlip x i) = toggle (encode a x) i := by
  induction n generalizing a with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨b,x,rfl⟩ : ∃ b y, x = Fin.cons b y := ⟨_,_,(Fin.cons_self_tail x).symm⟩
    cases i using Fin.cases with
    | zero =>
      rw [suffixFlip_zero, flip_cons, encode_cons, encode_flip, encode_cons, toggle_cons_zero]
      cases a <;> cases b <;> rfl
    | succ i => rw [suffixFlip_succ, encode_cons, ih, encode_cons, toggle_cons_succ]

theorem gray_suffix (x : Index n) (i : Fin n) :
    gray n (suffixFlip x i) = toggle (gray n x) i := encode_suffix false x i

/-- Concatenate a prefix of length L and a tail of length m. The order
m + L makes recursion on the length of the prefix definitional. -/
def joinWord : {L : ℕ} → Index L → Index m → Index (m+L)
  | 0, _, y => y
  | _+1, x, y => Fin.cons (x 0) (joinWord (Fin.tail x) y)

@[simp] theorem join_cons (b : Bool) (x : Index L) (y : Index m) :
    joinWord (Fin.cons b x) y = Fin.cons b (joinWord x y) := by simp [joinWord]

theorem join_injective {x x' : Index L} {y y' : Index m} (e : joinWord x y = joinWord x' y') :
    x = x' ∧ y = y' := by
  induction L with
  | zero => exact ⟨Subsingleton.elim _ _, e⟩
  | succ L ih =>
    have a := congrFun e 0
    have b := congrArg Fin.tail e
    simp only [joinWord, Fin.cons_zero, Fin.tail_cons] at a b
    obtain ⟨c,d⟩ := ih b
    refine ⟨?_,d⟩
    exact (Fin.cons_self_tail x).symm.trans ((congrArg₂ (fun u v => Fin.cons u v) a c).trans
      (Fin.cons_self_tail x'))

noncomputable def joinEquiv (L m : ℕ) : Index L × Index m ≃ Index (m+L) :=
  Equiv.ofBijective (fun z => joinWord z.1 z.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Prod.ext (join_injective h).1 (join_injective h).2,
        by simp [Index, pow_add, mul_comm]⟩)

def lastBit : {L : ℕ} → Bool → Index L → Bool
  | 0, a, _ => a
  | _+1, _, x => lastBit (x 0) (Fin.tail x)

/-- Prefix compatibility, with the exact initial condition of the tail. -/
theorem encode_join (a : Bool) (x : Index L) (y : Index m) :
    encode a (joinWord x y) = joinWord (encode a x) (encode (lastBit a x) y) := by
  induction L generalizing a with
  | zero => rfl
  | succ L ih =>
    rw [joinWord, encode_cons, ih]
    simp only [encode, lastBit, join_cons]

/-- Direction in the original word corresponding to a prefix direction. -/
def front (m : ℕ) : {L : ℕ} → Fin L → Fin (m+L)
  | 0, i => Fin.elim0 i
  | L+1, i => Fin.cases 0 (fun j : Fin L => (front m j).succ) i

@[simp] theorem front_zero : front m (0 : Fin (L+1)) = 0 := by simp [front]
@[simp] theorem front_succ (i : Fin L) : front m i.succ = (front m i).succ := by simp [front]

theorem toggle_join (x : Index L) (y : Index m) (i : Fin L) :
    toggle (joinWord x y) (front m i) = joinWord (toggle x i) y := by
  induction L with
  | zero => exact Fin.elim0 i
  | succ L ih =>
    obtain ⟨b,x,rfl⟩ : ∃ b q, x = Fin.cons b q := ⟨_,_,(Fin.cons_self_tail x).symm⟩
    cases i using Fin.cases <;> simp [ih]

def back : (L : ℕ) → Fin m → Fin (m+L)
  | 0, i => i
  | L+1, i => (back L i).succ

theorem sum_directions {A : Type*} [AddCommMonoid A] (L m : ℕ) (f : Fin (m+L) → A) :
    ∑ i, f i = (∑ i : Fin L, f (front m i)) + ∑ j : Fin m, f (back L j) := by
  induction L with
  | zero => simp [back]
  | succ L ih =>
    refine (Fin.sum_univ_succ (n := m+L) f).trans ?_
    rw [ih (fun i => f i.succ),
      Fin.sum_univ_succ (f := fun i => f (front m i)), add_assoc (f (front m (0 : Fin (L+1))))]
    simp only [front_zero, front_succ, back]

@[simp] theorem join_front (x : Index L) (y : Index m) (i : Fin L) :
    joinWord x y (front m i) = x i := by
  induction L with
  | zero => exact Fin.elim0 i
  | succ L ih =>
    cases i using Fin.cases <;> simp [joinWord, ih]
    rfl

@[simp] theorem join_back (x : Index L) (y : Index m) (j : Fin m) :
    joinWord x y (back L j) = y j := by
  induction L with
  | zero => rfl
  | succ L ih => simp [joinWord, back, ih]

theorem suffix_back (x : Index L) (y : Index m) (j : Fin m) :
    suffixFlip (joinWord x y) (back L j) = joinWord x (suffixFlip y j) := by
  induction L with
  | zero => rfl
  | succ L ih => rw [joinWord, back, suffixFlip_succ, ih, joinWord]

end CDComplexity
