import CDComplexity.Address.Free

/-!
# Separating addresses

For each nonempty set of rows there is exactly one label which
enables every row in the set. The change in a squarefree monomial
therefore contains the test for an address on that set with coefficient
one. All other tests left after subtraction use fewer rows. Induction
recovers every coefficient in a putative dependence, at every starting
value of the auxiliary bits.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Address
open Walsh Finset

variable {D K P J : Type} [DecidableEq D] [DecidableEq K]

abbrev Block (D K : Type) := Bits (D × K)
abbrev Register (D K : Type) := Bits (Finset D × (D → K))

def monoAt (S : Finset D) (t : D → K) (u : Block D K) : Bit := ∏ i ∈ S, u (i,t i)

def write (h : Bits D) (x : D → K) : Block D K :=
  fun p => h p.1 * if x p.1 = p.2 then 1 else 0

def test (S : Finset D) (t x : D → K) : Bit :=
  ∏ i ∈ S, if x i = t i then 1 else 0

def changeAt (S : Finset D) (t : D → K) (u r : Block D K) :=
  monoAt S t u + monoAt S t (u+r)

omit [DecidableEq D] [DecidableEq K] in
@[simp] theorem change_zero (S : Finset D) (t : D → K) (u : Block D K) :
    changeAt S t u 0 = 0 := by rw [changeAt,add_zero,bit_twice]

omit [DecidableEq D] [DecidableEq K] in
theorem change_add (S : Finset D) (t : D → K) (u r s : Block D K) :
    changeAt S t u r + changeAt S t (u+r) s = changeAt S t u (r+s) := by
  unfold changeAt
  rw [←add_assoc,add_assoc (monoAt S t u),bit_twice,add_zero,add_assoc]

theorem expand (S : Finset D) (t x : D → K) (u : Block D K) (h : Bits D) :
    changeAt S t u (write h x) =
      ∑ T ∈ S.powerset.erase ∅, test T t x * ((∏ i ∈ T, h i) * monoAt (S \ T) t u) := by
  unfold changeAt
  rw [add_comm u,monoAt,monoAt,show (∏ i ∈ S, (write h x + u) (i,t i)) =
    ∑ T ∈ S.powerset, test T t x * ((∏ i ∈ T, h i) * monoAt (S \ T) t u) by
      simp only [Pi.add_apply,Finset.prod_add,write,Finset.prod_mul_distrib,test,monoAt]
      exact sum_congr rfl fun _ _ => by ring]
  rw [←add_sum_erase _ _ (empty_mem_powerset _)]
  simp only [test,prod_empty,sdiff_empty,monoAt,one_mul,←add_assoc,bit_twice,zero_add]

variable [Fintype J] [Fintype P]

def moment (x : J → D → K) (w : Bits J) (S : Finset D) (t : D → K) :=
  ∑ j, w j * test S t (x j)

omit [Fintype P] in
theorem top (x : J → D → K) (w : Bits J) (S : Finset D) (hs : S.Nonempty)
    (t : D → K) (u : Block D K) (h : Bits D)
    (ih : ∀ T ⊂ S, T.Nonempty → moment x w T t = 0) :
    (∑ j, w j * changeAt S t u (write h (x j))) =
      moment x w S t * (∏ i ∈ S, h i) := by
  simp only [expand,mul_sum,←mul_assoc]
  rw [sum_comm,sum_eq_single_of_mem S (mem_erase.mpr ⟨hs.ne_empty,mem_powerset_self _⟩)]
  · simp only [←sum_mul,Finset.sdiff_self,monoAt,prod_empty,mul_one,moment]
  · intro T ht he
    obtain ⟨hne,hsub⟩ := mem_erase.mp ht
    have hz := ih T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hsub,he⟩)
      (nonempty_iff_ne_empty.mpr hne)
    unfold moment at hz
    simp only [←sum_mul,hz,zero_mul]

def jump (u : Finset D → P → Block D K) (h : Finset D → P → Bits D)
    (x : D → K) : Register D K :=
  fun st => ∑ p, changeAt st.1 st.2 (u st.1 p) (write (h st.1 p) x)

theorem independent [Fintype D] [Nonempty D] (x : J ↪ (D → K))
    (u : Finset D → P → Block D K) (h : Finset D → P → Bits D)
    (hu : ∀ S : Finset D, S.Nonempty → (∑ p, ∏ i ∈ S, h S p i) = 1)
    (w : Bits J) (hw : (∑ j, w j • jump u h (x j)) = 0) : w = 0 := by
  classical
  have hm (t : D → K) (S : Finset D) : S.Nonempty → moment x w S t = 0 := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hs
      have he := congrFun hw (S,t)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,jump,mul_sum,Pi.zero_apply] at he
      rw [sum_comm] at he
      simp only [top x w S hs t _ _ ih,←mul_sum,hu S hs,mul_one] at he
      exact he
  funext k
  have he := hm (x k) univ univ_nonempty
  have he' (j) : test univ (x k) (x j) = if j = k then 1 else 0 := by
    rw [test,prod_boole]
    by_cases hj : j = k
    · simp [hj]
    · rw [ite_eq_right hj,ite_eq_right (fun h => hj (x.injective (funext fun i => h i (mem_univ i))))]
  simpa [moment,he'] using he

end CDComplexity.Address
