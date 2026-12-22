module

public import specs.LoopAlgebras.CharacteristicTwo
public import proofs.LoopAlgebras.CentralProduct
public import proofs.LoopAlgebras.Convolution
public import proofs.LoopAlgebras.SignedLoop
public import proofs.LoopAlgebras.SignedBasis
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.IntervalCases

/-! Proofs of the characteristic-two statements specified in
`specs/LoopAlgebras/CharacteristicTwo.lean`. -/

set_option autoImplicit false

public section

open Classical

namespace MachineProofs.LoopAlgebras.Proofs

universe u
variable {K : Type u} [CommRing K]

theorem signed_product_bilinear : Statements.SignedProductBilinear (K := K) := by
  intro l σ x y z r
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k <;>
    simp only [loopProductWith, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
      Finset.mul_sum] <;>
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_)) <;>
    split_ifs <;> ring

theorem signed_product_unit : Statements.SignedProductUnit (K := K) := by
  intro l σ hσ x
  have hxor0 : ∀ p : Index l, xorIndex (indexZero l) p = p := fun p => (xor_index_zero l p).1
  have hxor0' : ∀ p : Index l, xorIndex p (indexZero l) = p := fun p => (xor_index_zero l p).2
  constructor <;> funext k
  · simp only [loopProductWith, loopUnit, loopBasis, signedOne, signedSign]
    rw [Finset.sum_eq_single (false, indexZero l)]
    · rw [Finset.sum_eq_single k]
      · simp [signedMultiplyWith, hσ, hxor0]
      · intro b _ hb
        simp only [Pi.single_eq_same, signedMultiplyWith, (hσ _).1, hxor0, Bool.false_xor,
          Bool.xor_false, one_mul]
        rw [if_neg]
        intro h
        exact hb (Prod.ext (by simpa using congrArg Prod.fst h) (by simpa using congrArg Prod.snd h))
      · simp
    · intro a _ ha
      simp [Pi.single_eq_of_ne ha]
    · simp
  · simp only [loopProductWith, loopUnit, loopBasis, signedOne, signedSign]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single (false, indexZero l)]
      · simp [signedMultiplyWith, hσ, hxor0']
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    · intro a _ ha
      rw [Finset.sum_eq_single (false, indexZero l)]
      · simp only [Pi.single_eq_same, mul_one, signedMultiplyWith, (hσ _).2, hxor0',
          Bool.xor_false]
        rw [if_neg]
        intro h
        exact ha (Prod.ext (by simpa using congrArg Prod.fst h) (by simpa using congrArg Prod.snd h))
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    · simp

theorem sign_lift_products : Statements.SignLiftProducts (K := K) := by
  intro l σ c y
  constructor <;> funext k
  · simp only [loopProductWith, signLift, xorProduct, quotientCoordinates, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    refine Finset.sum_congr rfl (fun q _ => ?_)
    obtain ⟨s, k⟩ := k
    cases s <;> cases hσ : σ p q <;> by_cases hi : xorIndex p q = k <;>
      simp [signedMultiplyWith, hσ, hi] <;> ring
  · simp only [loopProductWith, signLift, xorProduct, quotientCoordinates, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    refine Finset.sum_congr rfl (fun q _ => ?_)
    obtain ⟨s, k⟩ := k
    cases s <;> cases hσ : σ p q <;> by_cases hi : xorIndex p q = k <;>
      simp [signedMultiplyWith, hσ, hi] <;> ring

theorem xor_product_comm_assoc : Statements.XorProductCommAssoc (K := K) := by
  intro l a b c
  have hxor : ∀ p q r : Index l, xorIndex (xorIndex p q) (xorIndex p r) = xorIndex q r := by
    intro p q r; funext i; simp only [xorIndex]; cases p i <;> cases q i <;> cases r i <;> rfl
  have hcomm : ∀ p q : Index l, xorIndex p q = xorIndex q p := by
    intro p q; funext i; simp only [xorIndex]; cases p i <;> cases q i <;> rfl
  have hinv : ∀ p q : Index l, xorIndex p (xorIndex p q) = q := by
    intro p q; funext i; simp only [xorIndex]; cases p i <;> cases q i <;> rfl
  have hzero : ∀ p : Index l, xorIndex (indexZero l) p = p := by
    intro p; funext i; simp [xorIndex, indexZero]
  refine ⟨?_, ?_, ?_⟩
  · funext k
    simp only [xorProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun p _ => ?_))
    rw [hcomm q p, mul_comm]
  · funext k
    simp only [xor_product_single (R := K) l]
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    refine Fintype.sum_equiv ⟨fun q => xorIndex p q, fun r => xorIndex p r, fun q => hinv p q,
      fun r => hinv p r⟩ _ _ (fun q => ?_)
    simp only [Equiv.coe_fn_mk, hxor]
    ring
  · funext k
    simp only [xor_product_single (R := K) l]
    rw [Finset.sum_eq_single (indexZero l)]
    · simp [indexUnit, hzero]
    · intro p _ hp; simp [indexUnit, hp]
    · simp

theorem xor_product_frobenius (K : Type u) [Field K] : Statements.XorProductFrobenius K := by
  intro hchar l c
  haveI : CharP K 2 := ringChar.of_eq hchar
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  funext k
  rw [xor_product_single]
  by_cases hk : k = indexZero l
  · subst hk
    simp only [indexUnit, Pi.smul_apply, if_true, smul_eq_mul, mul_one]
    rw [sum_pow_char]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [(xor_index_zero l p).2, sq]
  · simp only [indexUnit, Pi.smul_apply, if_neg hk, smul_eq_mul, mul_zero]
    refine Finset.sum_involution (fun p _ => xorIndex p k) ?_ ?_ (fun p _ => Finset.mem_univ _) ?_
    · intro p _
      rw [(xor_index_cancel l p k).2]
      linear_combination (c p * c (xorIndex p k)) * h2
    · intro p _ _ hp
      apply hk
      have := congrArg (fun q => xorIndex p q) hp
      simp only [(xor_index_cancel l p k).1, xor_index_self] at this
      exact this
    · intro p _
      exact (xor_index_cancel l p k).2

theorem char_two_signed_no_splitting (K : Type u) [Field K] :
    Statements.CharTwoSignedNoSplitting K := by
  intro hchar l σ hσ
  haveI : CharP K 2 := ringChar.of_eq hchar
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hneg : (-1 : K) = 1 := by linear_combination (-1 : K) * h2
  have bil := signed_product_bilinear (K := K) l σ
  have addl : ∀ x y w : LoopCoordinates K l,
      loopProductWith σ (x + y) w = loopProductWith σ x w + loopProductWith σ y w :=
    fun x y w => (bil x y w 0).1
  have addr : ∀ x y w : LoopCoordinates K l,
      loopProductWith σ x (y + w) = loopProductWith σ x y + loopProductWith σ x w :=
    fun x y w => (bil x y w 0).2.1
  have sml : ∀ (r : K) (x y : LoopCoordinates K l),
      loopProductWith σ (r • x) y = r • loopProductWith σ x y := fun r x y => (bil x y x r).2.2.1
  have smr : ∀ (r : K) (x y : LoopCoordinates K l),
      loopProductWith σ x (r • y) = r • loopProductWith σ x y := fun r x y => (bil x y x r).2.2.2
  have hunit := signed_product_unit (K := K) l σ hσ
  have hlift := sign_lift_products (K := K) l σ
  have hxor := xor_product_comm_assoc (K := K) l
  have hquot := fun x y => (twisted_decomposition_multiplicative (R := K) l σ x y).1
  have hfrob := xor_product_frobenius K hchar l
  -- `κ(ζ w) = 2w = 0`
  have hqlift : ∀ c : Index l → K, quotientCoordinates (signLift c) = 0 := by
    intro c; funext p
    simp only [quotientCoordinates, signLift, Pi.zero_apply]
    linear_combination (c p) * h2
  -- `ζw` is central
  have hliftcentral : ∀ c : Index l → K, IsAlgebraCentral (loopProductWith σ) (signLift c) := by
    intro c a b
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(hlift c a).1, (hlift c a).2, (hxor c _ 0).1]
    · rw [(hlift c a).1, (hlift _ b).1, (hlift c _).1, hquot, (hxor _ _ _).2.1]
    · rw [(hlift c a).2, (hlift _ b).1, (hlift c b).1, (hlift _ a).2, (hxor _ _ _).2.1]
    · rw [(hlift c _).2, hquot, (hlift c b).2, (hlift _ a).2, (hxor _ _ _).2.1]
  -- the unit and its multiples are central
  have hunitcentral : ∀ r : K, IsAlgebraCentral (loopProductWith σ) (r • (loopUnit l : LoopCoordinates K l)) := by
    intro r a b
    have h1 : ∀ x, loopProductWith σ (r • (loopUnit l : LoopCoordinates K l)) x = r • x := fun x => by
      rw [(bil (loopUnit l : LoopCoordinates K l) x x r).2.2.1, (hunit x).1]
    have h2 : ∀ x, loopProductWith σ x (r • (loopUnit l : LoopCoordinates K l)) = r • x := fun x => by
      rw [(bil x (loopUnit l : LoopCoordinates K l) x r).2.2.2, (hunit x).2]
    have h3 : ∀ x y, loopProductWith σ (r • x) y = r • loopProductWith σ x y := fun x y => (bil x y x r).2.2.1
    have h4 : ∀ x y, loopProductWith σ x (r • y) = r • loopProductWith σ x y := fun x y => (bil x y x r).2.2.2
    exact ⟨by rw [h1, h2], by rw [h1, h3, h1], by rw [h2, h3, h1, h4], by rw [h2, h2, h4]⟩
  have hcentraladd : ∀ c d : LoopCoordinates K l, IsAlgebraCentral (loopProductWith σ) c → IsAlgebraCentral (loopProductWith σ) d →
      IsAlgebraCentral (loopProductWith σ) (c + d) := by
    intro c d hc hd a b
    obtain ⟨h1, h2', h3, h4⟩ := hc a b
    obtain ⟨k1, k2, k3, k4⟩ := hd a b
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [addl, addr, h1, k1]
    · simp only [addl, h2', k2]
    · simp only [addl, addr, h3, k3]
    · simp only [addr, h4, k4]
  -- the square of `x`
  have hsquare : ∀ x : LoopCoordinates K l,
      (loopProductWith σ) x x = (augmentation x ^ 2) • (loopUnit l : LoopCoordinates K l) +
        signLift (fun p => ((loopProductWith σ) x x - (augmentation x ^ 2) • (loopUnit l : LoopCoordinates K l)) (false, p)) := by
    intro x
    have hq : quotientCoordinates ((loopProductWith σ) x x - (augmentation x ^ 2) • (loopUnit l : LoopCoordinates K l)) = 0 := by
      have hsum : ∑ p : Index l, quotientCoordinates x p = augmentation x := by
        simp [quotientCoordinates, augmentation, Fintype.sum_prod_type, Fintype.sum_bool,
          Finset.sum_add_distrib, add_comm]
      have hu : quotientCoordinates (loopUnit (R := K) l) = indexUnit l := by
        funext p
        by_cases hp : p = indexZero l
        · subst hp; simp [quotientCoordinates, loopUnit, loopBasis, signedOne, signedSign, indexUnit]
        · simp [quotientCoordinates, loopUnit, loopBasis, signedOne, signedSign, indexUnit, hp,
            Pi.single_apply]
      funext p
      have := congrFun (hquot x x) p
      simp only [quotientCoordinates, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [hfrob, hsum] at this
      have hu' := congrFun hu p
      simp only [quotientCoordinates] at hu'
      rw [Pi.zero_apply]
      simp only [Pi.smul_apply, smul_eq_mul] at this
      linear_combination this - (augmentation x ^ 2) * hu'
    funext a
    obtain ⟨s, p⟩ := a
    have hp := congrFun hq p
    simp only [quotientCoordinates, Pi.zero_apply] at hp
    cases s
    · simp [signLift]
    · simp only [Pi.add_apply, signLift]
      have : ((loopProductWith σ) x x - augmentation x ^ 2 • (loopUnit l : LoopCoordinates K l)) (true, p) =
          ((loopProductWith σ) x x - augmentation x ^ 2 • (loopUnit l : LoopCoordinates K l)) (false, p) := by
        linear_combination hp - ((loopProductWith σ) x x - augmentation x ^ 2 • (loopUnit l : LoopCoordinates K l)) (false, p) * h2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination this
  -- the main assertions for one element
  have hmain : ∀ x : LoopCoordinates K l,
      IsAlgebraCentral (loopProductWith σ) ((loopProductWith σ) x x) ∧
      (∀ a b : Bracketing, a.leaves = b.leaves → a.eval (loopProductWith σ) x = b.eval (loopProductWith σ) x) ∧
      (loopProductWith σ) ((loopProductWith σ) x x) ((loopProductWith σ) x x) = augmentation x ^ 4 • loopUnit l := by
    intro x
    set A : K := augmentation x ^ 2 with hA
    set w : Index l → K := fun p => ((loopProductWith σ) x x - A • (loopUnit l : LoopCoordinates K l)) (false, p) with hw
    set c := (loopProductWith σ) x x with hc
    have hcdec : c = A • (loopUnit l : LoopCoordinates K l) + signLift w := hsquare x
    have hccentral : IsAlgebraCentral (loopProductWith σ) c := by
      rw [hcdec]; exact hcentraladd _ _ (hunitcentral A) (hliftcentral w)
    -- `c² = A²·1`
    have hcc : (loopProductWith σ) c c = A ^ 2 • loopUnit l := by
      rw [hcdec, addl, addr, addr]
      rw [sml, sml, smr, smr]
      rw [(hunit _).1, (hunit _).1, (hunit _).2, (hlift w _).1, hqlift]
      have hz : xorProduct l w (0 : Index l → K) = 0 := by
        funext k; simp [xorProduct]
      rw [hz]
      have hs0 : signLift (0 : Index l → K) = 0 := by funext a; simp [signLift]
      rw [hs0, add_zero, smul_smul, ← sq]
      have h2w : signLift w + signLift w = 0 := by
        funext a; simp only [signLift, Pi.add_apply, Pi.zero_apply]
        linear_combination (w a.2) * h2
      calc A ^ 2 • (loopUnit l : LoopCoordinates K l) + A • signLift w + A • signLift w
          = A ^ 2 • (loopUnit l : LoopCoordinates K l) + A • (signLift w + signLift w) := by rw [smul_add]; abel
        _ = A ^ 2 • loopUnit l := by rw [h2w, smul_zero, add_zero]
    -- the four basic products
    have hcx : (loopProductWith σ) c x = (loopProductWith σ) x c := (hccentral x x).1
    -- values of bracketings: `V j = A^(2(j/4)) • B (j % 4)`
    let B : ℕ → LoopCoordinates K l := fun r =>
      if r = 0 then (loopUnit l : LoopCoordinates K l) else if r = 1 then x else if r = 2 then c else (loopProductWith σ) c x
    let V : ℕ → LoopCoordinates K l := fun j => (A ^ (2 * (j / 4))) • B (j % 4)
    have hBB : ∀ a b : ℕ, a < 4 → b < 4 →
        (loopProductWith σ) (B a) (B b) = (A ^ (2 * ((a + b) / 4))) • B ((a + b) % 4) := by
      intro a b ha hb
      have e1 : (loopProductWith σ) x ((loopProductWith σ) c x) = A ^ 2 • (loopUnit l : LoopCoordinates K l) := by
        calc (loopProductWith σ) x ((loopProductWith σ) c x)
            = (loopProductWith σ) ((loopProductWith σ) x c) x := (hccentral x x).2.2.1.symm
          _ = (loopProductWith σ) ((loopProductWith σ) c x) x := by rw [hcx]
          _ = (loopProductWith σ) c ((loopProductWith σ) x x) := (hccentral x x).2.1
          _ = A ^ 2 • (loopUnit l : LoopCoordinates K l) := hcc
      have e2 : (loopProductWith σ) c ((loopProductWith σ) c x) = A ^ 2 • x := by
        rw [← (hccentral c x).2.1, hcc, sml, (hunit _).1]
      have e3 : (loopProductWith σ) ((loopProductWith σ) c x) x = A ^ 2 • loopUnit l := by
        rw [(hccentral x x).2.1, ← hc, hcc]
      have e4 : (loopProductWith σ) ((loopProductWith σ) c x) c = A ^ 2 • x :=
        (hccentral ((loopProductWith σ) c x) x).1.symm.trans e2
      have e5 : (loopProductWith σ) ((loopProductWith σ) c x) ((loopProductWith σ) c x) = A ^ 2 • c := by
        rw [(hccentral x ((loopProductWith σ) c x)).2.1, e1, smr, (hunit _).2]
      have e0 : (loopProductWith σ) x c = (loopProductWith σ) c x := hcx.symm
      have e6 : (loopProductWith σ) x x = c := hc.symm
      interval_cases a <;> interval_cases b <;>
        simp [B, (hunit _).1, (hunit _).2, hcc, e0, e1, e2, e3, e4, e5, e6]
    have hVV : ∀ i j : ℕ, (loopProductWith σ) (V i) (V j) = V (i + j) := by
      intro i j
      simp only [V]
      rw [sml, smr, hBB _ _ (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)), smul_smul, smul_smul, ← pow_add, ← pow_add]
      have hq : 2 * (j / 4) + (2 * (i / 4) + 2 * ((i % 4 + j % 4) / 4)) = 2 * ((i + j) / 4) := by
        omega
      have hr : (i % 4 + j % 4) % 4 = (i + j) % 4 := by omega
      congr 1 <;> congr 1 <;> omega
    have heval : ∀ a : Bracketing, a.eval (loopProductWith σ) x = V a.leaves := by
      intro a
      induction a with
      | leaf => simp [Bracketing.eval, Bracketing.leaves, V, B]
      | node a b iha ihb => simp only [Bracketing.eval, Bracketing.leaves, iha, ihb, hVV]
    refine ⟨hccentral, fun a b hab => by rw [heval, heval, hab], ?_⟩
    rw [hcc, hA, ← pow_mul]
  have hunit0 : loopUnit (R := K) l (false, indexZero l) = 1 := by
    simp [loopUnit, loopBasis, signedOne, signedSign]
  have hidem : ∀ e : LoopCoordinates K l, (loopProductWith σ) e e = e → e = 0 ∨ e = loopUnit l := by
    intro e he
    obtain ⟨_, _, h4⟩ := hmain e
    rw [he, he] at h4
    set s := augmentation e ^ 4 with hs
    have hval : e = s • loopUnit l := h4
    have hss : s * s = s := by
      have h' := congrFun he (false, indexZero l)
      rw [hval, sml, smr, (hunit _).1, smul_smul] at h'
      simpa [hunit0] using h'
    have hcases : s = 0 ∨ s = 1 := by
      have : s * (s - 1) = 0 := by linear_combination hss
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (by linear_combination h)
    rcases hcases with h | h
    · left; rw [hval, h, zero_smul]
    · right; rw [hval, h, one_smul]
  refine ⟨hmain, hidem, ?_⟩
  rintro ⟨I, J, hI, hJ, hIJ, hIid, hJid⟩
  have htop : loopUnit (R := K) l ∈ I ⊔ J := by rw [hIJ.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp htop
  have hcross : (loopProductWith σ) e f = 0 := by
    have h1 : (loopProductWith σ) e f ∈ I := (hIid e f he).1
    have h2' : (loopProductWith σ) e f ∈ J := (hJid f e hf).2
    have : (loopProductWith σ) e f ∈ I ⊓ J := ⟨h1, h2'⟩
    rwa [hIJ.inf_eq_bot, Submodule.mem_bot] at this
  have heidem : (loopProductWith σ) e e = e := by
    have h := (hunit e).2
    rw [← hef, addr, hcross, add_zero] at h
    exact h
  have hall : ∀ (S : Submodule K (LoopCoordinates K l)), IsTwoSidedIdeal (loopProductWith σ) S →
      (loopUnit l : LoopCoordinates K l) ∈ S → S = ⊤ := by
    intro S hS hu
    rw [eq_top_iff]
    intro a _
    have := (hS ((loopUnit l : LoopCoordinates K l)) a hu).1
    rwa [(hunit a).1] at this
  rcases hidem e heidem with h0 | h1
  · subst h0
    rw [zero_add] at hef
    have hJtop := hall J hJid (hef ▸ hf)
    apply hI
    have := hIJ.inf_eq_bot
    rwa [hJtop, inf_top_eq] at this
  · subst h1
    have hItop := hall I hIid he
    apply hJ
    have := hIJ.inf_eq_bot
    rwa [hItop, top_inf_eq] at this

theorem char_two_no_splitting (K : Type u) [Field K] : Statements.CharTwoNoSplitting K := by
  intro hchar
  have hgen := char_two_signed_no_splitting K hchar
  refine ⟨fun n _ => hgen n (twist n) (fun p => ⟨(twist_index_zero n p).1, (twist_index_zero n p).2⟩),
    fun n m _ _ => hgen (n + m) (centralTwist n m) (fun p => ⟨?_, ?_⟩)⟩
  · have h0 : (centralIndex n m).symm (indexZero (n + m)) = (indexZero n, indexZero m) := by
      rw [Equiv.symm_apply_eq]
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp [centralIndex, Fin.appendEquiv, indexZero, Fin.append_left, Fin.append_right]
    simp [centralTwist, h0, (twist_index_zero n _).1, (twist_index_zero m _).1]
  · have h0 : (centralIndex n m).symm (indexZero (n + m)) = (indexZero n, indexZero m) := by
      rw [Equiv.symm_apply_eq]
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp [centralIndex, Fin.appendEquiv, indexZero, Fin.append_left, Fin.append_right]
    simp [centralTwist, h0, (twist_index_zero n _).2, (twist_index_zero m _).2]

end MachineProofs.LoopAlgebras.Proofs
