import CDComplexity.Walsh.Binary
import OAI.LinearAlgebra.FiniteFourier.Batched

/-!
# Binary characters in the finite Fourier convention

An index word r selects the character x ↦ (−1)^(r · x).
Distinct words are separated by a single-coordinate vector. The
admissibility theorem then gives all the characters in the field.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.WalshLower
open MachineProofs.LoopAlgebras
open OAI.LinearAlgebra.FiniteFourier
open Walsh

variable {F : Type*} [Field F] {n : ℕ}

theorem admissible (h2 : (2:F) ≠ 0) (n : ℕ) : Admissible (G n) F := by
  refine ⟨by rw [card_G,Nat.cast_pow,Nat.cast_ofNat];exact pow_ne_zero _ h2,?_⟩
  have hd : AddMonoid.exponent (G n) ∣ 2 := by
    apply AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr
    intro x
    funext i;rw [Pi.smul_apply,two_nsmul,←two_mul,show (2:Bit)=0 by decide,zero_mul];rfl
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h|h
  · rw [h];exact ⟨1,IsPrimitiveRoot.one⟩
  · have hc : ringChar F ≠ 2 := fun h => h2 (by
      simpa [h] using (ringChar.Nat.cast_ringChar : (ringChar F : F) = 0))
    rw [h];exact ⟨-1,IsPrimitiveRoot.neg_one (ringChar F) hc⟩

theorem entry_add (r : Index n) (x y : G n) :
    hadamardEntry (R := F) r (Walsh.encode n (x+y)) =
      hadamardEntry r (Walsh.encode n x) * hadamardEntry r (Walsh.encode n y) := by
  have he : ∀ a b, boolEquiv (a+b) = (boolEquiv a ^^ boolEquiv b) := by decide
  have hx : ∀ a b c : Bool, (a && (b ^^ c)) = ((a && b) ^^ (a && c)) := by decide
  change (∏ i, bitSign F (r i && boolEquiv (x i + y i))) =
    (∏ i, bitSign F (r i && boolEquiv (x i))) * ∏ i, bitSign F (r i && boolEquiv (y i))
  simp only [he,hx,bitSign_xor,Finset.prod_mul_distrib]

theorem entry_zero (r : Index n) : hadamardEntry (R := F) r (Walsh.encode n 0) = 1 := by
  have h : Walsh.encode n 0 = fun _ => false := by funext i;rfl
  simp [h,hadamardEntry]

def character (F : Type*) [Field F] (r : Index n) : Character (G n) F where
  toFun x :=
    let v : F := hadamardEntry r (Walsh.encode n x.toAdd)
    have he : v*v = 1 := by
      unfold v
      rw [←entry_add,show x.toAdd+x.toAdd = 0 by
        funext i;rw [Pi.add_apply,←two_mul,show (2:Bit) = 0 by decide,zero_mul];rfl,entry_zero]
    ⟨v,v,he,he⟩
  map_one' := Units.ext (entry_zero _)
  map_mul' _ _ := Units.ext (entry_add _ _ _)

theorem character_digit (r : Index n) (i : Fin n) :
    (character F r (Multiplicative.ofAdd (Pi.single i 1)) : F) = bitSign F (r i) := by
  change hadamardEntry (R := F) r (Walsh.encode n (Pi.single i 1)) = _
  rw [hadamardEntry,Fintype.prod_eq_single i]
  · change (if r i && boolEquiv ((Pi.single i 1 : G n) i) then -1 else 1) = _
    rw [Pi.single_eq_same,show boolEquiv 1 = true by rfl,Bool.and_true];rfl
  · intro j hj
    change (if r j && boolEquiv ((Pi.single i 1 : G n) j) then -1 else (1:F)) = 1
    simp [hj,show boolEquiv 0 = false by rfl]

def enumerate (h2 : (2:F) ≠ 0) (n : ℕ) : Index n ≃ Character (G n) F :=
  Equiv.ofBijective (character F) ((Fintype.bijective_iff_injective_and_card _).mpr (by
    refine ⟨?_,by rw [card_character _ _ (admissible h2 n),Fintype.card_congr (Walsh.encode n)]⟩
    intro r s h
    funext i
    have he : bitSign F (r i) = bitSign F (s i) := by
      rw [←character_digit,←character_digit,h]
    have hn : (-1:F) ≠ 1 := fun h => h2 (by rw [←one_add_one_eq_two];exact neg_eq_iff_add_eq_zero.mp h)
    cases hr : r i <;> cases hs : s i <;> simp_all [bitSign,Ne.symm hn]))

def block (h2 : (2:F) ≠ 0) (n : ℕ) : FourierBlock F (2^n) where
  G := G n
  admissible := admissible h2 n
  points := (enumWord n).symm.trans (Walsh.encode n).symm
  frequencies := (enumWord n).symm.trans (enumerate h2 n)
  inverse := false

theorem block_entry (h2 : (2:F) ≠ 0) (i j : Fin (2^n)) :
    (block h2 n).matrix i j = hadamardEntry ((enumWord n).symm i) ((enumWord n).symm j) := by
  change hadamardEntry (R := F) ((enumWord n).symm i) (Walsh.encode n ((Walsh.encode n).symm ((enumWord n).symm j))) = _
  rw [Equiv.apply_symm_apply]

end CDComplexity.WalshLower
