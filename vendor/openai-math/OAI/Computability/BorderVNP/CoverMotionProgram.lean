-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedInitialLayout
import OAI.Computability.RationalHitting.DenseDeterminant

-- OAI/Computability/BorderVNP/CoverDeckBitArithmetic.lean
section

/-!
# Bit cost of modular tile-address multiplication

The word-operation count of Lemma 5.1 is output-linear up to a polynomial in
the cover depth. Each modular quaternion multiplication can be carried out by
one fixed binary stack program in polynomially many bit steps. Its inputs
are the positive modulus and the eight residue coordinates in binary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open RationalHitting RationalHitting.StackLanguage Function

private def remainderRoutine : Program (Fin 10) :=
  .seq divide (.seq (clear 7) (clear 5))

private theorem eval_remainder (a m : ℕ) (hm : 0 < m) :
    ∃ t ≤ 400*(a.bits.length+m.bits.length+1)^2,
      Eval remainderRoutine (both (0 : Fin 10) 5 a.bits m.bits) (single 0 (a%m).bits) t := by
  let s := both (0 : Fin 10) 5 a.bits m.bits
  obtain ⟨t,ht,he⟩ := eval_divide s (by simp [s,divScratch,both,single])
    (by simp [s,both,single]) (by simp [s,both,single]) (by simpa [s] using hm)
  simp only [s,both_first (by decide : (0 : Fin 10) ≠ 5),both_second,wordValue_bits] at ht he
  let u := update (update s 0 (a%m).bits) 7 (a/m).bits
  let v := update u 7 []
  have hc := Eval.seq he (Eval.seq (eval_clear 7 u) (eval_clear 5 v))
  have hend : update v 5 [] = single 0 (a%m).bits := by
    funext k
    by_cases h0 : k = 0 <;> by_cases h5 : k = 5 <;> by_cases h7 : k = 7 <;>
      simp_all [v,u,s,both,single]
  rw [hend] at hc
  refine ⟨_,?_,hc⟩
  simp [v,u,s]
  have hq := nat_bits_mono (Nat.div_le_self a m)
  have hprod : (a.bits.length+1)*(m.bits.length+1) ≤
      (a.bits.length+m.bits.length+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [ht,hprod,hq,Nat.zero_le a.bits.length,Nat.zero_le m.bits.length,
    Nat.zero_le (a.bits.length^2),Nat.zero_le (m.bits.length^2)]

/-- Binary long division on the existing stack machine computes the canonical
remainder with a quadratic bit-step bound. -/
theorem modularRemainder_poly : Poly (fun p : ℕ × {n : ℕ // 0 < n} => p.1 % p.2.val) := by
  refine ⟨Procedure.fromBinary remainderRoutine 0 5 0 (by decide)
    (400*TimeBound.variable^2) ?_ ?_⟩
  · intro a b
    change ∃ t ≤ 400*(a.bits.length+b.val.bits.length+1)^2,
      Eval remainderRoutine (both 0 5 a.bits b.val.bits) (single 0 (a%b.val).bits) t
    exact eval_remainder a b.val b.2
  · intro a b
    have h := nat_bits_mono (Nat.mod_le a b.val)
    change (a%b.val).bits.length ≤ 400*(a.bits.length+b.val.bits.length+1)^2
    have hh : a.bits.length+b.val.bits.length+1 ≤ (a.bits.length+b.val.bits.length+1)^2 :=
      Nat.le_self_pow (by decide) _
    omega

attribute [local fun_prop] modularRemainder_poly

/-- Four natural coordinates in the binary residue representation. -/
abbrev BinaryCoords := ℕ × ℕ × ℕ × ℕ

/-- Inputs to one uniform modular quaternion product. -/
abbrev ProductInput := {n : ℕ // 0 < n} × BinaryCoords × BinaryCoords

private def negDigit (m b : ℕ) := ((m : ℤ) - (b : ℤ)).natAbs

@[local fun_prop] private theorem negDigit_poly : Poly (fun t : ℕ × ℕ => negDigit t.1 t.2) :=
  Poly.natDifferenceAbs

/-- Multiply modular quaternion coordinates by natural additions and
multiplications, using the additive inverse of a reduced second-operand
coordinate for each negative term. -/
def binaryProduct (p : ProductInput) : BinaryCoords :=
  let m := p.1
  let x := p.2.1
  let y := p.2.2
  let nz := negDigit m.val
  ((x.1*y.1 + 2*x.2.1*y.2.1 + 3*x.2.2.1*y.2.2.1 + 6*x.2.2.2*nz y.2.2.2) % m.val,
   (x.1*y.2.1 + x.2.1*y.1 + 3*x.2.2.1*nz y.2.2.2 + 3*x.2.2.2*y.2.2.1) % m.val,
   (x.1*y.2.2.1 + 2*x.2.1*y.2.2.2 + x.2.2.1*y.1 + 2*x.2.2.2*nz y.2.1) % m.val,
   (x.1*y.2.2.2 + x.2.1*y.2.2.1 + x.2.2.1*nz y.2.1 + x.2.2.2*y.1) % m.val)

/-- A single bit-stack program computes the modular product, with a
polynomial bound uniform in the modulus and its binary operands. -/
theorem binaryProduct_poly : Poly binaryProduct := by
  have rem {f : ProductInput → ℕ} (hf : Poly f) :
      Poly (fun p => f p % p.1.val) := modularRemainder_poly.comp (hf.pair Poly.fst)
  unfold binaryProduct
  exact Poly.pair (rem (by fun_prop))
    (Poly.pair (rem (by fun_prop)) (Poly.pair (rem (by fun_prop))
      (rem (by fun_prop))))

/-- Extract the four natural representatives of a modular address. -/
def binaryCoords (l : ℕ) (x : Address l) : BinaryCoords :=
  (x.re.val,x.imI.val,x.imJ.val,x.imK.val)

/-- The stack program's output is exactly the canonical four-residue encoding
of the quaternion product used by the enumerator. -/
theorem binaryProduct_correct (l : ℕ) (x y : Address l) :
    binaryProduct (⟨7^l, by positivity⟩,binaryCoords l x,binaryCoords l y) =
      binaryCoords l (x*y) := by
  let n := 7^l
  have hn : 0 < n := by dsimp [n]; positivity
  let : NeZero n := ⟨hn.ne'⟩
  have minus (v : ZMod (7^l)) : (negDigit (7^l) v.val : ZMod (7^l)) = -v := by
    have hv := ZMod.val_lt v
    have hi : 0 ≤ (n : ℤ) - (v.val : ℤ) := by omega
    have hcast : (((n : ℤ) - (v.val : ℤ)).natAbs : ℤ) = (n : ℤ) - (v.val : ℤ) := by
      rw [Int.natCast_natAbs,abs_of_nonneg hi]
    have hh := congrArg (fun z : ℤ => (z : ZMod n)) hcast
    change (((n : ℤ) - (v.val : ℤ)).natAbs : ZMod n) = -v
    simpa only [Int.cast_natCast,Int.cast_sub,ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val] using hh
  have hc (a : ℕ) (z : ZMod n) (h : (a : ZMod n) = z) : a % n = z.val := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨u,v,w,z⟩
  apply Prod.ext
  · apply hc
    simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
    ring
  · apply Prod.ext
    · apply hc
      simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
      ring
    · apply Prod.ext
      all_goals
        apply hc
        simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
          ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
        ring

/-- The canonical binary product input has length linear in the cover depth. -/
theorem binaryProduct_input_length (l : ℕ) (x y : Address l) :
    (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y) : ProductInput)).length
      + 1 ≤ 80*(l+1) := by
  have bits (z : ZMod (7^l)) : z.val.bits.length ≤ 3*l := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound l z
  have bm : (7^l).bits.length ≤ 3*l+1 := by
    rw [Nat.size_eq_bits_len,Nat.size_le,pow_succ]
    have hh := Nat.pow_le_pow_left (show 7 ≤ 2^3 by decide) l
    rw [← pow_mul] at hh
    have hp : 0 < 2^(3*l) := by positivity
    omega
  simp only [binaryCoords,prod_code_length,nat_code_length]
  change 2 * (7^l).bits.length + 1 + _ + 1 ≤ _
  have b1 := bits x.re
  have b2 := bits x.imI
  have b3 := bits x.imJ
  have b4 := bits x.imK
  have b5 := bits y.re
  have b6 := bits y.imI
  have b7 := bits y.imJ
  have b8 := bits y.imK
  omega

/-- One fixed finite stack program realizes every modular multiplication in
the listing algorithm, with a polynomial bit-step bound in the cover depth.
The output is the exact coordinate encoding of the product. -/
theorem binaryProduct_bit_steps :
    ∃ p : Procedure code code binaryProduct,
      ∀ (l : ℕ) (x y : Address l), ∃ t ≤ p.bound.eval (80*(l+1)),
        Eval p.program
          (single p.input (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
            : ProductInput)))
          (single p.output (code (binaryCoords l (x*y)))) t := by
  obtain ⟨p⟩ := binaryProduct_poly
  refine ⟨p,?_⟩
  intro l x y
  obtain ⟨t,ht,he⟩ := p.correct (⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
  rw [binaryProduct_correct] at he
  exact ⟨t, ht.trans (p.bound.monotone (binaryProduct_input_length l x y)), he⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverMotionNumerator.lean
section

/-!
# Exact integral numerator of a deck correction

For the finite-table formula on p. 16, clearing the denominator in both the
motion and its inverse leaves a factor of `7^(2*a)`. Dividing the canonical
residue of that numerator by this factor recovers the canonical output
residue, even if an underlying integral coefficient is negative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- The quaternion inverse representative stored for a fixed low tile. -/
noncomputable def inverseRepresentative (a : ℕ) (t : Deck (1+2*a)) : Order :=
  ((baseFrame.symm ((deckTileEquiv (1+2*a) t).out)).val⁻¹ : Orderˣ).val

/-- The integral representative of the matrix correction in the base group. -/
noncomputable def correctedUnit {g : SL} {a : ℕ} (hg : Clears g a) (x : gamma 1) : gamma 1 :=
  baseFrame.symm (correction hg (baseFrame x))

/-- The numerator formula before reduction to a finite address. Both cleared
quaternions belong to a fixed motion table. -/
theorem cleared_numerator {g : SL} {a : ℕ} (hg : Clears g a) (u v : Order)
    (hu : (7:ℝ)^a • (g : Mat) = split u) (hv : (7:ℝ)^a • ((g⁻¹ : SL) : Mat) = split v)
    (x : gamma 1) :
    u * x.val.val * inverseRepresentative a (x : Deck (1+2*a)) * v =
      (7:ℤ)^(2*a) • (correctedUnit hg x).val.val := by
  let y : gamma 1 := baseFrame.symm (lowRepresentative a (baseFrame x))
  let z := correctedUnit hg x
  have he : baseFrame y = lowRepresentative a (baseFrame x) := baseFrame.apply_symm_apply _
  have hy : split ((y.val⁻¹ : Orderˣ).val) = (((lowRepresentative a (baseFrame x))⁻¹ : lattice 1) : Mat) := by
    change ((baseFrame y⁻¹ : lattice 1) : Mat) = _
    rw [map_inv,he]
  have hz : split z.val.val = ((correction hg (baseFrame x) : lattice 1) : Mat) := by
    change ((baseFrame z : lattice 1) : Mat) = _
    rw [show baseFrame z = correction hg (baseFrame x) from baseFrame.apply_symm_apply _]
  apply split_injective
  change split (u*x.val.val*(y.val⁻¹ : Orderˣ).val*v) = split ((7:ℤ)^(2*a) • z.val.val)
  rw [map_mul,map_mul,map_mul,← hu,← hv,hy,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,hz]
  change (((7:ℝ)^a • (g:Mat)) * split x.val.val * _ * ((7:ℝ)^a • ((g⁻¹:SL):Mat))) =
    (((7:ℤ)^(2*a) : ℤ) : ℝ) • ((g:Mat)*(split x.val.val * _)*((g⁻¹:SL):Mat))
  push_cast
  rw [two_mul,pow_add,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  simp only [mul_assoc]

/-- Recover a signed integral coefficient at the smaller modulus by division
of the nonnegative canonical representative at the larger modulus. -/
theorem divide_scaled_residue (d e : ℕ) (z : ℤ) :
    (((7:ℤ)^e*z : ℤ) : ZMod (7^(d+e))).val / 7^e = (z : ZMod (7^d)).val := by
  have h : (((7:ℤ)^e*z : ℤ) : ZMod (7^(d+e))).val = 7^e*(z : ZMod (7^d)).val := by
    apply Int.ofNat_inj.mp
    rw [ZMod.val_intCast,Int.natCast_mul,ZMod.val_intCast]
    push_cast
    rw [pow_add,mul_comm ((7:ℤ)^d) _,Int.mul_emod_mul_of_pos _ _ (by positivity)]
  rw [h,Nat.mul_div_cancel_left _ (by positivity)]

/-- Divide each of the four canonical numerator residues by the known
positive denominator. -/
def divideCoords (k : ℕ) (z : BinaryCoords) : BinaryCoords :=
  (z.1/k,z.2.1/k,z.2.2.1/k,z.2.2.2/k)

/-- The computed output consists of the exact four coordinates of the
geometric correction at level `d`. -/
theorem divided_numerator {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (u v : Order) (hu : (7:ℝ)^a • (g : Mat) = split u)
    (hv : (7:ℝ)^a • ((g⁻¹:SL) : Mat) = split v) (x : gamma 1) :
    let l := d+2*a
    divideCoords (7^(2*a)) (binaryCoords l
      (reduce l u * coordinates l x.val * reduce l (inverseRepresentative a (x : Deck (1+2*a))) *
        reduce l v)) = binaryCoords d (coordinates d (correctedUnit hg x).val) := by
  dsimp only
  change divideCoords _ (binaryCoords _ (reduce _ _ * reduce _ _ * reduce _ _ * reduce _ _)) = _
  rw [← map_mul,← map_mul,← map_mul]
  change divideCoords _ (binaryCoords _ (reduce _
    (u*x.val.val*inverseRepresentative a (x : Deck (1+2*a))*v))) = _
  rw [cleared_numerator hg u v hu hv x]
  unfold divideCoords binaryCoords
  exact Prod.ext (divide_scaled_residue ..)
    (Prod.ext (divide_scaled_residue ..) (Prod.ext (divide_scaled_residue ..) (divide_scaled_residue ..)))

/-- Reading the correction coordinates gives the same label as the geometric
motion table, for every valid input tile. -/
theorem correctedUnit_address {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : gamma 1) :
    motionDeck hg hd (x : Deck (d+2*a)) = ((correctedUnit hg x) : Deck d) := by
  apply (deckTileEquiv d).injective
  rw [motionDeck_rep,deckTileEquiv_rep]
  exact congrArg (tile d) (baseFrame.apply_symm_apply _).symm

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverMotionTable.lean
section

/-!
# Executable residue-table correction for a quaternion frame motion

The two cleared motion quaternions and the inverse low representatives form
fixed finite data. Given only the high-level modular address, the correction
uses a table lookup, three modular quaternion products, and exact division of
the four output coefficients. The table has no dependence on the high level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- Canonical nonnegative residue of a signed fixed-table entry. -/
def storedInt (m : ℕ) (z : ℤ) : ℕ :=
  if z < 0 then (m - z.natAbs % m) % m else z.natAbs % m

private theorem storedInt_correct (m : ℕ) (hm : 0 < m) (z : ℤ) :
    storedInt m z = (z : ZMod m).val := by
  let : NeZero m := ⟨hm.ne'⟩
  cases z with
  | ofNat n =>
    simp [storedInt,ZMod.val_natCast]
  | negSucc n =>
    have hh := Nat.mod_lt (n+1) hm
    have hneg : (Int.negSucc n : ℤ) < 0 := by omega
    simp only [storedInt,hneg,↓reduceIte,Int.natAbs_negSucc,Int.cast_negSucc]
    rw [← ZMod.val_natCast,Nat.cast_sub hh.le,ZMod.natCast_self,zero_sub,ZMod.natCast_mod]

/-- Canonical binary encoding of a fixed signed quaternion at the modulus
specified by the running instance. -/
def storedCoords (m : ℕ) (z : Order) : BinaryCoords :=
  (storedInt m z.re, storedInt m z.imI, storedInt m z.imJ, storedInt m z.imK)

/-- Stored constants reduce to the genuine quaternion residue coordinates. -/
theorem storedCoords_correct (l : ℕ) (z : Order) :
    storedCoords (7^l) z = binaryCoords l (reduce l z) := by
  simp only [storedCoords,storedInt_correct _ (show 0 < 7^l by positivity),binaryCoords,reduce,
    RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]

/-- Restrict a four-residue address to a lower modulus. -/
def lowCoords (m : ℕ) (z : BinaryCoords) : BinaryCoords :=
  (z.1%m,z.2.1%m,z.2.2.1%m,z.2.2.2%m)

private theorem low_word {l k : ℕ} (hk : k ≤ l) (z : ℤ) :
    (z : ZMod (7^l)).val % 7^k = (z : ZMod (7^k)).val := by
  let f := ZMod.castHom (Nat.pow_dvd_pow 7 hk) (ZMod (7^k))
  rw [← ZMod.val_natCast]
  apply congrArg ZMod.val
  calc
    _ = f (((z : ZMod (7^l)).val : ℕ) : ZMod (7^l)) := (map_natCast f _).symm
    _ = _ := by rw [ZMod.natCast_zmod_val,map_intCast]

/-- Reducing the four modular coordinates recovers the coordinates at every shallower level. -/
theorem lowCoords_correct {k l : ℕ} (hk : k ≤ l) (x : Order) :
    lowCoords (7^k) (binaryCoords l (reduce l x)) = binaryCoords k (reduce k x) :=
  Prod.ext (low_word hk _) (Prod.ext (low_word hk _) (Prod.ext (low_word hk _) (low_word hk _)))

private def key (l : ℕ) (v : Deck l) : BinaryCoords := binaryCoords l (deckAddress l v).val

private theorem key_injective (l : ℕ) : Function.Injective (key l) := by
  intro x y h
  apply deckAddress_injective l
  apply Units.ext
  apply QuaternionAlgebra.ext
  · exact ZMod.val_injective _ (congrArg Prod.fst h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.1) h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.2.1) h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.2.2) h)

/-- The complete fixed inverse-representative table for one denominator
exponent. Its keys are canonical four-coordinate low addresses. -/
noncomputable def inverseTable (a : ℕ) : List (BinaryCoords × Order) :=
  (Finset.univ : Finset (Deck (1+2*a))).toList.map
    (fun v => (key (1+2*a) v, inverseRepresentative a v))

/-- Scan the fixed table. The fallback makes the operation total on malformed
addresses as well as on the valid quaternion tiles. -/
def lookupInverse (k : BinaryCoords) : List (BinaryCoords × Order) → Order
  | [] => 1
  | (v,g) :: tail => if k = v then g else lookupInverse k tail

private theorem lookup_map {S : Type*} (idx : S → BinaryCoords) (hidx : Function.Injective idx)
    (value : S → Order) (xs : List S) {x : S} (hx : x ∈ xs) :
    lookupInverse (idx x) (xs.map fun s => (idx s,value s)) = value x := by
  induction xs with
  | nil => simp at hx
  | cons s xs ih =>
    simp only [List.map_cons,lookupInverse]
    by_cases h : x = s
    · simp [h]
    · have hn : idx x ≠ idx s := fun he => h (hidx he)
      simpa only [hn,↓reduceIte] using ih ((List.mem_cons.mp hx).resolve_left h)

/-- Every valid tile retrieves its assigned integral low representative. -/
theorem lookupInverse_correct (a : ℕ) (v : Deck (1+2*a)) :
    lookupInverse (key (1+2*a) v) (inverseTable a) = inverseRepresentative a v :=
  lookup_map _ (key_injective _) _ _ (by simp)

/-- The four-coordinate procedure. The table and the two signed quaternions
are fixed for each motion. The varying inputs are the modulus and address. -/
def tableCorrection (a : ℕ) (u v : Order) (table : List (BinaryCoords × Order))
    (m : {n : ℕ // 0 < n}) (x : BinaryCoords) : BinaryCoords :=
  let δ := lookupInverse (lowCoords (7^(1+2*a)) x) table
  let t := binaryProduct (m, storedCoords m.val u, x)
  let r := binaryProduct (m, t, storedCoords m.val δ)
  divideCoords (7^(2*a)) (binaryProduct (m, r, storedCoords m.val v))

/-- The table calculation agrees with the matrix action for every valid input
tile and every output level of positive depth. -/
theorem tableCorrection_exact {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (u v : Order) (hu : (7:ℝ)^a • (g:Mat) = split u)
    (hv : (7:ℝ)^a • ((g⁻¹:SL):Mat) = split v) (input : Deck (d+2*a)) :
    tableCorrection a u v (inverseTable a) ⟨7^(d+2*a), by positivity⟩
      (binaryCoords _ (deckAddress _ input).val) =
      binaryCoords d (deckAddress d (motionDeck hg hd input)).val := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective ((gamma (d+2*a)).subgroupOf (gamma 1)) input
  change _ = binaryCoords d (deckAddress d (motionDeck hg hd (x : Deck (d+2*a)))).val
  rw [correctedUnit_address hg hd x]
  change tableCorrection _ _ _ _ _ (binaryCoords _ (reduce _ x.val.val)) =
    binaryCoords d (coordinates d (correctedUnit hg x).val)
  unfold tableCorrection
  rw [lowCoords_correct (show 1+2*a ≤ d+2*a by omega) x.val.val]
  change divideCoords _ (binaryProduct (_, binaryProduct (_, binaryProduct
    (_, storedCoords _ u, binaryCoords _ (reduce _ x.val.val)),
    storedCoords _ (lookupInverse (key _ (x : Deck (1+2*a))) (inverseTable a))), storedCoords _ v)) = _
  rw [lookupInverse_correct,storedCoords_correct,storedCoords_correct,storedCoords_correct,
    binaryProduct_correct,binaryProduct_correct,binaryProduct_correct]
  exact divided_numerator hg d u v hu hv x

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverMotionFibers.lean
section

/-!
# Bounded preimages of a finite-tile placement

The locality estimate in §6 can be expressed directly in tile addresses. Fix
one relative source segment. Its output tile is the motion correction times
a displacement depending only on the fixed low residue. For the same low
residue the displacement cancels. Conjugating back by the inverse motion
then bounds the number of possible input tiles by a fixed congruence index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

private theorem lift_card (d k l : ℕ) (hl : l = d+k) (hd : 2 ≤ d) (t : Deck d) :
    (CoverDeck.fiber (deckReduction (show d ≤ l by omega)) t).card = (7^3)^k := by
  subst l
  let π := deckReduction (show d ≤ d+k by omega)
  have hs := deckReduction_surjective (show d ≤ d+k by omega)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := π) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change Finset.univ.card = ∑ v, (CoverDeck.fiber π v).card at hsum
  simp_rw [CoverDeck.fiber_card_eq_kernel π hs] at hsum
  simp only [Finset.card_univ,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    ← Nat.card_eq_fintype_card (α := Deck _),deck_card] at hsum
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hd
  have hg : tileCount (d+k) = (7^3)^k * tileCount d := by
    rw [show d+k = (n+k)+2 by omega,show d=n+2 by omega,tileCount_eq (n+k),tileCount_eq n,pow_add]
    ring
  have hp : 0 < tileCount d := by
    rw [show d=n+2 by omega,tileCount_eq n]
    exact Nat.mul_pos (by positivity) tileCount_two_bounds.1
  rw [hg] at hsum
  rw [CoverDeck.fiber_card_eq_kernel π hs t]
  exact Nat.mul_right_cancel hp ((mul_comm _ _).trans hsum.symm)

/-- Two representatives with the same low table entry and the same output
correction at depth `d+2*a` have the same input tile at depth `d`. -/
theorem same_depth_of_same_correction {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x y : lattice 1) (hl : tile (1+2*a) x = tile (1+2*a) y)
    (ho : tile (d+2*a) (correction hg x) = tile (d+2*a) (correction hg y)) :
    tile d x = tile d y := by
  have hr : lowRepresentative a x = lowRepresentative a y := congrArg Quotient.out hl
  have h := conjugate_lattice hg.inv d ((tile_eq_iff _ _ _).mp ho)
  apply (tile_eq_iff _ _ _).mpr
  change g⁻¹*((g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
    (g*((x:SL)*(lowRepresentative a x : SL)⁻¹)*g⁻¹)⁻¹)*g⁻¹⁻¹ ∈ lattice d at h
  rw [hr] at h
  simpa only [show g⁻¹*((g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
    (g*((x:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹)⁻¹)*g⁻¹⁻¹ = (y:SL)*(x:SL)⁻¹ by group] using h

/-- Output tile of one fixed relative pattern. The fixed table determines
the displacement from the correction tile. -/
noncomputable def placedTile {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (offset : Deck (1+2*a) → Deck (d+2*a)) (x : Deck (d+2*a+2*a)) : Deck (d+2*a) :=
  motionDeck hg (show 1 ≤ d+2*a by omega) x *
    offset (deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) x)

private theorem coarse_of_same_placement {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (offset : Deck (1+2*a) → Deck (d+2*a)) (x y : Deck (d+2*a+2*a))
    (hl : deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) x =
      deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) y)
    (ho : placedTile hg hd offset x = placedTile hg hd offset y) :
    deckReduction (show d ≤ d+2*a+2*a by omega) x =
      deckReduction (show d ≤ d+2*a+2*a by omega) y := by
  unfold placedTile at ho
  rw [hl] at ho
  have he := mul_right_cancel ho
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective ((gamma _).subgroupOf (gamma 1)) x
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((gamma _).subgroupOf (gamma 1)) y
  have hl' := congrArg (deckTileEquiv (1+2*a)) hl
  change tile _ (baseFrame u) = tile _ (baseFrame v) at hl'
  have ho' := congrArg (deckTileEquiv (d+2*a)) he
  change deckTileEquiv _ (motionDeck hg _ (u : Deck (d+2*a+2*a))) =
    deckTileEquiv _ (motionDeck hg _ (v : Deck (d+2*a+2*a))) at ho'
  rw [motionDeck_rep,motionDeck_rep] at ho'
  exact (deckTileEquiv d).injective (same_depth_of_same_correction hg d _ _ hl' ho')

/-- The inverse-image multiplicity of a relative segment's output tile is
bounded independently of the output level. The factor `tileCount (1+2*a)`
counts low table keys, and `343^(4*a)` counts all high lifts after the
inverse-conjugation calculation. -/
theorem placedTile_fiber_bound {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 2 ≤ d)
    (offset : Deck (1+2*a) → Deck (d+2*a)) (t : Deck (d+2*a)) :
    (CoverDeck.fiber (placedTile hg (by omega) offset) t).card ≤
      tileCount (1+2*a) * (7^3)^(4*a) := by
  let P := placedTile hg (show 1 ≤ d by omega) offset
  let L := deckReduction (show 1+2*a ≤ d+2*a+2*a by omega)
  let Q := deckReduction (show d ≤ d+2*a+2*a by omega)
  let S := CoverDeck.fiber P t
  have hh (v : Deck (1+2*a)) : (S.filter (fun x => L x = v)).card ≤ (7^3)^(4*a) := by
    by_cases h : (S.filter (fun x => L x = v)).Nonempty
    · obtain ⟨x,hx⟩ := h
      have sub : S.filter (fun y => L y = v) ⊆ CoverDeck.fiber Q (Q x) := by
        intro y hy
        obtain ⟨sy,ly⟩ := Finset.mem_filter.mp hy
        obtain ⟨sx,lx⟩ := Finset.mem_filter.mp hx
        have he := coarse_of_same_placement hg (by omega) offset y x (ly.trans lx.symm)
          ((Finset.mem_filter.mp sy).2.trans (Finset.mem_filter.mp sx).2.symm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
      refine (Finset.card_le_card sub).trans_eq ?_
      exact lift_card d (4*a) (d+2*a+2*a) (by omega) hd (Q x)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hs := Finset.card_eq_sum_card_fiberwise (f := L) (s := S) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  change S.card ≤ _
  rw [hs]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
    ← Nat.card_eq_fintype_card (α := Deck _),deck_card] using
      Finset.sum_le_sum (s := Finset.univ) (fun v _ => hh v)

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverMotionProgram.lean
section

/-!
# Bit implementation of the finite quaternion motion table

A fixed positive denominator and a finite table of signed integral entries
are compiled into one stack program. On input the cover depth and four binary
address fields, the program evaluates the exact correction using polynomially
many bit steps in the depth. The output fields are canonical residues.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open RationalHitting RationalHitting.StackLanguage Function

private abbrev Modulus := {n : ℕ // 0 < n}

private def quotientRoutine : Program (Fin 10) := .seq divide (.seq (clear 0) (clear 5))

private theorem eval_quotient (a m : ℕ) (hm : 0 < m) :
    ∃ t ≤ 400*(a.bits.length+m.bits.length+1)^2,
      Eval quotientRoutine (both (0 : Fin 10) 5 a.bits m.bits) (single 7 (a/m).bits) t := by
  let s := both (0 : Fin 10) 5 a.bits m.bits
  obtain ⟨t,ht,he⟩ := eval_divide s (by simp [s,divScratch,both,single])
    (by simp [s,both,single]) (by simp [s,both,single]) (by simpa [s] using hm)
  simp only [s,both_first (by decide : (0 : Fin 10) ≠ 5),both_second,wordValue_bits] at ht he
  let u := update (update s 0 (a%m).bits) 7 (a/m).bits
  let v := update u 0 []
  have hc := Eval.seq he (Eval.seq (eval_clear 0 u) (eval_clear 5 v))
  have hend : update v 5 [] = single 7 (a/m).bits := by
    funext k
    by_cases h0 : k = 0 <;> by_cases h5 : k = 5 <;> by_cases h7 : k = 7 <;>
      simp_all [v,u,s,both,single]
  rw [hend] at hc
  refine ⟨_,?_,hc⟩
  simp [v,u,s]
  have hq := nat_bits_mono (Nat.mod_le a m)
  have hprod : (a.bits.length+1)*(m.bits.length+1) ≤
      (a.bits.length+m.bits.length+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [ht,hprod,hq,Nat.zero_le a.bits.length,Nat.zero_le m.bits.length,
    Nat.zero_le (a.bits.length^2),Nat.zero_le (m.bits.length^2)]

/-- Binary long division by a positive denominator is polynomial-time on the stack machine. -/
theorem quotient_poly : Poly (fun p : ℕ × Modulus => p.1/p.2.val) := by
  refine ⟨Procedure.fromBinary quotientRoutine 0 5 7 (by decide)
    (400*TimeBound.variable^2) ?_ ?_⟩
  · intro a b
    change ∃ t ≤ 400*(a.bits.length+b.val.bits.length+1)^2,
      Eval quotientRoutine (both 0 5 a.bits b.val.bits) (single 7 (a/b.val).bits) t
    exact eval_quotient a b.val b.2
  · intro a b
    have h := nat_bits_mono (Nat.div_le_self a b.val)
    change (a/b.val).bits.length ≤ 400*(a.bits.length+b.val.bits.length+1)^2
    have hh : a.bits.length+b.val.bits.length+1 ≤ (a.bits.length+b.val.bits.length+1)^2 :=
      Nat.le_self_pow (by decide) _
    omega

private theorem positive_remainder {A : Type} [Coding A] {f : A → ℕ} {m : A → Modulus}
    (hf : Poly f) (hm : Poly m) : Poly (fun a => f a % (m a).val) :=
  modularRemainder_poly.comp (hf.pair hm)

private theorem storedInt_poly (z : ℤ) : Poly (fun m : Modulus => storedInt m.val z) := by
  have hr : Poly (fun m : Modulus => z.natAbs%m.val) :=
    positive_remainder (StackLanguage.Poly.const _) Poly.id
  by_cases hz : z < 0
  · have hd := Poly.natDifferenceAbs.comp ((Poly.subtypeVal _).pair hr)
    have hs : Poly (fun m : Modulus => m.val - z.natAbs%m.val) := hd.of_eq (by
      intro m
      have h := Nat.mod_lt z.natAbs m.2
      have he : ((m.val - z.natAbs%m.val : ℕ) : ℤ) = (m.val:ℤ) - (z.natAbs%m.val:ℕ) :=
        Nat.cast_sub h.le
      rw [← he,Int.natAbs_natCast])
    simpa only [storedInt,hz,↓reduceIte] using positive_remainder hs Poly.id
  · simpa only [storedInt,hz,↓reduceIte] using hr

private theorem storedCoords_poly (z : Order) : Poly (fun m : Modulus => storedCoords m.val z) :=
  (storedInt_poly _).pair ((storedInt_poly _).pair ((storedInt_poly _).pair (storedInt_poly _)))

private theorem lowCoords_poly (m : Modulus) : Poly (lowCoords m.val) := by
  have cut {f : BinaryCoords → ℕ} (hf : Poly f) : Poly (fun z => f z % m.val) :=
    positive_remainder hf (StackLanguage.Poly.const m)
  exact (cut Poly.fst).pair ((cut (by fun_prop)).pair ((cut (by fun_prop)).pair (cut (by fun_prop))))

private theorem coord_eq_poly (v : BinaryCoords) : Poly (fun z : BinaryCoords => decide (z = v)) := by
  have bit {f : BinaryCoords → ℕ} (hf : Poly f) (n : ℕ) : Poly (fun z => decide (f z = n)) :=
    (Poly.natZero.comp (Poly.natDifferenceAbs.comp (hf.pair (StackLanguage.Poly.const n)))).of_eq (by intro z; simp [sub_eq_zero])
  have conj {f g : BinaryCoords → Bool} (hf : Poly f) (hg : Poly g) :
      Poly (fun x => f x && g x) := Poly.boolAnd.comp (hf.pair hg)
  have h := conj (bit Poly.fst v.1) (conj (bit (f := fun x => x.2.1) (by fun_prop) v.2.1)
    (conj (bit (f := fun x => x.2.2.1) (by fun_prop) v.2.2.1)
      (bit (f := fun x => x.2.2.2) (by fun_prop) v.2.2.2)))
  apply h.of_eq
  rintro ⟨a,b,c,d⟩
  rcases v with ⟨u,v,w,z⟩
  by_cases ha : a=u <;> by_cases hb : b=v <;> by_cases hc : c=w <;> by_cases hd : d=z <;> simp [ha,hb,hc,hd]

private theorem lookup_poly (table : List (BinaryCoords × Order)) :
    Poly (fun p : Modulus × BinaryCoords => storedCoords p.1.val (lookupInverse p.2 table)) := by
  induction table with
  | nil => exact (storedCoords_poly 1).comp Poly.fst
  | cons e t ih =>
    apply (Poly.cond ((coord_eq_poly e.1).comp Poly.snd) ((storedCoords_poly e.2).comp Poly.fst)
      ih).of_eq
    intro p
    by_cases h : p.2 = e.1 <;> simp [lookupInverse,h]

private theorem divideCoords_poly (m : Modulus) : Poly (divideCoords m.val) := by
  have cut {f : BinaryCoords → ℕ} (hf : Poly f) : Poly (fun z => f z / m.val) :=
    quotient_poly.comp (hf.pair (StackLanguage.Poly.const m))
  exact (cut Poly.fst).pair ((cut (by fun_prop)).pair ((cut (by fun_prop)).pair (cut (by fun_prop))))

/-- A binary polynomial-time stack procedure evaluates the entire fixed table,
including signed constant reduction, lookup, multiplication and division. -/
theorem tableCorrection_poly (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order)) :
    Poly (fun p : Modulus × BinaryCoords => tableCorrection a u v t p.1 p.2) := by
  have prod {f h : Modulus × BinaryCoords → BinaryCoords} (hf : Poly f) (hh : Poly h) :
      Poly (fun p => binaryProduct (p.1, f p, h p)) :=
    binaryProduct_poly.comp (Poly.fst.pair (hf.pair hh))
  have hi := (lookup_poly t).comp (Poly.fst.pair ((lowCoords_poly ⟨7^(1+2*a),by positivity⟩).comp Poly.snd))
  exact (divideCoords_poly ⟨7^(2*a),by positivity⟩).comp
    (prod (prod (prod ((storedCoords_poly u).comp Poly.fst) Poly.snd) hi)
      ((storedCoords_poly v).comp Poly.fst))

private theorem high_modulus_poly (a : ℕ) :
    Poly (fun d : Unary => (⟨7^(d.val+2*a), by positivity⟩ : Modulus)) := by
  have hp : Poly (fun d : Unary => (7:ℤ)^d.val) := Poly.intPow.comp ((StackLanguage.Poly.const 7).pair Poly.id)
  have hn : Poly (fun d : Unary => (7:ℕ)^d.val) :=
    (Poly.intAbs.comp hp).of_eq (by intro d; simp)
  have h := Poly.natMul.comp (hn.pair (StackLanguage.Poly.const (7^(2*a))))
  exact (h.of_eq (by intro d; exact (pow_add 7 d.val (2*a)).symm)).subtypeMk
    (fun _ => by positivity)

/-- Input to the running machine consists solely of the output depth and the
four binary coordinates of the input tile. -/
def correctionAt (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order))
    (input : Unary × BinaryCoords) : BinaryCoords :=
  tableCorrection a u v t ⟨7^(input.1.val+2*a), by positivity⟩ input.2

private theorem correctionAt_poly (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order)) :
    Poly (correctionAt a u v t) := by
  let next (i : Unary × BinaryCoords) : Modulus × BinaryCoords :=
    (⟨7^(i.1.val+2*a),by positivity⟩,i.2)
  have step : Poly next := Poly.pair ((high_modulus_poly a).comp Poly.fst) Poly.snd
  have h := (tableCorrection_poly a u v t).comp step
  exact h.of_eq (fun _ => rfl)

/-- The unary depth and the four modular coordinates fit in the linear motion-input budget. -/
theorem motionDeck_input_length (d a : ℕ) (x : Address (d+2*a)) :
    (code ((⟨d⟩,binaryCoords (d+2*a) x) : Unary × BinaryCoords)).length+1 ≤
      30*(d+2*a+1) := by
  have bits (z : ZMod (7^(d+2*a))) : z.val.bits.length ≤ 3*(d+2*a) := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound _ z
  simp only [binaryCoords,prod_code_length,unary_code_length,nat_code_length]
  have b1 := bits x.re
  have b2 := bits x.imI
  have b3 := bits x.imJ
  have b4 := bits x.imK
  omega

/-- For a fixed finite motion, one finite stack program computes the exact
deck correction from the varying depth and modular input address in a
polynomial number of bit steps. -/
theorem motionDeck_bit_steps {g : SL} {a : ℕ} (hg : Clears g a) :
    ∃ (u v : Order) (p : Procedure code code (correctionAt a u v (inverseTable a))),
      ∀ (d : ℕ) (hd : 1 ≤ d) (x : Deck (d+2*a)), ∃ n ≤ p.bound.eval (30*(d+2*a+1)),
        Eval p.program
          (single p.input (code ((⟨d⟩,binaryCoords _ (deckAddress _ x).val) : Unary × BinaryCoords)))
          (single p.output (code (binaryCoords d (deckAddress d (motionDeck hg hd x)).val))) n := by
  obtain ⟨u,hu⟩ := hg.1
  obtain ⟨v,hv⟩ := hg.2
  obtain ⟨p⟩ := correctionAt_poly a u v (inverseTable a)
  refine ⟨u,v,p,?_⟩
  intro d hd x
  obtain ⟨n,hn,he⟩ := p.correct (⟨d⟩,binaryCoords _ (deckAddress _ x).val)
  rw [show correctionAt a u v (inverseTable a) (⟨d⟩,binaryCoords _ (deckAddress _ x).val) =
    binaryCoords _ (deckAddress _ (motionDeck hg hd x)).val from
      tableCorrection_exact hg hd u v hu hv x] at he
  exact ⟨n,hn.trans (p.bound.monotone (motionDeck_input_length d a _)),he⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI

end
