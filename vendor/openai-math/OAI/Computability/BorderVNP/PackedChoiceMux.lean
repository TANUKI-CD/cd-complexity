-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CrossingProfileValue
import OAI.Computability.BorderVNP.GeometryFrameEncoding
import OAI.Computability.VPVNP.JointScalarCore
import OAI.Computability.VPVNP.ParseIncidenceDefs
import OAI.Computability.BorderVNP.CoverHeckeCorrespondenceWords
import OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
import Mathlib.Data.List.Sort
import OAI.Computability.QuantumFactoring.WordResize
import OAI.Computability.VPVNP.VerifierMachineSelector
import OAI.Computability.BorderVNP.ResidueEntryBasis
import OAI.Computability.BorderVNP.DiagonalResidueRAMPins
import Mathlib.Data.List.FinRange

-- OAI/Computability/BorderVNP/ResidueEntryCircuitIndex.lean
section

/-! # Preprocessing the variable Laurent monomial indices in §10.2

Encode each signed coordinate by adding `H`. For shifted words `E,M,K` for
`e,μ,k`, the signed Fourier index difference `sourceIndex q (k-μ) - e` is
the difference of two unsigned words `A = qK + q-1 + H` and `B = qM + E`.
The box test uses `B ≤ A ≤ B + width`, so its verdict is correct even when
the requested difference would underflow unsigned subtraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueIndex

open VPVNP.VerifierNetwork ParseBatchSort ParseRecords ResidueBox ResidueFourier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- Three signed Laurent exponent vectors, stored with a common offset, MSB first. -/
abbrev Raw (σ : Type*) (w : ℕ) := Fin 3 × Option σ × Fin w

/-- A validity flag and one little-endian exponent word per grid coordinate. -/
abbrev Out (σ : Type*) (w : ℕ) := Unit ⊕ Option σ × Fin w

/-- Range condition on a signed index before adding the encoding offset. -/
def Fits {σ : Type*} (H : ℕ) (e : Exponent σ) : Prop :=
  ∀ i, -(H : ℤ) ≤ e i ∧ e i ≤ H

/-- Every paper box index can be encoded by offsetting all coordinates by `H`. -/
theorem fits_of_inBox {σ : Type*} {e : Exponent σ} {H : ℕ} (h : InBox H e) : Fits H e
  | none => h.1
  | some i => ⟨(by omega : -(H : ℤ) ≤ 0).trans (h.2 i).1,(h.2 i).2⟩

/-- Canonical binary query input for the row, multiplier and column exponent. -/
def encode {σ : Type*} (w H : ℕ) (e μ k : Exponent σ) : Raw σ w → Bool := fun (s,i,b) =>
  let a := if s = 0 then e i else if s = 1 then μ i else k i
  (a+H).toNat.testBit (w-1-b.val)

variable {σ : Type*} [Fintype σ] {w : ℕ}

private abbrev Words (σ : Type*) (w : ℕ) := (Fin 3 × Option σ) × Fin w

private noncomputable def scaled (q w : ℕ) : Frame (Raw σ w) (Words σ w) :=
  (scale (Fin 3 × Option σ) w w q).subst (Frame.initial fun ((s,i),b) => (s,i,b))

private def arithmetic (q H width : ℕ) (i : Option σ) (s : Fin 3) :
    Fin w → Expr (Raw σ w ⊕ Words σ w) :=
  let qa : Fin w → Expr _ := fun b => .input (.inr ((2,i),b))
  let qm : Fin w → Expr _ := fun b => .input (.inr ((1,i),b))
  let e : Fin w → Expr _ := fun b => .input (.inl (0,i,b))
  let bword := addWord qm e
  if s = 0 then addWord qa (constWord w (q-1+H))
    else if s = 1 then bword else addWord bword (constWord w width)

private noncomputable def limits (q H width w : ℕ) : Frame (Raw σ w) (Words σ w) :=
  (scaled q w).withInput.step fun ((s,i),b) => arithmetic q H width i s b

private abbrev Local (σ : Type*) (w : ℕ) := Option σ ⊕ Option σ × Fin w

private def pin (s : Fin 3) (i : Option σ) (b : Fin w) : Words σ w := ((s,i),b)

private def localBits : Local σ w → Expr (Words σ w)
  | .inl i => .not (.and (leExpr (pin 1 i) (pin 0 i)) (leExpr (pin 0 i) (pin 2 i)))
  | .inr (i,b) => subWord (fun l => .input (pin 0 i l)) (fun l => .input (pin 1 i l)) b.rev

private noncomputable def gather : Out σ w → Expr (Local σ w)
  | .inl _ => VPVNP.JointScalar.allZero (Sum.inl ∘ (Fintype.equivFin (Option σ)).symm)
  | .inr j => .input (.inr j)

/-- Joint Boolean circuit producing the shifted-box flag and all bits of the nonnegative
difference required to raise the inverse grid point to the correct Laurent power. -/
noncomputable def frame (σ : Type*) [Fintype σ] (q H width w : ℕ) : Frame (Raw σ w) (Out σ w) :=
  ((limits q H width w).step localBits).step gather

private def offset (H : ℕ) (a : ℤ) : ℕ := (a+H).toNat

private theorem offset_spec (H : ℕ) (a : ℤ) (h : -(H:ℤ) ≤ a ∧ a ≤ H) :
    (offset H a : ℤ) = a+H ∧ offset H a ≤ 2*H := by
  unfold offset
  omega

private def left (q H : ℕ) (k : ℤ) := q * offset H k + (q-1+H)
private def right (q H : ℕ) (μ e : ℤ) := q * offset H μ + offset H e

omit [Fintype σ] in
private theorem difference (q H : ℕ) (hq : 0 < q) (e μ k : Exponent σ) (i : Option σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k) :
    (left q H (k i) : ℤ) - right q H (μ i) (e i) = sourceIndex q (k-μ) i - e i := by
  simp only [left,right,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q),
    Nat.cast_one, (offset_spec _ _ (he i)).1, (offset_spec _ _ (hm i)).1,
    (offset_spec _ _ (hk i)).1, sourceIndex, Pi.sub_apply]
  ring

private theorem limits_value (q H width w : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (e μ k : Exponent σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k) (i : Option σ) (s : Fin 3) :
    value ((limits q H width w).eval (encode w H e μ k) ∘ pin s i) =
      if s = 0 then left q H (k i) else if s = 1 then right q H (μ i) (e i)
      else right q H (μ i) (e i) + width := by
  let x := encode w H e μ k
  let z := (scaled q w).withInput.eval x
  let sq (s : Fin 3) : Fin w → Expr (Raw σ w ⊕ Words σ w) := fun j => .input (.inr ((s,i),j))
  let er : Fin w → Expr (Raw σ w ⊕ Words σ w) := fun j => .input (.inl (0,i,j))
  have ek := (offset_spec H _ (hk i)).2
  have em := (offset_spec H _ (hm i)).2
  have ee := (offset_spec H _ (he i)).2
  have kq : q * offset H (k i) ≤ 2*H*q := by simpa [mul_comm q] using Nat.mul_le_mul_left q ek
  have mq : q * offset H (μ i) ≤ 2*H*q := by simpa [mul_comm q] using Nat.mul_le_mul_left q em
  have bitval (s : Fin 3) (a : ℤ)
      (hs : (fun j : Fin w => x (s,i,j)) = fun j => (offset H a).testBit (w-1-j.val))
      (ha : offset H a ≤ 2*H) : value (fun j : Fin w => x (s,i,j)) = offset H a := by
    rw [hs,bigValue_testBit,Nat.mod_eq_of_lt (by omega)]
  have xv0 : value (fun j : Fin w => x (0,i,j)) = offset H (e i) := bitval 0 _ (by rfl) ee
  have xv1 : value (fun j : Fin w => x (1,i,j)) = offset H (μ i) := bitval 1 _ (by rfl) em
  have xv2 : value (fun j : Fin w => x (2,i,j)) = offset H (k i) := bitval 2 _ (by rfl) ek
  have sv (s : Fin 3) (v : ℕ) (hs : value (fun j : Fin w => x (s,i,j)) = v)
      (hv : q*v < 2^w) : wordValue z (sq s) = q*v := by
    simp only [ParseBatchSort.wordValue,z,sq,StatementCircuit.Expr.eval,Frame.withInput_eval_inr,scaled,Frame.subst_eval]
    let xx := (Frame.initial (fun ((t,k),b) => (t,k,b) : Words σ w → Raw σ w)).eval x
    have hx : value (fun j => xx ((s,i),j)) = v := by simpa [xx] using hs
    rw [scale_value w q xx (s,i) (by omega) (hx ▸ hv),hx]
  have sk := sv 2 _ xv2 (by omega)
  have sm := sv 1 _ xv1 (by omega)
  have se : wordValue z er = offset H (e i) := by
    simpa [ParseBatchSort.wordValue,z,er,StatementCircuit.Expr.eval] using xv0
  have sb : wordValue z (addWord (sq 1) er) = right q H (μ i) (e i) := by
    rw [addWord_value z _ _ (by rw [sm,se]; omega),sm,se,right]
  have hl := constWord_value z w (q-1+H) (by omega)
  have hd := constWord_value z w width (by omega)
  simp only [limits,Function.comp_def,pin,Frame.step_eval,arithmetic]
  split_ifs with h0 h1
  · change wordValue z (addWord (sq 2) _) = left q H (k i)
    rw [addWord_value z _ _ (by rw [sk,hl]; omega),sk,hl,left]
  · exact sb
  · change wordValue z (addWord (addWord (sq 1) er) _) = _
    rw [addWord_value z _ _ (by rw [sb,hd,right]; omega),sb,hd]

/-- Exact membership test for the shifted Laurent box, including failure below the
lower face. -/
theorem frame_valid (q H width w : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (e μ k : Exponent σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k) :
    (frame σ q H width w).eval (encode w H e μ k) (.inl ()) = true ↔
      inShiftedBox e (sourceIndex q (k-μ)) width := by
  let z := (limits q H width w).eval (encode w H e μ k)
  have val := limits_value q H width w hq hw e μ k he hm hk
  have localOK (i : Option σ) : (localBits (Sum.inl i : Local σ w)).eval z = false ↔
      e i ≤ sourceIndex q (k-μ) i ∧ sourceIndex q (k-μ) i ≤ e i + width := by
    have h := difference q H hq e μ k i he hm hk
    simp only [localBits,StatementCircuit.Expr.eval,Bool.not_eq_false',Bool.and_eq_true,
      leExpr_eval, decide_eq_true_eq, z, val]
    norm_num
    omega
  simp only [frame, Frame.step_eval, gather, VPVNP.JointScalar.allZero_eval, decide_eq_true_eq,
    Function.comp_apply]
  constructor
  · intro h i
    exact (localOK i).mp (by simpa using h (Fintype.equivFin _ i))
  · intro h i
    exact (localOK _).mpr (h _)

/-- On a valid row, the preprocessor emits the requested inverse-monomial exponent
in little-endian order. -/
theorem frame_delta (q H width w : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (e μ k : Exponent σ)
    (he : Fits H e) (hm : Fits H μ) (hk : Fits H k)
    (hv : inShiftedBox e (sourceIndex q (k-μ)) width) (i : Option σ) (b : Fin w) :
    (frame σ q H width w).eval (encode w H e μ k) (.inr (i,b)) =
      ((sourceIndex q (k-μ) i - e i).toNat).testBit b.val := by
  let z := (limits q H width w).eval (encode w H e μ k)
  let aw : Fin w → Expr (Words σ w) := fun j => .input (pin 0 i j)
  let bw : Fin w → Expr (Words σ w) := fun j => .input (pin 1 i j)
  let d := (sourceIndex q (k-μ) i - e i).toNat
  have ha : wordValue z aw = left q H (k i) := by
    simpa [ParseBatchSort.wordValue,z,aw,Function.comp_def,StatementCircuit.Expr.eval] using
      limits_value q H width w hq hw e μ k he hm hk i 0
  have hb : wordValue z bw = right q H (μ i) (e i) := by
    simpa [ParseBatchSort.wordValue,z,bw,Function.comp_def,StatementCircuit.Expr.eval] using
      limits_value q H width w hq hw e μ k he hm hk i 1
  have h := difference q H hq e μ k i he hm hk
  have hi := hv i
  have heq : wordValue z (subWord aw bw) = d := by
    rw [subWord_value z _ _ (by rw [ha,hb]; omega),ha,hb]
    dsimp [d]; omega
  have hd : d < 2^w := heq ▸ value_lt _
  have hx := value_injective w (heq.trans ((bigValue_testBit w d).trans (Nat.mod_eq_of_lt hd)).symm)
  simp only [frame,Frame.step_eval,gather,StatementCircuit.Expr.eval,localBits]
  change (subWord aw bw b.rev).eval z = d.testBit b.val
  simpa [Fin.val_rev,show w-1-(w-(b+1:ℕ)) = b.val by have := b.isLt; omega] using congrFun hx b.rev

/-- A sufficient word width, logarithmic even when the extraction power and chart
degree are singly exponential. -/
def workWidth (q H width : ℕ) : ℕ := Nat.clog 2 (2*H*q+3*H+q+width+2)

/-- The chosen word width avoids overflow in both endpoints of every comparison. -/
theorem workWidth_fit (q H width : ℕ) : 2*H*q+3*H+q+width+1 < 2^workWidth q H width :=
  Nat.lt_of_succ_le (Nat.le_pow_clog Nat.one_lt_two _)

/-- Polynomial bit lengths of the radius, power and interval imply polynomial working width. -/
theorem polynomiallyBounded_workWidth {q H width : ℕ → ℕ}
    (hq : VPVNP.PolynomiallyBounded fun n => Nat.clog 2 (q n))
    (hH : VPVNP.PolynomiallyBounded fun n => Nat.clog 2 (H n))
    (hw : VPVNP.PolynomiallyBounded fun n => Nat.clog 2 (width n)) :
    VPVNP.PolynomiallyBounded fun n => workWidth (q n) (H n) (width n) :=
  let c (n : ℕ) := (VPVNP.PolynomiallyBounded.const n).clog
  VPVNP.PolynomiallyBounded.clog_add (VPVNP.PolynomiallyBounded.clog_add
    (VPVNP.PolynomiallyBounded.clog_add (VPVNP.PolynomiallyBounded.clog_add
      (VPVNP.PolynomiallyBounded.clog_mul (VPVNP.PolynomiallyBounded.clog_mul (c 2) hH) hq)
      (VPVNP.PolynomiallyBounded.clog_mul (c 3) hH)) hq) hw) (c 2)

omit [Fintype σ] in
private theorem arithmetic_size (q H width : ℕ) (i : Option σ) (s : Fin 3) (b : Fin w) :
    (arithmetic q H width i s b).size ≤ 512*(w+1)^2 := by
  unfold arithmetic
  split_ifs
  · exact (sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) b).trans (by nlinarith)
  · exact (sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) b).trans (by nlinarith)
  · have sub (j : Fin w) : (addWord (fun b => (.input (.inr ((1,i),b)) : Expr (Raw σ w ⊕ Words σ w)))
        (fun b => .input (.inl (0,i,b))) j).size ≤ 16*w+22 :=
      sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) j
    exact (sumWord_size_le false _ _ (16*w+22) sub (fun _ => (by
      change 1 ≤ 16*w+22; omega)) b).trans (by nlinarith)

omit [Fintype σ] in
private theorem local_size (j : Local σ w) : (localBits j).size ≤ 64*(w+1) := by
  rcases j with i | ⟨i,b⟩
  · simp only [localBits,StatementCircuit.Expr.size,leExpr_size]
    omega
  · exact (subWord_size_le _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) b.rev).trans (by omega)

private theorem gather_size (j : Out σ w) : (gather j).size ≤ 2*Fintype.card (Option σ)+2 := by
  rcases j with j | j
  · exact VPVNP.JointScalar.allZero_size _
  · change 1 ≤ 2*Fintype.card (Option σ)+2; omega

/-- Explicit bound for the shared binary preprocessor, with `h` including the parameter
coordinate and `w` the working width. -/
def budget (h w : ℕ) : ℕ :=
  (w+1)*(3*h*w*(64*(w+1))) + 3*h*w*(512*(w+1)^2) +
    (h+h*w)*(64*(w+1)) + (1+h*w)*(2*h+2)

/-- The entire shared multi-output frame has polynomial size. -/
theorem frame_size (σ : Type*) [Fintype σ] (q H width w : ℕ) :
    (frame σ q H width w).size ≤ budget (Fintype.card (Option σ)) w := by
  let h := Fintype.card (Option σ)
  have hs : (scaled (σ := σ) q w).size ≤ (w+1)*(3*h*w*(64*(w+1))) := by
    simpa only [scaled,Frame.subst_size,Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_fin,h]
      using scale_size (I := Fin 3 × Option σ) (w := w) w q
  have hl := (scaled (σ := σ) q w).withInput.step_size_le
    (fun ((s,i),b) => arithmetic q H width i s b) (512*(w+1)^2)
    (fun ((s,i),b) => arithmetic_size q H width i s b)
  change (limits (σ := σ) q H width w).size ≤ _ at hl
  simp only [Frame.withInput_size,Fintype.card_prod,Fintype.card_fin] at hl
  have hb := (limits (σ := σ) q H width w).step_size_le localBits (64*(w+1)) local_size
  have hf := ((limits (σ := σ) q H width w).step localBits).step_size_le gather (2*h+2) gather_size
  change (frame σ q H width w).size ≤ _ at hf
  simp only [Local,Out,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit] at hb hf
  exact hf.trans (Nat.add_le_add_right (hb.trans (Nat.add_le_add_right
    (hl.trans (Nat.add_le_add_right hs _)) _)) _)

/-- A polynomially bounded coordinate count and word width give polynomial gate cost. -/
theorem polynomiallyBounded_budget {h w : ℕ → ℕ}
    (hh : VPVNP.PolynomiallyBounded h) (hw : VPVNP.PolynomiallyBounded w) :
    VPVNP.PolynomiallyBounded fun n => budget (h n) (w n) :=
  let c := VPVNP.PolynomiallyBounded.const
  let sw := hw.add (c 1)
  let n := ((c 3).mul hh).mul hw
  let bit := (c 64).mul sw
  (((sw.mul (n.mul bit)).add (n.mul ((c 512).mul (sw.pow 2)))).add
    ((hh.add (hh.mul hw)).mul bit)).add (((c 1).add (hh.mul hw)).mul (((c 2).mul hh).add (c 2)))

end ResidueIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryCircuitRaw.lean
section

/-! # Residue evaluation from the raw binary pin exponents

The same Boolean preprocessor and the same field circuit serve all entries
of all matrices. The former operates on signed integer labels and the
latter on the resulting words and the guessed multiplicative grid point.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP ResidueBox ResidueIndex
open scoped Classical

/-- Connect the output wires of the binary query preprocessor to the field circuit. -/
noncomputable def queryAssignment {σ K : Type*} [Fintype σ] [Field K]
    (q H width w : ℕ) (x : Option σ → Kˣ) (raw : Raw σ w → Bool) (a b : K) :
    EntryInput σ w → K :=
  let y := (frame σ q H width w).eval raw
  entryAssignment x (fun i j => y (.inr (i,j))) (y (.inl ())) a b

/-- With raw binary pin exponents, the field circuit chosen once per chart produces
the Fourier summand of every matrix entry, including the out-of-box rejection case. -/
theorem exists_rawEntryCircuit {σ ι E K : Type*} [Fintype σ] [Fintype ι]
    [Field E] [Field K] [Fintype K] (φ : E →+* K) (q H width w s : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : width = (q-1) * ∑ t, (g t).totalDegree) (hg : ∀ t, circuitSize (g t) ≤ s) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s
        (q-1).size (Fintype.card Kˣ-1).size w, ∃ c : Circuit K (EntryInput σ w) n,
      ∀ (a b : E) (e μ k : Exponent σ), Fits H e → Fits H μ → Fits H k →
      ∀ x : Option σ → Kˣ, c.eval id (queryAssignment q H width w x (encode w H e μ k) (φ a) (φ b)) =
        pathSummand φ q g a b e μ k x := by
  subst width
  obtain ⟨n, hn, c, hc⟩ := exists_entryCircuit φ q w s g hg (by omega)
  refine ⟨n, hn, c, ?_⟩
  intro a b e μ k he hm hk x
  let width := (q-1) * ∑ t, (g t).totalDegree
  let y := (frame σ q H width w).eval (encode w H e μ k)
  have valid := frame_valid q H width w hq hw e μ k he hm hk
  exact hc a b e μ k x (fun i j => y (.inr (i,j))) (y (.inl ())) valid
    fun h => frame_delta q H width w hq hw e μ k he hm hk (valid.mp h)

/-- Polynomial growth of all bit widths and chart sizes suffices for the field gate
budget, even when the raw powers and the grid itself have exponential size. -/
theorem polynomiallyBounded_entryGateBudget {charts coords s q f w : ℕ → ℕ}
    (hc : PolynomiallyBounded charts) (hn : PolynomiallyBounded coords)
    (hs : PolynomiallyBounded s) (hq : PolynomiallyBounded q)
    (hf : PolynomiallyBounded f) (hw : PolynomiallyBounded w) :
    PolynomiallyBounded fun n => entryGateBudget (charts n) (coords n) (s n) (q n) (f n) (w n) :=
  let c := PolynomiallyBounded.const
  ((c 5).add (hc.mul ((hs.add ((c 5).mul hq)).add (c 1)))).add
    (hn.mul ((((c 5).mul hf).add ((c 5).mul hw)).add (c 1)))

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryCircuitGadget.lean
section

/-! # Gadget multiplicities in the common residue evaluator

Section 11 supplies the multiplicities of a fixed list of advised field values.
The matrix scalar is their product, evaluated on the incoming binary words.
The circuit uses the same list and the same gates for all contractions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize ResidueBox ResidueIndex MvPolynomial
open scoped Classical

/-- Joint inputs with a little-endian multiplicity word for each advised gadget value. -/
abbrev GadgetInput (σ : Type*) (w : ℕ) (J : Type*) (m : ℕ) := EntryInput σ w ⊕ J × Fin m

variable {σ J ι E K : Type*} [Fintype J] [Fintype σ] [Fintype ι] [Field E] [Field K] [Fintype K]

/-- Multiply the advised gadget values raised to input-controlled exponents. -/
noncomputable def gadgetProduct (σ : Type*) (w m : ℕ) (gadgets : J → K) :
    MvPolynomial (GadgetInput σ w J m) K :=
  ∏ j, binaryPower (C (gadgets j)) m (fun t => X (.inr (j,t)))

omit [Fintype K] in
/-- The entire scalar product is a straight-line circuit of linear size in the
number of multiplicity bits. -/
theorem circuitSize_gadgetProduct (σ : Type*) (w m : ℕ) (gadgets : J → K) :
    circuitSize (gadgetProduct σ w m gadgets) ≤ Fintype.card J*(5*m+1) := by
  let R := MvPolynomial (GadgetInput σ w J m) K
  let t (j : J) : R := binaryPower (C (gadgets j)) m (fun i => X (.inr (j,i)))
  have ht (j : J) : circuitSize (t j) ≤ 5*m := by
    let p := (Program.nil : Program K (GadgetInput σ w J m) 0)
    obtain ⟨q, _, u, hu⟩ := binaryPower_wires p (C (gadgets j)) (hasWire_const p _) m
      (fun i => X (.inr (j,i))) (fun _ => hasWire_var p _)
    exact circuitSize_le_iff.mpr ⟨_, by simp, ⟨q,u⟩, hu⟩
  have hs (S : Finset J) : circuitSize (∏ j ∈ S, t j) ≤ S.card * (5*m+1) := by
    induction S using Finset.induction_on with
    | empty => simpa using (circuitSize_C (σ := GadgetInput σ w J m) (1 : K)).le
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.add_mul, one_mul]
      have := ht j
      exact (circuitSize_binOp_le .mul ..).trans (by omega)
  exact hs Finset.univ

/-- One chart circuit works on raw index and gadget multiplicity inputs. The old
scalar slot is wired to one and the variable gadget product is applied at the output. -/
theorem exists_gadgetEntryCircuit (φ : E →+* K) (q H width w s m : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : width = (q-1) * ∑ t, (g t).totalDegree) (hg : ∀ t, circuitSize (g t) ≤ s)
    (gadgets : J → E) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s
        (q-1).size (Fintype.card Kˣ-1).size w + Fintype.card J*(5*m+1)+1,
      ∃ c : Circuit K (GadgetInput σ w J m) n, ∀ (b : E) (e μ k : Exponent σ),
      Fits H e → Fits H μ → Fits H k → ∀ (x : Option σ → Kˣ) (δ : J → ℕ),
      (∀ j, δ j < 2^m) →
        c.eval id (Sum.elim (queryAssignment q H width w x (encode w H e μ k) 1 (φ b))
          (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) =
        pathSummand φ q g (∏ j, gadgets j^(δ j)) b e μ k x := by
  let A := GadgetInput σ w J m
  let G := gadgetProduct σ w m (φ ∘ gadgets)
  obtain ⟨n,hn,c,hc⟩ := exists_rawEntryCircuit φ q H width w s hq hw g hwidth hg
  let c' := c.subst (fun i => Sum.inl (Sum.inl i : A)) id
  obtain ⟨u,hu⟩ := circuitSize_spec G
  refine ⟨n+circuitSize G+1, Nat.add_le_add_right (Nat.add_le_add hn
    (circuitSize_gadgetProduct σ w m (φ ∘ gadgets))) _, c'.combine .mul u, ?_⟩
  intro b e μ k he hm hk x δ hδ
  let input := queryAssignment q H width w x (encode w H e μ k) (1 : K) (φ b)
  let bits : J × Fin m → K := fun (j,i) => if (δ j).testBit i.val then 1 else 0
  let z := Sum.elim input bits
  have hbase : c'.eval id z = pathSummand φ q g 1 b e μ k x := by
    simp only [c', Circuit.eval_subst, Sum.elim_inl]
    change c.eval id (queryAssignment q H width w x (encode w H e μ k) 1 (φ b)) = _
    simpa only [map_one] using hc 1 b e μ k he hm hk x
  have hu' : u.eval id z = eval z G := by
    refine Eq.trans ?_ (congrArg (eval z) hu)
    rw [Circuit.polynomial, Circuit.eval_hom]
    congr 1 <;> funext i <;> simp
  have hbits (j : J) : (eval z ∘ (fun i : Fin m => X (Sum.inr (j,i)))) =
      fun i => if (δ j).testBit i.val then (1 : K) else 0 := by
    funext i
    rw [Function.comp_apply, eval_X]
    rfl
  have prod : eval z G = φ (∏ j, gadgets j ^ δ j) := by
    simp only [G, gadgetProduct, map_prod, map_binaryPower, eval_C, hbits, map_pow]
    exact Finset.prod_congr rfl (fun j _ => binaryPower_testBit _ _ _ (hδ j))
  change (c'.combine .mul u).eval id z = _
  rw [Circuit.eval_combine, hbase, hu', prod]
  simp only [BinOp.apply, pathSummand, map_one, one_mul]
  split_ifs <;> ring

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingParallelFrame.lean
section

/-! # Parallel Boolean verifiers on a shared input

The fusion construction tests one local crossing per step. Their input references
can point to the same guessed occupancy bits. Concatenating the verifier programs
retains all outputs and charges each local gate list only once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.VerifierNetwork

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

/-- Run two verifier frames on the same input and expose both output arrays. -/
noncomputable def parallelFrame (f : Frame σ τ) (g : Frame σ ρ) : Frame σ (τ ⊕ ρ) :=
  VPVNP.JointScalar.parallel f g

@[simp] theorem parallelFrame_size (f : Frame σ τ) (g : Frame σ ρ) :
    (parallelFrame f g).size = f.size + g.size := by simp [parallelFrame]

@[simp] theorem parallelFrame_eval_inl (f : Frame σ τ) (g : Frame σ ρ) (x : σ → Bool) (i : τ) :
    (parallelFrame f g).eval x (.inl i) = f.eval x i := by simp [parallelFrame]

@[simp] theorem parallelFrame_eval_inr (f : Frame σ τ) (g : Frame σ ρ) (x : σ → Bool) (j : ρ) :
    (parallelFrame f g).eval x (.inr j) = g.eval x j := by simp [parallelFrame]

/-- A finite family of verifier frames with potentially different output arities
has one combined frame. Only a single shared initialization gate is needed. -/
theorem exists_parallelFrames {ι : Type*} [Fintype ι] {out : ι → Type*} [∀ i, Fintype (out i)]
    (f : ∀ i, Frame σ (out i)) :
    ∃ p : Frame σ (Σ i, out i), p.size ≤ 1 + ∑ i, (f i).size ∧
      ∀ x i j, p.eval x ⟨i,j⟩ = (f i).eval x j := by
  classical
  have partials (s : Finset ι) :
      ∃ p : Frame σ (Σ i, out i), p.size ≤ 1 + ∑ i ∈ s, (f i).size ∧
        ∀ i ∈ s, ∀ x j, p.eval x ⟨i,j⟩ = (f i).eval x j := by
    induction s using Finset.induction_on with
    | empty =>
      let start : Frame σ Empty := Frame.initial Empty.elim
      let init : Frame σ Unit := start.step fun _ => .const false
      have h := Frame.step_size_le start (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
      exact ⟨init.select (fun _ => ()), by simpa [init, start] using h, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨p, hsize, h⟩ := ih
      let pick (a : Σ j, out j) : (Σ j, out j) ⊕ out i :=
        if h : a.1 = i then .inr (h ▸ a.2) else .inl a
      refine ⟨(parallelFrame p (f i)).select pick, ?_, ?_⟩
      · simp only [Frame.select_size, parallelFrame_size, Finset.sum_insert hi]
        omega
      · intro j hj x v
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [pick]
        · have hne : j ≠ i := fun e => hi (e ▸ hj)
          simpa [pick, hne] using h j hj x v
  obtain ⟨p, hp, he⟩ := partials Finset.univ
  exact ⟨p, hp, fun x i j => he i (Finset.mem_univ _) x j⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierLeavesSort.lean
section

/-!
# Multiset comparison of two fixed-width bit arrays

The two Batcher sorts preserve multiplicities. A linear scan tests equality of
every output bit. All gates are deterministic, including the treatment of ties.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

variable {τ : Type*} [Fintype τ]

private def different (i : τ) : Expr (τ ⊕ τ) :=
  .or (.and (.input (.inl i)) (.not (.input (.inr i))))
    (.and (.not (.input (.inl i))) (.input (.inr i)))

private noncomputable def same : Expr (τ ⊕ τ) :=
  .not (StatementCircuit.Expr.disjoin (Finset.univ.toList.map different))

private theorem same_eval (z : τ ⊕ τ → Bool) :
    same.eval z = true ↔ ∀ i, z (.inl i) = z (.inr i) := by
  have hd (i : τ) : (different i).eval z = true ↔ z (.inl i) ≠ z (.inr i) := by
    cases hl : z (.inl i) <;> cases hr : z (.inr i) <;> simp [different, StatementCircuit.Expr.eval, hl, hr]
  simp only [same, StatementCircuit.Expr.eval, Bool.not_eq_true']
  rw [Bool.eq_false_iff]
  change (¬ _ = true) ↔ _
  simp only [StatementCircuit.Expr.eval_disjoin_true]
  simp [hd]

private theorem same_size : (same (τ := τ)).size ≤ 10 * Fintype.card τ + 2 := by
  have hd := StatementCircuit.Expr.size_disjoin_le (Finset.univ.toList.map (different (τ := τ))) 9
    (by rintro _ hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact (show 9 ≤ 9 from le_rfl))
  simp only [same, StatementCircuit.Expr.size]
  simp at hd
  omega

variable {b w : ℕ}

/-- Input wires of the two arrays, each padded to a power-of-two row count. -/
abbrev SortInputs (b w : ℕ) := Pins b w ⊕ Pins b w

private noncomputable def sortLeft (b w : ℕ) : Frame (SortInputs b w) (Pins b w) :=
  phases b le_rfl (Frame.initial Sum.inl)

private noncomputable def sortRight (b w : ℕ) : Frame (SortInputs b w) (Pins b w) :=
  phases b le_rfl (Frame.initial Sum.inr)

/-- Concrete Boolean network comparing the multisets of two word arrays. -/
noncomputable def compareFrame (b w : ℕ) : Frame (SortInputs b w) Unit :=
  (Crossing.parallelFrame (sortLeft b w) (sortRight b w)).step fun _ => same

private theorem sort_eq_iff (a c : Fin (2^b) → ℕ) :
    RAMSort.sort b true a = RAMSort.sort b true c ↔ (List.ofFn a).Perm (List.ofFn c) := by
  have ha := RAMSort.sort_perm b true a
  have hc := RAMSort.sort_perm b true c
  constructor
  · intro e
    rw [← e] at hc
    exact ha.symm.trans hc
  · intro e
    apply List.ofFn_injective
    apply ((ha.trans e).trans hc.symm).eq_of_pairwise' (r := (· ≤ ·))
    · exact List.pairwise_ofFn.mpr fun _ _ hij => RAMSort.sort_monotone _ _ hij.le
    · exact List.pairwise_ofFn.mpr fun _ _ hij => RAMSort.sort_monotone _ _ hij.le

/-- The frame accepts precisely equal multisets of the actual fixed-width words. -/
theorem compareFrame_eval (z : SortInputs b w → Bool) :
    (compareFrame b w).eval z () = true ↔
      (List.ofFn fun i : Fin (2^b) => value (fun j : Fin w => z (.inl (i,j)))).Perm
        (List.ofFn fun i : Fin (2^b) => value (fun j : Fin w => z (.inr (i,j)))) := by
  rw [compareFrame, Frame.step_eval, same_eval]
  simp only [Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr]
  have ha := phases_correct (Frame.initial (Sum.inl : Pins b w → SortInputs b w)) z
  have hc := phases_correct (Frame.initial (Sum.inr : Pins b w → SortInputs b w)) z
  simp only [Frame.initial_eval] at ha hc
  rw [← sort_eq_iff, ← ha, ← hc]
  constructor
  · intro h
    funext i
    exact congrArg value (funext fun j => h (i,j))
  · intro h i
    exact congrFun (value_injective w (congrFun h i.1)) i.2

/-- Two quadratic-depth sorting networks and a single linear scan suffice. -/
theorem compareFrame_size (b w : ℕ) : (compareFrame b w).size ≤
    2 * (b^2 * (2^b * (24*w+1))) + 10 * (2^b * w) + 2 := by
  have h₁ := phases_size b le_rfl (Frame.initial (Sum.inl : Pins b w → SortInputs b w))
  have h₂ := phases_size b le_rfl (Frame.initial (Sum.inr : Pins b w → SortInputs b w))
  have h₃ := Frame.step_size_le (Crossing.parallelFrame (sortLeft b w) (sortRight b w))
    (fun _ : Unit => same) (10 * Fintype.card (Pins b w) + 2) (fun _ => same_size)
  simp only [Crossing.parallelFrame_size, Fintype.card_unit, one_mul, Pins, Fintype.card_prod, Fintype.card_fin] at h₃
  simp only [Frame.initial_size, zero_add] at h₁ h₂
  change (sortLeft b w).size ≤ _ at h₁
  change (sortRight b w).size ≤ _ at h₂
  change (compareFrame b w).size ≤ _ at h₃
  omega

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryFrame.lean
section

/-! # Compiling a shared verifier frame into a Boolean network

The residue index frame computes one validity flag and all binary exponent differences.
Translate its gate list once and expose the same live outputs to the field evaluator.
An OR gate costs four AND/NOT gates by De Morgan's law. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryFrame

open ExactQuantumFactoring (BooleanNetwork)
open ExactQuantumFactoring.BooleanNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open VPVNP.VerifierNetwork (Frame)

private def gate {n : ℕ} : (g : Gate) → g.Bounded n → BooleanNetwork n 1
  | .const b, _ => constant b
  | .not j, h => (bit ⟨j,h⟩).bnot
  | .and j k, h => (bit ⟨j,h.1⟩).band (bit ⟨k,h.2⟩)
  | .or j k, h => (bit ⟨j,h.1⟩).bor (bit ⟨k,h.2⟩)

private theorem gate_eval {n : ℕ} (g : Gate) (h : g.Bounded n) (a : ℕ → Bool) :
    (gate g h).eval (fun i => a i) 0 = g.eval a := by
  cases g <;> simp [gate, Gate.eval]

private theorem gate_count {n : ℕ} (g : Gate) (h : g.Bounded n) :
    (gate g h).net.count ≤ 4 := by
  cases g <;> simp [gate]

private def push {n : ℕ} (g : Gate) (h : g.Bounded n) : BooleanNetwork n (n+1) :=
  (select id).pair (gate g h)

private theorem push_eval {n : ℕ} (g : Gate) (h : g.Bounded n) (a : ℕ → Bool) :
    (push g h).eval (fun i => a i) = fun j : Fin (n+1) => Function.update a n (g.eval a) j := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · simp only [push, eval_pair, Fin.append_left, eval_select, Function.comp_apply, id_eq,
      Fin.val_castAdd]
    exact (Function.update_of_ne (Nat.ne_of_lt i.isLt) _ _).symm
  · have hk : k = 0 := Subsingleton.elim ..
    subst k
    simp only [push, eval_pair, Fin.append_right, gate_eval, Fin.val_natAdd, Fin.val_zero,
      Nat.add_zero, Function.update_self]

private def gates (n : ℕ) : (gs : List Gate) → Ordered n gs →
    BooleanNetwork n (n + gs.length)
  | [], _ => select id
  | g :: gs, h =>
    let hs := (ordered_cons n g gs).mp h
    ((push g hs.1).comp (gates (n+1) gs hs.2)).rewire (Fin.cast (by simp; omega))

private theorem gates_eval (gs : List Gate) (n : ℕ) (h : Ordered n gs) (a : ℕ → Bool)
    (i : Fin (n+gs.length)) : (gates n gs h).eval (fun j => a j) i = run n gs a i := by
  induction gs generalizing n a with
  | nil => rfl
  | cons g gs ih =>
    simp only [gates, eval_rewire, Function.comp_apply, eval_comp, push_eval, run]
    exact ih _ _ _ _

private theorem gates_count (gs : List Gate) (n : ℕ) (h : Ordered n gs) :
    (gates n gs h).net.count ≤ 4*gs.length := by
  induction gs generalizing n with
  | nil => simp [gates]
  | cons g gs ih =>
    obtain ⟨hg,hs⟩ := (ordered_cons n g gs).mp h
    have := gate_count g hg
    have := ih (n+1) hs
    simp only [gates, count_rewire, count_comp, push, count_pair, count_select, zero_add,
      List.length_cons, Nat.mul_succ]
    omega

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- Compile a frame with named wires to one shared ordinal-indexed network. -/
def network (f : Frame σ τ) : BooleanNetwork (Fintype.card σ) (Fintype.card τ) :=
  (gates _ f.core.fragment.gates f.core.fragment.ordered).rewire f.core.wires

/-- The compiled network retains all named output values under the canonical wire numbering. -/
theorem network_eval (f : Frame σ τ) (x : σ → Bool) (i : τ) :
    (network f).eval (x ∘ (Fintype.equivFin σ).symm) (Fintype.equivFin τ i) = f.eval x i := by
  let a := inputEnv (x ∘ (Fintype.equivFin σ).symm)
  have hx : x ∘ (Fintype.equivFin σ).symm = fun i : Fin (Fintype.card σ) => a i := by
    funext j
    simp [a,inputEnv,j.isLt]
  unfold network
  rw [eval_rewire, Function.comp_apply, hx, gates_eval]
  rfl

/-- No gate is duplicated across frame outputs; at most four Boolean nodes suffice per gate. -/
theorem network_count (f : Frame σ τ) : (network f).net.count ≤ 4*f.size :=
  gates_count _ _ _

end ResidueEntryFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryInput.lean
section

/-! # Register inputs of the shared residue-entry verifier

The query supplies the three offset exponent vectors, the row and column basis indices,
and the gadget multiplicities. The guess supplies the interpolation grid and the final
threshold. All selections are from this same numbered tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryInput

open ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResidueIndex ResidueFourier ResidueEntryField ResidueBox

/-- Query bits. The Boolean selector labels the row address by false and the column by true. -/
abbrev Query (σ : Type*) (idx D : ℕ) (J : Type*) (m : ℕ) :=
  Raw σ idx ⊕ ((Bool × Fin (Nat.clog 2 D)) ⊕ J × Fin m)

/-- Guess bits. Each coordinate gets one extension-field word, followed by a threshold word. -/
abbrev Guess (σ : Type*) (d w b : ℕ) := (Option σ × Fin (d*w)) ⊕ Fin b

/-- Named wires of the joint query and guess. -/
abbrev Input (σ : Type*) (idx D : ℕ) (J : Type*) (m d w b : ℕ) :=
  Query σ idx D J m ⊕ Guess σ d w b

variable {σ J K : Type*} {idx D m d w b p : ℕ}

/-- Encode an in-range row or column in the minimal little-endian address width. -/
def addressWord (i : Fin D) : Fin (Nat.clog 2 D) → Bool :=
  fun j => (BitVec.ofNat (Nat.clog 2 D) i.val).getLsbD j.val

/-- Decoding the address bits gives the original table index, including for a singleton table. -/
theorem addressWord_value (i : Fin D) : value (addressWord i) = i.val := by
  unfold value addressWord
  rw [bitsValue_bits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact i.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two D)

/-- Serialize all fixed query fields, with multiplicities in little-endian order. -/
def encodeQuery (idx H m : ℕ) (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ) :
    Query σ idx D J m → Bool :=
  Sum.elim (encode idx H e μ k) (Sum.elim
    (fun (side,j) => addressWord (if side then col else row) j)
    (fun (j,i) => (δ j).testBit i.val))

/-- Serialize the guessed grid and threshold words. -/
def encodeGuess (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    Guess σ d w b → Bool := Sum.elim (fun (i,j) => grid i j) y

/-- Row or column address on the joint tape. -/
def addressWire (side : Bool) (j : Fin (Nat.clog 2 D)) : Input σ idx D J m d w b := .inl (.inr (.inl (side,j)))

/-- A bit of one guessed grid coordinate. -/
def gridWire (i : Option σ) (j : Fin (d*w)) : Input σ idx D J m d w b := .inr (.inl (i,j))

/-- A bit of the final threshold. -/
def thresholdWire (j : Fin b) : Input σ idx D J m d w b := .inr (.inr j)

/-- Number a named assignment by the finite equivalence used by the Boolean interpreter. -/
noncomputable def number {S : Type*} [Fintype S] (a : S → Bool) : Fin (Fintype.card S) → Bool :=
  a ∘ (Fintype.equivFin S).symm

/-- Zero-cost selection of named wires from a numbered input. -/
noncomputable def route {S : Type*} [Fintype S] {l : ℕ} (f : Fin l → S) :
    BooleanNetwork (Fintype.card S) l := select (Fintype.equivFin S ∘ f)

/-- Reading selected named wires commutes with numbering. -/
theorem route_eval {S : Type*} [Fintype S] {l : ℕ} (f : Fin l → S) (a : S → Bool) :
    (route f).eval (number a) = a ∘ f := by
  funext i
  simp [route,number]

/-- Named selections introduce no gates. -/
theorem route_count {S : Type*} [Fintype S] {l : ℕ} (f : Fin l → S) :
    (route f).net.count = 0 := rfl

variable [Fintype σ] [Fintype J]

local notation "Tape" => Input σ idx D J m d w b

private noncomputable def indexBit (q H width : ℕ) (pin : Out σ idx) :
    BooleanNetwork (Fintype.card Tape) 1 :=
  let raw (j : Fin (Fintype.card (Raw σ idx))) : Tape :=
    .inl (.inl ((Fintype.equivFin _).symm j))
  ((route raw).comp (ResidueEntryFrame.network (frame σ q H width idx))).rewire
    fun _ => Fintype.equivFin _ pin

private theorem indexBit_eval (q H width : ℕ) (pin : Out σ idx) (a : Tape → Bool) :
    (indexBit q H width pin).eval (number a) 0 =
      (frame σ q H width idx).eval (fun j => a (.inl (.inl j))) pin := by
  simp only [indexBit, eval_rewire, Function.comp_apply, eval_comp, route_eval]
  exact ResidueEntryFrame.network_eval (frame σ q H width idx) (fun j => a (.inl (.inl j))) pin

private theorem indexBit_count (q H width : ℕ) (pin : Out σ idx) :
    (indexBit (D := D) (J := J) (m := m) (d := d) (w := w) (b := b) q H width pin).net.count ≤
      4 * ResidueIndex.budget (Fintype.card (Option σ)) idx := by
  simp only [indexBit,count_rewire,count_comp,route_count,zero_add]
  exact (ResidueEntryFrame.network_count _).trans (Nat.mul_le_mul_left 4 (frame_size ..))

variable [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

private noncomputable def liftBit {n : ℕ} (w : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (v : BooleanNetwork n 1) : BooleanNetwork n (d*w) :=
  wordMux v (fieldConst n w B 1) (fieldConst n w B 0)

private theorem liftBit_value {n : ℕ} (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (v : BooleanNetwork n 1) (x : Fin n → Bool) :
    Represents B ((liftBit w B v).eval x) (if v.eval x 0 then 1 else 0) := by
  rw [liftBit,wordMux_eval]
  split <;> exact fieldConst_value hp B _ x

private theorem liftBit_count {n : ℕ} (B : Module.Basis (Fin d) (ZMod p) K)
    (v : BooleanNetwork n 1) :
    (liftBit w B v).net.count ≤ v.net.count + 2*(d*w*w) + 7*(d*w) := by
  rw [liftBit,wordMux_count]
  have := fieldConst_count (n := n) (w := w) B (1 : K)
  have := fieldConst_count (n := n) (w := w) B (0 : K)
  omega

/-- Each input of the single arithmetic entry circuit is read as a field register. The
old scalar slot is one because the gadget multiplicities provide the scalar separately. -/
noncomputable def fieldNet (q H width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (u : Fin D → K) : GadgetInput σ idx J m → BooleanNetwork (Fintype.card Tape) (d*w)
  | .inl (.inl i) => route (gridWire i)
  | .inl (.inr (.inl (i,j))) => liftBit w B (indexBit q H width (.inr (i,j)))
  | .inl (.inr (.inr t)) => Fin.cases (liftBit w B (indexBit q H width (.inl ())))
      (Fin.cases (fieldConst _ w B 1) (fun _ =>
        (route (addressWire false)).comp (ResidueEntryBasis.basisLookup w B u))) t
  | .inr (j,i) => liftBit w B (route fun _ => (.inl (.inr (.inr (j,i))) : Tape))

/-- Every arithmetic input has its required formal assignment under a decoded grid guess. -/
theorem fieldNet_represents (q H width : ℕ) (hp : p < 2^w)
    (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) (x : Option σ → Kˣ)
    (hx : ∀ i, Represents B (grid i) (x i : K)) (v : GadgetInput σ idx J m) :
    Represents B ((fieldNet q H width B u v).eval
      (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))))
      ((Sum.elim (queryAssignment q H width idx x (encode idx H e μ k) 1 (u row))
        (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) v) := by
  let a : Tape → Bool := Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y)
  have hidx (j : Out σ idx) : (indexBit q H width j).eval (number a) 0 =
      (frame σ q H width idx).eval (encode idx H e μ k) j := indexBit_eval ..
  rcases v with (i | (⟨i,j⟩ | t)) | ⟨j,i⟩
  · change Represents B ((route (gridWire i)).eval (number a)) (x i : K)
    rw [route_eval]; exact hx i
  · change Represents B ((liftBit w B (indexBit q H width (.inr (i,j)))).eval (number a))
      (if (frame σ q H width idx).eval (encode idx H e μ k) (.inr (i,j)) then 1 else 0)
    rw [← hidx]
    exact liftBit_value hp B _ _
  · fin_cases t
    · change Represents B ((liftBit w B (indexBit q H width (.inl ()))).eval (number a))
        (if (frame σ q H width idx).eval (encode idx H e μ k) (.inl ()) then 1 else 0)
      rw [← hidx]
      exact liftBit_value hp B _ _
    · exact fieldConst_value hp B 1 (number a)
    · change Represents B (((route (addressWire false)).comp _).eval (number a)) (u row)
      rw [eval_comp,route_eval]
      exact ResidueEntryBasis.basisLookup_at hp B u _ row (addressWord_value row)
  · let v : BooleanNetwork (Fintype.card Tape) 1 :=
      route fun _ => (.inl (.inr (.inr (j,i))) : Tape)
    change Represents B ((liftBit w B v).eval (number a))
      (if (δ j).testBit i.val then 1 else 0)
    have he : v.eval (number a) 0 = (δ j).testBit i.val := by unfold v; rw [route_eval]; rfl
    rw [← he]
    exact liftBit_value hp B _ _

/-- Accepted grid words supply precisely the decoded field registers of the query. -/
theorem fieldNet_represents_valid (q H width : ℕ) (hp : p < 2^w)
    (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) (x : Option σ → Kˣ)
    (hv : ∀ i, validLimbs p (limbWords d w (grid i)))
    (hx : ∀ i, (x i : K) = unpackScalar B (limbWords d w (grid i))) (v : GadgetInput σ idx J m) :
    Represents B ((fieldNet q H width B u v).eval
      (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))))
      ((Sum.elim (queryAssignment q H width idx x (encode idx H e μ k) 1 (u row))
        (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) v) :=
  fieldNet_represents q H width hp B u e μ k row col δ grid y x
    (fun i => hx i ▸ represents_unpack B _ (hv i)) v

/-- Gate bound for any one input register, with no field-cardinality enumeration. -/
def budget (h idx D d w : ℕ) : ℕ :=
  4*ResidueIndex.budget h idx + 2*(d*w*w) + 7*(d*w) +
    ResidueEntryBasis.lookupBudget D (d*w) (Nat.clog 2 D) (d*w)

/-- Binary selection of a grid word, index bit, field-basis element or multiplicity bit
costs at most the common polynomial input-register budget. -/
theorem fieldNet_count (q H width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (u : Fin D → K) (v : GadgetInput σ idx J m) :
    (fieldNet (w := w) (b := b) q H width B u v).net.count ≤ budget (Fintype.card (Option σ)) idx D d w := by
  have hb (j : Out σ idx) := indexBit_count (D := D) (J := J) (m := m) (d := d) (w := w)
    (b := b) q H width j
  let h := Fintype.card (Option σ)
  have hbit (j : Out σ idx) :
      (liftBit w B (indexBit (D := D) (J := J) (m := m) (d := d) (w := w) (b := b)
        q H width j)).net.count ≤ budget h idx D d w := by
    apply (liftBit_count B _).trans
    unfold budget; have := hb j; dsimp [h]; omega
  rcases v with (i | (⟨i,j⟩ | t)) | ⟨j,i⟩
  · exact Nat.zero_le _
  · exact hbit _
  · fin_cases t
    · exact hbit _
    · exact (fieldConst_count B 1).trans (by unfold budget; omega)
    · change ((route (addressWire false : _ → Tape)).comp _).net.count ≤ _
      rw [count_comp,route_count,zero_add]
      exact (ResidueEntryBasis.basisLookup_count B u).trans (by unfold budget; omega)
  · apply (liftBit_count B _).trans
    rw [route_count]; unfold budget; omega

/-- Polynomial dimensions and word widths give a polynomial input-register gate count. -/
theorem polynomiallyBounded_budget {h idx D d w : ℕ → ℕ} (hh : VPVNP.PolynomiallyBounded h)
    (hi : VPVNP.PolynomiallyBounded idx) (hD : VPVNP.PolynomiallyBounded D)
    (hd : VPVNP.PolynomiallyBounded d) (hw : VPVNP.PolynomiallyBounded w) :
    VPVNP.PolynomiallyBounded fun n => budget (h n) (idx n) (D n) (d n) (w n) := by
  let c := VPVNP.PolynomiallyBounded.const
  let dw := hd.mul hw
  let lookup := dw.mul ((hD.mul ((((c 97).mul hD.clog).add dw).add (c 26))).add (c 1))
  exact ((((c 4).mul (ResidueIndex.polynomiallyBounded_budget hh hi)).add
    ((c 2).mul (dw.mul hw))).add ((c 7).mul dw)).add lookup

end ResidueEntryInput

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryInputWidths.lean
section

/-! # Widths and multiplicity of the residue query and guess tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryInput

open ResidueFourier ResidueEntryField ExactQuantumFactoring

variable {σ J : Type*} {idx D m d w b : ℕ}

/-- The fixed input consists of three offset exponent vectors, two addresses and the
gadget multiplicity words. -/
theorem query_card [Fintype σ] [Fintype J] :
    Fintype.card (Query σ idx D J m) =
      3*(Fintype.card (Option σ)*idx) + 2*Nat.clog 2 D + Fintype.card J*m := by
  simp [Query,ResidueIndex.Raw,Nat.add_assoc]

/-- The guess uses exactly one binary field register per coordinate and one threshold. -/
theorem guess_card [Fintype σ] :
    Fintype.card (Guess σ d w b) = Fintype.card (Option σ)*(d*w)+b := by
  simp [Guess]

/-- Exact arity of the shared entry verifier. -/
theorem input_card [Fintype σ] [Fintype J] :
    Fintype.card (Input σ idx D J m d w b) =
      (3*(Fintype.card (Option σ)*idx) + 2*Nat.clog 2 D + Fintype.card J*m) +
      (Fintype.card (Option σ)*(d*w)+b) := by
  unfold Input
  rw [Fintype.card_sum, query_card, guess_card]

/-- The private named tape enumerates every tuple of candidate limb words and every
threshold word exactly once, including invalid candidates rejected by the grid guard. -/
def guessEquiv (σ : Type*) (d w b : ℕ) :
    (Guess σ d w b → Bool) ≃ ((Option σ → LimbWords d w) × Fin (2^b)) :=
  let grid := (Equiv.curry _ _ _).trans ((Equiv.refl _).arrowCongr (limbWords d w))
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (grid.prodCongr ((bitsEquiv b).trans BitVec.equivFin.toEquiv))

/-- The guess equivalence on an encoded tuple performs ordinary little-endian decoding. -/
theorem guessEquiv_encodeGuess (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    guessEquiv σ d w b (encodeGuess grid y) =
      (fun i => limbWords d w (grid i), ⟨value y,(bitsValue y).isLt⟩) := rfl

/-- The inverse of the guess equivalence selects the binary representation of each limb
word and of the threshold. -/
theorem guessEquiv_symm (z : Option σ → LimbWords d w) (y : Fin (2^b)) :
    (guessEquiv σ d w b).symm (z,y) =
      encodeGuess (fun i => (limbWords d w).symm (z i))
        (((bitsEquiv b).trans BitVec.equivFin.toEquiv).symm y) := rfl

end ResidueEntryInput

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryOutput.lean
section

/-! # Output wiring of the variable residue-entry verifier

A common input tape carries the queried column, a multiplicative grid tuple and
the final threshold word. The output circuit reads the column's linear form
from its advised basis table, rejects noncanonical and zero grid coordinates,
and tests the threshold against the resulting prime-field representative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryOutput

open ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResidueEntryField ResidueEntryFieldGrid ResidueEntryInput ResidueFourier ResidueBox
open scoped Classical

variable {σ J K : Type*} [Fintype σ] [Fintype J] {idx D m d w b p : ℕ}
local notation "Tape" => Input σ idx D J m d w b

/-- A grid tuple is accepted only if all limb vectors encode nonzero field elements. -/
noncomputable def valid (p : ℕ) : BooleanNetwork (Fintype.card Tape) 1 :=
  gridGuard p fun i => route (gridWire ((Fintype.equivFin (Option σ)).symm i))

/-- Every grid coordinate, including the Laurent parameter, is checked. -/
theorem valid_eval (hp : p < 2^w) (query : Query σ idx D J m → Bool)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    (valid p).eval (number (Sum.elim query (encodeGuess grid y))) 0 = true ↔
      ∀ i, validLimbs p (limbWords d w (grid i)) := by
  rw [valid,gridGuard_eval hp]
  simp only [route_eval]
  have read (i : Option σ) : Sum.elim query (encodeGuess grid y) ∘ gridWire i = grid i := rfl
  simp only [read]
  constructor
  · intro h i
    simpa only [Equiv.symm_apply_apply] using h (Fintype.equivFin _ i)
  · intro h i
    exact h _

/-- The grid guard checks a polynomial number of binary limbs. -/
theorem valid_count (p : ℕ) :
    (valid (σ := σ) (idx := idx) (D := D) (J := J) (m := m) (d := d) (w := w) (b := b) p).net.count ≤
      Fintype.card (Option σ)*((d*(49*w+9)+d*(49*w+12)+3)+1)+1 := by
  exact (gridGuard_count (p := p) _ 0 (fun _ => le_rfl)).trans_eq (by simp)

/-- Final threshold word as supplied by the private guess. -/
noncomputable def yNet : BooleanNetwork (Fintype.card Tape) b := route thresholdWire

/-- Reading the threshold costs zero gates. -/
theorem yNet_count : (yNet (σ := σ) (idx := idx) (D := D) (J := J) (m := m)
    (d := d) (w := w) (b := b)).net.count = 0 := rfl

/-- The threshold reads all bits in their incoming little-endian order. -/
theorem yNet_eval (query : Query σ idx D J m → Bool)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    yNet.eval (number (Sum.elim query (encodeGuess grid y))) = y := by
  rw [yNet,route_eval]
  rfl

variable [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

/-- Feed the raw column address followed by the terminal register to the
advised table of prime-field coordinate functionals. -/
noncomputable def project (width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) : BooleanNetwork (Fintype.card (Input σ idx D J m d width b)+d*width) width :=
  let T := Input σ idx D J m d width b
  let column := select fun j => ((Fintype.equivFin T) (addressWire true j)).castAdd (d*width)
  let register := select (Fin.natAdd (Fintype.card T))
  (column.pair register).comp (ResidueEntryBasis.projectionLookup _ width B π)

/-- The linear functional selected from the tape is exactly the queried column's
functional on the represented field register. -/
theorem project_eval (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) (H : ℕ) (e μ k : Exponent σ)
    (row col : Fin D) (δ : J → ℕ) (grid : Option σ → Fin (d*w) → Bool)
    (y : Fin b → Bool) (z : Fin (d*w) → Bool) (a : K) (hz : Represents B z a) :
    value ((project (idx := idx) (m := m) w B π).eval (Fin.append
      (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))) z)) =
        (π col a).val := by
  let tape : Tape → Bool := Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y)
  let f := Fin.append (number tape) z
  have left : f ∘ (fun j => ((Fintype.equivFin Tape) (addressWire true j)).castAdd (d*w)) =
      addressWord col := by
    funext j
    simp only [f,Function.comp_apply,Fin.append_left,number,Equiv.symm_apply_apply]
    rfl
  have right : f ∘ Fin.natAdd (Fintype.card Tape) = z := funext (fun _ => Fin.append_right ..)
  change value ((project w B π).eval f) = _
  rw [project,eval_comp,eval_pair,eval_select,eval_select,left,right]
  exact ResidueEntryBasis.projectionLookup_at (Nat.le_pow_clog Nat.one_lt_two _) hp B π
    _ col (addressWord_value col) z a hz

/-- The routing before the projection table adds no gates. -/
theorem project_count (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) :
    (project (σ := σ) (idx := idx) (J := J) (m := m) (b := b) w B π).net.count ≤
      ResidueEntryBasis.lookupBudget D w (Nat.clog 2 D) (w+d*(w+limbCost w+limbCost w)) := by
  simpa only [project,count_comp,count_pair,count_select,zero_add] using
    ResidueEntryBasis.projectionLookup_count (r := Nat.clog 2 D) (w := w) B π

end ResidueEntryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryOutputEvaluation.lean
section

/-! # Acceptance of the binary residue-entry verifier on every raw guess -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryOutput

open ExactQuantumFactoring BooleanNetwork BitArithmetic VPVNP
open ResidueEntryInput ResidueEntryField ResidueEntryVerifierCore ResidueFourier ResidueBox
open scoped Classical

variable {σ J ι E K : Type*} [Fintype σ] [Fintype J] [Fintype ι]
  [Field E] [Field K] [Fintype K] {idx D m d w b p gates : ℕ}
  [Fact p.Prime] [Algebra (ZMod p) K]

/-- For fixed query data and arbitrary binary guesses, the common verifier
accepts exactly when the final word is below the projected interpolation
summand. Out-of-range limbs and zero grid points give value zero. -/
theorem build_eval_scalar (hp : p < 2^w) (hb : b ≤ w) (B : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →+* K) (basis : Fin D → E) (π : Fin D → K →ₗ[ZMod p] ZMod p)
    (C : Circuit K (GadgetInput σ idx J m) gates) (q H width : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (a : E)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (hc : ∀ x : Option σ → Kˣ, C.eval id
        (Sum.elim (queryAssignment q H width idx x (ResidueIndex.encode idx H e μ k) 1 (φ (basis row)))
          (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) =
        pathSummand φ q g a (basis row) e μ k x)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    (build B hp C (fieldNet q H width B (φ ∘ basis)) (valid p) yNet (project w B π)).eval
        (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))) = true ↔
      value y < (packedValue B (fun x => π col
        (pathSummand φ q g a (basis row) e μ k x))
        (fun i => limbWords d w (grid i))).val := by
  let query := encodeQuery idx H m e μ k row col δ
  let raw := number (Sum.elim query (encodeGuess grid y))
  let inputs := fieldNet (σ := σ) (idx := idx) (J := J) (m := m) (w := w) (b := b) q H width B (φ ∘ basis)
  let C' := build B hp C inputs (valid p) yNet (project w B π)
  let f (x : Option σ → Kˣ) : GadgetInput σ idx J m → K := Sum.elim
    (queryAssignment q H width idx x (ResidueIndex.encode idx H e μ k) 1 (φ (basis row)))
    (fun (j,i) => if (δ j).testBit i.val then (1 : K) else 0)
  let R (x : Option σ → Kˣ) := pathSummand φ q g a (basis row) e μ k x
  let limbs (i : Option σ) := limbWords d w (grid i)
  have guard := valid_eval hp query grid y
  have hg (hv : ∀ i, validLimbs p (limbs i)) (x : Option σ → Kˣ)
      (hx : ∀ i, (x i : K) = unpackScalar B (limbs i)) :
      C'.eval raw = true ↔ value y < (π col (R x)).val := by
    have hh := build_eval B hp hb C inputs (valid p) yNet (project w B π) raw (f x) (π col (R x))
      (fun _ => fieldNet_represents_valid q H width hp B (φ ∘ basis) e μ k row col δ grid y x hv hx)
      (fun _ z hz => (project_eval hp B π H e μ k row col δ grid y z _ hz).trans
        (congrArg (fun a => (π col a).val) (hc x)))
    rw [yNet_eval query grid y] at hh
    exact hh.trans (and_iff_right (guard.mpr hv))
  change C'.eval raw = true ↔ value y < (packedValue B (fun x => π col (R x)) limbs).val
  rw [packedValue]
  split
  next hv => exact hg hv _ (fun _ => rfl)
  next hv =>
    have h := build_eval B hp hb C inputs (valid p) yNet (project w B π) raw
      (fun _ => 0) 0 (fun ok => (hv (guard.mp ok)).elim) (fun ok => (hv (guard.mp ok)).elim)
    exact h.trans (by simp)

/-- Specialization to the product of gadget values specified by their multiplicity words. -/
theorem build_eval_packed (hp : p < 2^w) (hb : b ≤ w) (B : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →+* K) (basis : Fin D → E) (π : Fin D → K →ₗ[ZMod p] ZMod p)
    (C : Circuit K (GadgetInput σ idx J m) gates) (q H width : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (gadgets : J → E)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (hc : ∀ x : Option σ → Kˣ, C.eval id
        (Sum.elim (queryAssignment q H width idx x (ResidueIndex.encode idx H e μ k) 1 (φ (basis row)))
          (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) =
        pathSummand φ q g (∏ j, gadgets j^δ j) (basis row) e μ k x)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    (build B hp C (fieldNet q H width B (φ ∘ basis)) (valid p) yNet (project w B π)).eval
        (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))) = true ↔
      value y < (packedValue B (fun x => π col
        (pathSummand φ q g (∏ j, gadgets j^δ j) (basis row) e μ k x))
        (fun i => limbWords d w (grid i))).val :=
  build_eval_scalar hp hb B φ basis π C q H width g (∏ j, gadgets j^δ j) e μ k row col δ hc grid y

end ResidueEntryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMBoard.lean
section

/-!
# Wiring external pins and unshifted team tallies to the residue verifier

The physical pin fields and tally words are little-endian. The Laurent
preprocessor expects three high-bit-first offset words. The only arithmetic
in this wiring adds the advised box radius to each parameter multiplicity
using a bit adder at the full index width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Board

open Diagonal ResidueEntryInput ResidueEntryField ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResiduePins ResidueBox VPVNP.RAMSerialization
open scoped Classical

/-- The row and column pin fields and the team's serialized parameter and gadget tallies. -/
abbrev Physical (h pin tally : ℕ) (J : Type*) :=
  (Bool × Fin ((h+2)*pin)) ⊕ ((Fin h ⊕ J) × Fin tally)

variable {h pin tally idx m D H : ℕ} {J G : Type*} [Fintype J] [Fintype G]

set_option maxHeartbeats 2000000

local notation "BoardTape" => Physical h pin tally J ⊕ G
local notation "Net" => BooleanNetwork (Fintype.card BoardTape)

/-- The actual public bits are packed pin fields and unsigned team tallies.
There is no tally for the distinguished time coordinate. -/
def physicalInput (row col : Fin ((h+2)*pin) → Bool) (μ : Fin h → ℕ) (δ : J → ℕ) :
    Physical h pin tally J → Bool :=
  Sum.elim (fun (side,j) => (if side then col else row) j)
    (fun (t,j) => (Sum.elim μ δ t).testBit j.val)

/-- Pin field zero holds the basis address, field one the time exponent. -/
def exponentField : Option (Fin h) → Fin (h+2)
  | none => 1
  | some j => j.succ.succ

/-- A physical packed pin selected from the joint input. -/
noncomputable def pinBits (side : Bool) : Net ((h+2)*pin) :=
  route (fun j => (.inl (.inl (side,j)) : BoardTape))

/-- A physical tally word selected from the joint input. -/
noncomputable def tallyBits (tag : Fin h ⊕ J) : Net tally :=
  route (fun j => (.inl (.inr (tag,j)) : BoardTape))

/-- The shifted unsigned multiplier at index width. Its time-coordinate power is zero. -/
noncomputable def offsetNet (idx H : ℕ) (i : Option (Fin h)) : Net idx :=
  match i with
  | none => literal _ idx H
  | some j => ((((tallyBits (.inl j)).comp (resizeWord tally idx)).pair (literal _ idx H)).comp (add idx))

/-- Select one bit of an already computed shared word. -/
def pick {n k : ℕ} (A : BooleanNetwork n k) (i : Fin k) : BooleanNetwork n 1 :=
  A.rewire (fun _ => i)

/-- A complete joint verifier input bit, routed from the physical packet.
Taking a bit after resizing zero-extends small fields and reverses the
exponent words to the preprocessor's high-bit-first convention. -/
noncomputable def queryBit (H : ℕ) : (Query (Fin h) idx D J m ⊕ G) → Net 1
  | .inl (.inl (tag,i,j)) =>
    if tag = 1 then pick (offsetNet idx H i) j.rev
    else pick (((pinBits (tag != 0)).comp (Pins.field (exponentField i))).comp
      (resizeWord pin idx)) j.rev
  | .inl (.inr (.inl (side,j))) =>
    pick (((pinBits side).comp (Pins.field 0)).comp (resizeWord pin (Nat.clog 2 D))) j
  | .inl (.inr (.inr (l,j))) => pick ((tallyBits (.inr l)).comp (resizeWord tally m)) j
  | .inr g => bit (Fintype.equivFin BoardTape (.inr g))

private theorem resizeBit {n a k : ℕ} (A : BooleanNetwork n a) (x : Basis n) (j : Fin k) :
    ((A.comp (resizeWord a k)).eval x j) = (value (A.eval x)).testBit j.val := by
  rw [eval_comp, ← bitsValue_bit ((resizeWord a k).eval (A.eval x)) j,resizeWord_value,BitVec.getLsbD_setWidth]
  simp [value,BitVec.getLsbD,j.isLt]

private theorem offset_value (H : ℕ) (i : Option (Fin h)) (row col : Fin ((h+2)*pin) → Bool)
    (μ : Fin h → ℕ) (δ : J → ℕ) (guess : G → Bool) (hm : ∀ j, μ j < 2^tally)
    (b : Fin idx) :
    (offsetNet idx H i).eval (number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)) b =
      ((i.elim 0 μ) + H).testBit b.val := by
  cases i with
  | none =>
    rw [offsetNet,literal,← bitsValue_bit ((wordConstant _).eval _) b,wordConstant_eval]
    simp only [BitVec.getLsbD_ofNat, b.isLt, decide_true, Bool.true_and, Option.elim_none, zero_add]
  | some j =>
    let x := number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)
    have hv : value ((tallyBits (.inl j)).eval x) = μ j := by
      change value ((route _).eval (number _)) = _
      rw [route_eval]
      exact bitsValue_ofFn ⟨μ j,hm j⟩
    rw [offsetNet,eval_comp,eval_pair,add_correct,leftWord_append,rightWord_append,eval_comp,resizeWord_value,
      literal,wordConstant_eval,BitVec.getLsbD,BitVec.toNat_add,
      BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    change (((value ((tallyBits (.inl j)).eval x)) % 2^idx + H % 2^idx) % 2^idx).testBit b.val = _
    rw [hv, ← Nat.add_mod, Nat.testBit_mod_two_pow]
    simp

private theorem pin_field_val (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i : Index (Fin D) (Fin h) H) (f : Fin (h+2)) :
    value ((Pins.field f).eval ((boxPinCodec h hβ hH).encode i)) = (pinWords hβ hH i f).val := by
  rw [Pins.field_value]
  exact congrArg (fun z : Fin (h+2) → VPVNP.BurstRAM.Word pin => (z f).val)
    ((arrayBits (h+2) pin).symm_apply_apply _)

/-- On actual pin words and unsigned tally bits, each selected wire has the
exact value used in the residue coefficient formula. -/
theorem queryBit_value (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i j : Index (Fin D) (Fin h) H) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool)
    (t : Query (Fin h) idx D J m ⊕ G) :
    let raw := physicalInput (tally := tally) ((boxPinCodec h hβ hH).encode i) ((boxPinCodec h hβ hH).encode j) μ δ
    (queryBit H t).eval (number (Sum.elim raw guess)) 0 =
      Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess t := by
  intro raw
  rcases t with (⟨tag,l,b⟩ | (⟨side,b⟩ | ⟨k,b⟩)) | g
  · by_cases one : tag = 1
    · rw [queryBit, ite_eq_left one]
      change (offsetNet idx H l).eval (number (Sum.elim raw guess)) b.rev = _
      rw [offset_value H l _ _ _ _ guess hm b.rev]
      cases l <;> simp [ResidueIndex.encode,encodeQuery,one,parameterShift,Fin.rev,Nat.sub_sub,Nat.add_comm]
      congr 1; omega
    · rw [queryBit, ite_eq_right one]
      change ((_ : Net pin).comp (resizeWord pin idx)).eval _ b.rev = _
      rw [resizeBit,eval_comp,pinBits,route_eval]
      by_cases zero : tag = 0
      · have bits : (Sum.elim raw guess ∘ fun k => Sum.inl (Sum.inl (tag != 0,k))) =
            (boxPinCodec h hβ hH).encode i := by funext k; simp [raw,physicalInput,zero]
        rw [bits,pin_field_val hβ hH i]
        cases l <;> simp [encodeQuery,ResidueIndex.encode,zero,pinWords,exponentField,Fin.rev,Nat.sub_sub,Nat.add_comm]
      · have bits : (Sum.elim raw guess ∘ fun k => Sum.inl (Sum.inl (tag != 0,k))) =
            (boxPinCodec h hβ hH).encode j := by funext k; simp [raw,physicalInput,zero]
        rw [bits,pin_field_val hβ hH j]
        cases l <;> simp [encodeQuery,ResidueIndex.encode,zero,one,pinWords,exponentField,Fin.rev,Nat.sub_sub,Nat.add_comm]
  · change ((_ : Net pin).comp (resizeWord pin (Nat.clog 2 D))).eval _ b = _
    rw [resizeBit,eval_comp,pinBits,route_eval]
    cases side <;> simp [raw,physicalInput,Function.comp_def,pin_field_val hβ hH,encodeQuery,
      addressWord, pinWords, -BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
  · change ((_ : Net tally).comp (resizeWord tally m)).eval _ b = _
    rw [resizeBit,tallyBits,route_eval]
    have hv := bitsValue_ofFn (⟨δ k,hd k⟩ : Fin (2^tally))
    rw [show value (Sum.elim raw guess ∘ fun z => Sum.inl (Sum.inr (Sum.inr k,z))) = δ k from hv]
    rfl
  · simp [queryBit,number]

end DiagonalResidueRAM.Board

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedChoiceMux.lean
section

/-! # Reading dynamically selected words from finite candidate banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedChoiceMux

open VPVNP.VerifierNetwork (Expr)
open BinPackingGames.Foundations.Complexity.CookLevin

/-- A value selected by one common one-hot flag per candidate. -/
def read {σ : Type*} {m : ℕ} (flag value : Fin m → σ) : Expr σ :=
  StatementCircuit.Expr.disjoin ((List.finRange m).map fun j => .and (.input (flag j)) (.input (value j)))

theorem read_size {σ : Type*} {m : ℕ} (flag value : Fin m → σ) : (read flag value).size ≤ 4*m+1 := by
  apply (StatementCircuit.Expr.size_disjoin_le _ 3 ?_).trans_eq (by simp [Nat.mul_comm])
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  rfl

theorem read_eval {σ : Type*} {m : ℕ} (flag value : Fin m → σ) (x : σ → Bool)
    (j : Fin m) (h : ∀ i, x (flag i) = true ↔ i = j) : (read flag value).eval x = x (value j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [read,StatementCircuit.Expr.eval_disjoin_true,List.mem_map,List.mem_finRange,true_and,
    exists_exists_eq_and,StatementCircuit.Expr.eval,Bool.and_eq_true,h,exists_eq_left]

end PackedChoiceMux

end BorderVNP
end Computability
end OAI

end
