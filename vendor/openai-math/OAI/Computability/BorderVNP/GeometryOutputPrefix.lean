-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.ResiduePinsQuantitative
import OAI.Computability.BorderVNP.ResidueEntryBasis
import OAI.Computability.BorderVNP.ResidueEntryReaderExtension
import OAI.Computability.BorderVNP.SignedVerifier
import OAI.Computability.BorderVNP.TransmissionStartupArena
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.DiagonalNativeBroadcastUnit
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.ResidueEntryBudgetFamily
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.PackedChoiceMux

-- OAI/Computability/BorderVNP/ResiduePinRates.lean
section

/-!
# Binary widths on the actual selected residue box

One bound on the coordinate count and on the binary lengths of the scalar
field, input degree and total chart degree suffices for the box addresses,
the Cartier power and the finite interpolation field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueRates

open Branch ResidueBox ResiduePins VPVNP

/-- Bit bound for the chosen extraction power on inputs with common size ceiling M. -/
def powerBits (M : ℕ) :=
  let b := 2*M+7
  let c := ((b+2)*(4*(M+3))+2)*(M+1)
  M+(c+b)+c*M

/-- Bit and dimension ceiling for the interpolation field, the power and the box. -/
def gridBits (M : ℕ) := powerBits M + 2*M + 8

theorem polynomiallyBounded_gridBits : PolynomiallyBounded gridBits := by
  let n := PolynomiallyBounded.id
  let k := PolynomiallyBounded.const
  have b := ((k 2).mul n).add (k 7)
  have c := (((b.add (k 2)).mul ((k 4).mul (n.add (k 3)))).add (k 2)).mul (n.add (k 1))
  exact (((n.add (c.add b)).add (c.mul n)).add ((k 2).mul n)).add (k 8)

/-- The padded pin has `h+2` fields of `M+6` bits. The same numerical ceiling
also bounds the binary lengths of the interpolation interval and its field. -/
theorem chart_bit_bounds {h L S card q D N M : ℕ} (hh : h ≤ M) (hL : L ≤ 2^M)
    (hS : S ≤ 2^M) (hE : card ≤ 2^M) (hD : D ≤ M)
    (hq : q ≤ card * max (chartBoxPoleBudget h (radius L S) S) 1)
    (hN : N ≤ card * ((q-1)*S+1)) :
    let H := radius L S
    let width := (q-1)*S
    D ≤ 2^(M+6) ∧ 2*H < 2^(M+6) ∧
      Nat.clog 2 q ≤ powerBits M ∧ Nat.clog 2 H ≤ gridBits M ∧
      Nat.clog 2 width ≤ gridBits M ∧ Nat.clog 2 N ≤ gridBits M ∧
      (h+2)*(M+6) ≤ (M+2)*(M+6) := by
  intro H width
  have hm : M ≤ 2^M := (Nat.lt_two_pow_self : M < 2^M).le
  have hp : 0 < 2^M := pow_pos (by decide) _
  have hH : H ≤ 2^(M+4) := by
    dsimp only [H, radius]
    rw [pow_add]
    omega
  have hdeg : boxEliminantInputDegree h H S ≤ 2^(2*M+7) := by
    dsimp only [boxEliminantInputDegree]
    have ha : h*H ≤ 2^M * 2^(M+4) := Nat.mul_le_mul (hh.trans hm) hH
    have hs : 2^M ≤ 2^M * 2^M := Nat.le_mul_of_pos_right _ hp
    rw [two_mul, pow_add, pow_add]
    rw [pow_add] at ha hH
    norm_num only [Nat.reducePow] at ha hH ⊢
    rw [← Nat.mul_assoc] at ha
    omega
  have hb := chart_box_pin_power_bits hE hdeg hq
  have hq' : Nat.clog 2 q ≤ powerBits M := by
    dsimp only [powerBits]
    apply hb.trans
    gcongr
  have hQ : q ≤ 2^powerBits M := (Nat.le_pow_clog (by decide) q).trans (Nat.pow_le_pow_right (by decide) hq')
  have hw : width ≤ 2^(powerBits M + M) := by
    rw [pow_add]
    exact Nat.mul_le_mul ((Nat.sub_le ..).trans hQ) hS
  have hN' : N ≤ 2^(powerBits M+2*M+1) := by
    have hw1 : width+1 ≤ 2^(powerBits M+M+1) := by
      rw [pow_succ]
      have : 0 < 2^(powerBits M+M) := pow_pos (by decide) _
      omega
    have hn := hN.trans (Nat.mul_le_mul hE hw1)
    rw [← pow_add] at hn
    convert hn using 1
    congr 1
    omega
  have h6 : M+6 ≤ gridBits M := by unfold gridBits; omega
  have hd6 := hD.trans (hm.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show M ≤ M+6 by omega)))
  have ht6 : 2*H < 2^(M+6) := by
    rw [pow_add] at hH ⊢
    omega
  refine ⟨hd6,ht6,hq', (Nat.clog_le_of_le_pow hH).trans (by omega),?_,?_, Nat.mul_le_mul_right _ (by omega)⟩
  · exact (Nat.clog_le_of_le_pow hw).trans (by unfold gridBits; omega)
  · exact (Nat.clog_le_of_le_pow hN').trans (by unfold gridBits; omega)

end ResidueRates

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueStagedRates.lean
section

/-!
# One uniform bound on the actual staged residue-entry circuit

The binary power cutoff is the one proved on the nonsingular branch.
The advised circuit is chosen before either live pin, the monomial tally,
the coefficient tally and the guess path. Its cost includes physical input
bits, guess bits, Boolean gates, delivered binary literals and native ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueRates

open Branch ResidueBox ResidueEntryInput ResidueEntryBudget ResidueIndex
open DiagonalResidueRAM VPVNP

/-- The staged native reader of Lemma 10.1, with one absolute polynomial
resource bound simultaneously over all finite fields, charts and later inputs.
The same preselected Cartier power is used throughout. -/
theorem uniform_staged_reader :
    ∃ A C : ℕ, ∀ {E J : Type*} [Field E] [Fintype E] [Fintype J]
      (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E] {D h : ℕ}
      (B : Module.Basis (Fin D) (ZMod p) E) (g : Fin h → MvPolynomial (Option (Fin h)) E)
      (gadgets : J → E) (q L size m tally word M : ℕ) (hq : 0 < q),
      let S := ∑ i, (g i).totalDegree
      let H := radius L S
      let width := (q-1)*S
      let pin := M+6
      h ≤ M → L ≤ 2^M → S ≤ 2^M → Fintype.card E ≤ 2^M →
      size ≤ M → Fintype.card J ≤ M → m ≤ M → tally ≤ M → word ≤ M →
      q ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 →
      (∀ i, circuitSize (g i) ≤ size) →
      ∃ (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin), ∃ N ≤ Fintype.card E*(width+1),
      ∃ d ≤ Nat.clog 2 N, ∃ k,
        let x : ReaderSizes := ⟨h,size,Fintype.card J,m,pin,tally,D,d,word,p,q,H,width,N⟩
        x.stagedCharge k ≤ A*(M+1)^C ∧ ∃ circuit,
          StagedEntries (Guess (Fin h) d (Nat.clog 2 p+1) (Nat.clog 2 p))
            B q H hq hβ hH g gadgets m tally (k := k) circuit := by
  obtain ⟨a,c,select⟩ := uniform_reader_charge
  have bound := (PolynomiallyBounded.const a).mul
    ((polynomiallyBounded_gridBits.add (PolynomiallyBounded.const 1)).pow c)
  obtain ⟨A,C,hAC⟩ := bound.exists_global_bound
  refine ⟨A,C,?_⟩
  intro E J _ _ _ p _ _ _ D h B g gadgets q L size m tally word M hq S H width pin
    hh hL hS hE hsize hlabels hm ht hw hpower hg
  have hD := (ResidueEntryField.dimensions_le B hE).1
  obtain ⟨hβ,hH,-⟩ := chart_bit_bounds (N := 0) hh hL hS hE hD hpower (Nat.zero_le _)
  obtain ⟨N,hN,_,d,_,hd,hp,k,hk,circuit,entry⟩ :=
    exists_staged_over_base B q H size m tally hq hβ hH g hg gadgets
  let x : ReaderSizes := ⟨h,size,Fintype.card J,m,pin,tally,D,d,word,p,q,H,width,N⟩
  have hgate : k ≤ x.boardGates := by
    simpa only [ReaderSizes.boardGates, ReaderSizes.namedBits, ReaderSizes.guessBits,
      queryWidth, guessWidth, x, input_card, Fintype.card_option, Fintype.card_fin] using hk
  obtain ⟨_,_,hqbits,hHbits,hwidth,hNbits,_⟩ := chart_bit_bounds hh hL hS hE hD hpower hN
  have hpin : pin ≤ gridBits M := by dsimp only [pin,gridBits]; omega
  have hM : M ≤ gridBits M := (Nat.le_add_right M 6).trans hpin
  have hn {a} (ha : Nat.clog 2 a ≤ gridBits M) : a ≤ 2^gridBits M :=
    (Nat.le_pow_clog (by decide) a).trans (Nat.pow_le_pow_right (by decide) ha)
  have hq' : Nat.clog 2 q ≤ gridBits M := hqbits.trans (by unfold gridBits; omega)
  have hcharge := select x (gridBits M) (hh.trans hM) (hsize.trans hM) (hlabels.trans hM)
    (hm.trans hM) hpin (ht.trans hM) (hD.trans hM) (hd.trans hNbits) (hw.trans hM)
    (hp.trans (hn hNbits)) (hn hq') (hn hHbits) (hn hwidth) (hn hNbits)
  exact ⟨hβ,hH,N,hN,d,hd,k,(stagedCharge_le hgate).trans (hcharge.trans (hAC M)),circuit,entry⟩

end ResidueRates

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionJointRate.lean
section

/-! # Uniform startup and common-prefix charges for the stretched batch in §11

The binary packet contains the residue board, its query addresses, the 81 scalar
extension words and the distinguished live index. The common physical prefix gains
one branch bit and one subtotal field for every team and every coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM ResidueRates Diagonal Filter

/-- Number of new broadcast bits for the mode and all teams' rectangular count vectors. -/
def subtotalPrefix (teams : ℕ) (x : ReaderSizes) := 1+teams*((x.h+x.labels)*x.tally)

/-- Bits and native ticks of the physical startup, native matrix reader, and common
subtotal fields are bounded by a polynomial in the staged-reader charge and team count. -/
theorem ReferencePacket.staged_budget {g v : ℕ} (teams : ℕ) (x : ReaderSizes)
    (base entry : ℕ) (c : BooleanTranscript.Circuit (Fin x.publicBits ⊕ Fin v) g)
    (src : Fin x.publicBits → ℕ) (extension : Fin 81 → Word x.word)
    (star : Fin ((x.h+2)*x.pin) → Bool) :
    let p := ReferencePacket.ofCircuit base entry c src extension star
    p.bits.length + jointBudget p.bits.length x.word + x.stagedCharge g + subtotalPrefix teams x ≤
      10000*(teams+1)*(x.stagedCharge g+1)^2 := by
  intro p
  let C := x.stagedCharge g
  have paid := ReferencePacket.joint_charge_le base entry c src extension star
  change jointBudget p.bits.length x.word + p.bits.length ≤
    4096*(x.word+1)*(g+x.publicBits+(x.h+2)*x.pin+1) at paid
  have hg : g+x.publicBits ≤ C := by dsimp [C,ReaderSizes.stagedCharge]; omega
  have hp : (x.h+2)*x.pin ≤ x.publicBits := by dsimp only [ReaderSizes.publicBits]; omega
  have hh : (x.h+x.labels)*x.tally ≤ x.publicBits := by dsimp only [ReaderSizes.publicBits]; omega
  have hw : x.word ≤ C := by
    have sq := Nat.le_self_pow (by decide : 2 ≠ 0) (x.publicBits+x.guessBits+g+x.word+1)
    dsimp [C,ReaderSizes.stagedCharge]
    omega
  have pm : 4096*(x.word+1)*(g+x.publicBits+(x.h+2)*x.pin+1) ≤ 8192*(C+1)^2 := by
    calc
      _ ≤ 4096*(C+1)*(2*(C+1)) := by gcongr; omega
      _ = _ := by ring
  have ct : teams*((x.h+x.labels)*x.tally) ≤ teams*C := Nat.mul_le_mul_left teams (by omega)
  change p.bits.length + jointBudget p.bits.length x.word + C + (1+teams*((x.h+x.labels)*x.tally)) ≤ _
  change _ ≤ 10000*(teams+1)*(C+1)^2
  calc
    _ ≤ 8192*(C+1)^2 + C+1+teams*C := by omega
    _ ≤ _ := by nlinarith [Nat.zero_le (teams*C*C)]

/-- Every fixed polynomial stage certificate on the §9 chart yields room for the actual
joint processor packet, the live/reference indices and all team subtotals, uniformly in
their values. Multiplying the total charge by any fixed factor still fits the batch. -/
theorem eventually_joint_reader {σ ρ : ℝ} (hs : 0 < σ) (hgap : σ < ρ) (factor A B C D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (teams T g v : ℕ) (x : ReaderSizes),
      teams ≤ adviceScale σ ρ n → T ≤ B*(adviceScale σ ρ n+1)^D → x.stagedCharge g ≤ A*(T+1)^C →
      ∀ (base entry : ℕ) (c : BooleanTranscript.Circuit (Fin x.publicBits ⊕ Fin v) g)
        (src : Fin x.publicBits → ℕ) (extension : Fin 81 → Word x.word) (star : Fin ((x.h+2)*x.pin) → Bool),
        let p := ReferencePacket.ofCircuit base entry c src extension star
        factor*(p.bits.length + jointBudget p.bits.length x.word + x.stagedCharge g + subtotalPrefix teams x)
          < stretch ρ n := by
  let T (M : ℕ) := B*(M+1)^D
  let K (M : ℕ) := A*(T M+1)^C
  let cost (M : ℕ) := factor*(10000*(M+1)*(K M+1)^2)
  have ht : PolynomiallyBounded T := (PolynomiallyBounded.const B).mul
    ((PolynomiallyBounded.id.add (.const 1)).pow D)
  have hk : PolynomiallyBounded K := (PolynomiallyBounded.const A).mul ((ht.add (.const 1)).pow C)
  have hc : PolynomiallyBounded cost := (PolynomiallyBounded.const factor).mul
    (((PolynomiallyBounded.const 10000).mul (PolynomiallyBounded.id.add (.const 1))).mul ((hk.add (.const 1)).pow 2))
  obtain ⟨a,b,hab⟩ := hc.exists_global_bound
  filter_upwards [advice_polynomial_lt_batch hs hgap (a*2^b) b,eventually_ge_atTop 1] with n bound hn
  intro teams t g v x hteams hT hstage base entry c src extension star p
  let M := adviceScale σ ρ n
  have hM : 1 ≤ M := by dsimp only [M,adviceScale]; omega
  have htM : t ≤ T M := hT
  have charge : x.stagedCharge g ≤ K M := hstage.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ htM) _))
  have estimate := ReferencePacket.staged_budget teams x base entry c src extension star
  change p.bits.length + jointBudget p.bits.length x.word + x.stagedCharge g + subtotalPrefix teams x ≤ _ at estimate
  calc
    _ ≤ factor*(10000*(teams+1)*(x.stagedCharge g+1)^2) := Nat.mul_le_mul_left factor estimate
    _ ≤ cost M := by dsimp only [cost]; gcongr
    _ ≤ a*(M+1)^b := hab M
    _ ≤ a*(2*M)^b := by gcongr; omega
    _ = (a*2^b)*M^b := by rw [mul_pow,Nat.mul_assoc]
    _ < stretch ρ n := bound

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMLead.lean
section

/-! # Team zero executes the residue reader exactly once -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA RoutingISA.Evaluator

variable {w : ℕ}

/-- The word bank after reading team number and initializing the zero comparison operand. -/
def leadBank (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Bank w :=
  Function.update (Function.update (Function.update (Function.update s 62 (pub 0)) 63 0) 59
    (m (pub 0).val)) 58 0

/-- Fixed team-ID reads and checks before either native branch. -/
def leadPrefix (pub : Arg → Word w) (m : Memory w) : List (TeamRAM.Event w) :=
  [tick w,tick w,tick w,Evaluator.branchRead (pub 0).val m,tick w,tick w]

private theorem leadRead {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) :
    let t := Function.update (Function.update (Function.update s 62 (pub 0)) 63 0) 59 (m (pub 0).val)
    Runs pub mac (readFrame 59 62 63 0) s m
      [tick w,tick w,tick w,Evaluator.branchRead (pub 0).val m] t m := by
  intro t
  let b := Function.update s (62 : Reg) (pub 0)
  let c := Function.update b (63 : Reg) 0
  have hp : Runs pub mac (.publicWord 62 0) s m [tick w] b m := Runs.localStep _ rfl rfl
  have hc : Runs pub mac (.constant 63 0) b m [tick w] c m := Runs.localStep _ rfl rfl
  have hadd : Runs pub mac (.binary .add 62 62 63) c m [tick w] c m := by
    apply Runs.localStep _ rfl
    have restore : Function.update c (62 : Reg) (c 62) = c := Function.update_eq_self ..
    simp [Code.atom,BinaryOp.eval,c,b,Function.update] at restore ⊢
  have hget : Runs pub mac (.load 59 62) c m [Evaluator.branchRead (pub 0).val m] t m := by
    simpa [t,c,b,Function.update,Evaluator.branchRead] using Runs.load pub mac 59 62 c m
  exact hp.seq (hc.seq (hadd.seq hget))

/-- Every returning path through the linked lead fragment consists of six
deterministic read/compare ticks and precisely the selected branch. Both
directions preserve the final register bank and memory. -/
theorem lead_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) {es z mz} :
    Runs pub mac leadEntry s m es z mz ↔
      ∃ tail, es = leadPrefix pub m ++ tail ∧
        Runs pub mac (if m (pub 0).val = 0 then stagedReader else .nop) (leadBank pub s m) m tail z mz := by
  let t := Function.update (Function.update (Function.update s (62 : Reg) (pub 0)) 63 0) 59 (m (pub 0).val)
  let z' := leadBank pub s m
  have first := leadRead (pub := pub) (mac := mac) s m
  have second : Runs pub mac (.constant 58 0) t m [tick w] z' m := Runs.localStep _ rfl rfl
  have cmp : z' 59 = z' 58 ↔ m (pub 0).val = 0 := by simp [z',leadBank,Function.update]
  change Runs pub mac (.seq (readFrame 59 62 63 0) (.seq (.constant 58 0) (.ifEq 59 58 stagedReader .nop)))
    s m es z mz ↔ _
  constructor
  · intro run
    obtain ⟨_,_,a,b,rfl,ra,rb⟩ := Runs.seq_iff.mp run
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) ra
    obtain ⟨_,_,a,b,rfl,ra,rb⟩ := Runs.seq_iff.mp rb
    obtain ⟨rfl,rfl,rfl⟩ := second.unique_of_deterministic rfl ra
    obtain ⟨tail,rfl,rt⟩ := CellDispatch.eq_split rb
    exact ⟨tail,rfl,by simpa only [←cmp] using rt⟩
  · rintro ⟨tail,rfl,rt⟩
    have branch : Runs pub mac (.ifEq 59 58 stagedReader .nop) z' m (tick w::tail) z mz :=
      .ifEq (by simpa only [cmp] using rt)
    exact first.seq (second.seq branch)

/-- A nonzero team contributes one positive seven-tick path and performs
no writes at this stage. -/
theorem lead_other_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) (team : m (pub 0).val ≠ 0) {es z mz} :
    Runs pub mac leadEntry s m es z mz ↔
      es = leadPrefix pub m ++ [tick w] ∧ z = leadBank pub s m ∧ mz = m := by
  rw [lead_iff s m,ite_eq_right team]
  have nop : Runs pub mac .nop (leadBank pub s m) m [tick w] (leadBank pub s m) m := Runs.localStep m rfl rfl
  constructor
  · rintro ⟨tail,rfl,r⟩
    obtain ⟨rfl,rfl,rfl⟩ := r.unique_of_deterministic rfl nop
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨_,rfl,nop⟩

/-- Event traces of a returning linked lead fragment. -/
def LeadReturns (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {es : List (TeamRAM.Event w) // ∃ z mz, Runs pub mac leadEntry s m es z mz}

/-- Prefixing the six team-test instructions identifies all team-zero returns
with the actual native traces of the staged reader. -/
noncomputable def leadZeroEquiv {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) (team : m (pub 0).val = 0) :
    StagedPaths pub mac (leadBank pub s m) m ≃ LeadReturns pub mac s m := by
  let f (p : StagedPaths pub mac (leadBank pub s m) m) : LeadReturns pub mac s m :=
    ⟨leadPrefix pub m++p.val,by
      obtain ⟨⟨z,mz,r⟩,_⟩ := (Code.execute_iff_runs (c := stagedReader) (by decide)).mp p.property
      exact ⟨z,mz,(lead_iff s m).mpr ⟨_,rfl,by simpa only [ite_eq_left team] using r⟩⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    exact Subtype.ext (List.append_cancel_left (congrArg Subtype.val h))
  · intro p
    obtain ⟨z,mz,r⟩ := p.property
    obtain ⟨tail,he,rt⟩ := (lead_iff s m).mp r
    rw [ite_eq_left team] at rt
    exact ⟨⟨tail,rt.execute⟩,Subtype.ext he.symm⟩

/-- The six fixed lead ticks contribute one and use no branch choices. -/
theorem leadPrefix_trace (pub : Arg → Word w) (m : Memory w) : TraceOK (leadPrefix pub m) [] 6 := by
  simp [TraceOK,leadPrefix,tick,Evaluator.branchRead]

/-- Every other team's unique return is the required unsigned unit. -/
theorem lead_other_card {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) (team : m (pub 0).val ≠ 0) : Nat.card (LeadReturns pub mac s m) = 1 := by
  let val : LeadReturns pub mac s m := ⟨leadPrefix pub m++[tick w],_,_,(lead_other_iff s m team).mpr ⟨rfl,rfl,rfl⟩⟩
  let e : LeadReturns pub mac s m ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => val
    left_inv := fun p => by
      obtain ⟨_,_,r⟩ := p.property
      exact Subtype.ext ((lead_other_iff s m team).mp r).1.symm
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]; rfl

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMLeadSum.lean
section

/-! # The lead team's signed native sum and burst-accounted tick cost -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator
variable {w : ℕ} {S : Type*}

private def unsigned : TeamRAM.Instr w S → Bool
  | .call .. => false
  | .localStep _ z => z == .plus
  | _ => true

private theorem plain_action (i : TeamRAM.Instr w S) (h : unsigned i = true)
    {a b vs t sign} (ha : i.action = some a) (ht : i.advance b vs = some (t,sign)) :
    a.extra = 0 ∧ sign = .plus := by
  cases i with
  | accept | reject | call => contradiction
  | localStep s z =>
    simp [TeamRAM.Instr.action] at ha
    subst a
    cases b <;> cases vs <;> try contradiction
    simp [TeamRAM.Instr.advance] at ht
    simp_all [unsigned, TeamTranscript.Action.extra]
  | choose f =>
    simp [TeamRAM.Instr.action] at ha; subst a
    cases b with
    | nil => contradiction
    | cons x xs =>
      cases xs <;> cases vs <;> try contradiction
      simp [TeamRAM.Instr.advance] at ht
      simp [ht.2.symm,TeamTranscript.Action.extra]
  | load | store =>
    simp [TeamRAM.Instr.action] at ha; subst a
    cases b <;> try contradiction
    cases vs with
    | nil => contradiction
    | cons x xs =>
      cases xs <;> try contradiction
      simp [TeamRAM.Instr.advance] at ht
      simp [ht.2.symm,TeamTranscript.Action.extra]

private theorem plain_prefix {P : S → TeamRAM.Instr w S} (hp : ∀ s, unsigned (P s) = true)
    {s m es z mz} (r : NativePrefix P s m es z mz) :
    traceCost es = es.length ∧ signedWeight es = 1 := by
  induction r with
  | nil => exact ⟨rfl,rfl⟩
  | @cons s m a bits t sign es z mz ha ht _ ih =>
    have hh := plain_action (P s) (hp s) ha ht
    simp [traceCost, VPVNP.RAMBuckets.cost,signedWeight,hh.1,hh.2,TeamRAM.Sign.value] at ih ⊢
    exact ⟨by rw [ih.1, Nat.add_comm],ih.2⟩

/-- Every ordinary signed-team program with only native opcodes uses one
ordinary tick per event and contributes sign plus on each returning path. -/
theorem plain_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} (c : Code)
    (hc : ∀ pc, c.program.tag pc = .native) {s m es z mz} (r : Runs pub mac c s m es z mz) :
    traceCost es = es.length ∧ signedWeight es = 1 := by
  apply plain_prefix _ (at_last r)
  intro q
  simp only [TeamOpcode.Program.fetch,hc]
  split
  · cases ((c.program.base.code q.pc).resize w).runLogged pub q.logged <;> try rfl
    rename_i a
    cases a <;> rfl
  · rfl

/-- Reduction of the lead team's count, with the deterministic other-team
branch represented by its one physical trace. -/
theorem lead_card (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :
    Nat.card (LeadReturns pub mac s m) =
      if m (pub 0).val = 0 then Nat.card (StagedPaths pub mac (leadBank pub s m) m) else 1 := by
  split
  next h => exact (Nat.card_congr (leadZeroEquiv s m h)).symm
  next h => exact lead_other_card s m h

/-- The lead fragment has finitely many returns. The finite reader proof is
needed only for team zero, since every other team follows its single unit path. -/
theorem lead_finite (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (h : m (pub 0).val = 0 → Finite (StagedPaths pub mac (leadBank pub s m) m)) :
    Finite (LeadReturns pub mac s m) := by
  by_cases zero : m (pub 0).val = 0
  · let _ := h zero
    exact Finite.of_equiv _ (leadZeroEquiv s m zero)
  · exact Nat.finite_of_card_ne_zero (by rw [lead_other_card s m zero]; decide)

/-- With any finite enumeration of actual returning event histories the
signed sum is the residue path count on team zero and the integer one on
every other team. -/
theorem lead_signed (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    [Fintype (LeadReturns pub mac s m)] :
    (∑ z : LeadReturns pub mac s m, signedWeight z.val) =
      if m (pub 0).val = 0 then (Nat.card (StagedPaths pub mac (leadBank pub s m) m) : ℤ) else 1 := by
  have one (p : LeadReturns pub mac s m) : signedWeight p.val = 1 := by
    obtain ⟨_,_,r⟩ := p.property
    exact (plain_return leadEntry (by decide) r).2
  simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card,
    lead_card pub mac s m, Nat.cast_ite, Nat.cast_one]

/-- The nonzero team has exactly seven charged ticks. -/
theorem lead_other_ticks {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es z mz}
    (team : m (pub 0).val ≠ 0) (r : Runs pub mac leadEntry s m es z mz) :
    traceCost es = 7 ∧ signedWeight es = 1 := by
  have hr := (lead_other_iff s m team).mp r
  have eq := plain_return leadEntry (by decide) r
  exact ⟨eq.1.trans (hr.1 ▸ rfl),eq.2⟩

variable {u v k : ℕ}

/-- Exact charged clock and private choices of every accepting lead-team
path, including staging and the six actual team-ID checks. -/
theorem lead_zero_ticks (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : VPVNP.BooleanTranscript.Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub mem dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt mem dense ((payload w base start c src).map wordBits))
    (hsrc : ∀ i, mem (src i) = wordBit w (x i)) (team : mem (pub 0).val = 0)
    {es z mz} (r : Runs pub mac leadEntry s mem es z mz) :
    ∃ y : Fin v → Bool, c.eval (Sum.elim x y) = true ∧ es.flatMap TeamRAM.Event.choices = List.ofFn y ∧
      traceCost es = 6 + (prepareTicks u k w + ticks k v) ∧ signedWeight es = 1 := by
  obtain ⟨tail,he,rt⟩ := (lead_iff s mem).mp r
  rw [ite_eq_left team] at rt
  obtain ⟨y,hy,ht⟩ := staged_trace pub mac (leadBank pub s mem) mem base start dense src c x L hpub hframe
    hbits hsrc ⟨tail,rt.execute⟩
  have tr := (leadPrefix_trace pub mem).append ht
  rw [← he] at tr
  have hc := plain_return leadEntry (by decide) r
  exact ⟨y,hy,tr.2.1,hc.1.trans tr.1,hc.2⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryAdvicePipeline.lean
section

/-! # From actual processor literals and profile bits to packed public placement words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open GeometryFrameEncoding DiagonalResidueRAM

variable {u o b w : ℕ}

/-- The gate program, input addresses, validity address, and row-major output addresses. -/
def packet (base start : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ) : List (Word w) :=
  payload w base start t.circuit src ++ GeometryOutput.referenceWords w base t

/-- All staged words are included in the distributed literal length. -/
theorem packet_length (base start : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ) :
    (packet (w := w) base start t src).length = GeometryOutput.packetCount u t.size o b := by
  simp [packet,payload_length,GeometryOutput.packetCount]

/-- The fixed native table, with literal deinterleaving, public gate evaluation, the
validity guard and packing of all selected geometry outputs. -/
def reconstruct : Code := .seq readStripe GeometryOutput.staged

/-- The physical start state of the reconstruction table. The circuit description is
present in actual literal fields and the profile inputs are read through the public
source-address list. This precondition places no decoded advice in scratch. -/
structure PhysicalInput (pub : Arg → Word w) (m : Memory w) (f : BroadcastFrame) (a : Stripe)
    (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout) (base start : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) : Prop where
  /-- The parser's field sizes agree with the broadcast program. -/
  dimensions : L.processors = f.processors ∧ L.literal = f.literal ∧ L.stride = f.stride
  /-- Actual time-zero words for the processor fields with geometry stripes installed. -/
  literal : (a.install P (serialized (packet (w := w) base start t src))).ContainsInput m
  /-- The physical input frame. -/
  broadcast : f.At (readings pub) (readings m)
  /-- The geometry stripe's start, per-processor length, dense base, word count and width. -/
  stripe : a.At w (readings pub) (readings m)
  /-- The count agrees with the serialized gate and output-address payload. -/
  count : a.words = GeometryOutput.packetCount u t.size o b
  /-- The unpacker's true directory (frame words 98–101). -/
  pack : GeometryAdvicePrepare.frame98 pub m a.dense start (GeometryOutput.packetCount u t.size o b)
  /-- Output array directory (frame words 104–108). -/
  output : l.loaded pub m
  /-- The circuit's actual public inputs. -/
  sources : ∀ i, m (src i) = wordBit w (x i)
  /-- Copying geometry advice preserves every profile input. -/
  disjoint : ∀ i, src i < a.dense ∨ a.dense+a.words*w ≤ src i

private theorem staged_input (pub : Arg → Word w) (m : Memory w) (f : BroadcastFrame) (a : Stripe)
    (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout) (base start : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (space : a.Fits f w (pub 0).val) (h : PhysicalInput pub m f a L P l base start src t x) :
    GeometryOutput.Input pub (a.image f.stride m (a.words*w)) l base start a.dense src t x := by
  have field (j : ℕ) (hj : j ≤ 108) :
      a.image f.stride m (a.words*w) ((pub 0).val+j) = m ((pub 0).val+j) :=
    a.image_outside m (Or.inl (by have := space.afterFrame; omega))
  have hw : 0 < w := by
    by_contra! hw
    have he : w = 0 := by omega
    subst w
    have hn := space.denseFit
    have hb := space.afterFrame
    simp at hn
    omega
  constructor
  case packFrame =>
    unfold GeometryAdvicePrepare.frame98
    simp only [field 98 (by decide),field 99 (by decide),field 100 (by decide),field 101 (by decide)]
    exact h.pack
  case outputFrame =>
    unfold GeometryOutput.Layout.loaded
    simp only [field 104 (by decide),field 105 (by decide),field 106 (by decide),
      field 107 (by decide),field 108 (by decide)]
    exact h.output
  case bits =>
    have bits := a.dense_words P (packet base start t src) m h.literal space.positive
      (h.dimensions.2.1 ▸ space.literal) ((packet_length ..).trans h.count.symm)
      (h.dimensions.1 ▸ space.capacity) hw
    simpa only [h.dimensions.2.2,packet] using bits
  case sources =>
    exact fun i => (a.image_outside m (h.disjoint i)).trans (h.sources i)

/-- True cost bound for the whole ordinary instruction table. -/
def cost (w u k o b : ℕ) :=
  beginStripe.slots + GeometryOutput.packetCount u k o b*w*(copyStripeBit.slots+1) + 1 +
    GeometryOutput.stagedTicks w u k o b

set_option maxRecDepth 4000 in
/-- On a valid profile the native table produces the actual packed output words from the
original Boolean gate model. There are no private branch choices. The bound counts true
RAM ticks and the result includes every untouched memory position. -/
theorem reconstruct_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b)
    (x : Fin u → Bool) (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (h : PhysicalInput pub m f a L P l base start src t x)
    (valid : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = true) :
    ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧ traceCost es ≤ cost w u t.size o b ∧
      es.flatMap TeamRAM.Event.choices = [] ∧
      GeometryOutput.Result (a.image f.stride m (a.words*w)) mz l base start t x := by
  obtain ⟨es,v,r,ct⟩ := readStripe_runs a f pub mac s m h.broadcast h.stripe fit space
  obtain ⟨z,mz,⟨fs,rs,tr⟩,result⟩ := GeometryOutput.staged_runs pub mac v _ l base start a.dense src t x
    layout (staged_input pub m f a L P l base start src t x space h) valid
  have actual := (plain_return GeometryOutput.staged (by decide) rs).1
  have used : es.flatMap TeamRAM.Event.choices = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    exact fun e he => (r.unsigned_events (by decide) e he).1
  refine ⟨_,z,mz,r.seq rs,?_,by simp only [List.flatMap_append,used,tr.2.1,List.nil_append],result⟩
  rw [show traceCost (es++fs) = traceCost es+traceCost fs from RAMBuckets.cost_append ..,actual,tr.1]
  exact Nat.add_le_add_right (h.count ▸ ct) _

/-- False validity prevents a return from every execution of the physical reconstruction
program, even when the caller supplies an arbitrary ambient choice tape. -/
theorem reconstruct_invalid (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b)
    (x : Fin u → Bool) (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (h : PhysicalInput pub m f a L P l base start src t x)
    (invalid : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = false)
    {es z mz} : ¬ Runs pub mac reconstruct s m es z mz := by
  obtain ⟨ds,v,r,ct⟩ := readStripe_runs a f pub mac s m h.broadcast h.stripe fit space
  intro run
  cases run with
  | atom hh _ _ => cases hh
  | seq first rest =>
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) r
    exact GeometryOutput.staged_invalid_no_run pub mac _ _ l base start a.dense src t x layout
      (staged_input pub m f a L P l base start src t x space h) invalid rest

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryAdviceFrame.lean
section

/-! # Physical evaluation of every output of the Section 6 geometry frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding

variable {σ : Type*} [Fintype σ] {w u o b : ℕ}

set_option maxRecDepth 4000 in
/-- Starting with the advised bits installed on the actual processor tapes, the fixed
native program accepts exactly the valid assignments of the original shared Boolean
frame. The accepting trace is unique. Every output word is the value of the original
MSB-first wires and the complete runtime obeys the charged serialization bound. -/
theorem frame_execute (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (frame : VerifierNetwork.Frame σ (Outputs o b)) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool)
    (x : Fin u → Bool) (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val) :
    let t := compile frame pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
      ((∃ es bits, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some es) ↔
        frame.eval input (.inr ()) = true) ∧
      (frame.eval input (.inr ()) = true →
        ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧
          traceCost es ≤ GeometryAdviceRate.ticks t.size u o b w ∧
          (∀ i : Fin o, mz (l.dest+i) = word w (ParseBatchSort.value fun j => frame.eval input (.inl (i,j)))) ∧
          (∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
            fs = es ∧ bits = es.map TeamRAM.Event.choices)) := by
  intro t input layout h
  have eq : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = frame.eval input (.inr ()) :=
    GeometryOutput.compiled_valid frame pins _
  have valid (hv : frame.eval input (.inr ()) = true) :=
    reconstruct_runs pub mac s m f a L P l base start src t x fit space layout h (eq.trans hv)
  constructor
  · constructor
    · rintro ⟨es,bits,accepted⟩
      by_contra bad
      obtain ⟨⟨z,mz,r⟩,_⟩ := (Code.execute_iff_runs (by decide : reconstruct.withoutAccept = true)).mp accepted
      exact reconstruct_invalid pub mac s m f a L P l base start src t x fit space layout h
        (eq.trans (Bool.eq_false_iff.mpr bad)) r
    · intro hv
      obtain ⟨es,z,mz,r,_,_,_⟩ := valid hv
      exact ⟨es,_,r.execute⟩
  · intro hv
    obtain ⟨es,z,mz,r,charge,choice,out⟩ := valid hv
    refine ⟨es,z,mz,r,?_,?_,?_⟩
    · simpa only [cost,GeometryOutput.stagedTicks,GeometryOutput.packetCount,
        GeometryAdviceRate.ticks,GeometryAdviceRate.packetWords,Nat.add_assoc] using charge
    · intro i
      rw [out.words i]
      exact congrArg (word w) (congrArg ParseBatchSort.value (funext fun j => bit_eval frame pins i j _))
    · intro bits fs
      rw [Code.execute_iff_runs (by decide : reconstruct.withoutAccept = true)]
      constructor
      · rintro ⟨⟨_,_,other⟩,order⟩
        obtain ⟨rfl,_,_⟩ := unique_returns (c := reconstruct) (by decide) r other
          (tail := fs.flatMap TeamRAM.Event.choices) (tail' := []) (by rw [choice]; simp)
        exact ⟨rfl,order.symm⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨⟨z,mz,r⟩,rfl⟩

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryAdviceAllocation.lean
section

/-! # Concrete allocation of public geometry scratch and its extended frame words

Above the existing frame and public input-address range, reserve the gate valuation, gathered
output bits, packed result words, deinterleaved literal bits, and finally the decoded packet.
The output reference list is the suffix of this last array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice.Allocation

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding
variable {w u o b : ℕ}

/-- Address where gathered output bits start, just after the shared gate valuation. -/
def temp (fresh u k : ℕ) := fresh+2+u+k

/-- Address where the final native words start, just after the gathered output bits. -/
def dest (fresh u k o b : ℕ) := temp fresh u k + o*b

/-- Address where the deinterleaved source bits start. -/
def dense (fresh u k o b : ℕ) := dest fresh u k o b + o

/-- Address where the decoded gate packet and output-reference list start. -/
def packed (fresh u k o b w : ℕ) :=
  dense fresh u k o b + GeometryOutput.packetCount u k o b*w

/-- One-past-the-last word of the complete geometry allocation. -/
def stop (fresh u k o b w : ℕ) :=
  packed fresh u k o b w + GeometryOutput.packetCount u k o b

/-- The output reader's directory derived from the preceding five contiguous regions. -/
def output (fresh u k o b w : ℕ) : GeometryOutput.Layout :=
  ⟨packed fresh u k o b w+(6+3*k+u),temp fresh u k,dest fresh u k o b,o,b⟩

/-- Number of bits per physical processor and their common literal offset. -/
def stripe (fresh u k o b off ell : ℕ) : Stripe :=
  ⟨off,ell,dense fresh u k o b,GeometryOutput.packetCount u k o b⟩

/-- The entire reservation is polynomial in the circuit's input/output and gate counts
and the machine word width. This bound includes even zero-width output words. -/
theorem stop_le (fresh u k o b w : ℕ) :
    stop fresh u k o b w ≤ fresh + (8+4*k+2*u+o*(b+1))*(w+2) := by
  unfold stop packed dense dest temp GeometryOutput.packetCount
  nlinarith only [Nat.zero_le k,Nat.zero_le u,Nat.zero_le o,Nat.zero_le b,Nat.zero_le w,
    Nat.zero_le (k*w),Nat.zero_le (u*w),Nat.zero_le (o*w)]

/-- A single upper bound on the end sentinel suffices for every scalar address and
every separation premise of the native geometry reader. -/
theorem placement (pub : Arg → Word w) (fresh : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ)
    (frameRoom : (pub 0).val+112 ≤ fresh) (srcBefore : ∀ i, src i < fresh)
    (width : b ≤ w) (room : stop fresh u t.size o b w < 2^w) :
    GeometryOutput.Placement pub (output fresh u t.size o b w) fresh (packed fresh u t.size o b w)
      (dense fresh u t.size o b) src t := by
  unfold stop packed dense dest temp at room
  constructor
  case input =>
    constructor
    case sourceFit => intro i; have := srcBefore i; omega
    case sourceQuery => intro i; exact Or.inl (srcBefore i)
    case sourcePacked => intro i; left; have := srcBefore i; unfold packed dense dest temp; omega
    all_goals dsimp only [gateBase,packed,dense,dest,temp]; omega
  case output =>
    constructor
    case width => exact width
    all_goals dsimp only [output,packed,dense,dest,temp] at *; unfold GeometryOutput.packetCount at *; omega
  case count | width | directory => rfl
  case temporary => exact Or.inr (by simp [gateBase,output,temp])
  case frameFit => omega
  case frameOutside =>
    intro i lo hi
    exact ⟨Or.inl (by omega),Or.inl (by unfold packed dense dest temp; omega)⟩

/-- The deinterleaver's allocation and the geometry input-list source ranges fit at
the same end sentinel. No scratch word overlaps any profile bit below `fresh`. -/
theorem stripe_fits (pub : Arg → Word w) (fresh off ell : ℕ) (f : BroadcastFrame)
    (t : Table (Fin u ⊕ Fin 0) o b) (frameRoom : (pub 0).val+112 ≤ fresh)
    (ellPos : 0 < ell) (literalRoom : off+ell ≤ f.literal)
    (capacity : GeometryOutput.packetCount u t.size o b*w ≤ f.processors*ell)
    (room : stop fresh u t.size o b w < 2^w) :
    (stripe fresh u t.size o b off ell).Fits f w (pub 0).val := by
  refine ⟨ellPos,literalRoom,capacity,?_,?_⟩
  all_goals dsimp only [stripe,stop,packed,dense,dest,temp] at *; omega

/-- Choose the geometry operands inside the 81-word extended frame. Every other
operand retains its value for the tally, cube, public directory and entry routines. -/
def fields (old : Fin 81 → Word w) (fresh u k o b off ell : ℕ) (j : Fin 81) : Word w :=
  let l := output fresh u k o b w
  match j.val+31 with
  | 96 => word w off
  | 97 => word w ell
  | 98 => word w (dense fresh u k o b)
  | 99 => word w (packed fresh u k o b w)
  | 100 => word w (GeometryOutput.packetCount u k o b)
  | 101 => word w w
  | 104 => word w l.refs
  | 105 => word w l.temp
  | 106 => word w l.dest
  | 107 => word w l.count
  | 108 => word w l.width
  | _ => old j

/-- Existing core, tally, cube and placement-frame operands retain their selected
values when the geometry fields are filled. -/
theorem fields_other (old : Fin 81 → Word w) (fresh u k o b off ell : ℕ) (j : Fin 81)
    (other : j.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108]) :
    fields old fresh u k o b off ell j = old j := by
  unfold fields
  split <;> simp_all

private theorem atField (m : Memory w) (pub : Arg → Word w) (fs : Fin 81 → Word w)
    (j : ℕ) (hj : 31 ≤ j) (ht : j ≤ 111) :
    ExtendedFrame.installed m (pub 0).val fs ((pub 0).val+j) = fs ⟨j-31,by omega⟩ := by
  simpa only [Nat.add_assoc,Nat.add_sub_of_le hj] using
    ExtendedFrame.installed_at m (pub 0).val fs (⟨j-31,by omega⟩ : Fin 81)

/-- The exact memory image of the 81-word native frame installer supplies every
geometry-stage operand with its intended value. -/
theorem installed (m : Memory w) (pub : Arg → Word w) (old : Fin 81 → Word w)
    (fresh u k o b off ell : ℕ) (ho : off < 2^w) (he : ell < 2^w)
    (room : stop fresh u k o b w < 2^w) :
    let a := stripe fresh u k o b off ell
    let m' := ExtendedFrame.installed m (pub 0).val (fields old fresh u k o b off ell)
    a.At w (readings pub) (readings m') ∧
      GeometryAdvicePrepare.frame98 pub m' a.dense (packed fresh u k o b w) a.words ∧
      (output fresh u k o b w).loaded pub m' := by
  have hw : w < 2^w := Nat.lt_pow_self (by decide)
  have hcount : GeometryOutput.packetCount u k o b < 2^w := by unfold stop at room; omega
  have hd : dense fresh u k o b < 2^w := by unfold stop packed at room; omega
  let fs := fields old fresh u k o b off ell
  have field (j : ℕ) (lo : 31 ≤ j) (hi : j ≤ 111) := atField m pub fs j lo hi
  dsimp only
  change (stripe fresh u k o b off ell).At w (readings pub)
      (readings (ExtendedFrame.installed m (pub 0).val fs)) ∧ _
  simp (config := {decide := true}) [Stripe.At,stripe,frameField,readings,GeometryAdvicePrepare.frame98,
    GeometryOutput.Layout.loaded,field,fs,fields,word_val _ off ho,word_val _ ell he,
    word_val _ _ hd,word_val _ _ hcount,word_val _ _ hw]

end GeometryAdvice.Allocation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryAdviceAllocatedInput.lean
section

/-! # Geometry operands in the actual extended-frame initialization image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice.Allocation

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding

variable {w u o b : ℕ}

/-- Initializing the extended frame preserves all seven core broadcast fields. -/
theorem broadcast_installed (m : Memory w) (pub : Arg → Word w) (fs : Fin 81 → Word w)
    (f : BroadcastFrame) (frame : f.At (readings pub) (readings m)) :
    f.At (readings pub) (readings (ExtendedFrame.installed m (pub 0).val fs)) := by
  have field (i : ℕ) (hi : i < 31) : frameField (readings pub)
      (readings (ExtendedFrame.installed m (pub 0).val fs)) i =
        frameField (readings pub) (readings m) i :=
    congrArg Fin.val (ExtendedFrame.installed_outside m _ fs _ (Or.inl (Nat.add_lt_add_left hi _)))
  simpa only [BroadcastFrame.At,field 0 (by decide),field 1 (by decide),field 2 (by decide),
    field 3 (by decide),field 4 (by decide),field 5 (by decide),field 25 (by decide)] using frame

/-- Placing the advised packet in physical processor literals and installing the fixed
extended frame produces the entire input to the placement circuit. All valuation, packed
descriptor, gather, and output banks can contain arbitrary scratch on entry. -/
theorem physicalInput (pub : Arg → Word w) (m : Memory w) (old : Fin 81 → Word w)
    (fresh off ell : ℕ) (f : BroadcastFrame) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (dims : L.processors = f.processors ∧ L.literal = f.literal ∧ L.stride = f.stride)
    (frame : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (srcBefore : ∀ i, src i < fresh)
    (srcClear : ∀ i, src i < (pub 0).val+31 ∨ (pub 0).val+112 ≤ src i)
    (source : ∀ i, m (src i) = wordBit w (x i))
    (ho : off < 2^w) (he : ell < 2^w) (room : stop fresh u t.size o b w < 2^w) :
    let a := stripe fresh u t.size o b off ell
    let start := packed fresh u t.size o b w
    let l := output fresh u t.size o b w
    let fs := fields old fresh u t.size o b off ell
    let pins := a.install P (serialized (packet (w := w) fresh start t src))
    pins.ContainsInput m →
      PhysicalInput pub (ExtendedFrame.installed m (pub 0).val fs) f a L P l fresh start src t x := by
  intro a start l fs pins h
  obtain ⟨st,hpack,hoFrame⟩ := installed m pub old fresh u t.size o b off ell ho he room
  refine ⟨dims,?_,broadcast_installed m pub fs f frame,st,rfl,hpack,hoFrame,?_,?_⟩
  · intro j hj
    change j < pins.header.length at hj
    rw [Pins.ProcessorFields.header_length,dims.1,dims.2.2] at hj
    exact (ExtendedFrame.installed_outside m _ fs _ (Or.inl (by have := fit.input; omega))).trans
      (h j (by rw [Pins.ProcessorFields.header_length,dims.1,dims.2.2]; exact hj))
  · intro i
    exact (ExtendedFrame.installed_outside m _ fs _ (srcClear i)).trans (source i)
  · intro i
    left
    change src i < dense fresh u t.size o b
    unfold dense dest temp
    have := srcBefore i
    omega

end GeometryAdvice.Allocation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeEvaluate.lean
section

/-! # Signed path decomposition of the complete native evaluation branch

The first stage guesses the substituted index exactly once. Each such choice starts
the expansion, routing, cell and tally code in the actual resulting memory. The
physical last stage supplies the residue reader's multiplicity on the lead team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction Pins DiagonalResidueRAM
open scoped BigOperators Classical

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- Stages between the fresh index guess and the final residue reader, in execution order. -/
def expansionStages (epochs groups arguments occurrences : Code) : List Code :=
  [epochs, Packing.Directory.ISA.program, groups, route, arguments, callOwnedCells, occurrences,
    DiagonalTallyRAM.complete]

private theorem expand_iff (epochs groups arguments occurrences : Code) {s m es t mt} :
    Runs pub mac (evaluate epochs groups arguments occurrences) s m es t mt ↔
      Runs pub mac (.seq preparePins (.seq (.block (expansionStages epochs groups arguments occurrences)) leadEntry))
        s m es t mt := by
  change Runs _ _ (.seq preparePins (.block (expansionStages epochs groups arguments occurrences ++ [leadEntry]))) _ _ _ _ _ ↔ _
  simp only [Runs.seq_iff, Runs.block_append_iff (a := expansionStages epochs groups arguments occurrences)
    (b := [leadEntry]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _),Code.block]

/-- A physical residue-reader history has a unique final state and memory. Keeping that
state in a return preserves its trace and integer weight. -/
noncomputable def leadReturnEquiv (s : Bank w) (m : Memory w) : Returns leadEntry pub mac s m ≃ LeadReturns pub mac s m := by
  let f (z : Returns leadEntry pub mac s m) : LeadReturns pub mac s m := ⟨z.val.1,z.val.2.1,z.val.2.2,z.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    have h : a.val.1 = b.val.1 := congrArg Subtype.val he
    obtain ⟨_,hr,hm⟩ := a.property.eq_of_shared_events b.property (congrArg (· ++ []) h)
    exact Subtype.ext (Prod.ext h (Prod.ext hr hm))
  · rintro ⟨es,z,mz,r⟩
    exact ⟨⟨(es,z,mz),r⟩,rfl⟩

/-- The matrix-entry multiplicity in the current, post-tally state. -/
noncomputable def leadMultiplicity (s : Bank w) (m : Memory w) : ℤ :=
  if m (pub 0).val = 0 then (Nat.card (StagedPaths pub mac (leadBank pub s m) m) : ℤ) else 1

/-- Sum of signs of all possible matrix-entry continuations. -/
theorem leadReturn_sum (s : Bank w) (m : Memory w) [Fintype (Returns leadEntry pub mac s m)] :
    (∑ z : Returns leadEntry pub mac s m, pathWeight z.val.1) = leadMultiplicity pub mac s m := by
  let := Fintype.ofEquiv (Returns leadEntry pub mac s m) (leadReturnEquiv pub mac s m)
  calc
    _ = ∑ z : LeadReturns pub mac s m, signedWeight z.val :=
      (leadReturnEquiv pub mac s m).sum_comp (fun z => signedWeight z.val)
    _ = _ := lead_signed pub mac s m

variable (epochs groups arguments occurrences : Code) (s : Bank w) (m : Memory w)

/-- The contiguous native table handling all expansion, cell and tally stages. -/
abbrev expansionBody := Code.block (expansionStages epochs groups arguments occurrences)

/-- Joining a genuine initial pin guess, all middle-stage returns and a real residue
continuation is a bijection preserving the entire chronological history. -/
noncomputable def evaluateReturnEquiv {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m) :
    (Σ b : Fin k → Bool,
      Σ x : Returns (expansionBody epochs groups arguments occurrences) pub mac (pins b).val.2.1 (pins b).val.2.2,
      Returns leadEntry pub mac x.val.2.1 x.val.2.2) ≃
    Returns (evaluate epochs groups arguments occurrences) pub mac s m := by
  let mid := expansionBody epochs groups arguments occurrences
  let eqv : Returns (.seq preparePins (.seq mid leadEntry)) pub mac s m ≃
      Returns (evaluate epochs groups arguments occurrences) pub mac s m :=
    Equiv.subtypeEquivRight (fun _ => (expand_iff pub mac epochs groups arguments occurrences).symm)
  exact (Equiv.sigmaCongrRight fun b => seqReturnEquiv mid leadEntry pub mac (pins b).val.2.1 (pins b).val.2.2).trans
    ((Equiv.sigmaCongrLeft (β := fun z : Returns preparePins pub mac s m =>
      Returns (.seq mid leadEntry) pub mac z.val.2.1 z.val.2.2) pins).trans
    ((seqReturnEquiv preparePins (.seq mid leadEntry) pub mac s m).trans eqv))

/-- The event history preserves the fresh guess and all expansion and residue traces. -/
theorem evaluateReturnEquiv_events {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m)
    (b : Fin k → Bool)
    (x : Returns (expansionBody epochs groups arguments occurrences) pub mac (pins b).val.2.1 (pins b).val.2.2)
    (y : Returns leadEntry pub mac x.val.2.1 x.val.2.2) :
    ((evaluateReturnEquiv pub mac epochs groups arguments occurrences s m pins) ⟨b,x,y⟩).val.1 =
      (pins b).val.1 ++ (x.val.1 ++ y.val.1) := rfl

/-- The full evaluation path sum, including arbitrary private outcomes in the middle
of the program, factors into one term per fresh index and one per expansion return.
The lead-team factor uses the actual staged residue memory at the end of that return. -/
theorem evaluate_sum {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m)
    [Fintype (Returns (evaluate epochs groups arguments occurrences) pub mac s m)]
    [∀ b : Fin k → Bool, Fintype (Returns (expansionBody epochs groups arguments occurrences)
      pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ (b : Fin k → Bool) (x : Returns (expansionBody epochs groups arguments occurrences)
      pub mac (pins b).val.2.1 (pins b).val.2.2), Fintype (Returns leadEntry pub mac x.val.2.1 x.val.2.2)] :
    (∑ z : Returns (evaluate epochs groups arguments occurrences) pub mac s m, pathWeight z.val.1) =
      ∑ b : Fin k → Bool, ∑ x : Returns (expansionBody epochs groups arguments occurrences)
        pub mac (pins b).val.2.1 (pins b).val.2.2, pathWeight x.val.1 * leadMultiplicity pub mac x.val.2.1 x.val.2.2 := by
  let e := evaluateReturnEquiv pub mac epochs groups arguments occurrences s m pins
  rw [← e.sum_comp (fun z => pathWeight z.val.1),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [← leadReturn_sum pub mac,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have one : pathWeight (pins b).val.1 = 1 := by
    apply List.prod_eq_one
    intro n hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
    simp [(preparePins_positive (pins b).property) a ha,TeamRAM.Sign.value]
  change pathWeight ((evaluateReturnEquiv pub mac epochs groups arguments occurrences s m pins) ⟨b,x,y⟩).val.1 = _
  rw [evaluateReturnEquiv_events]
  simp only [pathWeight,List.map_append,List.prod_append] at one ⊢
  rw [one,one_mul]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeEvalStartup.lean
section

/-! # Dispatch of the physically initialized evaluator on either common tag

All setup, header and dispatch instructions are deterministic and unsigned. They
consume actual ticks, but no burst words or private choices. The accepted histories
of the whole table are therefore the selected branch histories at the remaining clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Pins
open scoped BigOperators Classical
open private linked_iff withoutAccept noBurst positiveWeight from OAI.Computability.BorderVNP.TransmissionStartupArena

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The chronological startup and broadcast events before the selected body starts. -/
def dispatchPrefix (f : BroadcastFrame) (mb : Memory w) (pre broadcast : List (TeamRAM.Event w)) :
    List (TeamRAM.Event w) := pre ++ (broadcast ++ [branchRead f.dst mb,tick w])

variable (f : BroadcastFrame) (eval : Code)
    {s m pre u mu hs b mb}
    (start : Runs pub mac unitStartup s m pre u mu)
    (header : Runs pub mac readBroadcast u mu hs b mb)
    (stable : f.Stable (readings b))

private def enterStartup
    (x : Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb) :
    Returns (withStartup eval) pub mac s m := by
  let branch : Runs pub mac (select eval) b mb (dispatchEvents f mb x.val.1) x.val.2.1 x.val.2.2 :=
    (select_iff f eval b mb stable).mpr ⟨_,rfl,x.property⟩
  exact ⟨(pre ++ (hs ++ dispatchEvents f mb x.val.1),x.val.2),linked_iff.mpr (start.seq (header.seq branch))⟩

/-- Every full evaluator return traverses the uniquely completed prefix, and every
selected-body return extends to the entire actual assembled opcode table. -/
noncomputable def startupReturnEquiv :
    Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb ≃
      Returns (withStartup eval) pub mac s m := by
  refine Equiv.ofBijective (enterStartup f eval start header stable) ⟨?_,?_⟩
  · intro x y h
    have e := congrArg Subtype.val h
    change (pre ++ (hs ++ dispatchEvents f mb x.val.1),x.val.2) =
      (pre ++ (hs ++ dispatchEvents f mb y.val.1),y.val.2) at e
    obtain ⟨events,state⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (by simpa [dispatchEvents] using events) state)
  · rintro ⟨⟨es,z,mz⟩,r⟩
    obtain ⟨b',m',fs,tail,rfl,first,next⟩ := Runs.seq_iff.mp (linked_iff.mp r)
    obtain ⟨rfl,rfl,rfl⟩ := start.unique_of_deterministic (by decide) first
    obtain ⟨u',mu',gs,body,rfl,bc,sel⟩ := Runs.seq_iff.mp next
    obtain ⟨rfl,rfl,rfl⟩ := header.unique_of_deterministic (by decide) bc
    obtain ⟨fs,rfl,go⟩ := (select_iff f eval b mb stable).mp sel
    exact ⟨⟨(fs,z,mz),go⟩,rfl⟩

/-- The exact event and post-state projections of the startup equivalence. -/
theorem startupReturnEquiv_val
    (x : Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb) :
    (startupReturnEquiv f eval start header stable x).val =
      (dispatchPrefix f mb pre hs ++ x.val.1,x.val.2) := by
  change (pre ++ (hs ++ dispatchEvents f mb x.val.1),x.val.2) = _
  simp [dispatchPrefix,dispatchEvents]

include start header in
/-- The common startup and dispatch contributes unit sign, no bursts, no private
choices, and exactly the lengths of the two traces plus the two selector instructions. -/
theorem dispatchPrefix_effects :
    Within (pre.length+hs.length+2) 0 0 (dispatchPrefix f mb pre hs) ∧
      pathWeight (dispatchPrefix f mb pre hs) = 1 := by
  have a := start.unsigned_events (by decide)
  have h := header.unsigned_events (by decide)
  have la := start.deterministic_cost (by decide)
  have lh := header.deterministic_cost (by decide)
  have ca := noBurst la
  have ch := noBurst lh
  have complete (x : TeamRAM.Event w) (hx : x ∈ dispatchPrefix f mb pre hs) :
      x.action.extra = 0 ∧ x.choices = [] ∧ x.sign = .plus := by
    simp only [dispatchPrefix,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with first | second | rfl | rfl
    · exact ⟨ca x first,a x first⟩
    · exact ⟨ch x second,h x second⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  have cost : traceCost (dispatchPrefix f mb pre hs) = pre.length+hs.length+2 := by
    simp only [dispatchPrefix,traceCost,RAMBuckets.cost_append]
    change traceCost pre + (traceCost hs + 2) = _
    omega
  exact ⟨⟨cost.le,fun e he => (complete e he).1.le,fun e he => by rw [(complete e he).2.1]; rfl⟩,
    positiveWeight fun e he => (complete e he).2.2⟩

private theorem within_prefix {pre tail : List (TeamRAM.Event w)} {cost ticks burst clock : ℕ}
    (preBounds : Within cost 0 0 pre) (exactCost : traceCost pre = cost) (fits : cost ≤ ticks) :
    Within ticks burst clock (pre++tail) ↔ Within (ticks-cost) burst clock tail := by
  have total : traceCost (pre++tail) = cost + traceCost tail := by
    rw [← exactCost]; exact RAMBuckets.cost_append ..
  constructor
  · intro x
    refine ⟨?_,fun e he => x.length e (List.mem_append_right _ he),fun e he => x.choices e (List.mem_append_right _ he)⟩
    change traceCost tail ≤ _
    have h : traceCost (pre++tail) ≤ ticks := x.cost
    omega
  · intro x
    refine ⟨?_,fun e he => ?_,fun e he => ?_⟩
    · change traceCost (pre++tail) ≤ _
      have h : traceCost tail ≤ ticks-cost := x.cost
      omega
    · exact (List.mem_append.mp he).elim (fun h => (preBounds.length e h).trans (Nat.zero_le _)) (x.length e)
    · exact (List.mem_append.mp he).elim (fun h => (preBounds.choices e h).trans (Nat.zero_le _)) (x.choices e)

/-- At the real processor-memory initialization, removing the startup prefix gives
exactly the budgeted selected-body paths, including at a cutoff strictly below the
longest body trace. -/
noncomputable def chargedStartupEquiv {L : Layout} (fields : ProcessorFields L)
    (initial : m = processorMemory fields w) (he : eval.withoutAccept = true)
    (ticks burst clock : ℕ) (fits : pre.length+hs.length+2 ≤ ticks) :
    {x : Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb //
      Within (ticks-(pre.length+hs.length+2)) burst clock x.val.1} ≃
      NativePath (processorMachine (withStartup eval) pub mac s fields) ticks burst clock := by
  subst m
  let E := (startupReturnEquiv f eval start header stable).trans
    (returnAcceptEquiv (withStartup eval) pub mac s (processorMemory fields w) (withoutAccept he))
  apply Equiv.trans _ (boundedAcceptEquiv (withStartup eval) pub mac s fields ticks burst clock)
  apply E.subtypeEquiv
  intro x
  change _ ↔ Within ticks burst clock ((startupReturnEquiv f eval start header stable) x).val.1
  rw [startupReturnEquiv_val]
  apply Iff.symm
  apply within_prefix (dispatchPrefix_effects f start header).1 _ fits
  simp only [dispatchPrefix,traceCost,RAMBuckets.cost_append]
  change traceCost pre + (traceCost hs + 2) = _
  rw [start.deterministic_cost (by decide),header.deterministic_cost (by decide)]
  omega

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeBudgetValue.lean
section

/-! # The charged signed value of an evaluator continuation

The finite enumeration uses the actual chronological private choice blocks. It works
on a post-prefix RAM image, including all writes already made by the startup table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Pins
open scoped BigOperators Classical
open private Tapes tapesFinite from OAI.Computability.BorderVNP.ParseBatchScalarExtension

variable {w : ℕ}

/-- Returning native histories satisfying all three paper resource cutoffs on the current RAM image. -/
abbrev BoundedReturns (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) := {p : Returns c pub mac s m // Within ticks burst clock p.val.1}

/-- On any actual RAM image, the exact chronological choice blocks uniquely identify
every bounded return, including its final registers and memory. -/
instance finiteBoundedReturns (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) : Finite (BoundedReturns c pub mac s m ticks burst clock) := by
  let := tapesFinite ticks clock
  let key (x : BoundedReturns c pub mac s m ticks burst clock) : Tapes ticks clock :=
    ⟨x.val.val.1.map TeamRAM.Event.choices, by
      constructor
      · rw [List.length_map]
        have h := x.property.cost
        rw [RAMBuckets.cost_eq_length_add_probes] at h
        omega
      · intro b hb
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
        exact x.property.choices e he⟩
  apply Finite.of_injective key
  intro a b he
  have tapes : a.val.val.1.map TeamRAM.Event.choices = b.val.val.1.map TeamRAM.Event.choices := congrArg Subtype.val he
  have hr := a.val.property.execute
  rw [tapes,b.val.property.execute] at hr
  have same := (Option.some.inj hr).symm
  obtain ⟨_,ht,hm⟩ := a.val.property.eq_of_shared_events b.val.property (congrArg (· ++ []) same)
  exact Subtype.ext (Subtype.ext (Prod.ext same (Prod.ext ht hm)))

/-- Actual signed continuation value at a specified tick, burst and private-choice cutoff. -/
noncomputable def boundedValue (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) : ℤ :=
  letI := Fintype.ofFinite (BoundedReturns c pub mac s m ticks burst clock)
  ∑ p : BoundedReturns c pub mac s m ticks burst clock, pathWeight p.val.val.1

/-- Removing startup and common-tag dispatch from the fully charged initialized machine
leaves precisely the selected body's signed value at the remaining instruction budget. -/
theorem startup_selected_value (f : BroadcastFrame) (eval : Code) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {L : Layout} (fields : ProcessorFields L) (s : Bank w)
    {pre u mu hs b mb} (start : Runs pub mac unitStartup s (processorMemory fields w) pre u mu)
    (header : Runs pub mac readBroadcast u mu hs b mb) (stable : f.Stable (readings b))
    (he : eval.withoutAccept = true) (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks) :
    nativeValue (processorMachine (withStartup eval) pub mac s fields) ticks burst clock =
      boundedValue (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb
        (ticks-(pre.length+hs.length+2)) burst clock := by
  let := Fintype.ofFinite (BoundedReturns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb
    (ticks-(pre.length+hs.length+2)) burst clock)
  let := Fintype.ofFinite (NativePath (processorMachine (withStartup eval) pub mac s fields) ticks burst clock)
  let E := chargedStartupEquiv f eval start header stable fields rfl he ticks burst clock fit
  change (∑ p : NativePath _ ticks burst clock, pathWeight p.val) = ∑ p : BoundedReturns _ _ _ _ _ _ _ _, pathWeight p.val.val.1
  rw [← E.sum_comp (fun z => pathWeight z.val)]
  apply Finset.sum_congr rfl
  intro x _
  have events : (E x).val = dispatchPrefix f mb pre hs ++ x.val.val.1 :=
    congrArg Prod.fst (startupReturnEquiv_val f eval start header stable x.val)
  have pos := (dispatchPrefix_effects f start header).2
  rw [events]
  simp only [pathWeight,List.map_append,List.prod_append] at pos ⊢
  rw [pos,one_mul]

/-- If all real continuations meet their remaining resource allowances, the bounded
value is the signed sum over every native return. -/
theorem boundedValue_eq_sum (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) (budget : ∀ z : Returns c pub mac s m, Within ticks burst clock z.val.1)
    [Fintype (Returns c pub mac s m)] :
    boundedValue c pub mac s m ticks burst clock = ∑ z : Returns c pub mac s m, pathWeight z.val.1 := by
  let := Fintype.ofFinite (BoundedReturns c pub mac s m ticks burst clock)
  let E : Returns c pub mac s m ≃ BoundedReturns c pub mac s m ticks burst clock :=
    ⟨fun z => ⟨z,budget z⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  exact (E.sum_comp (fun z => pathWeight z.val.val.1)).symm

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/GeometryOutputPrefix.lean
section

/-! # Contiguous subarrays of the native geometry result

Prefixing a word array keeps its stable numerical order and preserves the other
frame's validity wire. The existing physical interpreter writes both arrays in
one execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VerifierNetwork GeometryFrameEncoding

variable {σ : Type*} [Fintype σ] {a b o : ℕ}

/-- One physical word array followed by an arbitrary further array and a validity flag. -/
noncomputable def prepend (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b)) :
    Frame σ (Outputs (a+o) b) :=
  (Crossing.parallelFrame p f).select (Sum.elim
    (fun q => Fin.addCases (fun i => Sum.inl (i,q.2)) (fun i => Sum.inr (.inl (i,q.2))) q.1)
    (fun _ => Sum.inr (.inr ())))

@[simp] theorem prepend_first (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b))
    (x : σ → Bool) (i : Fin a) (j : Fin b) :
    (prepend p f).eval x (.inl (i.castAdd o,j)) = p.eval x (i,j) := by simp [prepend]

@[simp] theorem prepend_rest (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b))
    (x : σ → Bool) (i : Fin o) (j : Fin b) :
    (prepend p f).eval x (.inl (Fin.natAdd a i,j)) = f.eval x (.inl (i,j)) := by simp [prepend]

@[simp] theorem prepend_valid (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b))
    (x : σ → Bool) : (prepend p f).eval x (.inr ()) = f.eval x (.inr ()) := by simp [prepend]

@[simp] theorem prepend_size (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b)) :
    (prepend p f).size = p.size+f.size := by simp [prepend]

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA GeometryAdvice DiagonalResidueRAM
variable {u w : ℕ}

/-- A successful native reconstruction produces the two contiguous addressed arrays with
their original Boolean-frame values, and every address below the scratch allocation is preserved. -/
theorem prefix_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (st : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : Layout) (base start : ℕ) (src : Fin u → ℕ) (p : Frame σ (Fin a × Fin b))
    (rest : Frame σ (Outputs o b)) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : st.Fits f w (pub 0).val) :
    let t := compile (prepend p rest) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    Placement pub l base start st.dense src t → PhysicalInput pub m f st L P l base start src t x →
    rest.eval input (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧ traceCost es ≤ GeometryAdvice.cost w u t.size (a+o) b ∧
      (∀ i : Fin a, mz (l.dest+i.val) = word w (ParseBatchSort.value fun j => p.eval input (i,j))) ∧
      (∀ i : Fin o, mz (l.dest+a+i.val) = word w (ParseBatchSort.value fun j => rest.eval input (.inl (i,j)))) ∧
      ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m addr := by
  intro t input place h valid
  have hv : validBit t (Sum.elim x Fin.elim0) = true :=
    (compiled_valid (prepend p rest) pins _).trans ((prepend_valid p rest input).trans valid)
  obtain ⟨es,z,mz,run,ct,_,out⟩ := reconstruct_runs pub mac s m f st L P l base start src t x fit space place h hv
  have raw (i : Fin (a+o)) : mz (l.dest+i.val) = word w (ParseBatchSort.value fun j =>
      (prepend p rest).eval input (.inl (i,j))) :=
    (out.words i).trans (congrArg (word w) (congrArg ParseBatchSort.value (funext fun j => bit_eval ..)))
  refine ⟨es,z,mz,run,ct,fun i => ?_,fun i => ?_,?_⟩
  · simpa using raw (i.castAdd o)
  · simpa [Nat.add_assoc] using raw (Fin.natAdd a i)
  · intro addr hv hp ht hd hs
    exact (out.outside addr (Or.inl hv) (Or.inl hp) (Or.inl ht) (Or.inl hd)).trans
      (st.image_outside m (Or.inl hs))

end GeometryOutput

end BorderVNP
end Computability
end OAI

end
