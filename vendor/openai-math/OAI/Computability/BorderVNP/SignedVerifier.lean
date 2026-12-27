-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ResidueEntryReaderExtension
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import OAI.Computability.BorderVNP.CoverLorentzFrames
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.ResidueEntryBudgetFamily
import OAI.Computability.BorderVNP.PackedScanSpec
import OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
import OAI.Computability.VPVNP.VerifierMachineSelector
import OAI.Computability.VPVNP.UniversalCountAdvice

-- OAI/Computability/BorderVNP/TransmissionJointGeometry.lean
section

/-! # Fitting the joint signed processor, wide geometry and private half-tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamScales Filter Packing
open GeometryAdviceRate (stripeWidth packetWords)

/-- The large batch reads the small scalar packet from the single designated bit in
each processor. It needs no second wide boot stripe. -/
def emptyBoot (offset : ℕ) : GeometryAdvice.Stripe := ⟨offset,0,0,0⟩

/-- The shared geometry occupies at most one eighth of the literal starting at one
quarter. The dense pointer is independent of the bit positions in the input. -/
def geometryStripe (literal bits r dense words : ℕ) : GeometryAdvice.Stripe :=
  ⟨literal/4,stripeWidth bits r,dense,words⟩

/-- The source and destination capacities hold together for the actual physical
program, all its native interior slots, the serialized geometry and every private
site description. A single choice of the growth exponent works for arbitrary fixed
description and runtime constants. -/
theorem eventually_joint_geometry (E D : ℕ) {α τ ξ : ℝ}
    (ha : 0 < α) (hsmall : α < 1/1000) (ht : 0 < τ) (hts : τ < α/100) (hx : 0 < ξ) (hxa : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ (A B : ℝ), 0 ≤ A → 0 ≤ B →
      ∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
        (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g),
      ∀ᶠ n : ℕ in atTop, ∀ (r other K V dB original gates u o b dense : ℕ)
        (L : Packing.Directory.Layout),
        1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → gates ≤ 4*original →
        ((original+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D →
        ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^D →
        (dB:ℝ) ≤ B*(logWidth r n:ℝ)^D → L.literal = literal α n →
        let W := logWidth r n^(E+1)
        let start := freeStart P lib r W n
        let words := packetWords gates u o b
        let bits := words*W
        let stripe := geometryStripe L.literal bits r dense words
        SiteGeometry P lib α ξ r n other W (Wires.sortExponent (block ξ n)) ∧
          JointRoom L start (siteFree P lib α r W n) (emptyBoot start) stripe ∧
          bits ≤ r*stripe.width ∧ GeometryAdviceRate.ticks gates u o b W + bits ≤ r*width n (95/100:ℝ) ∧
          dB ≤ L.literal/2 ∧ K^epochs τ n*V*dB ≤ teams α τ K n*r*(L.literal/2) := by
  obtain ⟨ωs,hs,site⟩ := eventually_siteGeometry E (by linarith : α < 3) hx (by linarith) hxa
  obtain ⟨ωg,hg,geom⟩ := GeometryAdviceRate.eventually_fits D (E+1) (by linarith : (95/100:ℝ) < 1-α/3)
  obtain ⟨ωt,ht',tails⟩ := eventually_private_directory_fits ha hsmall ht hts D
  obtain ⟨ωd,hd,desc⟩ := exists_polylog_budget D (by norm_num : (0:ℝ) < 1/2)
  let ω := min (min ωs ωg) (min ωt ωd)
  refine ⟨ω, lt_min (lt_min hs hg) (lt_min ht' hd), fun A B hA hB pc reg k routines m g Q Γ _ P lib => ?_⟩
  have grow := eventually_le_rounded_width (by linarith : (1/2:ℝ) < 1-α/3) (by linarith : 0 < 1-α/3)
    (by norm_num : (0:ℝ) < 1/2) B
  filter_upwards [site P lib,geom A 1 hA (by norm_num) (TeamSite.Processor.machine P lib) k reg,
    tails B hB,desc,grow,eventually_ge_atTop 1] with n ns ng nt nd nc hn
  intro r other K V dB original gates u o b dense L hr up hb hgate size data single lit W start words bits stripe
  have bound {z : ℝ} (hz : ω ≤ z) := admissible_smaller hn hz up
  have hw : (W:ℝ) ≤ 1*(logWidth r n:ℝ)^(E+1) := by dsimp [W]; norm_cast; omega
  have s := ns r hr (bound ((min_le_left ..).trans (min_le_left ..))) other
  obtain ⟨time,head,cap,_,ends⟩ := ng r original gates u o b W hr (bound ((min_le_left ..).trans (min_le_right ..)))
    hb hgate size hw
  have priv := nt r K V dB hr (bound ((min_le_right ..).trans (min_le_left ..))) data
  have hdB := single.trans ((mul_le_mul_of_nonneg_left
    (nd r hr (bound ((min_le_right ..).trans (min_le_right ..)))) hB).trans nc)
  have twice : 2*dB ≤ L.literal := by
    rw [lit]
    change 2*dB ≤ width n (1-α/3)
    exact_mod_cast (show 2*(dB:ℝ) ≤ (width n (1-α/3):ℝ) by linarith)
  have hstart : start < L.literal/4 := lit ▸ ((freeStart_eq P lib n).trans_lt head)
  have last : stripe.offset+stripe.width ≤ L.literal-L.literal/2 := by
    dsimp [stripe,geometryStripe,bits,words]; rwa [lit]
  refine ⟨s,⟨?_,le_rfl,?_,last⟩,cap,time,by omega,lit ▸ priv⟩
  · change start+(literal α n-start) = L.literal
    rw [← lit]; omega
  · change start+0 ≤ L.literal/4
    omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalScheduleGeometry.lean
section

/-! # Geometry, packet stream and tail estimates on the same processor range -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamContraction.ProcessorSlots VPVNP.BurstRAM
open GeometryAdviceRate (packetWords)

variable {pc m g : ℕ} {Q Γ : Type} [Fintype Q]

/-- Physical geometry and stream for the 64-register, 32-argument evaluator. -/
def jointGeometryAt (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (E d copies : ℕ) (α τ A B : ℝ) (n r : ℕ) : Prop :=
  ∀ V dB original gates u o b dense : ℕ, ∀ L : Packing.Directory.Layout,
    1 ≤ b → gates ≤ 4*original →
    ((original+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^d →
    ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^d →
    (dB:ℝ) ≤ B*(logWidth r n:ℝ)^d → L.literal = literal α n →
    let W := logWidth r n^(E+1)
    let R := teams α τ copies n
    let start := freeStart P lib r W n
    let words := packetWords gates u o b
    let bits := words*W
    let stripe := geometryStripe L.literal bits r dense words
    SiteGeometry P lib α (τ/5) r n (R-1) W (Wires.sortExponent (block (τ/5) n)) ∧
      JointRoom L start (siteFree P lib α r W n) (emptyBoot start) stripe ∧
      bits ≤ r*stripe.width ∧ GeometryAdviceRate.ticks gates u o b W + bits ≤ r*width n (95/100:ℝ) ∧
      dB ≤ L.literal/2 ∧ copies^epochs τ n*V*dB ≤ R*r*(L.literal/2)

/-- Uniformity in fixed program and library, with both chosen ahead of the input length. -/
def GeometryBudget (E d copies : ℕ) (α τ ω : ℝ) : Prop :=
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    ∀ {pc m g : ℕ} {Q Γ : Type} [Fintype Q]
      (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Q Γ m g),
      AdmissibleRange ω (jointGeometryAt P lib E d copies α τ A B)

theorem GeometryBudget.shrink {E d copies : ℕ} {α τ u v : ℝ}
    (b : GeometryBudget E d copies α τ v) (huv : u ≤ v) :
    GeometryBudget E d copies α τ u :=
  fun A B ha hb _ _ _ _ _ _ P lib => (b A B ha hb P lib).shrink huv

theorem exists_geometryBudget {α τ : ℝ} (ha : 0 < α) (has : α < 1/1000)
    (ht : 0 < τ) (hts : τ < α/100) (E d copies : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ GeometryBudget E d copies α τ ω := by
  obtain ⟨ω,hω,fit⟩ := eventually_joint_geometry E d ha has ht hts
    (show 0 < τ/5 by positivity) (show τ/5 ≤ α by linarith)
  refine ⟨ω,hω,?_⟩
  intro A B hA hB pc m g Q Γ fq P lib
  filter_upwards [fit A B hA hB P lib] with n hn
  intro r hr room V dB original gates u o b dense L
  exact hn r (teams α τ copies n-1) copies V dB original gates u o b dense L hr room

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMRealization.lean
section

/-!
# The staged native residue-entry routine over the ground field

Choose an interpolation extension and its one bounded circuit before the pin
pair and all monomial multiplicities. The physical input then consists of
delivered literal bits, the two independent pin intervals and the unsigned
tally interval. No polynomial evaluator or shared-memory circuit frame is
assumed as a primitive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResidueEntryInput ResiduePins ResidueBox ResidueIndex ResidueFourier
open ResidueEntryBudget Diagonal
open scoped BigOperators Classical

variable {w h pin tally p m D k : ℕ} {J Q G : Type*} [Fintype J] [Fintype Q] [Fintype G]

/-- For the same named query, packing the delivered literals and gathering
each input wire produces precisely the native cardinal obtained with the
already-initialized operands. -/
theorem staged_typed_card (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin (Fintype.card Q) → ℕ)
    (C : BooleanTranscript.Circuit (Fin (Fintype.card (Q ⊕ G))) k) (x : Q → Bool)
    (L : Layout base start dense src (Fintype.card G) k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub mem dense start (6+3*k+Fintype.card Q))
    (hbits : DiagonalTallyBits.WordsAt mem dense
      ((payload w base start (typedCircuit Q G C) src).map BurstRAM.wordBits))
    (hsrc : ∀ i, mem (src i) = wordBit w (number x i)) :
    Nat.card (StagedPaths pub mac s mem) = Nat.card (typedPaths pub mac base (start+6) C x s mem) := by
  let T := typedCircuit Q G C
  let x' := number x
  have hv := L.valuation
  have hp := L.packed
  have fit : (frame base (start+6) T).fits w := ⟨hv.trans (Nat.le_add_right _ _),by
    change start+6+3*k < _; omega⟩
  have hw := staged_count pub mac s mem base start dense src T x' L hpub hframe hbits hsrc
  have hc := native_count pub mac base (start+6) T x'
    (initialBank s (frame base (start+6) T)) (initialMemory mem base (start+6) T x') fit
    (initialBank_loaded ..) (initialMemory_query _ _ _ _ _ (by unfold gateBase at hv; omega))
    (initialMemory_advice mem base (start+6) T x')
  exact_mod_cast hw.trans hc.symm

variable {E ι : Type*} [Fintype ι] [Field E] [Fact p.Prime] [Algebra (ZMod p) E]

/-- The actual native code, executed on physical sources, realizes one
padded matrix entry for all monomial indices and all initial scratch. -/
def StagedEntries (G : Type*) [Fintype G] (BE : Module.Basis (Fin D) (ZMod p) E)
    (q H : ℕ) (hq : 0 < q) (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (g : ι → MvPolynomial (Option (Fin h)) E) (gadgets : J → E) (m tally : ℕ)
    (C : BooleanTranscript.Circuit (Fin (Fintype.card (Board.Physical h pin tally J ⊕ G))) k) : Prop :=
  let P := Board.Physical h pin tally J
  let codec := boxPinCodec h hβ hH
  ∀ (W : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s : Bank W) (mem : Memory W)
    (base start dense row col tallies : ℕ),
    let src : Fin (Fintype.card P) → ℕ := sourceAddress row col tallies ∘ (Fintype.equivFin P).symm
    Layout base start dense src (Fintype.card G) k W → (pub 0).val+30 < 2^W →
    packFrame pub mem dense start (6+3*k+Fintype.card P) →
    DiagonalTallyBits.WordsAt mem dense ((payload W base start (typedCircuit P G C) src).map BurstRAM.wordBits) →
    ∀ (r c : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : J → ℕ),
      (∀ j, mem (row+j.val) = wordBit W (r j)) → (∀ j, mem (col+j.val) = wordBit W (c j)) →
      (∀ (i : Fin h) (j : Fin tally), mem (tallies+i.val*tally+j.val) = wordBit W ((μ i).testBit j.val)) →
      (∀ (l : J) (j : Fin tally), mem (tallies+(h+(Fintype.equivFin J l).val)*tally+j.val) =
        wordBit W ((δ l).testBit j.val)) →
      Fits H (parameterShift μ) → (∀ i, μ i < 2^tally) → (∀ l, δ l < 2^m) → (∀ l, δ l < 2^tally) →
      (Nat.card (StagedPaths pub mac s mem) : ZMod p) =
        (codec.decode r).elim 0 fun i => (codec.decode c).elim 0 fun j =>
          weights BE H q hq g (.id E) (parameterShift μ) (∏ l, gadgets l ^ δ l) i j

set_option maxHeartbeats 2000000 in
/-- Full §10.2–11 matrix-entry realization from the ground-field equations.
The interpolation extension is constructed, the exponents and basis bits are
bounded, and the emitted native reader handles all fields of its query. -/
theorem exists_staged_over_base [Fintype E] [CharP E p]
    (BE : Module.Basis (Fin D) (ZMod p) E) (q H s m tally : ℕ) (hq : 0 < q)
    (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin) (g : ι → MvPolynomial (Option (Fin h)) E)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let width := (q-1) * ∑ t, (g t).totalDegree
    let idx := workWidth q H width
    let b := Nat.clog 2 p
    let w := b+1
    let h' := Fintype.card (Option (Fin h))
    ∃ N ≤ Fintype.card E * (width+1), width < N-1 ∧
      ∃ d, D ≤ Nat.clog 2 N ∧ d ≤ Nat.clog 2 N ∧ p ≤ N ∧
      ∃ k ≤ boardBudget h idx D m pin (Fintype.card (Input (Fin h) idx D J m d w b))
        (jointBudget h' idx D d w (Fintype.card J) m
          (gadgetBudget (Fintype.card ι) h' s (q-1).size (N-1-1).size idx (Fintype.card J) m)),
      ∃ C, StagedEntries (Guess (Fin h) d w b) BE q H hq hβ hH g gadgets m tally (k := k) C := by
  intro width idx b w h'
  obtain ⟨K,hK,hfin,hAlg,φ,d,BK,hfield,hcard,hD,hd,hpN⟩ := ResidueEntryVerifier.exists_bounded_grid_basis p BE width
  let N := Fintype.card K
  have hs : Fintype.card Kˣ = N-1 := Fintype.card_units K
  have hp : p < 2^w := (ResidueEntryField.dimensions_le BK (Nat.le_pow_clog Nat.one_lt_two N)).2.2
  obtain ⟨k,hk,C,native⟩ := exists_physical_entry (tally := tally) (m := m) (idx := idx) BE BK φ hp q H width s
    hq hβ hH (workWidth_fit q H width) g rfl hfield hg gadgets
  refine ⟨N,hcard,hs ▸ hfield,d,hD,hd,hpN,k,?_,C,?_⟩
  · rw [← hs]; exact hk
  intro W pub mac state mem base start dense row col tallies src L hpub hframe hbits r c μ δ hr hc hm hdg hμ hu hδ hδt
  let raw := Board.physicalInput (tally := tally) r c μ δ
  have hsrc := sourceAddress_value mem row col tallies r c μ δ hr hc hm hdg
  have cc := staged_typed_card pub mac state mem base start dense src C raw L hpub hframe hbits hsrc
  rw [cc]
  exact native W pub mac base (start+6) state mem (L.valuation.trans (Nat.le_add_right _ _))
    (by have := L.packed; omega) r c μ δ hμ hu hδ hδt

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalResidueRAMPathSum.lean
section

/-! # The finite signed sum of staged residue traces used by the enclosing evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
variable (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
variable (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
variable (hframe : packFrame pub mem dense start (6+3*k+u))
variable (hbits : DiagonalTallyBits.WordsAt mem dense ((payload w base start c src).map BurstRAM.wordBits))
variable (hsrc : ∀ i, mem (src i) = wordBit w (x i))

/-- The witness equivalence on physical staged memory, preserving one path
for each accepting bit assignment. -/
noncomputable def stagedWitnessEquiv :
    {y : Fin v → Bool // c.eval (Sum.elim x y) = true} ≃ StagedPaths pub mac s mem := by
  classical
  let h := prepare_runs pub mac s mem base start dense src c x L hpub hframe hbits hsrc
  let z := h.choose
  let mz := h.choose_spec.choose
  have hr := h.choose_spec.choose_spec
  have prep : Runs pub mac prepare s mem hr.1.choose z mz := hr.1.choose_spec.1
  have hf : (frame base (start+6) c).fits w := ⟨L.valuation.trans (Nat.le_add_right _ _),by
    change start+6+3*k < _; have := L.packed; omega⟩
  exact (witnessEquiv pub mac base (start+6) c x z mz hf hr.2.1 hr.2.2.1 hr.2.2.2).trans (prefixEquiv prep)

include L hpub hframe hbits hsrc in
/-- All native event histories, including the prefix, form a finite type.
This statement applies even when the verifier has no accepting witnesses. -/
theorem staged_finite : Finite (StagedPaths pub mac s mem) := by
  exact Finite.of_equiv {y : Fin v → Bool // c.eval (Sum.elim x y) = true}
    (stagedWitnessEquiv pub mac s mem base start dense src c x L hpub hframe hbits hsrc)

/-- Signed contribution of a chronological trace. -/
def signedWeight (es : List (TeamRAM.Event w)) : ℤ :=
  (es.map fun e => e.sign.value).prod

/-- A checked positive trace contributes one, including for an empty sequence. -/
theorem TraceOK.signedWeight {es : List (TeamRAM.Event w)} {bs : List Bool} {n : ℕ}
    (h : TraceOK es bs n) : signedWeight es = 1 := by
  have he : ∀ e ∈ es, e.sign = .plus := h.2.2
  unfold DiagonalResidueRAM.signedWeight
  clear h
  induction es with
  | nil => rfl
  | cons a es ih =>
    rw [List.map_cons,List.prod_cons,he a (by simp)]
    exact (one_mul _).trans (ih (fun e he' => he e (by simp [he'])))

include L hpub hframe hbits hsrc in
/-- The signed sum over all actual staged native paths is their cardinality.
The enclosing team may choose its own equivalent finite enumeration. -/
theorem staged_signed_sum [Fintype (StagedPaths pub mac s mem)] :
    (∑ path : StagedPaths pub mac s mem, signedWeight path.val) = (Nat.card (StagedPaths pub mac s mem) : ℤ) := by
  have one (z : StagedPaths pub mac s mem) : signedWeight z.val = 1 := by
    obtain ⟨_,_,h⟩ := staged_trace pub mac s mem base start dense src c x L hpub hframe hbits hsrc z
    exact h.signedWeight
  simp [one,Nat.card_eq_fintype_card]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryScalar.lean
section

/-!
# Canonical binary encoding of an arbitrary matrix scalar

Lemma 10.1 allows any element of the finite coefficient field in a matrix query.
The input supplies its prime-field basis coordinates in binary. A linear-size
arithmetic circuit reconstructs the scalar, so one reader handles the entire
coefficient field without storing a table of its elements.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ResiduePins ResidueFourier ResidueBox ResidueIndex ResidueEntryInput ResidueEntryBudget
open ResidueEntryOutput ResidueEntryVerifierCore ResidueEntryField
open VPVNP ExactQuantumFactoring MvPolynomial
open scoped BigOperators Classical

/-- Little-endian base-two reconstruction using ring-valued bits. -/
def binaryValue {R : Type*} [Ring R] : (m : ℕ) → (Fin m → R) → R
  | 0, _ => 0
  | m+1, b => 2 * binaryValue m (b ∘ Fin.succ) + b 0

/-- Reconstruct the natural numeral inside the ring, in any characteristic. -/
theorem binaryValue_bits {R : Type*} [CommRing R] (m n : ℕ) (h : n < 2^m) :
    binaryValue m (fun i => if n.testBit i.val then (1 : R) else 0) = n := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [binaryValue, hn]
  | succ m ih =>
    let k := n >>> 1
    have hk : k < 2 ^ m := by rw [pow_succ] at h; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    have hbits : (fun i : Fin (m+1) => if n.testBit i.val then (1:R) else 0) ∘ Fin.succ =
        (fun i => if k.testBit i.val then 1 else 0) := by
      funext i; simp [k, Nat.testBit_shiftRight, Nat.add_comm]
    have ht := n.bit_testBit_zero_shiftRight_one
    change Nat.bit (n.testBit 0) k = n at ht
    rw [binaryValue, hbits, ih _ hk]
    cases hbit : n.testBit 0 <;> simp [hbit, Nat.bit] at ht ⊢ <;> rw [← ht] <;> push_cast <;> ring

/-- Formal evaluation commutes with binary reconstruction. -/
theorem map_binaryValue {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (m : ℕ) (b : Fin m → R) :
    φ (binaryValue m b) = binaryValue m (φ ∘ b) := by
  induction m with
  | zero => simp [binaryValue]
  | succ m ih => simp [binaryValue, ih, Function.comp_assoc, map_ofNat]

private theorem size_binaryValue {R σ : Type*} [CommRing R] (m : ℕ) (x : Fin m → σ) :
    circuitSize (binaryValue m (fun i => X (x i) : Fin m → MvPolynomial σ R)) ≤ 2*m := by
  induction m with
  | zero => simpa only [binaryValue, Nat.mul_zero, map_zero] using (circuitSize_C (σ := σ) (0:R)).le
  | succ m ih =>
    rw [binaryValue]
    let V := binaryValue m (fun i => (X (x i.succ) : MvPolynomial σ R))
    have hv : circuitSize V ≤ 2*m := ih (x ∘ Fin.succ)
    have hm := circuitSize_binOp_le .mul (C (2:R)) V
    have ha := circuitSize_binOp_le .add (C (2:R) * V) (X (x 0))
    simp only [BinOp.apply, circuitSize_C, circuitSize_X, Nat.zero_add, Nat.add_zero] at hm ha
    change circuitSize ((2 : MvPolynomial σ R) * V + X (x 0)) ≤ 2*(m+1)
    have bound : circuitSize (C (2:R) * V + X (x 0)) ≤ 2*(m+1) := by omega
    simpa only [map_ofNat] using bound

variable {σ ι E K : Type*} [Fintype σ] [Fintype ι] [Field E] [Field K] [Fintype K]
variable {p idx D d w : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- The input coordinate words, interpreted through the field basis and embedding. -/
noncomputable def scalarPolynomial (σ : Type*) (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E)
    (φ : E →+* K) : MvPolynomial (GadgetInput σ idx (Fin D) m) K :=
  ∑ j, C (φ (BE j)) * binaryValue m (fun i => X (.inr (j,i)))

omit [Fintype K] [Algebra (ZMod p) K] in
private theorem scalar_size (σ : Type*) (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E)
    (φ : E →+* K) : circuitSize (scalarPolynomial σ idx m BE φ) ≤ D*(2*m+2) := by
  let term := fun j : Fin D => C (φ (BE j)) * binaryValue m
    (fun i => (X (.inr (j,i)) : MvPolynomial (GadgetInput σ idx (Fin D) m) K))
  have size_term (j : Fin D) : circuitSize (term j) ≤ 2*m+1 := by
    apply (circuitSize_binOp_le .mul ..).trans
    rw [circuitSize_C, Nat.zero_add]
    exact Nat.add_le_add_right (size_binaryValue m _) 1
  have size_sum (s : Finset (Fin D)) : circuitSize (∑ j ∈ s, term j) ≤ s.card*(2*m+2) := by
    induction s using Finset.induction_on with
    | empty => simpa using (circuitSize_C (σ := GadgetInput σ idx (Fin D) m) (0:K)).le
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.add_mul, one_mul]
      have := size_term j
      exact (circuitSize_binOp_le .add ..).trans (by omega)
  simpa only [scalarPolynomial, term, Finset.card_univ, Fintype.card_fin] using size_sum Finset.univ

omit [Fintype σ] [Fintype K] [Algebra (ZMod p) K] in
private theorem scalar_eval (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E) (φ : E →+* K)
    (a : E) (hm : p ≤ 2^m) (z : GadgetInput σ idx (Fin D) m → K)
    (hz : ∀ j i, z (.inr (j,i)) = if (BE.coord j a).val.testBit i.val then 1 else 0) :
    eval z (scalarPolynomial σ idx m BE φ) = φ a := by
  rw [scalarPolynomial, map_sum]
  conv_rhs => rw [← BE.sum_repr a, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, eval_C, map_binaryValue]
  have e : eval z ∘ (fun i : Fin m => X (.inr (j,i))) =
      (fun i => if (BE.coord j a).val.testBit i.val then 1 else 0) := by
    funext i; rw [Function.comp_apply, eval_X, hz]
  rw [e, binaryValue_bits m _ ((ZMod.val_lt _).trans_le hm)]
  change φ (BE j) * ((BE.coord j a).val : K) = φ (BE.coord j a • BE j)
  have hs : BE.coord j a • BE j = ((BE.coord j a).val : E) * BE j := by
    rw [Algebra.smul_def, ← map_natCast (algebraMap (ZMod p) E), ZMod.natCast_zmod_val]
  rw [hs, map_mul, map_natCast, mul_comm]

omit [Algebra (ZMod p) K] in
/-- One shared field circuit works for all additive-coordinate encodings of a coefficient,
all basis rows and all exponents. -/
theorem exists_scalar_dag (BE : Module.Basis (Fin D) (ZMod p) E) (φ : E →+* K)
    (q H width idx s m : ℕ) (hq : 0 < q) (hm : p ≤ 2^m)
    (hw : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : width = (q-1) * ∑ t, (g t).totalDegree) (hg : ∀ t, circuitSize (g t) ≤ s) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s (q-1).size
        (Fintype.card Kˣ-1).size idx + D*(2*m+2)+1,
      ∃ c : Circuit K (GadgetInput σ idx (Fin D) m) n, ∀ a b : E, ∀ e μ k : Exponent σ,
        Fits H e → Fits H μ → Fits H k → ∀ x : Option σ → Kˣ,
        c.eval id (Sum.elim (queryAssignment q H width idx x (encode idx H e μ k) 1 (φ b))
          (fun (j,i) => if (BE.coord j a).val.testBit i.val then 1 else 0)) =
          pathSummand φ q g a b e μ k x := by
  let A := GadgetInput σ idx (Fin D) m
  let S := scalarPolynomial σ idx m BE φ
  obtain ⟨n, hn, c, hc⟩ := exists_rawEntryCircuit φ q H width idx s hq hw g hwidth hg
  let c' := c.subst (fun i => Sum.inl (Sum.inl i : A)) id
  obtain ⟨r, hr⟩ := circuitSize_spec S
  refine ⟨n+circuitSize S+1, Nat.add_le_add_right (Nat.add_le_add hn (scalar_size σ idx m BE φ)) _,
    c'.combine .mul r, ?_⟩
  intro a b e μ k he hμ hk x
  let y := queryAssignment q H width idx x (encode idx H e μ k) (1:K) (φ b)
  let z := Sum.elim y (fun j : Fin D × Fin m => if (BE.coord j.1 a).val.testBit j.2.val then (1:K) else 0)
  have hbase : c'.eval id z = pathSummand φ q g 1 b e μ k x := by
    simp only [c', Circuit.eval_subst, Sum.elim_inl]
    change c.eval id (queryAssignment q H width idx x (encode idx H e μ k) (1:K) (φ b)) = _
    simpa only [map_one] using hc 1 b e μ k he hμ hk x
  have hscalar : r.eval id z = φ a := by
    trans eval z r.polynomial
    · rw [Circuit.polynomial, Circuit.eval_hom]
      congr 1 <;> funext i <;> simp
    · rw [hr]
      exact scalar_eval idx m BE φ a hm z (fun _ _ => rfl)
  change (c'.combine .mul r).eval id z = _
  rw [Circuit.eval_combine, hbase, hscalar]
  simp only [BinOp.apply, pathSummand, map_one, one_mul]
  split_ifs <;> ring

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryScalarReader.lean
section

/-! # A single polynomial-size entry reader for all field coefficients

The word-bank interpretation here is the additive prime-field basis encoding, with one
word per coefficient. The sum ranges over actual binary guesses. It therefore supplies
the arbitrary-scalar computation in Lemma 10.1 independently of the multiplicative
gadget encoding needed later for §11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open VPVNP ExactQuantumFactoring Module ResidueEntryBudget ResidueEntryInput
open ResidueFourier ResiduePins ResidueBox ResidueIndex ResidueEntryOutput
open ResidueEntryVerifierCore ResidueEntryField
open scoped BigOperators Classical

/-- A single shared bounded Boolean circuit for all arbitrary scalar queries at the
given scale, with canonical additive basis coordinates and an exact prime-field count. -/
def ScalarEntryReader {σ ι E : Type*} [Fintype σ] [Fintype ι] [Field E] [Fintype E]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E)
    (q : ℕ) (hq : 0 < q) (H s : ℕ) (g : ι → MvPolynomial (Option σ) E) : Prop :=
    let width := (q-1) * ∑ t, (g t).totalDegree
    let idx := workWidth q H width
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let w := b+1
    ∃ N ≤ Fintype.card E * (width+1), width < N-1 ∧
      ∃ d, D ≤ Nat.clog 2 N ∧ d ≤ Nat.clog 2 N ∧ p ≤ N ∧
      ∃ circuit : BooleanNetwork (Fintype.card (Input σ idx D (Fin D) b d w b)) 1,
        circuit.net.count ≤ jointBudget h idx D d w D b
          (entryGateBudget (Fintype.card ι) h s (q-1).size (N-1-1).size idx + D*(2*b+2)+1) ∧
        ∀ (a : E) (μ : Exponent σ), Fits H μ → ∀ i j : Index (Fin D) σ H,
          (∑ guess : Guess σ d w b → Bool, if circuit.eval (number (Sum.elim
            (encodeQuery idx H b i.2.val μ j.2.val i.1 j.1 (fun l => (BE.coord l a).val)) guess)) 0
            then (1 : ZMod p) else 0) = weights BE H q hq g (.id E) μ a i j

/-- The concrete arbitrary-scalar reader on the bounded interpolation extension.
Both the field and the Boolean network are fixed before the coefficient, monomial
and two pin indices are supplied. -/
theorem exists_scalar_reader {σ ι E : Type*} [Fintype σ] [Fintype ι] [Field E] [Fintype E]
    (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E] {D : ℕ}
    (BE : Basis (Fin D) (ZMod p) E) (q H s : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s) :
    ScalarEntryReader BE q hq H s g := by
  unfold ScalarEntryReader
  intro width idx h b w
  obtain ⟨K, hK, hfin, hAlgebra, φ, d, BK, hfield, hcard, hD, hd, hpN⟩ :=
    exists_bounded_grid_basis p BE width
  let N := Fintype.card K
  have hsize : Fintype.card Kˣ = N-1 := Fintype.card_units K
  have hp : p < 2^w := (dimensions_le BK (Nat.le_pow_clog Nat.one_lt_two N)).2.2
  choose π hπ using fun j => exists_coordinate_extension p φ (BE.coord j)
  obtain ⟨k, hk, C, hc⟩ := exists_scalar_dag BE φ.toRingHom q H width idx s b hq
    (Nat.le_pow_clog Nat.one_lt_two p) (workWidth_fit q H width) g rfl hg
  let F := verifier BK hp C (fieldNet (b := b) q H width BK (φ ∘ BE)) (valid p) yNet (project w BK π)
  have budget := joint_count (b := b) q H width BK hp C (φ ∘ BE) π
  rw [Fintype.card_fin] at budget
  rw [hsize] at hk
  refine ⟨N, hcard, hsize ▸ hfield, d, hD, hd, hpN, F, budget.trans (jointBudget_mono_dag h idx D d w D b hk), ?_⟩
  intro a μ hm i j
  have h := counted_scalar BE BK φ π hπ hp q H width hq g hfield a C i j μ
    (fun l => (BE.coord l a).val) (fun x => hc a (BE i.1) i.2.val μ j.2.val
      (fits_of_inBox i.2.property) hm (fits_of_inBox j.2.property) x)
  simpa only [build, Transcript.circuit_eval] using h

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedScan.lean
section

/-! # Boolean circuit for segmented prefix sums of sorted wire records

Each row appends just its new sum bits. The input pins and all old sum pins are
retained by wire selection, so their arithmetic gates are shared by later rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {k w : ℕ}

/-- Read one unsigned, most-significant-bit-first field in the raw table. -/
def read {σ : Type*} {w : ℕ} (x : σ → Bool) (pins : ℕ → Fin w → σ) (i : ℕ) : ℕ :=
  value (x ∘ pins i)

private def equalKey {ι : Type*} (a b : Fin k → ι) : Expr ι := .and (leExpr a b) (leExpr b a)

private theorem equalKey_eval {ι : Type*} (a b : Fin k → ι) (x : ι → Bool) :
    (equalKey a b).eval x = decide (value (x ∘ a) = value (x ∘ b)) := by
  simp only [equalKey, StatementCircuit.Expr.eval, leExpr_eval]
  by_cases h : value (x ∘ a) = value (x ∘ b)
  · simp [h]
  · simp [h]
    omega

private abbrev Previous (σ : Type*) (rows w : ℕ) := σ ⊕ (Fin rows × Fin w)

private def rowExpr (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) :
    (t : ℕ) → Fin w → Expr (Previous σ t w)
  | 0, b => .input (.inl (width 0 b))
  | t+1, b =>
    let flag := equalKey (Sum.inl ∘ key (t+1)) (Sum.inl ∘ key t)
    let cur := fun i => StatementCircuit.Expr.input (.inl (width (t+1) i))
    let prev := fun i => StatementCircuit.Expr.input (.inr (Fin.last t, i))
    mux flag (addWord cur prev b) (cur b)

private theorem row_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (t : ℕ) (b : Fin w) :
    (rowExpr key width t b).size ≤ 60*k+16*w+33 := by
  cases t with
  | zero => simp [rowExpr, StatementCircuit.Expr.size]
  | succ t =>
    have h := sumWord_size_le false
      (fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w)))
      (fun i : Fin w => StatementCircuit.Expr.input (.inr (Fin.last t,i))) 1
      (fun _ => le_rfl) (fun _ => le_rfl) b
    simp only [rowExpr, mux, equalKey, StatementCircuit.Expr.size, leExpr_size, addWord]
    omega

private def retain (t w : ℕ) (row : Fin (t+1) × Fin w) : Previous σ t w ⊕ Fin w :=
  Fin.lastCases (.inr row.2) (fun i => .inl (.inr (i, row.2))) row.1

variable [Fintype σ]

private noncomputable def advance (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (t : ℕ) :
    Frame (Previous σ t w) (Fin (t+1) × Fin w) :=
  (((Frame.initial id).step (rowExpr key width t)).withInput).select (retain t w)

/-- Compile all inclusive per-key prefix totals. Each earlier row remains a live block of wires. -/
noncomputable def scan (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) :
    (rows : ℕ) → Frame σ (Fin rows × Fin w)
  | 0 => Frame.initial (fun p => p.1.elim0)
  | t+1 => (advance key width t).subst (scan key width t).withInput

private theorem scan_old (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (i : Fin t) (b : Fin w) :
    (scan key width (t+1)).eval x (i.castSucc,b) = (scan key width t).eval x (i,b) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_castSucc,
    Frame.withInput_eval_inl, Frame.withInput_eval_inr]

private theorem scan_new (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (b : Fin w) :
    (scan key width (t+1)).eval x (Fin.last t,b) =
      (rowExpr key width t b).eval ((scan key width t).withInput.eval x) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_last,
    Frame.withInput_eval_inr, Frame.step_eval]
  congr 1
  funext p
  exact Frame.initial_eval id _ p

/-- A table of `rows` wire records needs only `rows*w*(60*k+16*w+33)` Boolean gates. -/
theorem scan_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    (scan key width rows).size ≤ rows * (w*(60*k+16*w+33)) := by
  induction rows with
  | zero => simp [scan]
  | succ t ih =>
    have h := Frame.step_size_le (Frame.initial (id : Previous σ t w → _))
      (rowExpr key width t) _ (row_size key width t)
    simp only [Frame.initial_size, zero_add, Fintype.card_fin] at h
    simpa only [scan, Frame.subst_size, Frame.withInput_size, advance, Frame.select_size,
      Nat.succ_mul] using Nat.add_le_add ih h

/-- When run totals fit in the output word, every row gives its exact inclusive run total.
No assumption on sorting is needed for this contiguous-run version. -/
theorem scan_value (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ)
    (x : σ → Bool) (fits : ∀ j < rows, segmentTotal (read x key) (read x width) j < 2^w)
    (i : Fin rows) : value (fun b => (scan key width rows).eval x (i,b)) =
      segmentTotal (read x key) (read x width) i.val := by
  induction rows with
  | zero => exact i.elim0
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.val_last, scan_new]
      cases t with
      | zero => simp [rowExpr, segmentTotal, StatementCircuit.Expr.eval, read, Function.comp_def]
      | succ t =>
        let f := scan key width (t+1)
        let z := f.withInput.eval x
        let flag : Expr (Previous σ (t+1) w) := equalKey (Sum.inl ∘ key (t+1)) (Sum.inl ∘ key t)
        let cur := fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w))
        let prev := fun i : Fin w => (StatementCircuit.Expr.input (.inr (Fin.last t, i)) : Expr (Previous σ (t+1) w))
        have hf : flag.eval z = decide (read x key (t+1) = read x key t) := by
          simp [flag, z, equalKey_eval, read, Function.comp_def]
          rfl
        have hc : wordValue z cur = read x width (t+1) := by
          simp [wordValue, z, cur, StatementCircuit.Expr.eval, read, Function.comp_def]
        have hp : wordValue z prev = segmentTotal (read x key) (read x width) t := by
          simpa [wordValue, z, prev, StatementCircuit.Expr.eval, f] using
            ih (fun j hj => fits j (by omega)) (Fin.last t)
        change value (fun b => (mux flag (addWord cur prev b) (cur b)).eval z) = _
        by_cases he : read x key (t+1) = read x key t
        · simp only [mux_eval, hf, he, decide_true, ite_true, segmentTotal]
          have hfit := fits (t+1) (by omega)
          rw [segmentTotal, ite_eq_left he, ← hc, ← hp] at hfit
          exact (addWord_value z cur prev hfit).trans (congrArg₂ Nat.add hc hp)
        · simp only [mux_eval, hf, he, decide_false, Bool.false_eq_true, ite_false,
            segmentTotal, Nat.add_zero]
          exact hc
    · simpa only [scan_old, Fin.val_castSucc] using ih (fun j hj => fits j (by omega)) j

private def offsetBits (width : ℕ → Fin w → σ) (rows : ℕ) (i : Fin rows × Fin w) :
    Expr (Previous σ rows w) :=
  subWord (fun b => .input (.inr (i.1,b))) (fun b => .input (.inl (width i.1 b))) i.2

/-- Compile the first wire offset of each bundle within its key bucket. -/
noncomputable def offsetScan (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    Frame σ (Fin rows × Fin w) :=
  (scan key width rows).withInput.step (offsetBits width rows)

/-- Reading exclusive offsets adds only one subtraction per row. -/
theorem offsetScan_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    (offsetScan key width rows).size ≤ rows * (w*(60*k+40*w+63)) := by
  have h := Frame.step_size_le (scan key width rows).withInput (offsetBits width rows)
    (24*w+30) (fun i => subWord_size_le _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) i.2)
  simp only [Frame.withInput_size, Fintype.card_prod, Fintype.card_fin] at h
  have hs := scan_size key width rows
  change (offsetScan key width rows).size ≤ _ at h
  calc
    _ ≤ (scan key width rows).size + rows*w*(24*w+30) := h
    _ ≤ rows*(w*(60*k+16*w+33)) + rows*w*(24*w+30) := Nat.add_le_add_right hs _
    _ = _ := by ring

/-- For a sorted table the exclusive offset sums precisely the widths of earlier rows
in the same bucket. -/
theorem offsetScan_value (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ)
    (x : σ → Bool) (fits : ∀ j < rows, segmentTotal (read x key) (read x width) j < 2^w)
    (sorted : ∀ i j, i ≤ j → j < rows → read x key i ≤ read x key j) (i : Fin rows) :
    value (fun b => (offsetScan key width rows).eval x (i,b)) =
      ∑ j ∈ Finset.range i.val, if read x key j = read x key i then read x width j else 0 := by
  let z := (scan key width rows).withInput.eval x
  let total := fun b : Fin w => (StatementCircuit.Expr.input (.inr (i,b)) : Expr (Previous σ rows w))
  let cur := fun b : Fin w => (StatementCircuit.Expr.input (.inl (width i b)) : Expr (Previous σ rows w))
  have ht : wordValue z total = segmentTotal (read x key) (read x width) i := by
    simpa [wordValue, z, total, StatementCircuit.Expr.eval] using scan_value key width rows x fits i
  have hc : wordValue z cur = read x width i := by
    simp [wordValue, z, cur, StatementCircuit.Expr.eval, read, Function.comp_def]
  have hle : wordValue z cur ≤ wordValue z total := by
    rw [hc, ht]
    exact width_le_total _ _ _
  simp only [offsetScan, Frame.step_eval, offsetBits]
  change wordValue z (subWord total cur) = _
  rw [subWord_value _ _ _ hle, hc, ht]
  exact total_sub_eq_sum _ _ _ (fun a b hab hbi => sorted a b hab (lt_of_le_of_lt hbi i.isLt))

end PackedScan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingRankAdder.lean
section

/-!
# Adding a fixed table entry to a binary rank

The include-or-exclude ranking table has fixed integer entries. Each output bit of
addition by such a constant has a formula of linear size in its position. The ripple
carry through a constant bit uses either a single AND or a single OR.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {σ : Type*}

/-- Carry from all lower-order positions in a binary addition by the constant `a`. -/
def carryExpr (wire : ℕ → Expr σ) (a : ℕ) : ℕ → Expr σ
  | 0 => .const false
  | j+1 => if a.testBit j then .or (wire j) (carryExpr wire a j)
           else .and (wire j) (carryExpr wire a j)

/-- Output bit `j` after adding the fixed natural number `a`. -/
def addConstBit (wire : ℕ → Expr σ) (a j : ℕ) : Expr σ :=
  let c := carryExpr wire a j
  let v := Expr.mux (wire j) (.not c) c
  if a.testBit j then .not v else v

private theorem carryExpr_eval (wire : ℕ → Expr σ) (input : σ → Bool) (a x w j : ℕ) (hj : j ≤ w)
    (h : ∀ i < j, (wire i).eval input = x.testBit i) :
    (carryExpr wire a j).eval input = BitVec.carry j (BitVec.ofNat w x) (BitVec.ofNat w a) false := by
  induction j with
  | zero => simp [carryExpr, Expr.eval]
  | succ j ih =>
    have hjw : j < w := by omega
    have prev := ih (by omega) (fun i hi => h i (by omega))
    rw [BitVec.carry_succ]
    simp only [BitVec.getLsbD_ofNat, hjw, decide_true, Bool.true_and]
    cases ha : a.testBit j <;> cases hx : x.testBit j <;>
      simp [carryExpr, ha, Expr.eval, h j (by omega), hx, prev, Bool.atLeastTwo]

/-- The formula computes the requested bit of the ordinary natural-number sum. -/
theorem addConstBit_eval (wire : ℕ → Expr σ) (input : σ → Bool) (a x j : ℕ)
    (h : ∀ i ≤ j, (wire i).eval input = x.testBit i) :
    (addConstBit wire a j).eval input = (a+x).testBit j := by
  let w := j+1
  have hj : j < w := by dsimp [w]; omega
  have hc := carryExpr_eval wire input a x w j hj.le (fun i hi => h i hi.le)
  have hsum := BitVec.getLsbD_add hj (BitVec.ofNat w x) (BitVec.ofNat w a)
  rw [BitVec.ofNat_add_ofNat, Nat.add_comm x a] at hsum
  simp only [BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and] at hsum
  rw [hsum, ← hc]
  cases ha : a.testBit j <;> cases hx : x.testBit j <;>
    simp [addConstBit, ha, hx, Expr.eval, h j le_rfl]

private theorem carryExpr_size (wire : ℕ → Expr σ) (a j : ℕ) (h : ∀ i, (wire i).size ≤ 1) :
    (carryExpr wire a j).size ≤ 2*j+1 := by
  induction j with
  | zero => simp [carryExpr, Expr.size]
  | succ j ih =>
    have := h j
    cases ha : a.testBit j <;> simp only [carryExpr, ha, Bool.false_eq_true, ↓reduceIte, Expr.size] <;> omega

/-- At most four formula nodes per lower bit and ten further nodes for the selected bit. -/
theorem addConstBit_size (wire : ℕ → Expr σ) (a j : ℕ) (h : ∀ i, (wire i).size ≤ 1) :
    (addConstBit wire a j).size ≤ 4*j+10 := by
  have hc := carryExpr_size wire a j h
  have hw := h j
  cases ha : a.testBit j <;>
    simp only [addConstBit, ha, Bool.false_eq_true, ↓reduceIte, Expr.mux, Expr.size] <;> omega

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/SignedVerifier.lean
section

/-!
# Verifying the sign of a universal path

The decoder and transition layers are shared with the exact-circuit verifier.
At the signed clock we read both the accepting state and the symbol at the work
head. This yields one Boolean output for each of the two possible nonzero signs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace SignedVerifier

open VPVNP VPVNP.UniversalMachine VPVNP.VerifierMachineDecode
open VPVNP.VerifierMachineIteration VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch.Frame (step_gate_count_sum)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size)

private abbrev Inputs (n T : ℕ) := Fin n ⊕ Fin T
private abbrev Decoded (n T : ℕ) := Inputs n T ⊕ DecoderWire n

private noncomputable def parse (n T : ℕ) : Frame (Inputs n T) (Decoded n T) :=
  ((decoder n).subst (Frame.initial Sum.inl)).withInput

private def initExpr (n T : ℕ) : Slice n T T → Expr (Decoded n T)
  | .inl i => .input (.inl i)
  | .inr (.inl d) => .input (.inr d)
  | .inr (.inr j) => initialRegisterExpr (fun i => .inl (.inl i)) (.inr .empty) j

private noncomputable def start (n T : ℕ) := (parse n T).step (initExpr n T)

private theorem parse_word {n T : ℕ} (x : Fin n → Bool) (w : Fin T → Bool) :
    (Frame.initial Sum.inl : Frame (Inputs n T) (Fin n)).eval (Sum.elim x w) = x := by
  funext i
  simp

private theorem start_decode {n T : ℕ} (x : Fin n → Bool) (w : Fin T → Bool) (d : DecoderWire n) :
    (start n T).eval (Sum.elim x w) (.inr (.inl d)) = (decoder n).eval x d := by
  simp [start, initExpr, Expr.eval, parse, parse_word]

private theorem start_size_le (n T : ℕ) :
    (start n T).size ≤ (decoder n).size + Fintype.card (Slice n T T) * 2 := by
  have h := Frame.step_size_le (parse n T) (initExpr n T) 2 (by
    rintro (i | d | j)
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    · dsimp only [initExpr]
      exact initialRegisterExpr_size_le _ _ j)
  simpa [start, parse] using h

private def workHead (n T : ℕ) : Slice n T T :=
  .inr (.inr (.inr (true, windowCenter T, 2)))

private def readSign (negative : Bool) (n T : ℕ) (_ : Unit) : Expr (Slice n T T) :=
  let accepted : Expr (Slice n T T) := .and (.input (.inr (.inl .valid))) (.input (.inr (.inr (.inl ⟨1, by omega⟩))))
  let minus : Expr (Slice n T T) := .input (workHead n T)
  .and accepted (if negative then minus else .not minus)

private noncomputable def signFrame (negative : Bool) (n T : ℕ) : Frame (Inputs n T) Unit :=
  (simulate (start n T)).step (readSign negative n T)

private theorem signFrame_eval {n T : ℕ} (negative : Bool) (x : Fin n → Bool) (w : Fin T → Bool) :
    (signFrame negative n T).eval (Sum.elim x w) () =
      ((accept (start n T)).eval (Sum.elim x w) () &&
        ((simulate (start n T)).eval (Sum.elim x w) (workHead n T) == negative)) := by
  cases negative <;> cases h : (simulate (start n T)).eval (Sum.elim x w) (workHead n T) <;>
    simp [signFrame, readSign, accept, Expr.eval, h] <;> rfl

private theorem frame_eval_sign {n : ℕ} (negative : Bool) (x : Fin n → Bool)
    (w : Fin (n ^ 100) → Bool) :
    (signFrame negative n (n ^ 100)).eval (Sum.elim x w) () =
      decide (signedWitness x w = if negative then -1 else 1) := by
  let T := n ^ 100
  rw [signFrame_eval]
  cases hd : decode (List.ofFn x) with
  | none =>
    have hv : (start n T).eval (Sum.elim x w) (.inr (.inl .valid)) = false := by
      rw [start_decode, Bool.eq_false_iff]
      simp [decoder_eval_iff, hd]
    rw [accept_eval_invalid _ _ hv, Bool.false_and]
    cases negative <;> simp [signedWitness, hd]
  | some p =>
    have hp : p.extra ≤ n := by simpa using decoded_extra_le_length hd
    have decodeBits (q : DecoderWire n) : (decoder n).eval x q = true ↔ wireHolds p q := by
      simp [decoder_eval_iff, hd]
    have hv : (start n T).eval (Sum.elim x w) (.inr (.inl .valid)) = true := by
      rw [start_decode, decodeBits]; trivial
    have hs (i b k) : (start n T).eval (Sum.elim x w) (.inr (.inl (.slot i b k))) = true ↔
        wireHolds p (.slot i b k) := by rw [start_decode, decodeBits]
    have hr (j : WindowRegister n T) :
        (start n T).eval (Sum.elim x w) (.inr (.inr j)) = registerEncoding (windowInitial p T x) j := by
      rw [start, Frame.step_eval]
      dsimp only [initExpr]
      apply initialRegisterExpr_eval _ _ _ x p
      · intro i; simp [parse]
      · simp only [parse, Frame.withInput_eval_inr, Frame.subst_eval, parse_word]
        exact Bool.eq_iff_iff.mpr (by simpa [wireHolds] using decodeBits .empty)
    have hw (i : Fin T) : (start n T).eval (Sum.elim x w) (.inl (.inr i)) = w i := by
      simp [start, initExpr, Expr.eval, parse]
    let full := (List.ofFn w).foldl (choiceStep p) (initial p (List.ofFn x))
    let win := windowRun p (windowInitial p T x) (List.ofFn w)
    have agrees : WindowAgrees 0 win full := windowRun_agrees p (List.ofFn w) (by simp [T])
      _ _ (windowInitial_agrees p T _ x)
    have headEq : win.secondTape (windowCenter T) = full.secondTape.head := by
      simpa [windowOffset, windowCenter] using agrees.second (windowCenter T)
        (by simp [windowOffset, windowCenter]) (by simp [windowOffset, windowCenter])
    have headBit : (simulate (start n T)).eval (Sum.elim x w) (workHead n T) =
        decide (full.secondTape.head = 2) := by
      rw [workHead, simulate_eval_register _ _ p hp _ w hs hr hw]
      change decide (win.secondTape (windowCenter T) = 2) = _
      rw [headEq]
    rw [accept_eval_valid _ _ p hp _ w hv hs hr hw, headBit]
    change (decide (win.state.val = 1) && (decide (full.secondTape.head = 2) == negative)) = _
    rw [agrees.state]
    simp only [signedWitness, hd, haltOutput]
    change (decide (full.state.val = 1) && (decide (full.secondTape.head = 2) == negative)) =
      decide ((if full.state.val = 1 then if full.secondTape.head = 2 then -1 else 1 else 0 : ℤ) =
        if negative then -1 else 1)
    by_cases ha : full.state.val = 1 <;> by_cases hm : full.secondTape.head = 2 <;>
      cases negative <;> simp [ha, hm]

/-- Gate count of the compiled test for the indicated sign. -/
noncomputable def size (negative : Bool) (n : ℕ) := (signFrame negative n (n ^ 100)).circuitSize ()

/-- The compiled AND/NOT verifier tests for minus when `negative` is true, and plus otherwise. -/
noncomputable def circuit (negative : Bool) (n : ℕ) :
    BooleanTranscript.Circuit (Fin n ⊕ Fin (n ^ 100)) (size negative n) :=
  (signFrame negative n (n ^ 100)).circuit ()

/-- Evaluation of the Boolean gates agrees with the signed outcome on the full, unbounded tapes. -/
theorem circuit_eval {n : ℕ} (negative : Bool) (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    (circuit negative n).eval (Sum.elim x w) = decide (signedWitness x w = if negative then -1 else 1) :=
  (Frame.circuit_eval ..).trans (frame_eval_sign negative x w)

private theorem size_mono {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]
    (f : Frame σ τ) (e : ρ → Expr τ) : f.size ≤ (f.step e).size := by
  unfold Frame.size Frame.step
  rw [step_gate_count_sum]
  exact Nat.le_add_right _ _

private theorem frame_size_le (negative : Bool) (n T : ℕ) :
    (signFrame negative n T).size ≤ (decoder n).size + Fintype.card (Slice n T T) * 2 +
      T * (Fintype.card (Slice n T T) * (1000000 * (n + 2) ^ 2)) + 9 := by
  have ha := accept_size_le (start n T)
  have hm : (simulate (start n T)).size ≤ (accept (start n T)).size := size_mono ..
  have hr := Frame.step_size_le (simulate (start n T)) (readSign negative n T) 6 (fun _ => by
    cases negative <;> simp [readSign, Expr.size])
  simp only [Fintype.card_unit, Nat.one_mul] at hr
  have hi := start_size_le n T
  unfold signFrame
  omega

/-- Both signs have polynomially bounded verifier size, including all decoding and simulation gates. -/
theorem size_polynomiallyBounded (negative : Bool) : PolynomiallyBounded (size negative) := by
  let t (n : ℕ) := n ^ 100
  have ht : PolynomiallyBounded t := PolynomiallyBounded.id.pow _
  have h₂ := PolynomiallyBounded.id.add (.const 2)
  have hcard : PolynomiallyBounded (fun n => Fintype.card (Slice n (t n) (t n))) := by
    simp only [card_slice]
    have table := (PolynomiallyBounded.const 2).add
      (((((PolynomiallyBounded.const 9).mul .id).mul (.const 2)).mul h₂).mul (.const 81))
    have cells := ((PolynomiallyBounded.const 2).mul ht).add (.const 1)
    have tapes := (PolynomiallyBounded.const 2).mul (cells.mul (.const 3))
    exact (PolynomiallyBounded.id.add ht).add (table.add (h₂.add tapes))
  have hdecode := (PolynomiallyBounded.const 6000000000).mul (PolynomiallyBounded.succ.pow 9)
  have hstep := (PolynomiallyBounded.const 1000000).mul (h₂.pow 2)
  have hf : PolynomiallyBounded (fun n => (signFrame negative n (t n)).size) :=
    ((((hdecode.of_le decoder_size_le).add (hcard.mul (.const 2))).add
      (ht.mul (hcard.mul hstep))).add (.const 9)).of_le (fun n => frame_size_le negative n (t n))
  exact ((PolynomiallyBounded.const 4).mul hf).of_le fun n => (signFrame negative n (t n)).circuitSize_le ()

end SignedVerifier

end BorderVNP
end Computability
end OAI

end
