-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CoverDeckPackRunData
import OAI.Computability.BorderVNP.CrossingCellBoxRecords
import OAI.Computability.BorderVNP.BranchCurveDimension
import OAI.Computability.BorderVNP.PackedHistogram
import OAI.Computability.BorderVNP.ShortenEpochRoundClosure
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog
import OAI.Computability.BorderVNP.PackedHistogramWords
import OAI.Computability.BorderVNP.ShortenDenseFitted
import OAI.Computability.BorderVNP.PackedSiteEpochs
import OAI.Computability.BorderVNP.PackedDeckMean

-- OAI/Computability/BorderVNP/CoverDeckPackRunBounds.lean
section

/-! # Capacity and mean invariants for all stages of the pack circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

variable {B : Type*} [Fintype B] {q l m w K P H : ℕ}

/-- One working width covers the entire sequence of K packs when all individual
candidate cells are bounded by H. -/
def packRunWidth (n P K H : ℕ) : ℕ :=
  choiceBits n (P*n) (K*H+H) ((P*n)*(K*H)+P*(n*(K*H+H)))

/-- The physically read and written bank-state specification of the compiled
stage. -/
def VerifiedPackStep (P : ℕ) (prob : Fin m → ℚ)
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w)) : Prop :=
  ∀ x base N A, PackInputFits q l m w P N A x base → ∃ j h, BankState P prob x base (step.eval x) j h

private theorem fitsAt (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1)
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (hc : ∀ i j b g, tableCount z i j b g ≤ H)
    (hw : packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w) (i : Fin K)
    (hc0 : ∀ b g, bankAt step z i.val b g ≤ i.val*H)
    (hT : ∀ b, ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z i.val b = storedAt step z i.val b) :
    PackInputFits q l m w P (K*H+H) ((P*Fintype.card (Fin q → Deck l))*(K*H))
      (stageAssignment z (priorAt step z i.val) i) (baseAt prob z i.val) := by
  let D := P*Fintype.card (Fin q → Deck l)
  refine ⟨hT,?_,?_,hw⟩
  · intro b
    change storedAt step z i.val b ≤ D*(K*H)
    have h₁ := baseAt_le prob hn hs z H hc i.val b
    have h₂ : (i.val : ℚ)*H ≤ (K : ℚ)*H :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) (Nat.cast_nonneg _)
    have hh : (storedAt step z i.val b : ℚ) ≤ (D : ℚ)*((K:ℚ)*H) := by
      rw [← hT b]
      exact mul_le_mul_of_nonneg_left (h₁.trans h₂) (Nat.cast_nonneg D)
    exact_mod_cast hh
  · rintro (_|j) b g
    · exact (hc0 b g).trans ((Nat.mul_le_mul_right H i.isLt.le).trans (Nat.le_add_right _ _))
    · exact (hc i j b g).trans (Nat.le_add_left _ _)

/-- The two stored banks stay within range and contain the exact physical
counts and cleared expected means at every prefix. -/
theorem runBankBounds (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1)
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (verified : VerifiedPackStep P prob step) (z : PackTables B q l m w K → Bool)
    (hc : ∀ i j b g, tableCount z i j b g ≤ H)
    (hw : packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w) (r : ℕ) (hr : r ≤ K) :
    (∀ b g, bankAt step z r b g ≤ r*H) ∧
    ∀ b, ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z r b = storedAt step z r b := by
  induction r with
  | zero => simp [baseAt]
  | succ r ih =>
    let i : Fin K := ⟨r,by omega⟩
    obtain ⟨hcounts,hT⟩ := ih (by omega)
    obtain ⟨j,h,hstate⟩ := verified _ _ _ _ (fitsAt prob hn hs step z hc hw i hcounts hT)
    obtain ⟨nextCount,nextMean⟩ := nextBank_eq step z i
    constructor
    · intro b g
      have h₁ : bankAt step z (r+1) b g = bankAt step z r b g + tableCount z i j b (h*g) :=
        (nextCount b g).trans (hstate.accumulated b g)
      rw [h₁,Nat.succ_mul]
      exact Nat.add_le_add (hcounts b g) (hc i j b (h*g))
    · intro b
      change ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z (i.val+1) b = storedAt step z (i.val+1) b
      rw [baseAt_succ,nextMean]
      exact hstate.selected.updated b

/-- Each circuit stage has a genuine selected finite candidate and deck
translation, with no assumption about a future pack's choice. -/
theorem allStates (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1)
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (verified : VerifiedPackStep P prob step) (z : PackTables B q l m w K → Bool)
    (hc : ∀ i j b g, tableCount z i j b g ≤ H)
    (hw : packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w) (i : Fin K) :
    ∃ j h, BankState P prob (stageAssignment z (priorAt step z i.val) i) (baseAt prob z i.val)
      (stateAt step z i) j h := by
  obtain ⟨hcounts,hT⟩ := runBankBounds prob hn hs step verified z hc hw i.val i.isLt.le
  exact verified _ _ _ _ (fitsAt prob hn hs step z hc hw i hcounts hT)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckPackWidth.lean
section

/-!
# A logarithmic count width for the physical pack selector

The entire sequence of comparisons fits in a word whose length is logarithmic
in the tile volume, candidate denominator, pack count, and raw cell bound.
The same width satisfies the upper-width condition of the sparse physical
histogram circuits after a polynomial increase in their size parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate

/-- A public working width depending only on numerical layout bounds. -/
def packWidth (n P k H : ℕ) := Nat.clog 2 ((n+P+k+H+2)^12)

private theorem maxCharge_lt (n P k H : ℕ) :
    let N := k*H+H
    let D := P*n
    let L := D*(k*H)+P*(n*N)
    N + L + 3*D*n^2*N^2 + 2*n^2*L*N < (n+P+k+H+2)^12 := by
  let s := n+P+k+H+2
  let N := k*H+H
  let D := P*n
  let L := D*(k*H)+P*(n*N)
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hn : n ≤ s := by dsimp [s]; omega
  have hp : P ≤ s := by dsimp [s]; omega
  have hk : k+1 ≤ s := by dsimp [s]; omega
  have hh : H ≤ s := by dsimp [s]; omega
  have hN : N ≤ s^2 := by
    simpa [N,Nat.add_mul,pow_two] using Nat.mul_le_mul hk hh
  have hD : D ≤ s^2 := by simpa [D,pow_two] using Nat.mul_le_mul hp hn
  have hL : L ≤ 2*s^4 := by
    have h₁ := Nat.mul_le_mul hD ((Nat.le_add_right (k*H) H).trans hN)
    have h₂ := Nat.mul_le_mul hD hN
    calc
      L = D*(k*H)+D*N := by simp [L,D,Nat.mul_assoc]
      _ ≤ s^2*s^2+s^2*s^2 := Nat.add_le_add h₁ h₂
      _ = 2*s^4 := by rw [← pow_add,two_mul]
  have h₁ : 3*D*n^2*N^2 ≤ 3*s^8 := calc
    _ ≤ 3*s^2*s^2*(s^2)^2 := by gcongr
    _ = _ := by simp only [mul_assoc,← pow_mul,← pow_add]
  have h₂ : 2*n^2*L*N ≤ 4*s^8 := calc
    _ ≤ 2*s^2*(2*s^4)*s^2 := by gcongr
    _ = 4*(s^2*s^4*s^2) := by change _ = (2*2)*(s^2*s^4*s^2); ac_rfl
    _ = 4*s^8 := by rw [← pow_add,← pow_add]
  have h28 := Nat.pow_le_pow_right (show 0 < s by omega) (show 2 ≤ 8 by decide)
  have h48 := Nat.pow_le_pow_right (show 0 < s by omega) (show 4 ≤ 8 by decide)
  have hbase : 10 < s^4 := lt_of_lt_of_le (by decide : 10 < 2^4) (Nat.pow_le_pow_left hs 4)
  calc
    N+L+3*D*n^2*N^2+2*n^2*L*N ≤ 10*s^8 := by
      have hl := Nat.mul_le_mul_left 2 h48
      omega
    _ < s^4*s^8 := Nat.mul_lt_mul_of_pos_right hbase (pow_pos (by omega) _)
    _ = s^12 := (pow_add s 4 8).symm

/-- The denominator, raw counts, and every scalar in the compiled sequence
fit without truncation at the public width. -/
theorem packWidth_fits (n P k H : ℕ) :
    P < 2^packWidth n P k H ∧ H < 2^packWidth n P k H ∧ packRunWidth n P k H ≤ packWidth n P k H := by
  let s := n+P+k+H+2
  let w := packWidth n P k H
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hp : s^12 ≤ 2^w := Nat.le_pow_clog (by decide) _
  have hbase : s ≤ s^12 := (pow_one s).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 12))
  have hp' : P < 2^w := ((show P < s by dsimp [s]; omega).trans_le hbase).trans_le hp
  have hh : H < 2^w := ((show H < s by dsimp [s]; omega).trans_le hbase).trans_le hp
  refine ⟨hp',hh,?_⟩
  let N := k*H+H
  let D := P*n
  let L := D*(k*H)+P*(n*N)
  let M := N+L+3*D*n^2*N^2+2*n^2*L*N
  have hM : M < 2^w := (maxCharge_lt n P k H).trans_le hp
  change M.log2+1 ≤ w
  by_cases hz : M = 0
  · have hw : 0 < w := by
      by_contra! he
      have : w = 0 := by omega
      rw [this,pow_zero] at hp
      omega
    simpa [hz] using (show 1 ≤ w from hw)
  · exact (Nat.log2_lt hz).mpr hM

/-- The public word length is at most twelve times the logarithm of its
ordinary layout parameters. -/
theorem packWidth_le (n P k H : ℕ) : packWidth n P k H ≤ 12*Nat.clog 2 (n+P+k+H+2) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 12

/-- A common polynomial size parameter covers both physical rows and the
upper-width requirement of sparse histogram generation. -/
def packPadding (T n P k H : ℕ) := T+(n+P+k+H+2)^12

theorem packPadding_fits (T n P k H : ℕ) :
    T ≤ packPadding T n P k H ∧ packWidth n P k H ≤ Nat.clog 2 (packPadding T n P k H+1) := by
  refine ⟨Nat.le_add_right _ _,Nat.clog_mono_right _ ?_⟩
  dsimp [packPadding]
  omega

/-- The logarithm charged by the padded physical histogram stays logarithmic
in the original row count and layout parameters. -/
theorem packPadding_log (T n P k H : ℕ) :
    Nat.clog 2 (packPadding T n P k H+n+2) ≤ 13*Nat.clog 2 (T+n+P+k+H+3) := by
  let s := T+n+P+k+H+3
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hbase : T+n+2 ≤ s := by dsimp [s]; omega
  have hp := Nat.pow_le_pow_left (show n+P+k+H+2 ≤ s by dsimp [s]; omega) 12
  have hlarge : s ≤ s^12 := (pow_one s).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 12))
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  calc
    packPadding T n P k H+n+2 ≤ 2*s^12 := by dsimp [packPadding]; omega
    _ ≤ s*s^12 := Nat.mul_le_mul_right _ hs
    _ = s^13 := (pow_succ' s 12).symm
    _ ≤ 2^(13*Nat.clog 2 s) := by
      rw [mul_comm,pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 13

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckPackConcentration.lean
section

/-!
# The normalized concentration bound for the compiled pack choices

The input provides all candidate physical counts. The Boolean output chooses
one motion and one deck key per pack and contains the final histogram and
mean numerator. Under the per-candidate second-moment bound, the choices
on these very wires achieve the normalized bound in equation (6.2).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate PackedDeckEnergy

private theorem sum_updates {K : ℕ} (A : ℕ → ℕ) (f : Fin K → ℕ) (hz : A 0 = 0)
    (hs : ∀ i : Fin K, A (i.val+1) = A i.val + f i) : A K = ∑ i, f i := by
  let term t := if ht : t < K then f ⟨t,ht⟩ else 0
  have go (t : ℕ) (ht : t ≤ K) : A t = ∑ r ∈ Finset.range t, term r := by
    induction t with
    | zero => simp [hz]
    | succ t ih =>
      have h := hs ⟨t,ht⟩
      simpa [Finset.sum_range_succ,← ih (by omega),term,show t < K from ht] using h
  rw [go K le_rfl,← Fin.sum_univ_eq_sum_range term]
  exact Finset.sum_congr rfl fun i _ => by simp [term,i.isLt]

/-- Eq. (6.2) for the selected motions on the output wires of the actual
near-linear pack sequence. The circuit has fixed gate constants and a
fixed probability denominator across levels and count widths. -/
theorem packConcentration_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1) :
    ∃ P D p : ℕ, 0 < P ∧ ∀ K l w : ℕ, 0 < K → 1 ≤ l → P < 2^w →
      ∃ f : VPVNP.VerifierNetwork.Frame (PackTables B q l m w K) (PackTracePins B q l m w K),
        f.size ≤ 1 + K*(Fintype.card (Fin q → Deck l)*D*(l+w+1)^p) ∧
        ∀ (z : PackTables B q l m w K → Bool) (H : ℕ),
          (∀ i j b g, tableCount z i j b g ≤ H) →
          packRunWidth (Fintype.card (Fin q → Deck l)) P K H ≤ w →
          ∃ (choice : Fin K → Fin m) (deck : Fin K → Fin q → Deck l),
            (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
            (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord q l (deck i) b) ∧
            (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
              ∑ i, tableCount z i (choice i) b (deck i*g)) ∧
            (∀ b, ((P*Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*baseAt prob z K b =
              ParseBatchSort.value (fun s => f.eval z (.inl (.inr (b,s))))) ∧
            ∀ radius : ℝ, 0 ≤ radius →
              (∀ i j, (Fintype.card (Fin q → Deck l) : ℝ) *
                Epoch.binEnergy (fun a : (Fin q → Deck l) × B => (tableCount z i j a.2 a.1 : ℝ)) ≤ radius^2) →
              Real.sqrt (Fintype.card (Fin q → Deck l)) * Real.sqrt (Epoch.binEnergy
                (fun a : (Fin q → Deck l) × B =>
                  (∑ i, moved (tableCount z) i (choice i,deck i) a)/K -
                  (∑ i, Epoch.motionMean (motionWeight (fun _ => prob)) (moved (tableCount z)) i a)/K)) ≤
                radius / Real.sqrt K := by
  obtain ⟨P,D,p,hP,make⟩ := packSequence_frames B q m prob hn hs
  refine ⟨P,D,p,hP,?_⟩
  intro K l w hK hl hw
  obtain ⟨step,f,hsize,verified,trace⟩ := make K l w hl hw
  refine ⟨f,hsize,?_⟩
  intro z H hc hcap
  choose choice deck state using allStates prob hn hs step verified z hc hcap
  have updates (i : Fin K) (b : B) (g : Fin q → Deck l) : bankAt step z (i.val+1) b g =
      bankAt step z i.val b g + tableCount z i (choice i) b (deck i*g) :=
    ((nextBank_eq step z i).1 b g).trans ((state i).accumulated b g)
  have hstart (b : B) (g : Fin q → Deck l) : (bankAt step z 0 b g : ℚ) = baseAt prob z 0 b := by
    simp [baseAt]
  have picked (i : Fin K) : CoverDeck.increment
      (fun b g => (bankAt step z i.val b g : ℚ) - baseAt prob z i.val b)
      (fun b g => (tableCount z i (choice i) b g : ℚ)) (fun b => PackedDeckMean.mean prob (tableCount z i) b 1)
      (deck i) ≤ ∑ j, prob j * uniformScore (bankAt step z i.val) (tableCount z i j) (baseAt prob z i.val)
        (fun b => PackedDeckMean.mean prob (tableCount z i) b 1) := (state i).selected.increment_le
  have hT := (runBankBounds prob hn hs step verified z hc hcap K le_rfl).2
  refine ⟨choice,deck,?_,?_,?_,?_,?_⟩
  · intro i j
    rw [trace z]
    exact (state i).selected.flags j
  · intro i b
    rw [trace z]
    exact (state i).selected.key b
  · intro b g
    rw [trace z]
    exact sum_updates (fun t => bankAt step z t b g) _ (bankAt_zero step z b g) (fun i => updates i b g)
  · intro b
    rw [trace z]
    exact hT b
  · intro radius hr hbound
    have h := run_concentrated hK hr (fun _ => prob) (fun _ => hn) (fun _ => hs) (tableCount z)
      (bankAt step z) (baseAt prob z) choice deck hstart updates (baseAt_succ prob z) picked
      (fun i j => by simpa only [energy_cast_counts] using hbound i j)
    rw [normalized_array (fun _ => prob) (tableCount z) (bankAt step z) (baseAt prob z) choice deck
      hstart updates (baseAt_succ prob z)] at h
    exact h

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenCompiledSampleChoice.lean
section

/-! # Equation (6.2) for the compiled choices of actual geometric pack samples -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Packing PackMotions PackedDeckEnergy
open scoped Classical BorderVNP.Epoch.Cube

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

private theorem named_energy {l : ℕ} (F : (Cube D → Deck l) × B.Bin → ℝ) :
    binEnergy (fun a : (Fin q → Deck l) × B.Bin => F (a.1 ∘ enum.symm,a.2)) = binEnergy F :=
  Equiv.sum_comp ((enum.arrowCongr (Equiv.refl (Deck l))).prodCongr (Equiv.refl B.Bin)) (fun a => (F a)^2)

include enum in
private theorem card_names (l : ℕ) :
    Fintype.card (Fin q → Deck l) = Fintype.card (Cube D → Deck l) :=
  Fintype.card_congr (enum.arrowCongr (Equiv.refl (Deck l)))

/-- The finite candidate probabilities of the actual uniform speed permutation
and independent Hecke words, in the order of the physical count banks. -/
noncomputable def indexedProbability (j : Fin m) : ℚ :=
  PackedDeckMean.motionProbability (lattice 1) elliptic (index j)

/-- Normalized deviation at the physical names equals the deviation at the
canonical bit-key names, for the same choices and the true pack sample law. -/
theorem sampled_deviation_eq {copies l : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)
    (choice : Fin copies → Fin m) (deck : Fin copies → Fin q → Deck l) :
    let C := B.deckCounts input active kind lift enum index
    let tags := B.tag (d := l) (n := n) input active kind lift
    let ω := fun i => deckSample enum index (choice i,deck i)
    binEnergy (fun a => SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) a / copies -
      binMean input tags (sampleProb l n) a) =
    binEnergy (fun a : (Fin q → Deck l) × B.Bin => (∑ i, moved C i (choice i,deck i) a)/copies -
      (∑ i, motionMean (motionWeight (fun _ => indexedProbability index)) (moved C) i a)/copies) := by
  dsimp only
  rw [← named_energy B enum]
  apply congrArg binEnergy
  funext a
  rw [B.joint_deck_count input active kind lift enum index choice deck a.1 a.2,
    B.deck_binMean input active kind lift enum index a.1 a.2,Nat.cast_sum]
  rfl

/-- A fixed circuit family reads the actual unshifted candidate histograms
and selects forward geometric samples. Its choices achieve (6.2) for the
joint physical bins, at the same level-independent gate constants as the
deck computation. -/
theorem compiledSample_frames :
    ∃ P Dg p : ℕ, 0 < P ∧ ∀ copies l w : ℕ, 0 < copies → 1 ≤ l → P < 2^w →
      ∃ f : VPVNP.VerifierNetwork.Frame (PackTables B.Bin q l m w copies) (PackTracePins B.Bin q l m w copies),
        f.size ≤ 1+copies*(Fintype.card (Cube D → Deck l)*Dg*(l+w+1)^p) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type*} (input : Fin copies → Pack D Port bits K)
          (active : ∀ i, (input i).layout.Edge → Bool) (kind : Active input active → B.types)
          (lift : Active input active → Cube D → gamma 1) (z : PackTables B.Bin q l m w copies → Bool)
          (H : ℕ), tableCount z = B.deckCounts input active kind lift enum index →
          (∀ i j b g, B.deckCounts (d := l) input active kind lift enum index i j b g ≤ H) →
          packRunWidth (Fintype.card (Cube D → Deck l)) P copies H ≤ w →
          ∃ (choice : Fin copies → Fin m) (deck : Fin copies → Fin q → Deck l),
            let tags := B.tag (d := l) (n := n) input active kind lift
            let ω := fun i => deckSample enum index (choice i,deck i)
            (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
            (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord q l (deck i) b) ∧
            (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
              SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) (g ∘ enum.symm,b)) ∧
            ∀ R : ℝ, 0 ≤ R →
              (∀ i j, (Fintype.card (Cube D → Deck l) : ℝ) * binEnergy (fun a =>
                (SeedIntervals.count (input i).layout (tags i ((index j).1,(index j).2,1)) a : ℝ)) ≤ R^2) →
              Real.sqrt (Fintype.card (Cube D → Deck l)) * Real.sqrt (binEnergy fun a =>
                SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) a / copies -
                binMean input tags (sampleProb l n) a) ≤ R / Real.sqrt copies := by
  let prob := indexedProbability index
  have hp (j) : 0 ≤ prob j := (PackedDeckMean.motionProbability_pos _ _ (index j)).le
  have hs : ∑ j, prob j = 1 := by
    obtain ⟨den,weights,hd,hs,_,he,_⟩ := PackedDeckMean.quaternion_candidate_numerators index
    have each (j : Fin m) : prob j = (weights j : ℚ)/den := he j
    simp_rw [each]
    rw [← Finset.sum_div,← Nat.cast_sum,hs,div_self (Nat.cast_ne_zero.mpr hd.ne')]
  obtain ⟨P,Dg,p,hP,make⟩ := packConcentration_frames B.Bin q m prob hp hs
  refine ⟨P,Dg,p,hP,?_⟩
  intro copies l w hk hl hw
  obtain ⟨f,hf,hout⟩ := make copies l w hk hl hw
  have hcard := card_names enum l
  refine ⟨f,by rwa [← hcard],?_⟩
  intro Port bits K input active kind lift z H hz hcounts hwidth
  obtain ⟨choice,deck,flags,keys,counts,_,bound⟩ := hout z H (by rwa [hz]) (by rwa [hcard])
  refine ⟨choice,deck,flags,keys,?_,?_⟩
  · intro b g
    rw [B.joint_deck_count input active kind lift enum index choice deck]
    simpa [hz] using counts b g
  · intro R hr hR
    have cap (i : Fin copies) (j : Fin m) : (Fintype.card (Fin q → Deck l) : ℝ) *
        binEnergy (fun a : (Fin q → Deck l) × B.Bin => (tableCount z i j a.2 a.1 : ℝ)) ≤ R^2 := by
      rw [hz,hcard]
      have hh := hR i j
      rw [← named_energy B enum] at hh
      exact hh
    have hbound := bound R hr cap
    rw [hz,hcard] at hbound
    rw [B.sampled_deviation_eq enum index input active kind lift choice deck]
    exact hbound

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenCompiledChildChoice.lean
section

/-! # The compiled samples at the measured child midpoint radius -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Packing PackMotions Framed
open scoped Classical BorderVNP.Epoch.Cube

variable {D q n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

set_option maxHeartbeats 1400000 in
/-- The physical samples chosen on the trace wires satisfy the exact
deviation hypothesis of the measured shortening step. Their radius constant
is chosen before the depth, fan-in, count width, and children. -/
theorem compiledChildSample_frames :
    ∃ N P C e : ℕ, 0 < P ∧ ∀ d k w : ℕ, 0 < d → ∀ hk : 0 < k, P < 2^w →
      ∃ f : VPVNP.VerifierNetwork.Frame (PackTables B.Bin q (d+1) m w k) (PackTracePins B.Bin q (d+1) m w k),
        f.size ≤ 1+k*(Fintype.card (Cube D → Deck (d+1))*C*(d+1+w+1)^e) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type*} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n)),
          let input := fun i => (child i).pack
          let active := fun i => (child i).active
          ∀ (L : Labels B input active (childSites (d := d) (n := n) child)),
            (∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
              dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
            ∀ (z : PackTables B.Bin q (d+1) m w k → Bool) (H : ℕ),
              tableCount z = B.deckCounts input active L.kind L.lift enum index →
              (∀ i j b g, B.deckCounts (d := d+1) input active L.kind L.lift enum index i j b g ≤ H) →
              packRunWidth (Fintype.card (Cube D → Deck (d+1))) P k H ≤ w →
              ∃ (choice : Fin k → Fin m) (deck : Fin k → Fin q → Deck (d+1)),
                let tags := B.tag (d := d+1) (n := n) input active L.kind L.lift
                let ω := fun i => deckSample enum index (choice i,deck i)
                (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
                (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord q (d+1) (deck i) b) ∧
                (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
                  SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) (g ∘ enum.symm,b)) ∧
                Real.sqrt (Fintype.card (Cube D → Deck (d+1))) * Real.sqrt (binEnergy fun a =>
                  SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) a / k -
                  binMean input tags (sampleProb (d+1) n) a) ≤
                  (N : ℝ)*PlacedStep.childMaximum child hk / Real.sqrt k := by
  obtain ⟨N,energy⟩ := B.child_sample_energy n
  obtain ⟨P,C,e,hP,make⟩ := B.compiledSample_frames enum index
  refine ⟨N,P,C,e,hP,?_⟩
  intro d k w hd hk hw
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨f,hf,choose⟩ := make k (d+2) w hk (by omega) hw
    refine ⟨f,hf,?_⟩
    intro Port bits K child input active L hm z H hz hcounts hwidth
    obtain ⟨j,deck,flags,keys,counts,dev⟩ := choose input active L.kind L.lift z H hz hcounts hwidth
    let X := PlacedStep.childMaximum child hk
    have hX (i : Fin k) : (child i).concentration ≤ X := Finset.le_sup'
      (s := (Finset.univ : Finset (Fin k))) (fun i => (child i).concentration) (Finset.mem_univ i)
    have hX₀ : 0 ≤ X := ((child ⟨0,hk⟩).nonneg.2).trans (hX ⟨0,hk⟩)
    refine ⟨j,deck,flags,keys,counts,dev ((N : ℝ)*X) (mul_nonneg (Nat.cast_nonneg _) hX₀) ?_⟩
    intro i a
    exact (energy d child L hm i ((index a).1,(index a).2,1)).trans (pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg N) (child i).nonneg.2) (mul_le_mul_of_nonneg_left (hX i) (Nat.cast_nonneg N)) 2)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenCompiledAt.lean
section

/-!
# Calibrating the compiled pack choices before the cover depth

The deviation coefficient belongs to the count-bank selector itself. The
same coefficient, denominator and gate-size constants work at every positive
cover depth. Encoding the actual candidate populations supplies the selector
with a concrete table and gives physical samples read from its trace wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch PackMotions Packing Framed Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Canonical order of the sign-vector coordinates used by the selector's address wires. -/
noncomputable abbrev factorEnum (D : ℕ) := (Fintype.equivFin (Cube D)).symm

/-- Canonical order of all permutation and Hecke-word tuples at the given cutoff. -/
noncomputable abbrev candidateEnum (D n : ℕ) :=
  (Fintype.equivFin (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)).symm

/-- The selector's candidate-count input wires. -/
abbrev SelectionTables (n l w k : ℕ) :=
  PackTables B.Bin (Fintype.card (Cube D)) l (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)) w k

/-- The final count bank and the selected flags and keys for all children. -/
abbrev SelectionPins (n l w k : ℕ) :=
  PackTracePins B.Bin (Fintype.card (Cube D)) l (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)) w k

/-- A physical sample trace for one actual table and one literal selector circuit. -/
def PhysicalTrace {n d w k : ℕ} {Port : Type} {bits : Port → ℕ} {K : Type u}
    (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (f : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k))
    (z : B.SelectionTables n (d+1) w k → Bool) (hk : 0 < k) (N : ℕ) : Prop :=
  let input := fun i => (child i).pack
  let tags := B.tag (d := d+1) (n := n) input (fun i => (child i).active) L.kind L.lift
  ∃ (choice : Fin k → Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
    (deck : Fin k → Fin (Fintype.card (Cube D)) → Deck (d+1)),
    let ω := fun i => deckSample (factorEnum D) (candidateEnum D n) (choice i,deck i)
    (∀ i j, f.eval z (.inr (i,.inl j)) = true ↔ j = choice i) ∧
    (∀ i b, f.eval z (.inr (i,.inr b)) = keyWord _ (d+1) (deck i) b) ∧
    (∀ b g, ParseBatchSort.value (fun s => f.eval z (.inl (.inl (b,g,s)))) =
      SeedIntervals.count (parallelPacks input).layout (jointBin input tags ω) (g ∘ (factorEnum D).symm,b)) ∧
    B.SampleDeviation child L ω hk N

/-- The common positive denominator, gate-size constants and selector specification for
the deviation coefficient fixed at preparation time. -/
def CompiledAt (n N : ℕ) : Prop :=
  ∃ P C e : ℕ, 0 < P ∧ ∀ d k w : ℕ, 0 < d → ∀ hk : 0 < k, P < 2^w →
    ∃ f : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k),
      f.size ≤ 1+k*(Fintype.card (Cube D → Deck (d+1))*C*(d+1+w+1)^e) ∧
      ∀ {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
        (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child)),
        (∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
          dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
        ∀ (z : B.SelectionTables n (d+1) w k → Bool) (H : ℕ),
          let counts := B.deckCounts (d := d+1) (fun i => (child i).pack) (fun i => (child i).active)
            L.kind L.lift (factorEnum D) (candidateEnum D n)
          tableCount z = counts → (∀ i j b g, counts i j b g ≤ H) →
          packRunWidth (Fintype.card (Cube D → Deck (d+1))) P k H ≤ w →
          B.PhysicalTrace child L f z hk N

/-- A single deviation coefficient is realized by the compiled physical selector on all depths. -/
theorem exists_compiledAt (n : ℕ) : ∃ N : ℕ, CompiledAt.{u} B n N := by
  obtain ⟨N,P,C,e,hP,h⟩ := B.compiledChildSample_frames (factorEnum D) (candidateEnum D n)
  refine ⟨N,P,C,e,hP,?_⟩
  intro d k w hd hk hw
  obtain ⟨f,hsize,run⟩ := h d k w hd hk hw
  exact ⟨f,hsize,fun child L hm z H hz hb hf => run child L hm z H hz hb hf⟩

/-- Read the actual physical samples and count bank from a sufficiently wide encoded
table. The width is positive and the frame is the one supplied by the calibrated selector. -/
theorem physical_trace {n N d k : ℕ} (compiled : CompiledAt.{u} B n N) (hd : 0 < d) (hk : 0 < k)
    {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (hm : ∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
      dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) :
    ∃ w > 0, ∃ f : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k),
      ∃ z : B.SelectionTables n (d+1) w k → Bool,
        tableCount z = B.deckCounts (d := d+1) (fun i => (child i).pack) (fun i => (child i).active)
          L.kind L.lift (factorEnum D) (candidateEnum D n) ∧ B.PhysicalTrace child L f z hk N := by
  obtain ⟨P,C,e,hP,make⟩ := compiled
  let counts := B.deckCounts (d := d+1) (fun i => (child i).pack) (fun i => (child i).active)
    L.kind L.lift (factorEnum D) (candidateEnum D n)
  let cell := fun x : Fin k × _ × B.Bin × _ => counts x.1 x.2.1 x.2.2.1 x.2.2.2
  let H := Finset.univ.sup cell
  have cap i j b g : counts i j b g ≤ H := Finset.le_sup (f := cell) (Finset.mem_univ (i,j,b,g))
  let V := Fintype.card (Cube D → Deck (d+1))
  let w := Cover.AddressCircuit.packWidth V P k H
  obtain ⟨den,room,fits⟩ := packWidth_fits V P k H
  have wp : 0 < w := by
    by_contra! he
    have h0 : w = 0 := Nat.eq_zero_of_le_zero he
    change P < 2^w at den
    rw [h0,pow_zero] at den
    omega
  obtain ⟨f,_,run⟩ := make d k w hd hk den
  let word (i j b g) := (ParseBatchCounts.numberWords w).symm ⟨counts i j b g,(cap i j b g).trans_lt room⟩
  let z : B.SelectionTables n (d+1) w k → Bool := fun x => word x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  have hz : tableCount z = counts := by
    funext i j b g
    exact ParseBatchCounts.value_encode (w := w) ⟨counts i j b g,(cap i j b g).trans_lt room⟩
  exact ⟨w,wp,f,z,hz,run child L hm z H hz cap fits⟩

/-- Existence of physical samples at the calibrated coefficient, obtained by decoding
the literal selection circuit on the actual population table. -/
theorem physical_choice {n N d k : ℕ} (compiled : CompiledAt.{u} B n N) (hd : 0 < d) (hk : 0 < k)
    {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (hm : ∀ i c, (child i).active c = true → dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
      dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) :
    ∃ ω, B.SampleDeviation child L ω hk N := by
  obtain ⟨_,_,_,_,_,j,g,_,_,_,dev⟩ := B.physical_trace compiled hd hk child L hm
  exact ⟨fun i => deckSample (factorEnum D) (candidateEnum D n) (j i,g i),dev⟩

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenCompiledSourceTemplate.lean
section

/-!
# Source-visible stage templates for the native physical allocator

The finite bin system, Hecke word length, compiled candidate ordering and
deviation coefficient are chosen before the input packs or quotient depth.
The motion frames and the quantitative stage calibration use exactly the
same coefficient. A decoded child tuple can use its own labels and actual
wire-selected samples and receive a receipt on that exact stable ordering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Cover.Frame Hecke Shortening Shortening.Framed Packing
open scoped Classical BorderVNP.Epoch.Cube

universe u

variable {D m : ℕ} [NeZero D] {K : Type u} [Field K]

/-- A native source stage and its quantitative certificates. The compiled
motion coefficient used by the recurrence is the one actually certified
for the frame's returned samples. -/
structure SourceTemplate (e : PaidIdentity K D m) (h H ν : ℝ) (S : Finset (HyperbolicHost (Cube D))) where
  /-- Signed center and direction tolerance of this finite bin system. -/
  tolerance : ℝ
  /-- Actual finite relative bins and canonical lookup charts. -/
  bins : PreparedBins D S h tolerance
  /-- Prepared sample word length. -/
  word : ℕ
  /-- Lowest admissible output level. -/
  floor : ℕ
  /-- The compiled deck trace is defined at positive output depths. -/
  floor_pos : 0 < floor
  /-- Constant controlling the true mean's Euclidean norm. -/
  mean : ℝ
  /-- Nonnegativity required in the quantitative recurrence. -/
  mean_nonneg : 0 ≤ mean
  /-- The exact radius constant supplied by the native sample circuit. -/
  motion : ℕ
  /-- The uniform per-step factor for both types of site record. -/
  record : ℕ
  /-- Quantified physical circuit guarantee for this very word length and radius. -/
  compiled : PreparedBins.CompiledAt.{u} bins word motion
  /-- Install on the actual decoded labels, selected samples and stable row embedding.
  The returned step determines both measured rows and all outgoing site records. -/
  run_selected : ∀ d ≥ floor, ∀ {k rows : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*word)), (∀ i, Catalog.PlacedAt S h (child i)) →
      ∀ (L : PreparedBins.Labels bins (fun i => (child i).pack) (fun i => (child i).active)
        (PreparedBins.childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) word)
      (slot : (raw child).layout.Edge ↪ Fin rows), bins.SampleDeviation child L ω hk motion →
      ∃ s : Stage m bins.Bin d child, Nonempty (bins.DenseReceipt e child L ω slot s hk H ν mean motion record)

variable {e : PaidIdentity K D m} {h H ν : ℝ} {S : Finset (HyperbolicHost (Cube D))}

namespace SourceTemplate

variable (src : SourceTemplate e h H ν S)

/-- The public source stage supplies a concrete sorted crossing for each
child tuple and row injection. One may alternatively invoke its
`run_selected` with labels and samples read from a shared upstream frame. -/
theorem realize (d : ℕ) (hd : src.floor ≤ d) {k rows : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*src.word)) (prep : ∀ i, Catalog.PlacedAt S h (child i))
    (slot : (raw child).layout.Edge ↪ Fin rows) :
    ∃ (L : PreparedBins.Labels src.bins (fun i => (child i).pack) (fun i => (child i).active)
      (PreparedBins.childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) src.word)
      (s : Stage m src.bins.Bin d child),
        Nonempty (src.bins.DenseReceipt e child L ω slot s hk H ν src.mean src.motion src.record) := by
  obtain ⟨L⟩ := src.bins.exists_childLabels child (fun i => (prep i).sites) (fun i => (prep i).short)
  obtain ⟨ω,hdev⟩ := src.bins.physical_choice src.compiled (src.floor_pos.trans_le hd) hk child L
    (fun i => (prep i).midpoint)
  exact ⟨L,ω,src.run_selected d hd hk child prep L ω slot hdev⟩

/-- Geometric stage view used by the recurrence. Its bin and its successor
catalog are the actual native data of this source template. -/
noncomputable def asTemplate : StageTemplate e (Cube D) h H ν S where
  Bin := src.bins.Bin
  nextSites := src.bins.successorSites src.word e
  word := src.word
  floor := src.floor
  meanFactor := src.mean
  motionFactor := src.motion
  nonneg := ⟨src.mean_nonneg,Nat.cast_nonneg _⟩
  run := by
    intro d hd k hk P bits child prep rows slot
    obtain ⟨L,ω,s,⟨receipt⟩⟩ := src.realize d hd hk child prep slot
    refine ⟨s,?_,?_,⟨receipt.measure⟩,receipt.closure⟩
    · rw [receipt.trace.realizes]; rfl
    · intro c; rw [receipt.trace.realizes]; rfl

end SourceTemplate

/-- All geometric, record and compiled-sample parameters come from the
same prepared finite bin system. -/
theorem sourceTemplate_of_bins (e : PaidIdentity K D m) {η θ : ℝ} (B : PreparedBins D S h η)
    (hm : 0 < m) (hh : 0 ≤ h) (hH : h ≤ H) (ht : 0 ≤ θ) (hθ : θ ≤ ν) (hsafe : θ ≤ 4) (hη : η ≤ θ/4) :
    Nonempty (SourceTemplate e h H ν S) := by
  obtain ⟨n,l,C,u,hu,hl,run⟩ := (B.eventually_dense_receipts e hm hh hH ht hθ hsafe hη).exists
  obtain ⟨N,compiled⟩ := PreparedBins.exists_compiledAt.{u} B n
  exact ⟨{
    tolerance := η
    bins := B
    word := n
    floor := l
    floor_pos := hl
    mean := u
    mean_nonneg := hu
    motion := N
    record := C
    compiled := compiled
    run_selected := fun d hd {_ _} hk {_ _} child prep L ω slot dev =>
      run d hd hk child prep L ω slot N dev }⟩

/-- Source path retaining all true bin, motion frame and record interfaces. -/
abbrev SourcePath (b : ℕ) (e : PaidIdentity K D m) (h H ν : ℝ) :=
  Adaptive.PreparedPath b (SourceTemplate e h H ν) (fun _ src => src.bins.successorSites src.word e)

/-- Projecting the path into its geometric recurrence view retains exactly
the source bins and public samples at each index. -/
noncomputable def SourcePath.asPath {b : ℕ} (path : SourcePath b e h H ν) :
    StagePath b e (Cube D) h H ν :=
  ⟨path.catalog,fun i => (path.pattern i).asTemplate,path.next⟩

/-- A fixed short radius and a source-visible path for every finite round count
and every initial relative catalog, before the fan-in and quotient depth. -/
theorem exists_source_path (e : PaidIdentity K D m) (hm : 0 < m) (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ b (S : Finset (HyperbolicHost (Cube D))),
      ∃ path : SourcePath b e h H ν, path.catalog 0 = S := by
  let θ := min ν 1
  have ht : 0 < θ := lt_min hν zero_lt_one
  let η := θ/4
  obtain ⟨h₀,hp,charts⟩ := exists_preparedBins (D := D) (show 0 < η from div_pos ht (by norm_num))
  let h := min (min H h₀) (1/8)
  have hh : 0 < h := lt_min (lt_min hH hp) (by norm_num)
  have small : h ≤ min H h₀ := min_le_left ..
  refine ⟨h,hh,min_le_right ..,?_⟩
  intro b S
  apply Adaptive.exists_prepared_path
  intro S'
  obtain ⟨B⟩ := charts h ⟨hh,small.trans (min_le_right ..)⟩ S'
  exact sourceTemplate_of_bins e B hm hh.le (small.trans (min_le_left ..)) ht.le (min_le_left ..)
    ((min_le_right ν 1).trans (by norm_num)) le_rfl

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenSourceSelectedPath.lean
section

/-!
# Installing the compiled choices of a whole source path

A selected stage records its actual decoded labels and frame-selected
samples. Choosing such data at every child tuple yields one program whose
input cable order, receipt, site record factor and stored histogram rows all
refer to those selections. The equality of scheduled depths is explicit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Cover.Frame Hecke Shortening Shortening.Framed Packing
open scoped Classical BorderVNP.Epoch.Cube

variable {D m b k d old : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ}

namespace SourceTemplate

variable (src : SourceTemplate e h H ν S)

/-- Publicly decoded endpoint labels and the selected sample for every
child, with the deviation certificate supplied by the sample frame. -/
structure Selection (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*src.word)) (hk : 0 < k) where
  /-- The common label bank determined from the actual old endpoints. -/
  labels : PreparedBins.Labels src.bins (fun i => (child i).pack) (fun i => (child i).active)
    (PreparedBins.childSites child)
  /-- Frame-selected word, factor permutation and posttranslation of each child. -/
  sample : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) src.word
  /-- The true finite sample law gives this deviation for those exact labels. -/
  bound : src.bins.SampleDeviation child labels sample hk src.motion

/-- The very same public selection at an arithmetically equal scheduled
input level. Eliminating the level equality recovers the literal labels
and samples without any address permutation. -/
def SelectionAt (he : old = d+2*src.word) (child : Fin k → PlacedPack D P bits K (Cube D) old)
    (hk : 0 < k) : Type := by
  subst old
  exact src.Selection child hk

/-- The physical receipt of a prescribed selection and row directory at
the scheduled input level. -/
def ReceiptAt (he : old = d+2*src.word) (child : Fin k → PlacedPack D P bits K (Cube D) old)
    (hk : 0 < k) (sel : src.SelectionAt he child hk) (dir : CableSlots (raw child))
    (s : Stage m src.bins.Bin d child) : Prop := by
  subst old
  let selected : src.Selection child hk := sel
  exact Nonempty (src.bins.DenseReceipt e child selected.labels selected.sample dir.number s hk H ν
    src.mean src.motion src.record)

/-- Existence of public selections on every admissible tuple, by the actual
compiled radius chosen by the source template. -/
theorem exists_selectionAt (he : old = d+2*src.word) (hf : src.floor ≤ d) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K (Cube D) old) (prep : ∀ i, Catalog.PlacedAt S h (child i)) :
    Nonempty (src.SelectionAt he child hk) := by
  subst old
  obtain ⟨L⟩ := src.bins.exists_childLabels child (fun i => (prep i).sites) (fun i => (prep i).short)
  obtain ⟨ω,hdev⟩ := src.bins.physical_choice src.compiled (src.floor_pos.trans_le hf) hk child L
    (fun i => (prep i).midpoint)
  exact ⟨⟨L,ω,hdev⟩⟩

/-- Install precisely the selection supplied at the scheduled level and
the incoming directory, preserving its physical quantitative witnesses. -/
theorem installAt (he : old = d+2*src.word) (hf : src.floor ≤ d) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K (Cube D) old) (prep : ∀ i, Catalog.PlacedAt S h (child i))
    (sel : src.SelectionAt he child hk) (dir : CableSlots (raw child)) :
    ∃ s : Stage m src.bins.Bin d child,
      s.rowCount = dir.rows ∧ (∀ x, (s.slot x).val = (dir.number x).val) ∧
      Nonempty (Stage.Measurements s hk H ν src.mean src.motion) ∧
      (src.ReceiptAt he child hk sel dir s ∧ s.RecordFactor e src.record) ∧
      ∀ q : s.Index e, Catalog.PlacedAt (src.bins.successorSites src.word e) h (s.result e q) := by
  subst old
  let selected : src.Selection child hk := sel
  obtain ⟨s,⟨R⟩⟩ := src.run_selected d hf hk child prep selected.labels selected.sample dir.number selected.bound
  refine ⟨s,?_,?_,⟨R.measure⟩,⟨⟨R⟩,R.records⟩,R.closure⟩
  · rw [R.trace.realizes]; rfl
  · intro x; rw [R.trace.realizes]; rfl

end SourceTemplate

namespace SourcePath

variable (p : SourcePath b e h H ν) (last high : ℕ)

/-- Arithmetic depth agreement between the schedule and the source motion table. -/
theorem stepDepth (i : Fin b) :
    p.asPath.depth last high i.val = p.asPath.depth last high (i.val+1) + 2*(p.pattern i).word :=
  Adaptive.Levels.step_depth (fun j => (p.pattern j).word) _ _ i

variable (before : ∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val),
    CableSlots (raw fun j => (c j).val))
variable (after : ∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val)
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => (c j).val))
    (q : s.Index e), CableSlots (s.result e q).pack)

set_option maxHeartbeats 1200000 in
/-- Choose the exact normalized program for a prescribed public selection
and both actual row directories. Its saved states and all returned receipts
are indexed by the same physical histogram. -/
theorem program_selected (hk : 0 < k) (hf : ∀ i : Fin b, (p.pattern i).floor ≤ p.asPath.depth last high (i.val+1))
    (sel : ∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val),
      (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => (c j).val) hk) :
    ∃ F : p.asPath.ProgramAt P bits k last high,
      (∀ i c, (F.stage i c).rowCount = (before i c).rows ∧ ∀ x, ((F.stage i c).slot x).val = ((before i c).number x).val) ∧
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk H ν (p.pattern i).mean (p.pattern i).motion)) ∧
      (∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val), (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => (c j).val) hk (sel i c)
        (before i c) (F.stage i c) ∧ (F.stage i c).RecordFactor e (p.pattern i).record) ∧
      ∀ i c q, (F.advance i c q).val = ((F.stage i c).result e q).dense ((after i c (F.stage i c) q).number) := by
  refine p.asPath.exists_program_with last high before after hk (fun i c s =>
    (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => (c j).val) hk (sel i c) (before i c) s ∧
      s.RecordFactor e (p.pattern i).record) ?_
  intro i c
  exact (p.pattern i).installAt (p.stepDepth last high i) (hf i) hk (fun j => (c j).val)
    (fun j => (c j).property) (sel i c) (before i c)

end SourcePath
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenDenseExecution.lean
section

/-!
# Public choices and stored histories of a site-to-site epoch

The prepared path retains each real bin system and its compiled selector.
An execution records the supplied input row order, the actual selected
motion, the stable output numbering, and the final site motion. Thus the
ports, charges, site routes and record counts all refer to one concrete
adaptive history, including its dense storage layout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed constants and finite public tables before any absolute level or input pack is chosen. -/
structure SiteSchedule where
  /-- Site move budget at both epoch boundaries. -/
  budget : ℝ
  budget_pos : 0 < budget
  /-- All of the fixed routing generators fit the public move budget. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
    s ∈ allowedMoves (Cube D) budget
  /-- Common short scale of geodesic subdivision. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_small : radius ≤ 1/8
  /-- Radius used to prove the crossing saving. -/
  saving : ℝ
  /-- Relative endpoint tolerance used to prove the crossing saving. -/
  tolerance : ℝ
  /-- Number of physical combining rounds in the epoch. -/
  rounds : ℕ
  rounds_pos : 0 < rounds
  /-- Number of input packs at each combining node. -/
  fanIn : ℕ
  fanIn_two : 2 ≤ fanIn
  /-- Each finite bin system with the actual native selector and its calibrated deviation. -/
  source : SourcePath rounds e radius saving tolerance
  initial_catalog : source.catalog 0 = SiteRoutes.startingSites (Cube D) budget radius
  /-- Fixed word length reserved for the last site motion. -/
  last : ℕ
  /-- Number of candidate one-factor final motions. -/
  motions : ℕ
  /-- The final one-factor motion table. -/
  matrix : Fin motions → SL
  clears : ∀ i, Clears (matrix i) last
  hasMotion : Nonempty (Cube D → Fin motions)
  /-- Final local record multiplier. -/
  finalCap : ℕ
  /-- Coefficient converting geodesic length to final site width. -/
  finalWidth : ℝ
  /-- Coefficient converting geodesic midpoint concentration to site incidence. -/
  finalConcentration : ℝ
  /-- Minimal output offset for all preparations. -/
  floor : ℕ
  /-- Site incidence weight. -/
  weight : ℝ
  weight_pos : 0 < weight
  /-- Additive coefficient per tile in the input cover. -/
  error : ℝ
  error_pos : 0 < error

namespace SiteSchedule

variable {e} (S : SiteSchedule e)

/-- Positive number of packs at each combining node. -/
theorem positiveFanIn : 0 < S.fanIn := Nat.lt_of_lt_of_le (by decide) S.fanIn_two

/-- Complete congruence level drop, including the final motion. -/
def drop := Levels.totalDrop (fun i => (S.source.pattern i).word) S.last

/-- Starting level when the final stored site routes use offset d+1. -/
def high (d : ℕ) := d+1+S.drop

/-- Scheduled level of stage j in this actual epoch. -/
noncomputable def level (d j : ℕ) := S.source.asPath.depth S.last (S.high d) j

/-- The last site rounding operates at the exact required congruence level. -/
theorem finish_level (d : ℕ) : S.level d S.rounds+1 = d+2+2*S.last := by
  let w := fun i => (S.source.pattern i).word
  change Levels.level w (S.high d-S.drop) S.last S.rounds+1 = _
  rw [Levels.finish]
  unfold high; omega

/-- Publicly tracked admissible states on the chosen sequence of levels. -/
abbrev State (d : ℕ) (P : Type) (bits : P → ℕ) (j : ℕ) :=
  S.source.asPath.State P bits S.fanIn S.last (S.high d) j

/-- The input row request at each actual child tuple. -/
abbrev InputRows (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val), CableSlots (raw fun j => (c j).val)

/-- The requested public storage rows at each particular attained profile. -/
abbrev OutputRows (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val)
    (s : Stage m (S.source.pattern i).bins.Bin (S.level d (i.val+1)) (fun j => (c j).val))
    (q : s.Index e), CableSlots (s.result e q).pack

/-- The actual decoded integral labels and the selected compiled whole-pack samples. -/
abbrev Selections (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val),
    (S.source.pattern i).SelectionAt (S.source.stepDepth S.last (S.high d) i) (fun j => (c j).val) S.positiveFanIn

/-- Apply one particular product motion to each site of a terminal pack. -/
noncomputable def terminalMove {d : ℕ} {P : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)) (σ : Cube D → Fin S.motions) (v : p.pack.layout.Site) :=
  productMotion (d+2) (Equiv.refl _) (fun i => S.clears (σ i)) (levelCast (S.finish_level d) (p.site v))

/-- The final publicly scored choice has no larger rounded width than any candidate. -/
def Minimizes {d : ℕ} {P : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)) (σ : Cube D → Fin S.motions) : Prop :=
  ∀ τ, terminalScore p.pack (S.terminalMove p σ) p.active ≤ terminalScore p.pack (S.terminalMove p τ) p.active

end SiteSchedule

variable {e} (S : SiteSchedule e) {d : ℕ} {P : Type} {bits : P → ℕ}

/-- The installed normalized program on prescribed physical input rows, storage
rows and compiled sample selections. All measurements use this one program. -/
structure SiteMachine (d : ℕ) (P : Type) (bits : P → ℕ) where
  /-- Sparse input rows actually used by the sorted allocator. -/
  before : S.InputRows d P bits
  /-- Sparse rows used when each output is stored. -/
  after : S.OutputRows d P bits
  /-- Labels and samples actually requested by the public computation. -/
  select : S.Selections d P bits
  /-- Actual adaptive program on those specific inputs and output profiles. -/
  F : S.source.asPath.ProgramAt P bits S.fanIn S.last (S.high d)
  names : ∀ i c, (F.stage i c).rowCount = (before i c).rows ∧
    ∀ x, ((F.stage i c).slot x).val = ((before i c).number x).val
  measured : ∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
    (S.source.pattern i).mean (S.source.pattern i).motion)
  receipt : ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val), (S.source.pattern i).ReceiptAt (S.source.stepDepth S.last (S.high d) i)
    (fun j => (c j).val) S.positiveFanIn (select i c) (before i c) (F.stage i c)
  records : ∀ i c, (F.stage i c).RecordFactor e (S.source.pattern i).record
  stored : ∀ i c q, (F.advance i c q).val = ((F.stage i c).result e q).dense ((after i c (F.stage i c) q).number)

namespace SiteMachine

variable {S} (M : SiteMachine S d P bits)

/-- The actual destination directory consumed by record replay. -/
noncomputable def saveNames : M.F.SaveNames where
  capacity := fun i c q => (M.after i c (M.F.stage i c) q).rows
  number := fun i c q => (M.after i c (M.F.stage i c) q).number
  stored := M.stored

end SiteMachine

/-- One full normalized execution, including the particular minimizing terminal
motion, the true origin addresses, and the retained charged slots. -/
structure SiteExecution [Fintype P] (M : SiteMachine S d P bits)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget) where
  /-- Actual subdivided leaf states, in row-major order. -/
  flat : Fin (S.fanIn^S.rounds) → S.State d P bits 0
  /-- Original site pack and equality subdivision at every leaf. -/
  initialSites : ∀ i, InitialSites (flat i).val S.budget S.radius_pos
  originalPack : ∀ i, (initialSites i).pack = input i
  originalRoutes : ∀ i, HEq (initialSites i).routes (route i)
  /-- The public terminal selector in each true histogram. -/
  selected : M.F.Hist flat → Cube D → Fin S.motions
  minimum : ∀ i, S.Minimizes (M.F.terminal flat i) (selected i)
  /-- Actual site routes and bounds on every attained terminal network. -/
  out : ∀ i : M.F.Hist flat, SiteOutput (M.F.terminal flat i) (d+1) S.budget S.finalWidth S.finalConcentration S.finalCap
  origins : ∀ i v, reduceMove (d+1) ((out i).routes.origin v) =
    productAddress (d+1) (S.terminalMove (M.F.terminal flat i) (selected i) v)
  charges : ∀ i c, (out i).routes.active c ↔
    let p := M.F.terminal flat i
    p.active c ∧ productAddress (d+1) (S.terminalMove p (selected i) (p.pack.layout.src c)) ≠
      productAddress (d+1) (S.terminalMove p (selected i) (p.pack.layout.dst c))
  first : ∀ i, (out i).routes.FirstAligned
  bound : ∀ i, (out i).routes.potential S.weight / (S.fanIn:ℝ)^S.rounds ≤
    maximumLeaf S.positiveFanIn id (fun j => (route j).potential S.weight)/2 +
      S.error*Fintype.card (Cube D → Deck (S.high d+1))
  tensor : ∀ x, (parallelPacks input).tensor x =
    ∑ i : M.F.Hist flat, (flattenPack S.rounds (M.F.terminal flat i).pack).tensor x

namespace SiteExecution

variable {S} [Fintype P] {M : SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : SiteExecution S M input route)

/-- Enumerate the true stored dense histograms at their finite output ordinals. -/
noncomputable def enum := (Fintype.equivFin (M.F.Hist run.flat)).symm

/-- Ordinary flat site packs with the calibrated potential and tensor sum, from these same histograms. -/
noncomputable def expansion : Shortening.SiteExpansion (outputDepth := d+1) S.positiveFanIn input route S.weight S.error where
  terms := Fintype.card (M.F.Hist run.flat)
  pack j := flattenPack S.rounds (M.F.terminal run.flat (run.enum j)).pack
  routes j := (run.out (run.enum j)).routes.flatten
  tensor x := (run.tensor x).trans
    (run.enum.sum_comp (fun i => (flattenPack S.rounds (M.F.terminal run.flat i).pack).tensor x)).symm
  bound j := run.bound (run.enum j)

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEnrichedSiteExecution.lean
section

/-!
# Site executions on states retaining every public pin

The placement of a state is a projection of the stored public data. The
stage may examine all those data when choosing rows and motions. This
execution therefore uses the histogram of the actual program with its
complete state, even when two different pin arrays have identical geometry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (d : ℕ)

namespace SiteSchedule

/-- The absolute starting level and every source cutoff permit the actual
compiled preparation. -/
def FitsLevels : Prop :=
  S.level d 0 = S.high d ∧ ∀ i : Fin S.rounds, (S.source.pattern i).floor ≤ S.level d (i.val+1)

/-- The input subdivision, with its original routes, values and potentials,
is available for any choice of incoming public site networks. -/
def HasLeaves : Prop :=
  ∀ {P : Type} {bits : P → ℕ} (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget),
    ∃ f : Fin (S.fanIn^S.rounds) → S.State d P bits 0,
    ∃ init : ∀ i, InitialSites (f i).val S.budget S.radius_pos,
      (∀ i, (init i).pack = input i) ∧ (∀ i, (init i).routes.potential S.weight = (route i).potential S.weight) ∧
      ∀ i, HEq (init i).routes (route i)

/-- The complete data of any public state are accessible to the program,
whose geometry is read through this projection. -/
abbrev GeometricView (P : Type) (bits : P → ℕ) (states : ℕ → Type u) :=
  ∀ j, states j → PlacedPack D (Port S.fanIn P j) (width bits S.fanIn j) K (Cube D) (S.level d j)

/-- The normalized program whose branching depends on the actual enriched
child data and saves its corresponding state on each individual branch. -/
abbrev EnrichedProgram {P : Type} {bits : P → ℕ} {states : ℕ → Type u}
    (view : S.GeometricView d P bits states) := Program (B := fun i => (S.source.pattern i).bins.Bin) e view

variable {S d} {P : Type} {bits : P → ℕ} {states : ℕ → Type u}
    {view : S.GeometricView d P bits states} (F : S.EnrichedProgram d view)
    (flat : Fin (S.fanIn^S.rounds) → states 0)
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    (σ : F.Hist flat → Cube D → Fin S.motions)

/-- The final sites at the prescribed motion, with exact retained addresses,
charged slots, integral moves, potential and free-label tensor. -/
structure EnrichedOutput [Fintype P] where
  /-- Routes assigned to each actual enriched terminal state. -/
  out : ∀ i, SiteOutput (F.terminal flat i) (d+1) S.budget S.finalWidth S.finalConcentration S.finalCap
  origins : ∀ i v, reduceMove (d+1) ((out i).routes.origin v) =
    productAddress (d+1) (S.terminalMove (F.terminal flat i) (σ i) v)
  charges : ∀ i c, (out i).routes.active c ↔
    let p := F.terminal flat i
    p.active c ∧ productAddress (d+1) (S.terminalMove p (σ i) (p.pack.layout.src c)) ≠
      productAddress (d+1) (S.terminalMove p (σ i) (p.pack.layout.dst c))
  first : ∀ i, (out i).routes.FirstAligned
  bound : ∀ i, (out i).routes.potential S.weight / (S.fanIn : ℝ)^S.rounds ≤
    maximumLeaf S.positiveFanIn id (fun j => (initial j).routes.potential S.weight)/2 +
      S.error*Fintype.card (Cube D → Deck (S.high d+1))
  tensor : ∀ x, (parallelPacks (fun j => (initial j).pack)).tensor x =
    ∑ i : F.Hist flat, (flattenPack S.rounds (F.terminal flat i).pack).tensor x

/-- The same fixed calibration works for every richer representation whose
actual stages satisfy the physical measurements and whose public saves
use their actual cable directories. -/
def RunsEnriched (S : SiteSchedule e) (d : ℕ) : Prop :=
  ∀ {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u} (view : S.GeometricView d P bits states)
    (F : S.EnrichedProgram d view),
    (∀ a, PlacedAt (S.source.catalog S.rounds) S.radius (view S.rounds a)) →
    (∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
      (S.source.pattern i).mean (S.source.pattern i).motion)) →
    F.SaveNames →
    ∀ (flat : Fin (S.fanIn^S.rounds) → states 0) (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
      (σ : F.Hist flat → Cube D → Fin S.motions), (∀ i, S.Minimizes (F.terminal flat i) (σ i)) →
      Nonempty (EnrichedOutput F flat initial σ)

end SiteSchedule
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEnrichedSiteEpoch.lean
section

/-!
# Uniform calibrated geometry on the complete public state

One fixed site schedule works on any public representation of the actual
input and successor networks. The inequalities and final tensor sum use
the same histogram as the representation's program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v

variable {D m : ℕ} [NeZero D] {K : Type v} [Field K]

set_option maxHeartbeats 1600000 in
/-- One calibrated schedule for every admissible enriched-state program,
at every deep enough level, with its actual public terminal motions. -/
theorem exists_enriched_executions (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{u,v} d := by
  let I := Cube D
  obtain ⟨C,hC,setup⟩ := terminal_catalog_minimum
  obtain ⟨L,hL,hgen,final⟩ := setup I (1/4) (by norm_num)
  let A : ℝ := Fintype.card I*C
  obtain ⟨ν,hν,H,hH,cal⟩ := site_calibration (I := I) e hm
  obtain ⟨b,hb,coeff⟩ := cal L A hL.le (mul_nonneg (Nat.cast_nonneg _) hC)
  obtain ⟨h,hh,hs,prepare⟩ := exists_source_path e hm hH hν
  obtain ⟨source,hinit⟩ := prepare b (SiteRoutes.startingSites I L h)
  let path := source.asPath
  obtain ⟨V,hV,segment⟩ := finite_segments (path.catalog b).finite_toSet (2*h)
  obtain ⟨a,t,cap,Cout,u,clears,hout,ht,finish⟩ := final V hV
  obtain ⟨weight,hw,E,hE,k0⟩ := coeff hh (fun i => (source.pattern i).bins.Bin)
    (fun i => (source.pattern i).mean) (fun i => ((source.pattern i).motion : ℝ)) Cout
    (fun i => (source.pattern i).mean_nonneg) (fun i => Nat.cast_nonneg _) hout
  obtain ⟨k,⟨hk,round⟩,hk2⟩ := (k0.and (eventually_ge_atTop 2)).exists
  obtain ⟨startFloor,leaves⟩ := path.initial_leaves (L := L) hh
  let floor := max startFloor (∑ i, (source.pattern i).floor)
  let S : SiteSchedule e := ⟨L,hL,hgen,h,hh,hs,H,ν,b,hb,k,hk2,source,hinit,a,t,u,clears,ht,cap,A,Cout,
    floor,weight,hw,E,hE⟩
  refine ⟨S,?_⟩
  intro d hd
  let high := S.high d
  have hhigh : path.threshold a 1 ≤ high := by
    change S.drop + (1 + ∑ i, (source.pattern i).floor) ≤ d+1+S.drop
    have hf : (∑ i, (source.pattern i).floor) ≤ d := (le_max_right ..).trans hd
    omega
  obtain ⟨hstart,_,floors,vol⟩ := path.levels_at_start a high 1 hhigh
  refine ⟨⟨hstart,floors⟩,?_,?_⟩
  · intro P bits input route
    exact leaves (k := k) (bits := bits) weight a high hstart
      (by change startFloor ≤ d+1+S.drop+1; have := (le_max_left startFloor _).trans hd; omega)
      hinit input route
  · intro P fp bits states view F valid measured names flat initial σ hmin
    have canon (i : F.Hist flat) : (F.terminal flat i).canonical :=
      F.terminal_canonical hb (F.saved_canonical (fun j c q => ⟨names.capacity j c q,names.number j c q⟩)
        names.stored) flat i
    have fits (i : F.Hist flat) : FitsCatalog (F.terminal flat i) V (1/4) := by
      let state := (F.system.layer b).state ((F.system.histories b le_rfl (leavesEquiv k (states 0) b flat)).term i)
      change FitsCatalog (view b state) V (1/4)
      intro c
      obtain ⟨act,distinct⟩ := ((view b state).active_iff c.val).mp c.property
      have short := (valid state).short _ act
      exact ⟨short.trans (by change 2*h ≤ 1/4; linarith),
        segment _ _ _ ((valid state).sites _) ((valid state).sites _) distinct short⟩
    have finalData (i : F.Hist flat) :=
      finish (S.finish_level d) (F.terminal flat i) (canon i) (fits i) (σ i) (hmin i)
    choose out origins charges first using finalData
    let depth := path.depth a high
    have maxTile (i : Fin b) : (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ Fintype.card (I → Deck (high+1)) := by
      exact_mod_cast vol (i.val+1)
    obtain ⟨bound,tensor⟩ := round depth view F (Fintype.card (I → Deck (high+1))) (Nat.cast_nonneg _)
      maxTile measured flat initial out
    exact ⟨⟨out,origins,charges,first,bound,tensor⟩⟩

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicEndpoint.lean
section

/-!
# Batched lookup of the two old sites of each cable

In a shortening epoch the public cable row contains its width and the two
site addresses. The public site row stores its local position, tile address,
and pointer to its private table. A single sort-and-scan circuit reads both
endpoint records for all cables, using the stable row numbers as table keys.
The cost counts public record bits and is independent of cable widths and
private table lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Fields of a public site record: the local-position tag, the coordinates
of its deck address, and its public table pointer. -/
abbrev SiteBit (tagBits coordinates addressBits pointerBits : ℕ) :=
  Fin tagBits ⊕ ((Fin coordinates × Fin addressBits) ⊕ Fin pointerBits)

/-- Public site payloads and cable rows in stable name order. Each cable
holds a width, source address (true), and destination address (false). -/
abbrev Inputs (FieldBit : Type*) (sites cables k w : ℕ) :=
  (Fin sites × FieldBit) ⊕ (Fin cables × (Fin w ⊕ (Bool × Fin k)))

/-- Joined endpoint records, retaining the original public arrays. -/
abbrev Outputs (FieldBit : Type*) (sites cables k w : ℕ) :=
  Inputs FieldBit sites cables k w ⊕ ((Fin cables × Bool) × FieldBit)

variable {FieldBit : Type*} {sites cables k w : ℕ}

/-- Decoded big-endian address at one end of a public cable row. -/
def address (x : Inputs FieldBit sites cables k w → Bool) (row : Fin cables) (source : Bool) : ℕ :=
  value (fun j => x (.inr (row, .inr (source,j))))

private noncomputable def table [Fintype FieldBit] (row : Fin sites) (j : Fin (Fintype.card FieldBit)) :
    Expr (Inputs FieldBit sites cables k w) :=
  .input (.inl (row,(Fintype.equivFin FieldBit).symm j))

private def request (q : Fin cables × Bool) (j : Fin k) : Expr (Inputs FieldBit sites cables k w) :=
  .input (.inr (q.1, .inr (q.2,j)))

/-- Join the dynamic source and target addresses of all cables against
the site array in one shared Boolean network. -/
noncomputable def join (FieldBit : Type*) [Fintype FieldBit] {sites cables k : ℕ} (w : ℕ)
    (fit : sites ≤ 2^k) :
    Frame (Inputs FieldBit sites cables k w) (Outputs FieldBit sites cables k w) :=
  ((PackedLookup.lookup (layout (Fin sites) (Fin cables × Bool)) (Fin.castLEEmb fit)
    table request).select (fun qj : (Fin cables × Bool) × FieldBit =>
      (qj.1,Fintype.equivFin FieldBit qj.2))).withInput

/-- Every public input row is still accessible after the join. -/
theorem join_input [Fintype FieldBit] (fit : sites ≤ 2^k)
    (x : Inputs FieldBit sites cables k w → Bool) (j : Inputs FieldBit sites cables k w) :
    (join FieldBit w fit).eval x (.inl j) = x j := Frame.withInput_eval_inl _ _ _

/-- Every bit of a valid source or target record agrees with the addressed
site's public data, even for repeated endpoint requests. -/
theorem join_bits [Fintype FieldBit] (fit : sites ≤ 2^k)
    (x : Inputs FieldBit sites cables k w → Bool) (row : Fin cables) (source : Bool)
    (site : Fin sites) (valid : address x row source = site.val) (j : FieldBit) :
    (join FieldBit w fit).eval x (.inr ((row,source),j)) = x (.inl (site,j)) := by
  rw [join, Frame.withInput_eval_inr, Frame.select_eval]
  have result := PackedLookup.lookup_bits (layout (Fin sites) (Fin cables × Bool))
    (Fin.castLEEmb fit) table request x (row,source) site valid (Fintype.equivFin FieldBit j)
  simpa only [table, Equiv.symm_apply_apply, StatementCircuit.Expr.eval] using result

/-- Gate bound with one physical lane per site or endpoint request up to
binary padding, and cubic overhead in address, row, and ordinal lengths. -/
theorem join_size (FieldBit : Type*) [Fintype FieldBit] {sites cables k : ℕ} (w : ℕ)
    (fit : sites ≤ 2^k) :
    (join (cables := cables) FieldBit w fit).size ≤
      300 * (sites + 2*cables + 1) *
        (Nat.clog 2 (sites + 2*cables) + k + Fintype.card FieldBit + 1)^3 := by
  let Q := Fin cables × Bool
  let b := PackedDeckScore.batchBits (Fin sites) Q
  have hb : b = Nat.clog 2 (sites+2*cables) := by
    simp [b, Q, PackedDeckScore.batchBits, Nat.mul_comm]
  have pad : 2^b ≤ 2*(sites+2*cables+1) := by
    by_cases hp : 0 < sites+2*cables
    · have := PackedHistogram.layout_size (Fin sites) Q (by simpa [Q, Nat.mul_comm] using hp)
      rw [hb]
      simp only [Q, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm cables] at this
      omega
    · have hz : sites+2*cables = 0 := Nat.eq_zero_of_not_pos hp
      simp [hb, hz]
  have base : (join (cables := cables) FieldBit w fit).size ≤
      PackedDeckScore.queryCost b k (Fintype.card FieldBit) := by
    rw [join, Frame.withInput_size, Frame.select_size]
    simpa only [PackedLookup.lookup, PackedDeckScore.queryCost, b, PackedDeckScore.batchBits, Nat.mul_one] using
      queries_size (layout (Fin sites) Q) (fun i => PackedHistogram.fixed (Fin.castLEEmb fit i))
        (table (FieldBit := FieldBit) (cables := cables) (k := k) (w := w)) request 1 le_rfl
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  calc
    _ ≤ 2^b * (150*(b+k+Fintype.card FieldBit+1)^3) := base.trans (PackedDeckScore.queryCost_le ..)
    _ ≤ (2*(sites+2*cables+1)) * (150*(b+k+Fintype.card FieldBit+1)^3) := Nat.mul_le_mul_right _ pad
    _ = _ := by rw [hb]; ring

end Shortening.PublicEndpoints

end BorderVNP
end Computability
end OAI

end
