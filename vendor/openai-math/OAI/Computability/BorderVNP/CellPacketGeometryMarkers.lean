-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedHistogram

-- OAI/Computability/BorderVNP/PackedStableOffsets.lean
section

/-! # Stable weighted offsets restored to public row order

All source tags are zero. The expanded sort word therefore orders the address,
then the original ordinal, then the weight. Equal-address rows are strictly
ordered by the public ordinal. The exclusive scan is returned by a second sort.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram
open private restore from OAI.Computability.BorderVNP.PackedHistogram

namespace Stable

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

variable {b k w : ℕ}

/-- Public rows of address and weight bits, including zero-width unused rows. -/
abbrev Input (b k w : ℕ) := Fin (2^b) × (Fin k ⊕ Fin w)

/-- Read one unsorted address word. -/
def key (x : Input b k w → Bool) (i : Fin (2^b)) := value fun j => x (i,.inl j)

/-- Read one unsorted weight word. -/
def weight (x : Input b k w → Bool) (i : Fin (2^b)) := value fun j => x (i,.inr j)

private def tagPin (p : Raw b k w) : Input b k w ⊕ Unit := match p.2 with
  | .inl j => .inl (p.1,.inl j)
  | .inr (.inl _) => .inr ()
  | .inr (.inr j) => .inl (p.1,.inr j)

private noncomputable def source (b k w : ℕ) : Frame (Input b k w) (Raw b k w) :=
  (((Frame.initial id).step (fun _ : Unit => .const false)).withInput).select tagPin

private theorem source_size (b k w : ℕ) : (source b k w).size ≤ 1 := by
  have hs := Frame.step_size_le (Frame.initial (id : Input b k w → _)) (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
  simpa [source] using hs

private noncomputable def first (b k w : ℕ) : Frame (Input b k w) (Expanded b k w) :=
  (phases b le_rfl (expanded b k w)).subst (source b k w)

private noncomputable def totals (b k w : ℕ) : Frame (Expanded b k w) (Pins b w) :=
  PackedScan.offsetScan (addressWires b k w) (weightWires b k w) (2^b)

private noncomputable def ret (b k w : ℕ) : Frame (Input b k w) (Pins b (w+b)) :=
  ((totals b k w).withInput.select (fun ij : Pins b (w+b) =>
    prepend (fun j => Sum.inl (ij.1,ordinalPin k w j)) (fun j => Sum.inr (ij.1,j)) ij.2)).subst (first b k w)

/-- The exclusive same-bin wire offsets, in the original ordinal order. -/
noncomputable def frame (b k w : ℕ) : Frame (Input b k w) (Pins b w) :=
  (phases b le_rfl (ret b k w)).select fun ij => (ij.1,lowPin b ij.2)

/-- Two shared Batcher sorts and one segmented scan. -/
theorem frame_size (b k w : ℕ) : (frame b k w).size ≤ 1 + 2^b *
    (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)) := by
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := PackedScan.offsetScan_size (addressWires b k w) (weightWires b k w) (2^b)
  have h₄ := phases_size b le_rfl (ret b k w)
  have h₅ := source_size b k w
  change (totals b k w).size ≤ _ at h₃
  simp only [ret, first, Frame.subst_size, Frame.select_size, Frame.withInput_size] at h₄
  simp only [frame, ret, first, Frame.select_size]
  nlinarith only [h₁,h₂,h₃,h₄,h₅]

private noncomputable def code (x : Input b k w → Bool) (i : Fin (2^b)) :=
  record (fun j => x (i,.inl j)) false ((numberWords b).symm i) (fun j => x (i,.inr j))

private theorem source_word (x : Input b k w → Bool) (i : Fin (2^b)) :
    rawWord ((source b k w).eval x) i = code x i := by
  simp [rawWord, source, code, isQuery, tagPin, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

private theorem code_rank (x : Input b k w → Bool) (i : Fin (2^b)) :
    value (code x i) / 2^w = 2*key x i*2^b+i.val := by
  have h : value (code x i) = 2^w * (2*key x i*2^b+i.val) + weight x i := by
    simp only [code, record, bits, value_prepend, value, Fin.cons_zero, Fin.cons_succ,
      Bool.toNat_false, zero_mul, zero_add, value_encode, key, weight, pow_succ, pow_add]
    ring
  have hw : weight x i < 2^w := value_lt _
  rw [h, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hw, Nat.add_zero]

private theorem prefix_univ {n j : ℕ} (hj : j < n) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range j, f i) = ∑ i : Fin n, if i.val < j then f i.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0), ← Finset.sum_filter]
  have he : (Finset.range n).filter (· < j) = Finset.range j := by ext k; simp; omega
  rw [he]

/-- All earlier rows with the same input-dependent key contribute their width, with multiplicity.
Rows of width zero may occupy arbitrary holes in the public ordinal table. -/
theorem frame_value (x : Input b k w → Bool)
    (fits : ∀ a, bucket (key x) (weight x) a < 2^w) (i : Fin (2^b)) :
    value (fun j => (frame b k w).eval x (i,j)) =
      ∑ u : Fin (2^b), if key x u = key x i ∧ u < i then weight x u else 0 := by
  let s := (first b k w).eval x
  let y := (source b k w).eval x
  obtain ⟨π,hπ⟩ := phases_order (expanded b k w) y
  have wire (u j) : s (u,j) = code x (π u) j := by
    rw [show s (u,j) = (phases b le_rfl (expanded b k w)).eval y (u,j) from Frame.subst_eval _ _ _ _,
      hπ, expanded_eval, source_word]
  let ks := PackedScan.read s (addressWires b k w)
  let ws := PackedScan.read s (weightWires b k w)
  have hk (u : Fin (2^b)) : ks u.val = key x (π u) := by
    simp [ks, PackedScan.read, addressWires, Function.comp_def, wire, code, key]
  have hw (u : Fin (2^b)) : ws u.val = weight x (π u) := by
    simp [ws, PackedScan.read, weightWires, Function.comp_def, wire, code, weight]
  have rank : Monotone fun u => 2*key x (π u)*2^b+(π u).val := by
    intro u v huv
    have hn := Nat.div_le_div_right (c := 2^w) (phases_monotone (expanded b k w) y huv)
    simpa only [hπ, expanded_eval, y, source_word, code_rank] using hn
  have mono : Monotone (fun u : Fin (2^b) => ks u.val) := by
    intro u v huv
    change ks u.val ≤ ks v.val
    rw [hk,hk]
    have h := rank huv
    change 2*key x (π u)*2^b+(π u).val ≤ 2*key x (π v)*2^b+(π v).val at h
    by_contra! hn
    have h' := Nat.mul_le_mul_right (2^b) (show 2*key x (π v)+1 ≤ 2*key x (π u) by omega)
    rw [Nat.succ_mul] at h'
    have := (π v).isLt
    omega
  have stable (u v : Fin (2^b)) (he : key x (π u) = key x (π v)) : u < v ↔ π u < π v := by
    have weak (l r : Fin (2^b)) (hl : l ≤ r) (eq : key x (π l) = key x (π r)) : π l ≤ π r := by
      have h := rank hl
      change 2*key x (π l)*2^b+(π l).val ≤ 2*key x (π r)*2^b+(π r).val at h
      rw [eq, Nat.add_le_add_iff_left] at h
      exact h
    exact ⟨fun h => lt_of_le_of_ne (weak u v h.le he) (π.injective.ne h.ne),
      fun h => lt_of_not_ge (fun h' => h.not_ge (weak v u h' he.symm))⟩
  have hfit (l : ℕ) (hl : l < 2^b) : PackedScan.segmentTotal ks ws l < 2^w := by
    let u : Fin (2^b) := ⟨l,hl⟩
    have h := segment_le_bucket ks ws mono u
    have bins (a : ℕ) : bucket (fun v : Fin (2^b) => ks v.val) (fun v => ws v.val) a =
        bucket (key x) (weight x) a := by simpa only [hk,hw,Function.comp_def] using bucket_perm (key x) (weight x) π a
    exact h.trans_lt ((bins _).trans_lt (fits _))
  let vals := fun l : Fin (2^b) => fun d : Fin w => (totals b k w).eval s (l,d)
  have retBits (l j) : (ret b k w).eval x (l,j) = prepend ((numberWords b).symm (π l)) (vals l) j := by
    simp only [ret, Frame.subst_eval, Frame.select_eval]
    have h := congrFun (prepend_map ((totals b k w).withInput.eval s)
      (fun d : Fin b => Sum.inl (l,ordinalPin k w d)) (fun d : Fin w => Sum.inr (l,d))) j
    simpa only [Function.comp_def, Frame.withInput_eval_inl, Frame.withInput_eval_inr, wire, code, record_ordinal] using h
  have returned j : (frame b k w).eval x (i,j) = vals (π.symm i) j := by
    rw [frame, Frame.select_eval]
    exact restore _ x π vals retBits i j
  simp only [returned]
  have hsrt (u v : ℕ) (hu : u ≤ v) (hv : v < 2^b) : ks u ≤ ks v :=
    mono (show (⟨u,by omega⟩ : Fin (2^b)) ≤ ⟨v,hv⟩ from hu)
  let l := π.symm i
  change value (fun d => (PackedScan.offsetScan _ _ _).eval s (l,d)) = _
  rw [PackedScan.offsetScan_value _ _ _ s hfit hsrt l]
  change (∑ j ∈ Finset.range l.val, if ks j = ks l.val then ws j else 0) = _
  rw [prefix_univ l.isLt, ← Equiv.sum_comp π (fun u => if key x u = key x i ∧ u < i then weight x u else 0)]
  apply Finset.sum_congr rfl
  intro u _
  have hl : π l = i := π.apply_symm_apply _
  simp only [hk, hw, ← hl]
  by_cases eq : key x (π u) = key x (π l)
  · simp [eq, show (u.val < l.val) ↔ π u < π l from stable u l eq]
  · simp [eq]

end Stable
end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometrySort.lean
section

/-! # Sorting geometry word rows by current cell and stable word ordinal

The forward sort carries each whole word to the appropriate cell section. The second
sort returns the sorted position to its original row. Start and end marker rows thus
expose their true addresses in the output without a search by the receiving team.
Both passes use the shared Batcher circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open OAI.Computability.BorderVNP.PackedHistogram.Stable (first source code source_word code_rank source_size)
open private restore from OAI.Computability.BorderVNP.PackedHistogram

/-- One sorted payload array followed by the original-order array of position words. -/
abbrev Bank (b : ℕ) := Fin (2^b) ⊕ Fin (2^b)

private noncomputable def position (w : ℕ) (i : ℕ) : Fin w → Bool :=
  (numberWords w).symm (Fin.ofNat (2^w) i)

private def stampBits {b k w : ℕ} (i : Fin (2^b)) (pos : Fin w → Bool) :
    Fin (w+b) → Expr (Expanded b k w) :=
  prepend (fun j => .input (i,ordinalPin k w j)) (fun j => .const (pos j))

private noncomputable def stamped (b k w : ℕ) : Frame (Expanded b k w) (Pins b (w+b)) :=
  (Frame.initial id).step fun ij => stampBits ij.1 (position w ij.1.val) ij.2

private theorem stamp_eval {b k w : ℕ} (x : Expanded b k w → Bool) (i : Fin (2^b)) (j : Fin (w+b)) :
    (stamped b k w).eval x (i,j) = prepend (fun l => x (i,ordinalPin k w l)) (position w i.val) j := by
  simp only [stamped,Frame.step_eval,stampBits]
  rw [show (Frame.initial (id : Expanded b k w → _)).eval x = x from funext fun v => Frame.initial_eval id x v]
  exact congrFun (prepend_map (fun e : Expr (Expanded b k w) => e.eval x)
    (fun l => .input (i,ordinalPin k w l)) (fun l => .const (position w i.val l))) j

private noncomputable def inverse (b k w : ℕ) : Frame (Expanded b k w) (Pins b w) :=
  (phases b le_rfl (stamped b k w)).select fun ij => (ij.1,lowPin b ij.2)

/-- All payloads in ascending cell/ordinal order and all returned addresses share
a single execution of the first sort. -/
noncomputable def sortedFrame (b k w : ℕ) : Frame (Stable.Input b k w) (Bank b × Fin w) :=
  (((inverse b k w).withInput.select (fun p : Bank b × Fin w =>
    p.1.elim (fun i => .inl (i,weightPin k b p.2)) (fun i => .inr (i,p.2)))).subst (first b k w))

/-- The total overhead is linear in the number of physical words up to logarithmic
factors for the word widths and sorting depth. -/
theorem sortedFrame_size (b k w : ℕ) : (sortedFrame b k w).size ≤
    1 + 2^b * (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + (w+b) + b^2*(24*(w+b)+1)) := by
  have hh (i : Fin (2^b)) (j : Fin (w+b)) : (stampBits (k := k) i (position w i.val) j).size ≤ 1 := by
    let f (e : Expr (Expanded b k w)) := e.size
    have h := congrFun (prepend_map f (fun t => .input (i,ordinalPin k w t))
      (fun t => .const (position w i.val t))) j
    have eq : prepend (fun _ : Fin b => 1) (fun _ : Fin w => 1) = (fun _ => 1) := by
      have he := prepend_map (fun _ : Unit => (1 : ℕ)) (fun _ : Fin b => ()) (fun _ : Fin w => ())
      exact he.symm
    exact (h.trans (congrFun eq j)).le
  have hs := Frame.step_size_le (Frame.initial (id : Expanded b k w → _))
    (fun ij : Pins b (w+b) => stampBits ij.1 (position w ij.1.val) ij.2) 1 (fun ij => hh ij.1 ij.2)
  change (stamped b k w).size ≤ _ at hs
  simp only [Frame.initial_size, Pins,Fintype.card_prod,Fintype.card_fin,mul_one,zero_add] at hs
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := phases_size b le_rfl (stamped b k w)
  have h₄ := source_size b k w
  simp only [sortedFrame, Frame.select_size,Frame.withInput_size,Frame.subst_size,inverse,first]
  nlinarith only [hs,h₁,h₂,h₃,h₄]

/-- The same permutation describes the ordered payloads and the returned marker
addresses. Equal cell keys retain original ordinal order. -/
theorem sortedFrame_values {b k w : ℕ} (x : Stable.Input b k w → Bool) (fit : 2^b ≤ 2^w) :
    ∃ π : Equiv.Perm (Fin (2^b)),
      Monotone (fun u => 2*Stable.key x (π u)*2^b+(π u).val) ∧
      (∀ u, value (fun j => (sortedFrame b k w).eval x (.inl u,j)) = Stable.weight x (π u)) ∧
      ∀ u, value (fun j => (sortedFrame b k w).eval x (.inr u,j)) = (π.symm u).val := by
  let y := (source b k w).eval x
  let s := (first b k w).eval x
  obtain ⟨π,hπ⟩ := phases_order (expanded b k w) y
  have wire (u j) : s (u,j) = code x (π u) j := by
    rw [show s (u,j) = (phases b le_rfl (expanded b k w)).eval y (u,j) from Frame.subst_eval _ _ _ _,
      hπ,expanded_eval,source_word]
  refine ⟨π,?_,?_,?_⟩
  · intro i j hij
    have hn := Nat.div_le_div_right (c := 2^w) (phases_monotone (expanded b k w) y hij)
    simpa only [hπ,expanded_eval,y,source_word,code_rank] using hn
  · intro u
    unfold Stable.weight
    apply congrArg value
    funext j
    simp only [sortedFrame,Frame.subst_eval,Frame.select_eval,Sum.elim_inl]
    change (inverse b k w).withInput.eval s (.inl (u,weightPin k b j)) = _
    rw [Frame.withInput_eval_inl,wire]
    simp [code]
  · intro u
    have bits (l j) : (stamped b k w).eval s (l,j) =
        prepend ((numberWords b).symm (π l)) (position w l.val) j := by
      rw [stamp_eval]
      simp only [wire,code,record_ordinal]
    have get (j : Fin w) : (sortedFrame b k w).eval x (.inr u,j) = position w (π.symm u).val j := by
      simp only [sortedFrame,Frame.subst_eval,Frame.select_eval,Sum.elim_inr]
      change (inverse b k w).withInput.eval s (.inr (u,j)) = _
      rw [Frame.withInput_eval_inr,inverse,Frame.select_eval]
      exact restore _ s π (fun i => position w i.val) bits u j
    simp only [get,position,value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt ((π.symm u).isLt.trans_le fit)]

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryRanges.lean
section

/-! # Compact intervals of the public cell directory

Two rows at a cell key bracket its original word ordinals. Sorting all words globally
returns one contiguous interval between the two markers, in precisely the original
order within the cell. Zero-length sections have adjacent markers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort

/-- Words between two source ordinals in their common cell. Other cells and padding
can appear anywhere in the raw rectangle. -/
def inside {n : ℕ} (key : Fin n → ℕ) (lo hi : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (key i = key lo ∧ lo < i ∧ i < hi)

/-- Natural address of the indicated word after the left marker in the sorted table. -/
def innerIndex {n : ℕ} (lo hi : Fin n) (i : Fin (hi.val-lo.val-1)) : Fin n :=
  ⟨lo.val+1+i.val,by have := hi.isLt; have := i.isLt; omega⟩

private theorem key_mono {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) : Monotone (key ∘ π) := by
  intro i j hij
  have h := hrank hij
  change 2*key (π i)*2^b+(π i).val ≤ 2*key (π j)*2^b+(π j).val at h
  change key (π i) ≤ key (π j)
  by_contra! hbad
  have hh := Nat.mul_le_mul_right (2^b) (show 2*key (π j)+1 ≤ 2*key (π i) by omega)
  rw [Nat.succ_mul] at hh
  have := (π j).isLt
  omega

private theorem key_stable {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) {i j : Fin (2^b)}
    (eqn : key (π i) = key (π j)) : i < j ↔ π i < π j := by
  have weak (l r : Fin (2^b)) (hl : l ≤ r) (eq : key (π l) = key (π r)) : π l ≤ π r := by
    have h := hrank hl
    change 2*key (π l)*2^b+(π l).val ≤ 2*key (π r)*2^b+(π r).val at h
    rw [eq,Nat.add_le_add_iff_left] at h
    exact h
  exact ⟨fun h => lt_of_le_of_ne (weak i j h.le eqn) (π.injective.ne h.ne),
    fun h => lt_of_not_ge (fun hn => h.not_ge (weak j i hn eqn.symm))⟩

/-- In the actual sorted table, the rows between the returned marker positions are
exactly the cell's indicated raw words, with no holes and no change of order. -/
theorem inside_sorted {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) (lo hi : Fin (2^b))
    (same : key lo = key hi) :
    List.ofFn (fun j => π (innerIndex (π.symm lo) (π.symm hi) j)) = inside key lo hi := by
  let l := π.symm lo
  let r := π.symm hi
  let pos := innerIndex l r
  let pick := π ∘ pos
  have left : π l = lo := π.apply_symm_apply lo
  have right : π r = hi := π.apply_symm_apply hi
  have eqKey (u : Fin (2^b)) (hu : l < u) (hv : u < r) : key (π u) = key lo := by
    have h₁ := key_mono key π hrank hu.le
    have h₂ := key_mono key π hrank hv.le
    change key (π l) ≤ key (π u) at h₁
    change key (π u) ≤ key (π r) at h₂
    rw [left] at h₁
    rw [right,← same] at h₂
    exact h₂.antisymm h₁
  have bounds (j : Fin (r.val-l.val-1)) : l < pos j ∧ pos j < r := by
    change l.val < l.val+1+j.val ∧ l.val+1+j.val < r.val
    have := j.isLt
    omega
  have strict : StrictMono pick := by
    intro i j h
    apply (key_stable key π hrank ((eqKey _ (bounds i).1 (bounds i).2).trans
      (eqKey _ (bounds j).1 (bounds j).2).symm)).mp
    change l.val+1+i.val < l.val+1+j.val
    omega
  have sameMem (u : Fin (2^b)) : u ∈ List.ofFn pick ↔ u ∈ inside key lo hi := by
    simp only [inside,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_ofFn]
    constructor
    · rintro ⟨j,rfl⟩
      have bds := bounds j
      have hk := eqKey _ bds.1 bds.2
      refine ⟨hk,?_,?_⟩
      · rw [← left]
        exact (key_stable key π hrank (left ▸ hk.symm)).mp bds.1
      · rw [← right]
        exact (key_stable key π hrank (hk.trans (right ▸ same))).mp bds.2
    · rintro ⟨hk,hl,hr⟩
      let i := π.symm u
      have eqn : π i = u := π.apply_symm_apply _
      have a : l < i := (key_stable key π hrank (by rw [left,eqn,hk])).mpr (by rwa [left,eqn])
      have z : i < r := (key_stable key π hrank (by rw [eqn,right,hk,same])).mpr (by rwa [eqn,right])
      let j : Fin (r.val-l.val-1) := ⟨i.val-(l.val+1),by change l.val < i.val at a; change i.val < r.val at z; omega⟩
      have hp : pos j = i := Fin.ext (by change l.val+1+(i.val-(l.val+1)) = i.val; change l.val < i.val at a; omega)
      exact ⟨j,by simp [pick,hp,eqn]⟩
  have hp := (List.perm_ext_iff_of_nodup (List.nodup_ofFn_ofInjective strict.injective)
    ((List.nodup_finRange _).filter _)).mpr sameMem
  have mono : Monotone (id : Fin (2^b) → Fin (2^b)) := monotone_id
  exact hp.eq_of_pairwise' strict.monotone.sortedLE_ofFn.pairwise
    (List.Pairwise.filter _ (List.ofFn_id _ ▸ mono.sortedLE_ofFn.pairwise))

/-- Width read by subtracting the two sorted marker addresses and skipping the
left marker. -/
theorem interval_count {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) (lo hi : Fin (2^b))
    (same : key lo = key hi) :
    (π.symm hi).val-(π.symm lo).val-1 = (inside key lo hi).length := by
  simpa only [List.length_ofFn] using congrArg List.length (inside_sorted key π hrank lo hi same)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryMarkers.lean
section

/-! # Public marker and data rows in a power-of-two geometry rectangle

The start and end markers have fixed addresses, independently of the owners of
the intervening sparse rows. Padding receives a distinct key. The exact source
filter between a cell's markers contains precisely its live payload words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Markers

open PackedHistogram ParseBatchSort


/-- Source rows before the key/ordinal Batcher sort. -/
inductive Row (C N : ℕ) where
  | start (cell : Fin C)
  | data (word : Fin N)
  | stop (cell : Fin C)
  | pad

/-- The order is all left markers, all public payload words in ordinal order,
all right markers, and the remaining holes of the power-of-two rectangle. -/
def row (C N i : ℕ) : Row C N :=
  if h₁ : i < C then .start ⟨i,h₁⟩
  else if h₂ : i-C < N then .data ⟨i-C,h₂⟩
  else if h₃ : i-(C+N) < C then .stop ⟨i-(C+N),h₃⟩ else .pad

/-- Marker keys are fixed, data keys come from the current public site locations,
and padding belongs to the spare bucket just above the real cells. -/
def key {C N : ℕ} (owner : Fin N → Fin C) : Row C N → ℕ
  | .start c | .stop c => c.val
  | .data j => (owner j).val
  | .pad => C

/-- Only data rows contribute public payload. The marker values themselves are
skipped by the native section-address calculation. -/
def word {C N : ℕ} (data : Fin N → ℕ) : Row C N → ℕ
  | .data j => data j
  | _ => 0

variable {C N b : ℕ} (fit : C+N+C ≤ 2^b)

/-- Hardwired source ordinal of the cell's left marker. -/
def start (c : Fin C) : Fin (2^b) := ⟨c.val,by have := c.isLt; omega⟩

/-- Hardwired source ordinal of the cell's right marker. -/
def stop (c : Fin C) : Fin (2^b) := ⟨C+N+c.val,by have := c.isLt; omega⟩

/-- Source ordinal of a physical payload word, independent of its cell. -/
def dataRow (j : Fin N) : Fin (2^b) := ⟨C+j.val,by have := j.isLt; omega⟩

@[simp] theorem row_start (c : Fin C) : row C N (start fit c).val = .start c := by simp [start,row,c.isLt]

@[simp] theorem row_stop (c : Fin C) : row C N (stop fit c).val = .stop c := by
  simp [stop,row,Nat.not_lt.mpr (by omega : C ≤ C+N+c.val),
    Nat.not_lt.mpr (by omega : N ≤ C+N+c.val-C),c.isLt]

@[simp] theorem row_data (j : Fin N) : row C N (dataRow fit j).val = .data j := by
  simp [dataRow,row,Nat.not_lt.mpr (Nat.le_add_right _ _),j.isLt]

/-- The compact source list for a cell, before translating any payload values. -/
theorem inside_rows (owner : Fin N → Fin C) (c : Fin C) :
    inside (fun i => key owner (row C N i.val)) (start fit c) (stop fit c) =
      ((List.finRange N).filter fun j => decide (owner j = c)).map (dataRow fit) := by
  let src := inside (fun i : Fin (2^b) => key owner (row C N i.val)) (start fit c) (stop fit c)
  let inCell := (List.finRange N).filter fun j => decide (owner j = c)
  have inj : Function.Injective (dataRow fit) := fun a z hz => Fin.ext (by
    have h := congrArg Fin.val hz; simp only [dataRow,Nat.add_right_inj] at h; exact h)
  have sortedFin (n : ℕ) : (List.finRange n).Pairwise (· ≤ ·) :=
    List.ofFn_id n ▸ (monotone_id : Monotone (id : Fin n → Fin n)).sortedLE_ofFn.pairwise
  have hpair : (inCell.map (dataRow fit)).Pairwise (· ≤ ·) := by
    apply List.Pairwise.map
    · intro i j hij
      exact Nat.add_le_add_left hij _
    · exact (sortedFin N).filter _
  have mem (i : Fin (2^b)) : i ∈ src ↔ i ∈ inCell.map (dataRow fit) := by
    simp only [src,inside,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,row_start,key,
      inCell,List.mem_map]
    constructor
    · rintro ⟨hkey,hl,hr⟩
      change c.val < i.val at hl
      change i.val < C+N+c.val at hr
      by_cases a : i.val < C
      · simp [row,a] at hkey; omega
      · by_cases z : i.val-C < N
        · let j : Fin N := ⟨i.val-C,z⟩
          have eqn : owner j = c := Fin.ext (by simpa [row,a,z,j] using hkey)
          exact ⟨j,eqn,Fin.ext (by change C+(i.val-C) = i.val; omega)⟩
        · have stopBound : i.val-(C+N) < C := by have := c.isLt; omega
          simp [row,a,z,stopBound] at hkey
          omega
    · rintro ⟨j,hj,rfl⟩
      simp only [row_data,Fin.val_inj]
      exact ⟨hj,by change c.val < C+j.val; have := c.isLt; omega,
        by change C+j.val < C+N+c.val; have := j.isLt; omega⟩
  have hp := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (((List.nodup_finRange _).filter _).map inj)).mpr mem
  exact hp.eq_of_pairwise' ((sortedFin _).filter _) hpair

/-- Payloads inside the physical cell markers have exactly the filtered order of
the original sparse words. No reserved word of an unrelated cell is included. -/
theorem inside_words (owner : Fin N → Fin C) (data : Fin N → ℕ) (c : Fin C) :
    (inside (fun i => key owner (row C N i.val)) (start fit c) (stop fit c)).map
      (fun i => word data (row C N i.val)) =
    ((List.finRange N).filter fun j => decide (owner j = c)).map data := by
  rw [inside_rows, List.map_map]
  simp only [Function.comp_def,row_data,word]

/-- The real returned rank of a payload word is the start marker's rank plus one
and the word's ordinal among the cell's source rows. -/
theorem rank_payload (owner : Fin N → Fin C) (c : Fin C) (π : Equiv.Perm (Fin (2^b)))
    (ordered : Monotone fun i => 2*key owner (row C N (π i).val)*2^b+(π i).val)
    (j : Fin ((List.finRange N).filter (fun t => decide (owner t = c))).length) :
    (π.symm (dataRow fit (((List.finRange N).filter fun t => decide (owner t = c))[j.val]))).val =
      (π.symm (start fit c)).val+1+j.val := by
  let lo := start fit c
  let hi := stop fit c
  let keys := fun i : Fin (2^b) => key owner (row C N i.val)
  have equal : keys lo = keys hi := by simp [keys,lo,hi,key]
  have hs := (inside_sorted keys π ordered lo hi equal).trans (inside_rows fit owner c)
  have hcount := congrArg List.length hs
  simp only [List.length_ofFn,List.length_map] at hcount
  let pos : Fin ((π.symm hi).val-(π.symm lo).val-1) := ⟨j.val,hcount.symm ▸ j.isLt⟩
  have h := congrArg (fun xs : List (Fin (2^b)) => xs[j.val]?) hs
  simp only [List.getElem?_ofFn,List.getElem?_map,List.getElem?_eq_getElem j.isLt, Option.map_some] at h
  rw [dite_eq_left pos.isLt] at h
  have he := Option.some.inj h
  have hp := congrArg (fun v => (π.symm v).val) he.symm
  simpa [innerIndex,lo] using hp

/-- The returned position of a specified source word is the cell base plus the
number of preceding source words with the same cell key. -/
theorem rank_prefix (owner : Fin N → Fin C) (c : Fin C) (π : Equiv.Perm (Fin (2^b)))
    (ordered : Monotone fun i => 2*key owner (row C N (π i).val)*2^b+(π i).val)
    (i : Fin N) (belongs : owner i = c) :
    (π.symm (dataRow fit i)).val = (π.symm (start fit c)).val+1+
      (((List.finRange N).take i.val).filter fun t => decide (owner t = c)).length := by
  let xs := List.finRange N
  let f := fun t => decide (owner t = c)
  have h : xs.take i.val ++ i :: xs.drop (i.val+1) = xs := by
    have fit' : i.val < xs.length := by simp [xs]
    have eqn : xs[i.val] = i := by simp [xs]
    have split := List.drop_eq_getElem_cons fit'
    rw [eqn] at split
    rw [← split, List.take_append_drop]
  have split : (xs.take i.val).filter f ++ i :: (xs.drop (i.val+1)).filter f = xs.filter f := by
    simpa only [List.filter_append,List.filter_cons,show f i = true by simp [f,belongs],ite_true] using
      congrArg (List.filter f) h
  let n := ((xs.take i.val).filter f).length
  have bound : n < (xs.filter f).length := by rw [←split]; simp [n]
  have value : (xs.filter f)[n] = i := by
    have atN := congrArg (fun ls : List (Fin N) => ls[n]?) split
    rw [List.getElem?_eq_getElem bound] at atN
    simpa [n,List.getElem?_append_right] using atN.symm
  have pos := rank_payload fit owner c π ordered ⟨n,bound⟩
  change (π.symm (dataRow fit (xs.filter f)[n])).val = (π.symm (start fit c)).val+1+n at pos
  rwa [value] at pos

/-- The end marker follows the start marker even when a cell has no payload.
Consequently the exclusive end address is exactly the returned stop address. -/
theorem start_lt_stop (owner : Fin N → Fin C) (c : Fin C) (π : Equiv.Perm (Fin (2^b)))
    (ordered : Monotone fun i => 2*key owner (row C N (π i).val)*2^b+(π i).val) :
    π.symm (start fit c) < π.symm (stop fit c) := by
  apply (key_stable (fun i => key owner (row C N i.val)) π ordered (by simp [key])).mpr
  simp only [Equiv.apply_symm_apply]
  change c.val < C+N+c.val
  have := c.isLt
  omega

end CellPacketGeometry.Markers

end BorderVNP
end Computability
end OAI

end
