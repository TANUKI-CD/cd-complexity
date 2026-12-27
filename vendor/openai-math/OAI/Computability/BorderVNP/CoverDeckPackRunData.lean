-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellPacketGeometryMarkers
import OAI.Computability.BorderVNP.ShortenEpochProfileRecords
import OAI.Computability.BorderVNP.ShortenPublicEndpointIndex
import OAI.Computability.BorderVNP.PackedCutCircuit
import OAI.Computability.BorderVNP.ShortenEpochLocality
import OAI.Computability.BorderVNP.ShortenStaticOldRows
import OAI.Computability.BorderVNP.PackedDeckMean

-- OAI/Computability/BorderVNP/PackedStableCableOffset.lean
section

/-! # The stable scatter circuit returns the allocator's actual cable offset -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening.SeedIntervals PackedHistogram ParseBatchSort
open scoped Classical

variable {D b k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin (2^b)) {A : Type} (bin : N.Edge → Option A)

/-- Reordering a sparse descriptor array by its input-dependent bin and stable public row ID,
scanning it, and returning the offsets to public order computes the physical dense allocator.
Holes are free to carry any address bits and have zero width. -/
theorem stableOffset_eq_dense (x : Stable.Input b k w → Bool)
    (fits : ∀ a, bucket (Stable.key x) (Stable.weight x) a < 2^w)
    (width : ∀ e, Stable.weight x (rows e) = N.width e)
    (hole : ∀ u, u ∉ Set.range rows → Stable.weight x u = 0)
    (hkey : ∀ e f, Stable.key x (rows e) = Stable.key x (rows f) ↔ bin e = bin f)
    (e : N.Edge) (a : A) (hi : bin e = some a) :
    value (fun j => (Stable.frame b k w).eval x (rows e,j)) =
      cableOffset (denseLayout N rows) (bin ∘ (denseSlot N rows).symm) a (denseSlot N rows e) := by
  rw [Stable.frame_value x fits, denseOffset]
  symm
  apply Fintype.sum_of_injective rows rows.injective
  · intro u hu
    simp [hole u hu]
  · intro f
    simp only [width, hkey, hi]

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedStableActiveOffsets.lean
section

/-! # Restored offsets for active and inactive sparse public slots

Inactive slots have zero weight in the scan regardless of the contents of their
address and width registers. A separate retained input wire can still read a
frozen cable's physical width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Crossing PackedHistogram Packing.Names ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical
open private weight weight_value from OAI.Computability.BorderVNP.ShortenPublicEndpointIndex

variable {m k w : ℕ} {σ : Type*} [Fintype σ] (p : Pins (Fin m) σ k w)

/-- The real row's unchanged ordinal inside the padded power-of-two batch. -/
def paddedSlot (m : ℕ) : Fin m ↪ Fin (2^Nat.clog 2 m) := Fin.castLEEmb (Nat.le_pow_clog (by decide) _)

private def rawExpr (a : Stable.Input (Nat.clog 2 m) k w) : Expr σ :=
  if h : a.1.val < m then
    a.2.elim (fun j => .input (p.key ⟨a.1.val,h⟩ j)) (fun j => weight p ⟨a.1.val,h⟩ j)
  else .const false

private noncomputable def rawFrame : Frame σ (Stable.Input (Nat.clog 2 m) k w) :=
  (Frame.initial id).step (rawExpr p)

/-- The exact same-bin offsets, returned at each real source row in its original order. -/
noncomputable def offsets : Frame σ (Fin m × Fin w) :=
  ((Stable.frame (Nat.clog 2 m) k w).subst (rawFrame p)).select (fun uj => (paddedSlot m uj.1,uj.2))

/-- Gate cost for the active mask, two padded sorts, and the exclusive arithmetic scan. -/
theorem offsets_size : let b := Nat.clog 2 m
    (offsets p).size ≤ 1 + 2^b * ((k+w)*3 + ((w+b)+1+k) +
      b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)) := by
  intro b
  have he (q : Stable.Input (Nat.clog 2 m) k w) : (rawExpr p q).size ≤ 3 := by
    rcases q with ⟨u,j|j⟩ <;> simp only [rawExpr] <;> split <;> simp [weight, StatementCircuit.Expr.size]
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (rawExpr p) 3 he
  simp only [Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Frame.initial_size,zero_add] at h
  change (rawFrame p).size ≤ 2^b*(k+w)*3 at h
  rw [offsets, Frame.select_size, Frame.subst_size]
  exact (Nat.add_le_add h (Stable.frame_size b k w)).trans (by ring_nf; rfl)

private theorem raw_eval (x : σ → Bool) (q : Stable.Input (Nat.clog 2 m) k w) :
    (rawFrame p).eval x q = (rawExpr p q).eval x := by
  have he : (Frame.initial (id : σ → σ)).eval x = x := funext (Frame.initial_eval id x)
  simp only [rawFrame, Frame.step_eval, he]

private theorem raw_key (x : σ → Bool) (i : Fin m) :
    Stable.key ((rawFrame p).eval x) (paddedSlot m i) = value (x ∘ p.key i) := by
  simp [Stable.key, raw_eval, rawExpr, paddedSlot, i.isLt, StatementCircuit.Expr.eval, Function.comp_def]

private theorem raw_weight (x : σ → Bool) (i : Fin m) :
    Stable.weight ((rawFrame p).eval x) (paddedSlot m i) =
      if x (p.active i) then value (x ∘ p.width i) else 0 := by
  simpa [Stable.weight, raw_eval, rawExpr, paddedSlot, i.isLt, wordValue] using weight_value p x i

private theorem padding_zero (x : σ → Bool) (u : Fin (2^Nat.clog 2 m)) (hu : ¬ u.val < m) :
    Stable.weight ((rawFrame p).eval x) u = 0 := by
  have zero : ∀ n, value (fun _ : Fin n => false) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simpa [value] using ih
  simp [Stable.weight, raw_eval, rawExpr, hu, StatementCircuit.Expr.eval, zero]

variable {A : Type} {D : ℕ} {P : Type*} {bits : P → ℕ}
variable (N : Network D P bits) (bin : N.Edge → Option A) (slot : N.Edge ↪ Fin m) (code : A ↪ Fin (2^k))

/-- The populated sparse input describes the same bin totals before and after power-of-two padding.
The predicate selects either all rows or the rows strictly before one cable. -/
private theorem selected_sum (x : σ → Bool) (h : Represents p N bin slot code x) (t : ℕ)
    (pick : Fin (2^Nat.clog 2 m) → Bool) :
    let y := (rawFrame p).eval x
    (∑ u, if Stable.key y u = t ∧ pick u = true then Stable.weight y u else 0) =
      ∑ e, if (bin e).any (fun a => decide ((code a).val = t)) && pick (paddedSlot m (slot e)) then N.width e else 0 := by
  intro y
  symm
  let r := slot.trans (paddedSlot m)
  apply Fintype.sum_of_injective r r.injective
  · intro u hu
    by_cases hr : u.val < m
    · let v : Fin m := ⟨u.val,hr⟩
      have he : paddedSlot m v = u := Fin.ext rfl
      have hv : v ∉ Set.range slot := fun ⟨e,hh⟩ => hu ⟨e, (congrArg (paddedSlot m) hh).trans he⟩
      rw [← he, raw_weight p x v, h.absent v hv]
      simp
    · rw [padding_zero p x u hr]
      simp
  · intro e
    change _ = if Stable.key y (paddedSlot m (slot e)) = t ∧ pick (paddedSlot m (slot e)) = true
      then Stable.weight y (paddedSlot m (slot e)) else 0
    rw [raw_key, raw_weight, h.active]
    cases hb : bin e with
    | none => simp
    | some a => simp [h.address e a hb, h.width e a hb]

/-- The active masked source gives exactly the dense allocator's offset. Unused rows and
frozen uncharged widths may contain arbitrary stale bits. Only legal bin totals must fit. -/
theorem offsets_dense (x : σ → Bool) (h : Represents p N bin slot code x)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (e : N.Edge) (a : A) (he : bin e = some a) :
    value (fun j => (offsets p).eval x (slot e,j)) =
      SeedIntervals.cableOffset (denseLayout N slot) (bin ∘ (denseSlot N slot).symm) a (denseSlot N slot e) := by
  let y := (rawFrame p).eval x
  have hb (t : ℕ) : bucket (Stable.key y) (Stable.weight y) t =
      ∑ e, if (bin e).any (fun a => decide ((code a).val = t)) then N.width e else 0 := by
    simpa only [y,bucket,and_true,Bool.and_true] using selected_sum p N bin slot code x h t (fun _ => true)
  have hf (t : ℕ) : bucket (Stable.key y) (Stable.weight y) t < 2^w := by
    rw [hb]
    by_cases ha : ∃ a, (code a).val = t
    · obtain ⟨v,rfl⟩ := ha
      have hsame (g : N.Edge) : (bin g).any (fun a => decide ((code a).val = (code v).val)) = decide (bin g = some v) := by
        cases hh : bin g <;> simp [Fin.val_inj, code.injective.eq_iff]
      simpa only [SeedIntervals.count_eq_sum, hsame, decide_eq_true_eq] using fits v
    · have hn (g : N.Edge) : (bin g).any (fun a => decide ((code a).val = t)) = false := by
        cases bin g with
        | none => rfl
        | some a => simp [show (code a).val ≠ t from fun hv => ha ⟨a,hv⟩]
      simp [hn]
  simp only [offsets, Frame.select_eval, Frame.subst_eval]
  rw [Stable.frame_value y hf, denseOffset]
  have hkey : Stable.key y (paddedSlot m (slot e)) = (code a).val := (raw_key p x _).trans (h.address e a he)
  rw [hkey]
  have hh := selected_sum p N bin slot code x h (code a).val (fun u => decide (u < paddedSlot m (slot e)))
  simp only [decide_eq_true_eq] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro g _
  cases hg : bin g <;> simp [Fin.val_inj, code.injective.eq_iff, paddedSlot]

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDescriptorInputs.lean
section

/-! # Source words for every cut of an actual pack

The cable table uses sparse stable names. Its physical representative has only the occupied
cables, ordered by their row IDs. Combining the stable offsets, scattered band endpoints
and the frozen-tail rule supplies each of the four inputs of the clipping circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open Crossing Shortening Shortening.SeedIntervals ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (slot : N.Edge ↪ Fin M) {A : Type} (bin : N.Edge → Option A)

/-- The bin labeling transported to the physical dense presentation. -/
noncomputable def denseBin : (Names.denseLayout N slot).Edge → Option A :=
  bin ∘ (Names.denseSlot N slot).symm

/-- The public sparse ID is retained when the real cables are relabeled by dense rank. -/
noncomputable def denseRows : (Names.denseLayout N slot).Edge ↪ Fin M :=
  (Names.denseSlot N slot).symm.toEmbedding.trans slot

/-- No bin width changes when a physical layout is reordered. -/
theorem dense_count (a : A) :
    count (Names.denseLayout N slot) (denseBin N slot bin) a = count N bin a := by
  classical
  rw [count_eq_sum,count_eq_sum,← (Names.denseSlot N slot).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  change (if bin ((Names.denseSlot N slot).symm (Names.denseSlot N slot e)) = some a
      then (Names.denseLayout N slot).width (Names.denseSlot N slot e) else 0) = _
  rw [Equiv.symm_apply_apply]
  split_ifs
  · exact Names.width_slot N _ _ e
  · rfl

/-- Sparse occupied/charged input rows represent the reordered physical layout as well. -/
theorem dense_represents {σ : Type*} {k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
    (code : A ↪ Fin (2^k)) (x : σ → Bool) (h : PublicPopulation.Represents p N bin slot code x) :
    PublicPopulation.Represents p (Names.denseLayout N slot) (denseBin N slot bin)
      (denseRows N slot) code x where
  active e := h.active _
  absent u hu := h.absent u (fun ⟨e,he⟩ => hu ⟨Names.denseSlot N slot e,by
    simpa [denseRows] using he⟩)
  address e a he := h.address _ a he
  width e a he := (h.width _ a he).trans (by
    obtain ⟨f,rfl⟩ := (Names.denseSlot N slot).surjective e
    rw [Equiv.symm_apply_apply]
    exact (Names.width_slot N _ _ f).symm)

/-- Both charged and frozen rows produce one actual cut descriptor in public ID order. -/
noncomputable def liveDescriptor [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ)
    (names : A → ℕ) (e : N.Edge) (b : Band D) : CutDescriptor :=
  let L := Names.denseLayout N slot
  let c := Names.denseSlot N slot e
  match hb : bin e with
  | none => frozenDescriptor L 0 c b
  | some a => descriptor L (denseBin N slot bin) perm m names
      (⟨c,by simpa [c,denseBin] using hb⟩ : {c // denseBin N slot bin c = some a}) b

/-- An uncharged physical cable uses the intact tail descriptor. -/
theorem live_frozen [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ) (names : A → ℕ)
    (e : N.Edge) (h : bin e = none) (b : Band D) :
    liveDescriptor N slot bin perm m names e b =
      frozenDescriptor (Names.denseLayout N slot) 0 (Names.denseSlot N slot e) b := by
  unfold liveDescriptor
  split
  · rfl
  · rename_i a ha
    cases h.symm.trans ha

/-- A charged physical cable receives the descriptor of its actual labeled bin. -/
theorem live_charged [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ) (names : A → ℕ)
    (e : N.Edge) (a : A) (h : bin e = some a) (b : Band D) :
    liveDescriptor N slot bin perm m names e b =
      descriptor (Names.denseLayout N slot) (denseBin N slot bin) perm m names
        (⟨Names.denseSlot N slot e,by simpa only [denseBin,Function.comp_apply,Equiv.symm_apply_apply] using h⟩ :
          {c // denseBin N slot bin c = some a}) b := by
  unfold liveDescriptor
  split
  · rename_i ha
    cases ha.symm.trans h
  · rename_i a' ha
    obtain rfl := Option.some.inj (h.symm.trans ha)
    rfl

/-- The offset of a live cable plus its own width fits in its bin. -/
theorem offset_width_le (a : A) (e : N.Edge) (h : bin e = some a) :
    cableOffset N bin a e + N.width e ≤ count N bin a := by
  classical
  rw [cableOffset_eq_sum,count_eq_sum]
  have hsingle : N.width e = ∑ f : N.Edge, if f = e then N.width f else 0 := by simp
  conv_lhs => rhs; rw [hsingle]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f _
  by_cases he : f = e
  · subst f
    simp [h]
  · by_cases hb : bin f = some a <;> by_cases ht : cableName N f < cableName N e <;> simp [he,hb,ht]

/-- No cut extends past the input bin, including when one of its direction pools is empty. -/
theorem bandEnd_le {D : ℕ} (n : ℕ) (take : Fin D → ℕ) (h : ∀ d, take d ≤ n/D)
    (b : Band D) (r : Bool) : PoolCircuit.bandEnd n (n/D) take b r ≤ n := by
  have hD : D*(n/D) ≤ n := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n D
  have hx (k : ℕ) (hk : k ≤ D) : k*(n/D) ≤ n := (Nat.mul_le_mul_right _ hk).trans hD
  have hs (d : Fin D) : d.val*(n/D)+take d ≤ n :=
    (Nat.add_le_add_left (h d) _).trans ((Nat.succ_mul d.val (n/D)) ▸ hx _ d.isLt)
  rcases b with _ | ⟨d,t⟩
  · cases r
    · exact hD
    · exact le_rfl
  · cases t <;> cases r
    · exact hs d
    · exact hx _ d.isLt
    · exact hx _ d.isLt.le
    · exact hs d

/-- Every live row fits the word width whenever bin totals and individual cable widths fit. -/
theorem live_fits [NeZero D] (perm : Fin D → Equiv.Perm A) (m w : ℕ) (names : A → ℕ)
    (fit : ∀ a, count N bin a < 2^w) (e : N.Edge) (he : N.width e < 2^w) (b : Band D) :
    let d := liveDescriptor N slot bin perm m names e b
    d.start + d.width < 2^w ∧ d.lo < 2^w ∧ d.hi < 2^w := by
  let L := Names.denseLayout N slot
  let c := Names.denseSlot N slot e
  let f := denseBin N slot bin
  have hw : L.width c = N.width e := Names.width_slot N _ _ e
  cases hb : bin e with
  | none =>
    dsimp only
    rw [live_frozen N slot bin perm m names e hb b]
    change 0 + L.width c < 2^w ∧ 0 < 2^w ∧ (if b.isNone then L.width c else 0) < 2^w
    rw [Nat.zero_add,hw]
    exact ⟨he,Nat.two_pow_pos _,by split <;> first | exact he | exact Nat.two_pow_pos _⟩
  | some a =>
    have ha : f c = some a := by simpa only [f,c,denseBin,Function.comp_apply,Equiv.symm_apply_apply] using hb
    have hc : count L f a < 2^w := (dense_count N slot bin a).trans_lt (fit a)
    let cuts := bandCuts (count L f a) (count L f a / D) (take L f perm m a) b
    dsimp only
    rw [live_charged N slot bin perm m names e a hb b]
    change cableOffset L f a c + L.width c < 2^w ∧ cuts.1 < 2^w ∧ cuts.2 < 2^w
    exact ⟨(offset_width_le L f a c ha).trans_lt hc,
      (bandEnd_le _ _ (take_le L f perm m a) b false).trans_lt hc,
      (bandEnd_le _ _ (take_le L f perm m a) b true).trans_lt hc⟩

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedLiveCuts.lean
section

/-! # Boolean interval clipping on the physical sparse cable table

On an occupied charged cable, all inputs come from actual sort-and-scan circuits. On an
uncharged cable the same fragment uses its full-width tail. Virtual holes can contain
arbitrary old words. They impose no predicate on the other rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open Crossing Shortening Shortening.SeedIntervals ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

private abbrev Stage (σ : Type*) (D M w : ℕ) := σ ⊕ ((Fin M × Fin w) ⊕ (Fin M × (Band D × Bool) × Fin w))

private def inputFormula {σ : Type*} {D M k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
    (z : (Fin M × Band D) × Input × Fin w) : Expr (Stage σ D M w) :=
  let u := z.1.1
  let b := z.1.2
  let j := z.2.2
  let width := StatementCircuit.Expr.input (.inl (p.width u j))
  let active := StatementCircuit.Expr.input (.inl (p.active u))
  match z.2.1 with
  | .width => width
  | .start => .and active (.input (.inr (.inl (u,j))))
  | .lo => .and active (.input (.inr (.inr (u,(b,false),j))))
  | .hi => mux active (.input (.inr (.inr (u,(b,true),j))))
      (if b.isNone then width else .const false)

private theorem formula_size {σ : Type*} {D M k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
    (z : (Fin M × Band D) × Input × Fin w) : (inputFormula p z).size ≤ 12 := by
  rcases z with ⟨⟨u,b⟩, f,j⟩
  cases f <;> cases b <;> simp [inputFormula,mux,StatementCircuit.Expr.size]

private theorem zeroValue (w : ℕ) : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [value,ih]

/-- One computed layout of all old band starts, spans and matched ordinals. The same layout
works for every geometric network represented by the raw words and any previous history. -/
theorem live_cut_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ (M k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame σ ((Fin M × Band D) × Result × Fin w),
        f.size ≤ (PublicPopulation.offsets p).size +
          PoolCircuit.scatterCost (Fintype.card A) M D C e k w +
          M*Fintype.card (Band D)*(48*w) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ Fin M) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          (∀ c, value (x ∘ p.width (slot c)) = N.width c) →
          ∀ c b r, value (fun j => f.eval x ((slot c,b),r,j)) =
            r.read (liveDescriptor N slot bin perm m (fun a => (code a).val) c b) := by
  obtain ⟨C,e,sc⟩ := PoolCircuit.scatter_frames D m hm
  refine ⟨C,e,fun M k w A σ _ _ p code perm => ?_⟩
  obtain ⟨bounds,hb,eb⟩ := sc k w p code perm
  let joined := parallelFrame (Frame.initial (id : σ → σ)) (parallelFrame (PublicPopulation.offsets p) bounds)
  let inputs := joined.step (inputFormula (D := D) p)
  obtain ⟨f,hf,ef⟩ := exists_local_cutFrame w inputs
  refine ⟨f,?_,?_⟩
  · have hi := Frame.step_size_le joined (inputFormula (D := D) p) 12 (formula_size p)
    have hcard : Fintype.card Input = 4 := by decide
    simp only [Fintype.card_prod,Fintype.card_fin,hcard,joined,parallelFrame_size,Frame.initial_size,zero_add] at hi
    simp only [Fintype.card_prod,Fintype.card_fin] at hf hb
    change inputs.size ≤ _ at hi
    calc
      _ ≤ inputs.size + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) := hf
      _ ≤ ((PublicPopulation.offsets p).size + PoolCircuit.scatterCost (Fintype.card A) M D C e k w +
            ((M*Fintype.card (Band D))*(4*w))*12) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) :=
        Nat.add_le_add_right (Nat.add_le_add_right (hi.trans (by omega)) _) _
      _ = _ := by ring
  · intro P bits N bin slot x hx fits widths c b r
    let L := Names.denseLayout N slot
    let dense := denseBin N slot bin
    let q := Names.denseSlot N slot c
    let d := liveDescriptor N slot bin perm m (fun a => (code a).val) c b
    have hc : L.width q = N.width c := Names.width_slot N _ _ c
    have hroom := live_fits N slot bin perm m w (fun a => (code a).val) fits c
      ((widths c).symm ▸ value_lt _) b
    apply ef x (slot c,b) d _ hroom.1 hroom.2.1 hroom.2.2 r
    intro field
    cases ha : bin c with
    | none =>
      have inactive : x (p.active (slot c)) = false := (hx.active c).trans (ha ▸ rfl)
      have hfr : d = frozenDescriptor L 0 q b := live_frozen N slot bin perm m _ c ha b
      rw [hfr]
      cases field <;> cases b <;>
        simp [inputs,Frame.step_eval,joined,inputFormula,mux_eval,StatementCircuit.Expr.eval,
          inactive,Input.read,frozenDescriptor,zeroValue]
      all_goals exact (widths c).trans hc.symm
    | some a =>
      have active : x (p.active (slot c)) = true := (hx.active c).trans (ha ▸ rfl)
      have hdense : PublicPopulation.Represents p L dense (denseRows N slot) code x :=
        dense_represents N slot bin p code x hx
      have hd (a : A) : count L dense a < 2^w := (dense_count N slot bin a).trans_lt (fits a)
      have hlabel : dense q = some a := by simpa only [dense,q,denseBin,Function.comp_apply,Equiv.symm_apply_apply] using ha
      have hrow : denseRows N slot q = slot c := by simp [denseRows,q]
      have hget (t : Bool) := eb L dense (denseRows N slot) x hdense hd q a hlabel b t
      rw [hrow] at hget
      have hoff := PublicPopulation.offsets_dense p N bin slot code x hx fits c a ha
      have hfr := live_charged N slot bin perm m (fun a => (code a).val) c a ha b
      change value _ = field.read (liveDescriptor N slot bin perm m _ c b)
      rw [hfr]
      cases field <;>
        simp only [inputs,Frame.step_eval,joined,inputFormula,mux_eval,StatementCircuit.Expr.eval,
          parallelFrame_eval_inl,parallelFrame_eval_inr,Frame.initial_eval,id_eq,active,
          Bool.true_and,ite_true,Input.read,descriptor]
      · exact hoff
      · exact (widths c).trans hc.symm
      · exact hget false
      · exact hget true

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankRecordWords.lean
section

/-! # Boolean public fields for the origin and terminal sparse records

The public branch supplies the number of matched blocks and one count per fixed
term. Each row's base, its padding offset, and its padding length are computed
by a fixed straight-line expression in those words. The private verifier reads
the resulting rectangles by copy and lane indices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Crossing.Profile.Cell Word
open scoped Classical

/-- A selector spoke at the origin, or a selector, original, or feeder at a terminal. -/
abbrev Slice (D A : ℕ) := (Fin D × Bool) ⊕ (Unit ⊕ Unit ⊕ Fin A)

/-- Mutable address columns of a row of the fixed-stride local assignment bank. -/
inductive SliceColumn where | base | padBase | padWidth
  deriving DecidableEq

instance : Fintype SliceColumn :=
  ⟨{.base,.padBase,.padWidth},by intro c; cases c <;> simp⟩

/-- Pass-through count words, followed by the computed addresses of all sparse rows. -/
abbrev Header (D A : ℕ) := Option (Fin A) ⊕ (Slice D A × SliceColumn)

variable {D A : ℕ} (b : ℕ)

private noncomputable def rank : Slice D A → ℕ
  | .inl u => (Fintype.equivFin (Fin D × Bool) u).val
  | .inr u => (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin A) u).val

/-- The fixed number of lanes per copy in this physical slice. -/
def lanes : Slice D A → ℕ
  | .inl _ | .inr (.inl _) => Nat.clog 2 A
  | .inr (.inr _) => b

private def countField : Slice D A → Option (Fin A)
  | .inr (.inr (.inr a)) => some a
  | _ => none

private def strideScale : Slice D A → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * Nat.clog 2 A
  | .inr _ => Nat.clog 2 A + 2*b

private noncomputable def code (r : Slice D A) (c : SliceColumn) : WidthExpr (Option (Fin A)) :=
  let base := PoolCircuit.scaleExpr none (rank r * strideScale b r)
  let stride := PoolCircuit.scaleExpr none (strideScale b r)
  let used := PoolCircuit.scaleExpr (countField r) (lanes b r)
  match c with
  | .base => base
  | .padBase => .binary .add base used
  | .padWidth => .binary .sub stride used

/-- Each accepted header has exactly these linear arithmetic field values. -/
noncomputable def headerWord (x : Option (Fin A) → ℕ) : Header D A → ℕ
  | .inl i => x i
  | .inr (r,c) =>
    let stride := strideScale b r * x none
    let start := rank r * stride
    let used := lanes b r * x (countField r)
    match c with
    | .base => start
    | .padBase => start + used
    | .padWidth => stride - used

private noncomputable def expression : Header D A → WidthExpr (Option (Fin A))
  | .inl i => .field i
  | .inr (r,c) => code b r c

private theorem expr_value (x : Option (Fin A) → ℕ) (i : Header D A) :
    (expression b i).eval x = headerWord b x i := by
  rcases i with _ | ⟨r,c⟩
  · rfl
  · cases c <;> simp only [expression,code,headerWord,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply,Nat.mul_assoc]

/-- A bound on the end of every reserved row and its occupied prefix. -/
def HeaderFits (w : ℕ) (x : Option (Fin A) → ℕ) : Prop :=
  ∀ r : Slice D A, (rank r + 1) * (strideScale b r * x none) < 2^w ∧
    lanes b r * x (countField r) ≤ strideScale b r * x none

private theorem expr_fits {w : ℕ} (x : Option (Fin A) → ℕ) (h : ∀ i, x i < 2^w)
    (hf : HeaderFits (D := D) b w x) (i : Header D A) : (expression b i).Fits w x := by
  rcases i with i | ⟨r,c⟩
  · exact h i
  · obtain ⟨hroom,hused⟩ := hf r
    rw [Nat.add_mul,Nat.one_mul] at hroom
    have hstart : rank r * strideScale b r * x none < 2^w := by rw [Nat.mul_assoc]; omega
    have hs := PoolCircuit.scale_fits w x none _ (h none) hstart
    have ht := PoolCircuit.scale_fits w x none (strideScale b r) (h none) (by omega)
    have hu := PoolCircuit.scale_fits w x (countField r) (lanes b r) (h _) (by omega)
    cases c with
    | base => exact hs
    | padBase =>
      refine ⟨hs,hu,?_⟩
      simp only [Op.apply,PoolCircuit.scale_eval,Nat.mul_assoc]
      omega
    | padWidth =>
      refine ⟨ht,hu,?_⟩
      simp only [Op.apply,PoolCircuit.scale_eval]
      omega

/-- Static size coefficient of the public word compiler for one seed. -/
noncomputable def headerNodes (D A b : ℕ) : ℕ :=
  ∑ i : Header D A, (expression b i).nodes

/-- All origin and terminal record operands are emitted by one shared gate list. -/
theorem exists_headerFrame {S σ : Type*} [Fintype S] [Fintype σ] (D A b w : ℕ)
    (source : Frame σ (S × Option (Fin A) × Fin w)) :
    ∃ f : Frame σ (S × Header D A × Fin w),
      f.size ≤ source.size + 1 + Fintype.card S * (headerNodes D A b * (100*(w+1)^2)) ∧
      ∀ x s, let counts := fun i => value (fun j => source.eval x (s,i,j))
        HeaderFits (D := D) b w counts →
          ∀ i, value (fun j => f.eval x (s,i,j)) = headerWord b counts i := by
  classical
  let leaf (p : S × Header D A) := ((expression b p.2).frame w).subst
    (Frame.initial (fun i : Option (Fin A) × Fin w => (p.1,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames leaf
  let pins (i : S × Header D A × Fin w) : Σ _ : S × Header D A, Fin w := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (p : S × Header D A) : (leaf p).size ≤ (expression b p.2).nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (expression b p.2).frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    have htotal : (∑ p : S × Header D A, (expression b p.2).nodes * (100*(w+1)^2)) =
        Fintype.card S * (headerNodes D A b * (100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Nat.cast_id,headerNodes,← Finset.sum_mul,Nat.mul_assoc]
    rw [htotal] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x s counts hfit i
    let z := fun p : Option (Fin A) × Fin w => source.eval x (s,p)
    have hv : (fun j => ((joint.select pins).subst source).eval x (s,i,j)) = ((expression b i).frame w).eval z := by
      funext j
      simp [Frame.subst_eval,pins,he,leaf,z]
      congr 1
      funext k
      simp
    rw [hv]
    exact ((expression b i).frame_value w z (expr_fits b counts (fun _ => value_lt _) hfit i)).trans
      (expr_value b counts i)

/-- Numerical values of the three columns of a physical assignment-bank slice. -/
noncomputable def sliceRead {R : Type*} [Fintype R] (L : BankLayout R) (r : R) : SliceColumn → ℕ
  | .base => address L r 0
  | .padBase => address L r (active L r)
  | .padWidth => L.stride - active L r

/-- At the origin the computed columns use exactly the shared selector-bank stride. -/
theorem origin_word (j : ℕ) (p : Fin A → ℕ) (r : Fin D × Bool) (c : SliceColumn) :
    headerWord b (fun i => i.elim j p) (.inr (.inl r,c)) =
      sliceRead (originLayout (Fin D × Bool) j A) r c := by
  cases c <;> simp only [headerWord,rank,strideScale,lanes,countField,Option.elim,sliceRead,
    address,active,originStride,add_zero] <;> (try simp only [originLayout]) <;> ac_rfl

/-- For an attained histogram the terminal uses the selector and the two copies of the
matched lanes (one gathered and one distributed over the feeders). -/
theorem terminal_word (j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j)
    (r : Unit ⊕ Unit ⊕ Fin A) (c : SliceColumn) :
    headerWord (D := D) b (fun i => i.elim j p) (.inr (.inr r,c)) =
      sliceRead (terminalLayout j b p) r c := by
  rcases r with _ | _ | _ <;> cases c <;>
    simp only [headerWord,rank,strideScale,lanes,countField,Option.elim,sliceRead,address,
      active,terminalStride j b p hp,add_zero] <;> (try simp only [terminalLayout,Sum.elim_inl,Sum.elim_inr]) <;> ac_rfl

/-- The arithmetic fit conditions follow from the sizes of the two allocated physical
banks and attainability of the count vector. -/
theorem headerFits_of_capacity (w j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j)
    (ho : Fintype.card (Fin D × Bool) * (originLayout (Fin D × Bool) j A).stride < 2^w)
    (ht : Fintype.card (Unit ⊕ Unit ⊕ Fin A) * (terminalLayout j b p).stride < 2^w) :
    HeaderFits (D := D) b w (fun i => i.elim j p) := by
  intro r
  rcases r with u | v
  · let L := originLayout (Fin D × Bool) j A
    have hstride : strideScale b (.inl u : Slice D A) * j = L.stride := by
      rw [show L.stride = _ from originStride (P := Fin D × Bool) j A]
      dsimp [strideScale]
      ac_rfl
    change (rank (.inl u : Slice D A) + 1) * (strideScale b (.inl u : Slice D A) * j) < 2^w ∧
      Nat.clog 2 A * j ≤ strideScale b (.inl u : Slice D A) * j
    rw [hstride]
    refine ⟨(Nat.mul_le_mul_right _ (Fintype.equivFin (Fin D × Bool) u).isLt).trans_lt ho, ?_⟩
    rw [Nat.mul_comm]
    exact Finset.single_le_sum (f := fun r => L.copies r * L.lanes r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · let L := terminalLayout j b p
    have hstride : strideScale b (.inr v : Slice D A) * j = L.stride := by
      rw [show L.stride = _ from terminalStride j b p hp]
      exact Nat.mul_comm _ _
    change (rank (.inr v : Slice D A) + 1) * (strideScale b (.inr v : Slice D A) * j) < 2^w ∧
      lanes b (.inr v : Slice D A) * (countField (.inr v : Slice D A)).elim j p ≤ strideScale b (.inr v : Slice D A) * j
    rw [hstride]
    refine ⟨(Nat.mul_le_mul_right _ (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin A) v).isLt).trans_lt ht, ?_⟩
    have h := Finset.single_le_sum (f := fun r => L.copies r * L.lanes r)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    rcases v with _ | _ | _ <;> rw [Nat.mul_comm] <;> exact h

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankRecords.lean
section

/-! # Origin and terminal descriptors assembled from the public words

The generated ports use the computed row addresses. Each row has one suffix
zero check. On the unique padded bank the whole generated list checks exactly
the local predicate of the physical network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open Crossing.Profile Crossing.Profile.Cell CellSparse
open scoped Classical

variable {D A : ℕ} (b : ℕ)

/-- Reconstruct the strided port from its publicly computed base and fixed lane count. -/
def readPort (words : Header D A → ℕ) (r : Slice D A) : Port :=
  ⟨words (.inr (r,.base)),lanes b r,1⟩

/-- The zero-padding command uses the two generated padding columns. -/
def readPadding (words : Header D A → ℕ) (r : Slice D A) : Record :=
  .zero 1 (words (.inr (r,.padWidth))) ⟨words (.inr (r,.padBase)),0,1⟩

/-- Enumerate the fixed rows of one sparse header in public template order. -/
noncomputable def allRows {R : Type*} [Fintype R] (f : R → Record) : List Record :=
  List.ofFn fun i : Fin (Fintype.card R) => f ((Fintype.equivFin R).symm i)

private theorem allRows_valid {R : Type*} [Fintype R] (f : R → Record) (P : Record → Prop) :
    (∀ t ∈ allRows f, P t) ↔ ∀ r, P (f r) := by
  simp only [allRows,List.forall_mem_ofFn_iff]
  constructor
  · intro h r
    simpa using h (Fintype.equivFin R r)
  · exact fun h i => h _

/-- The origin reads one route-free profile header and compares each selector spoke
with its reference spoke. One further row per spoke checks the bank padding. -/
noncomputable def originList (words : Header D A → ℕ) (first : Fin D × Bool) : List Record :=
  originRecords (words (.inl none)) (fun t => words (.inl (some t))) first
    (fun u => readPort b words (.inl u)) ++ allRows (fun u => readPadding words (.inl u))

/-- Each terminal needs one histogram routing record and one zero record per row. -/
noncomputable def terminalList (words : Header D A → ℕ) : List Record :=
  terminalRecord (words (.inl none)) b (fun t => words (.inl (some t))) (readPort b words (.inr (.inl ())))
    (readPort b words (.inr (.inr (.inl ())))) (fun t => readPort b words (.inr (.inr (.inr t)))) ::
      allRows (fun u => readPadding words (.inr u))

/-- The record count at an origin is independent of its matched multiplicity. -/
theorem originList_length (words : Header D A → ℕ) (first : Fin D × Bool) :
    (originList b words first).length = 1+2*Fintype.card (Fin D × Bool) := by
  simp only [originList,originRecords,allRows,List.length_append,List.length_cons,List.length_ofFn]
  omega

/-- Terminal record multiplicity depends only on the alphabet of the paid identity. -/
theorem terminalList_length (words : Header D A → ℕ) : (terminalList b words).length = A+3 := by
  simp [terminalList,allRows]; omega

variable (j : ℕ) (p : Fin A → ℕ)

/-- The compiled public words supply the exact origin ports used by the assignment layout. -/
theorem origin_port (r : Fin D × Bool) :
    readPort b (headerWord b (fun i => i.elim j p)) (.inl r) =
      (originLayout (Fin D × Bool) j A).port r := by
  unfold readPort
  rw [origin_word]
  simp [sliceRead,address,BankLayout.port,lanes,originLayout]

/-- The generated zero record constrains precisely the unused origin suffix. -/
theorem origin_padding (r : Fin D × Bool) :
    readPadding (headerWord b (fun i => i.elim j p)) (.inl r) =
      padding (originLayout (Fin D × Bool) j A) r := by
  unfold readPadding
  rw [origin_word,origin_word]
  rfl

/-- The compiled public words give the exact selector, original, and feeder ports. -/
theorem terminal_port (hp : ∑ a, p a = j) (r : Unit ⊕ Unit ⊕ Fin A) :
    readPort b (headerWord (D := D) b (fun i => i.elim j p)) (.inr r) = (terminalLayout j b p).port r := by
  unfold readPort
  rw [terminal_word b j p hp]
  rcases r with _ | _ | _ <;> simp [sliceRead,address,BankLayout.port,lanes,terminalLayout]

/-- At each terminal the two emitted words constrain precisely the unused suffix. -/
theorem terminal_padding (hp : ∑ a, p a = j) (r : Unit ⊕ Unit ⊕ Fin A) :
    readPadding (headerWord (D := D) b (fun i => i.elim j p)) (.inr r) = padding (terminalLayout j b p) r := by
  unfold readPadding
  rw [terminal_word b j p hp,terminal_word b j p hp]
  rfl

/-- The generated origin records on the padded physical bits test exactly the source
profile's common selector and attained histogram. -/
theorem originList_exact (first : Fin D × Bool) (boxes : List (List Factor))
    (s : (Fin D × Bool) → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    let L := originLayout (Fin D × Bool) j A
    let bank := paddedBank L (fun u i k => finTwoEquiv (s u i k))
    (∀ r ∈ originList b (headerWord b (fun i => i.elim j p)) first, r.Valid boxes bank) ↔ originTest first p s := by
  intro L bank
  rw [originList,List.forall_mem_append,allRows_valid]
  have hpad (u : Fin D × Bool) : (readPadding (headerWord b (fun i => i.elim j p)) (.inl u)).Valid boxes bank := by
    rw [origin_padding]; exact padded_valid _ _ _ _
  rw [and_iff_left hpad]
  have hports : (fun u => readPort b (headerWord b (fun i => i.elim j p)) (.inl u)) = L.port :=
    funext (origin_port b j p)
  rw [hports]
  change (∀ r ∈ originRecords j p first L.port, r.Valid boxes bank) ↔ _
  rw [origin_records_iff]
  have he : (fun u => selector (A := A) (j := j) bank (L.port u)) = s := by
    funext u i k
    exact (congrArg finTwoEquiv.symm (padded_read L _ u i k)).trans (finTwoEquiv.symm_apply_apply _)
  rw [he]

/-- The generated terminal records check precisely the private order-preserving feeder
routing of the physical profile table. Every padded bit is fixed by the zero rows. -/
theorem terminalList_exact (hp : ∑ a, p a = j) (boxes : List (List Factor))
    (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (f : ∀ a, Fin (p a) → Fin b → Bool)
    (x : Fin (j*b) → Bool) :
    let L := terminalLayout j b p
    let bank := paddedBank L (terminalData p s f x)
    (∀ r ∈ terminalList b (headerWord (D := D) b (fun i => i.elim j p)), r.Valid boxes bank) ↔ terminalTest p s f x := by
  intro L bank
  rw [terminalList,List.forall_mem_cons,allRows_valid]
  have hpad (r : Unit ⊕ Unit ⊕ Fin A) :
      (readPadding (headerWord (D := D) b (fun i => i.elim j p)) (.inr r)).Valid boxes bank := by
    rw [terminal_padding b j p hp]; exact padded_valid _ _ _ _
  rw [and_iff_left hpad]
  simp only [terminal_port b j p hp]
  change profileValid bank j (L.port (.inl ())) (Nat.clog 2 A) (List.ofFn p)
    (routes A b (L.port (.inr (.inl ()))) (fun a => L.port (.inr (.inr a)))) ↔ _
  rw [terminal_record_iff]
  have hs : selector (A := A) (j := j) bank (L.port (.inl ())) = s := by
    funext i k
    exact (congrArg finTwoEquiv.symm (padded_read L _ (.inl ()) i k)).trans (finTwoEquiv.symm_apply_apply _)
  have hf : feeders (b := b) p bank (fun a => L.port (.inr (.inr a))) = f := by
    funext a i k
    exact padded_read L _ (.inr (.inr a)) i k
  have hx : external (j := j) (b := b) bank (L.port (.inr (.inl ()))) = x := by
    apply blocks.injective
    funext i k
    rw [external,Equiv.apply_symm_apply]
    exact padded_read L _ (.inr (.inl ())) i k
  rw [hs,hf,hx]

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckShiftBank.lean
section

/-!
# Updating the bin counts after choosing a product-deck translation

The address multipliers compute the left-translated tile keys once. Every
relative bin then reads its candidate counts at these keys and adds them to
its previous counts at the original tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedHistogram ParseBatchSort PackedDeckScore VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

private abbrev Tiles (q l : ℕ) := Fin q → Deck l
private abbrev Raw (B : Type*) (q l w : ℕ) := CountBits B q l w ⊕ Fin (keyWidth q l)
private abbrev Mid (B : Type*) (q l w : ℕ) := CountBits B q l w ⊕ (Tiles q l × Fin (keyWidth q l))

private def candidate {B : Type*} {q l w : ℕ} (b : B) (g : Tiles q l) (j : Fin w) :
    Expr (Mid B q l w) := .input (.inl (true,b,g,j))

private def request {B : Type*} {q l w : ℕ} (g : Tiles q l) (j : Fin (keyWidth q l)) :
    Expr (Mid B q l w) := .input (.inr (g,j))

private noncomputable def reader {B : Type*} [Fintype B] (q l w : ℕ) (b : B) :
    Frame (Mid B q l w) (Tiles q l × Fin w) :=
  PackedLookup.lookup (layout (Tiles q l) (Tiles q l)) (productKey q l) (candidate b) request

private theorem reader_size {B : Type*} [Fintype B] (q l w : ℕ) (b : B) :
    (reader q l w b).size ≤ queryCost (batchBits (Tiles q l) (Tiles q l)) (keyWidth q l) w := by
  apply (queries_size _ _ _ _ 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)).trans
  simp [queryCost,batchBits]

private theorem add_mod {σ : Type*} {w : ℕ} (x : σ → Bool) (a b : Fin w → Expr σ) :
    wordValue x (addWord a b) = (wordValue x a + wordValue x b) % 2^w := by
  have h := sumWord_value_carry x false a b
  simp only [Bool.toNat_false,Nat.add_zero] at h
  rw [← h,Nat.mul_comm _ (2^w),Nat.mul_add_mod]
  exact (Nat.mod_eq_of_lt (value_lt _)).symm

private noncomputable def rawCost (B : Type*) [Fintype B] (q l w C e : ℕ) :=
  let V := Fintype.card (Tiles q l)
  (1+(V*q)*(3*width l+C*(l+1)^e)) +
    (1+Fintype.card B * queryCost (batchBits (Tiles q l) (Tiles q l)) (keyWidth q l) w) +
    (Fintype.card B*(V*w))*(16*w+22)

private theorem raw_frames :
    ∃ C e : ℕ, ∀ (B : Type*) [Fintype B] (q l w : ℕ),
      ∃ f : Frame (Raw B q l w) (B × Tiles q l × Fin w),
        f.size ≤ rawCost B q l w C e ∧
        ∀ (z : CountBits B q l w → Bool) (h : Tiles q l) (b : B) (g : Tiles q l),
          value (fun j => f.eval (Sum.elim z (keyWord q l h)) (b,g,j)) =
            (physicalCount z false b g + physicalCount z true b (h*g)) % 2^w := by
  obtain ⟨C,e,translate⟩ := translationKeys_frames
  refine ⟨C,e,?_⟩
  intro B inst q l w
  obtain ⟨keys,hkeys,evalKeys⟩ := translate q l 1
  let lift : Frame (Raw B q l w) (Fin 1 × Fin (keyWidth q l)) := Frame.initial (fun p => .inr p.2)
  let shifted := (keys.subst lift).select (fun p : Tiles q l × Fin (keyWidth q l) => (0,p))
  let start : Frame (Raw B q l w) (Mid B q l w) := Crossing.parallelFrame (Frame.initial Sum.inl) shifted
  obtain ⟨reads,hs,he⟩ := Crossing.exists_parallelFrames
    (out := fun _ : B => Tiles q l × Fin w) (reader q l w)
  let bank := reads.withInput.subst start
  let old (b : B) (g : Tiles q l) (j : Fin w) : Expr (Mid B q l w ⊕ (Σ _ : B, Tiles q l × Fin w)) :=
    .input (.inl (.inl (false,b,g,j)))
  let moved (b : B) (g : Tiles q l) (j : Fin w) : Expr (Mid B q l w ⊕ (Σ _ : B, Tiles q l × Fin w)) :=
    .input (.inr ⟨b,(g,j)⟩)
  let sums (p : B × Tiles q l × Fin w) := addWord (old p.1 p.2.1) (moved p.1 p.2.1) p.2.2
  refine ⟨bank.step sums,?_,?_⟩
  · have hstart : start.size ≤ 1+(Fintype.card (Tiles q l)*q)*(3*width l+C*(l+1)^e) := by
      simpa [start,shifted,lift] using hkeys
    have hr := Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun b _ => reader_size q l w b)
    have hreads : reads.size ≤ 1+Fintype.card B * queryCost (batchBits (Tiles q l) (Tiles q l)) (keyWidth q l) w := by
      simpa using hs.trans (Nat.add_le_add_left hr 1)
    have hb := Nat.add_le_add hstart hreads
    rw [show start.size+reads.size = bank.size by simp [bank]] at hb
    have hadd := Frame.step_size_le bank sums (16*w+22) (fun p =>
      sumWord_size_le false (old p.1 p.2.1) (moved p.1 p.2.1) 1 (fun _ => le_rfl) (fun _ => le_rfl) p.2.2)
    simpa [rawCost,Fintype.card_prod] using hadd.trans (Nat.add_le_add_right hb _)
  · intro z h b g
    let x : Raw B q l w → Bool := Sum.elim z (keyWord q l h)
    let y : Mid B q l w → Bool := Sum.elim z (fun p => keyWord q l (h*p.1) p.2)
    have hl : lift.eval x = fun p => keyWord q l h p.2 := by
      funext i; exact Frame.initial_eval _ _ _
    have hstart : start.eval x = y := by
      funext p
      rcases p with a | ⟨v,j⟩
      · simp [start,x,y]
      · simpa only [start,Crossing.parallelFrame_eval_inr,shifted,Frame.select_eval,Frame.subst_eval,hl,y,
          Sum.elim_inr] using evalKeys (fun _ => h) 0 v j
    have hread (v : Tiles q l) (j : Fin w) : (reader q l w b).eval y (v,j) = z (true,b,h*v,j) :=
      PackedLookup.lookup_bits (layout (Tiles q l) (Tiles q l)) (productKey q l) (candidate b)
        request y v (h*v) rfl j
    have ha : wordValue (bank.eval x) (old b g) = physicalCount z false b g := by
      apply congrArg value
      funext j
      simp [bank,old,hstart,y,StatementCircuit.Expr.eval]
    have hb : wordValue (bank.eval x) (moved b g) = physicalCount z true b (h*g) := by
      apply congrArg value
      funext j
      simp only [bank,moved,StatementCircuit.Expr.eval,Frame.subst_eval,hstart,Frame.withInput_eval_inr,
        he,hread]
    change value (fun j => (bank.step sums).eval x (b,g,j)) = _
    simp only [Frame.step_eval]
    exact (add_mod (bank.eval x) (old b g) (moved b g)).trans (by rw [ha,hb])

private theorem rawCost_uniform (B : Type*) [Fintype B] (q C e : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ, rawCost B q l w C e ≤ Fintype.card (Tiles q l)*D*(l+w+1)^p := by
  let A := 180*q+2
  let b := Fintype.card B
  let p := e+3
  let D := 2 + q*(90+C) + b*600*A^3 + b*38
  refine ⟨D,p,?_⟩
  intro l w
  let V := Fintype.card (Tiles q l)
  let S := l+w+1
  let k := keyWidth q l
  let T := batchBits (Tiles q l) (Tiles q l)
  let P := S^p
  have hv : 1 ≤ V := Fintype.card_pos
  have hS : 1 ≤ S := Nat.succ_pos _
  have hP (i : ℕ) (hi : i ≤ p) : S^i ≤ P := Nat.pow_le_pow_right hS hi
  have hSP : S ≤ P := by simpa only [pow_one] using hP 1 (by dsimp [p]; omega)
  have hVP : 1 ≤ V*P := Nat.mul_pos hv (hS.trans hSP)
  have hk : k ≤ (90*q)*S := by
    change q*(30*(l+1)*3) ≤ _
    calc
      _ = (90*q)*(l+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp [S]; omega)
  have hV : V ≤ 2^k := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (productKey q l).injective
  have hT : T ≤ k+1 := by
    apply Nat.clog_le_of_le_pow
    change V+V ≤ _
    rw [pow_succ]; omega
  have hpad : 2^T ≤ 4*V := by
    have h := (layout_size (Tiles q l) (Tiles q l) (Nat.add_pos_left hv _)).le
    change 2^T ≤ 2*(V+V) at h
    omega
  have hW : w+1 ≤ S := by dsimp [S]; omega
  have hwidth : T+k+w+1 ≤ A*S := by
    have he : A*S = 2*((90*q)*S)+2*S := by unfold A; ring
    omega
  have hq : queryCost T k w ≤ (4*V)*(150*(A^3*P)) := by
    apply (queryCost_le ..).trans
    gcongr
    exact (Nat.pow_le_pow_left hwidth 3).trans ((mul_pow ..).trans_le
      (Nat.mul_le_mul_left _ (hP 3 (by dsimp [p]; omega))))
  have hw : width l ≤ 30*P := Nat.mul_le_mul_left _ ((show l+1 ≤ S by dsimp [S]; omega).trans hSP)
  have hc : (l+1)^e ≤ P := (Nat.pow_le_pow_left (show l+1 ≤ S by dsimp [S]; omega) e).trans
    (hP e (by dsimp [p]; omega))
  have ha : w*(16*w+22) ≤ 38*P := by
    calc
      _ ≤ S*(16*S+22*S) := by gcongr <;> omega
      _ = 38*S^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hP 2 (by dsimp [p]; omega))
  unfold rawCost
  change 1+(V*q)*(3*width l+C*(l+1)^e)+(1+b*queryCost T k w)+(b*(V*w))*(16*w+22) ≤ _
  calc
    _ = 1+(V*q)*(3*width l+C*(l+1)^e)+(1+b*queryCost T k w)+(b*V)*(w*(16*w+22)) := by ring
    _ ≤ V*P+(V*q)*(3*(30*P)+C*P)+(V*P+b*((4*V)*(150*(A^3*P))))+(b*V)*(38*P) := by gcongr
    _ = V*D*P := by unfold D; ring

/-- Apply the selected left translation to all candidate bins and add the
previous bin counts at the original tiles. The bit-level update computes the
sum modulo its width for arbitrary inputs, and its gates cost one full-cover
volume times a polynomial in depth and bit width. -/
theorem shiftBank_frames (B : Type*) [Fintype B] (q : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ, ∃ f :
      Frame (CountBits B q l w ⊕ Fin (keyWidth q l)) (B × (Fin q → Deck l) × Fin w),
      f.size ≤ Fintype.card (Fin q → Deck l) * D * (l+w+1)^p ∧
      ∀ (z : CountBits B q l w → Bool) (h : Fin q → Deck l) (b : B) (g : Fin q → Deck l),
        value (fun j => f.eval (Sum.elim z (keyWord q l h)) (b,g,j)) =
          (physicalCount z false b g + physicalCount z true b (h*g)) % 2^w := by
  obtain ⟨C,e,make⟩ := raw_frames
  obtain ⟨D,p,bound⟩ := rawCost_uniform B q C e
  refine ⟨D,p,?_⟩
  intro l w
  obtain ⟨f,hf,he⟩ := make B q l w
  exact ⟨f,hf.trans (bound l w),he⟩

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckPackState.lean
section

/-!
# Updating both public banks after a deterministic pack motion

The finite candidate and its deck translation are chosen once. A sparse
batched read computes the translated counts and adds them to the prior
bank. The updated mean numerators use the same candidate distribution at
every level. Both banks can feed the following pack directly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

/-- Stored physical counts and mean numerators between successive packs. -/
abbrev PriorPins (B : Type*) (q l w : ℕ) := (B × (Fin q → Deck l) × Fin w) ⊕ (B × Fin w)

/-- The motion-selection ports and the newly accumulated physical counts. -/
abbrev BankStatePins (B : Type*) (q l m w : ℕ) :=
  SelectionPins B q l m w ⊕ (B × (Fin q → Deck l) × Fin w)

/-- Direct wire to the new state bank for the next pack. -/
def nextPriorPin {B : Type*} {q l m w : ℕ} : PriorPins B q l w → BankStatePins B q l m w :=
  Sum.elim Sum.inr (fun p => .inl (.inl (.inl (.inl (.inr p)))))

/-- The selected physical motion and its exact accumulated histogram. -/
structure BankState {B : Type*} [Fintype B] {q l m w : ℕ} (P : ℕ) (prob : Fin m → ℚ)
    (x : Input B (Fin q → Deck l) m w → Bool) (base : B → ℚ)
    (y : BankStatePins B q l m w → Bool) (j : Fin m) (h : Fin q → Deck l) : Prop where
  /-- All candidate flags, mean numerators, and the selected pullback address. -/
  selected : PackSelected P prob x base (y ∘ Sum.inl) j h
  /-- The histogram after physically moving rows by the inverse translation. -/
  accumulated : ∀ b g, ParseBatchSort.value (fun i => y (.inr (b,g,i))) =
    inputCounts x none b g + inputCounts x (some j) b (h*g)

/-- A sum of two output-linear gate bounds has the same single volume factor. -/
theorem addVolumeCost (v a b r s n : ℕ) (hn : 0 < n) :
    v*a*n^r + v*b*n^s ≤ v*(a+b)*n^(r+s) := by
  have hr := Nat.pow_le_pow_right hn (Nat.le_add_right r s)
  have hs := Nat.pow_le_pow_right hn (Nat.le_add_left s r)
  exact (Nat.add_le_add (Nat.mul_le_mul_left (v*a) hr) (Nat.mul_le_mul_left (v*b) hs)).trans_eq (by ring)

private theorem sum_fits {B : Type*} {q l m w P K A : ℕ}
    {x : Input B (Fin q → Deck l) m w → Bool} {base : B → ℚ} (hP : 0 < P)
    (hx : PackInputFits q l m w P K A x base) : K+K < 2^w := by
  let n := Fintype.card (Fin q → Deck l)
  let D := P*n
  let L := A+P*(n*K)
  have hn : 1 ≤ n := Fintype.card_pos
  have hmass : K ≤ L := calc
    K = 1*K := (one_mul K).symm
    _ ≤ n*K := Nat.mul_le_mul_right K hn
    _ = 1*(n*K) := (one_mul _).symm
    _ ≤ P*(n*K) := Nat.mul_le_mul_right _ hP
    _ ≤ L := Nat.le_add_left _ _
  have hbig : K+L+3*D*n^2*K^2+2*n^2*L*K < 2^choiceBits n D K L := Nat.lt_log2_self
  exact (lt_of_le_of_lt (by omega : K+K ≤ K+L+3*D*n^2*K^2+2*n^2*L*K) hbig).trans_le
    (Nat.pow_le_pow_right (by decide) hx.width)

/-- Complete physical bank update after selection, with one full-cover
volume factor in its gate count. The probability denominator is independent
of the depth and count width. -/
theorem bankState_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ i, 0 ≤ prob i) (hsum : ∑ i, prob i = 1) :
    ∃ P D p : ℕ, 0 < P ∧ ∀ l w : ℕ, 1 ≤ l → P < 2^w →
      ∃ f : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w),
        f.size ≤ Fintype.card (Fin q → Deck l)*D*(l+w+1)^p ∧
        ∀ x base K A, PackInputFits q l m w P K A x base →
          ∃ j h, BankState P prob x base (f.eval x) j h := by
  obtain ⟨P,U,t,C,e,M,z,D₁,p₁,hP,makeSelect⟩ := packSelection_frames B q m prob hn hsum
  obtain ⟨D₂,p₂,compact⟩ := packCost_uniform B q m U t C e M z
  obtain ⟨D₃,p₃,makeUpdate⟩ := shiftBank_frames B q
  refine ⟨P,D₂+D₁+D₃,p₂+p₁+p₃,hP,?_⟩
  intro l w hl hw
  let v := Fintype.card (Fin q → Deck l)
  let n := l+w+1
  have hn' : 0 < n := by dsimp [n]; omega
  obtain ⟨sel,hs,hsel⟩ := makeSelect l w hl hw
  obtain ⟨upd,hu,hupd⟩ := makeUpdate l w
  let get : Frame (SelectionPins B q l m w) (CountBits B q l w ⊕ Fin (keyWidth q l)) :=
    Frame.initial (Sum.elim (fun a => .inl (.inr a)) Sum.inr)
  let f := (upd.subst get).withInput.subst sel
  refine ⟨f,?_,?_⟩
  · have h₁ := hs.trans ((Nat.add_le_add_right (compact l w) _).trans (addVolumeCost v D₂ D₁ p₂ p₁ n hn'))
    simpa [f,get,v,n] using (Nat.add_le_add h₁ hu).trans (addVolumeCost v (D₂+D₁) D₃ (p₂+p₁) p₃ n hn')
  · intro x base K A hx
    obtain ⟨j,h,chosen⟩ := hsel x base K A hx
    have first : f.eval x ∘ Sum.inl = sel.eval x := by funext a; simp [f]
    have raw : get.eval (sel.eval x) = Sum.elim (bankWord x j) (keyWord q l h) := by
      funext a
      cases a <;> simp [get,chosen.banks,chosen.key]
    refine ⟨j,h,⟨first.symm ▸ chosen,?_⟩⟩
    intro b g
    have row : (fun i => f.eval x (.inr (b,g,i))) =
        fun i => upd.eval (Sum.elim (bankWord x j) (keyWord q l h)) (b,g,i) := by
      funext i; simp [f,raw]
    rw [row,hupd]
    have cap := (Nat.add_le_add (hx.counts none b g) (hx.counts (some j) b (h*g))).trans_lt (sum_fits hP hx)
    exact Nat.mod_eq_of_lt cap

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckPackSequence.lean
section

/-!
# A sequence of public pack motions

The stage network reads the new candidates and the previous two banks.
Every stage retains the earlier finite-motion flags and pullback keys. One
initial false gate provides zero counts and numerators. Subsequent stages
add the cost of the stage once each.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Candidate count rows for all input packs. -/
abbrev PackTables (B : Type*) (q l m w K : ℕ) :=
  Fin K × Fin m × B × (Fin q → Deck l) × Fin w

/-- The latest banks and the finite-motion flags and pullback keys of all
already processed packs. -/
abbrev PackTracePins (B : Type*) (q l m w t : ℕ) :=
  PriorPins B q l w ⊕ (Fin t × (Fin m ⊕ Fin (keyWidth q l)))

/-- A chosen motion's ordinal and key inside a completed pack's output. -/
def motionPin {B : Type*} {q l m w : ℕ} : Fin m ⊕ Fin (keyWidth q l) → BankStatePins B q l m w :=
  Sum.elim (fun i => .inl (.inl (.inl (.inr i)))) (fun b => .inl (.inr b))

/-- Pin of the current stage input in the retained original table and prior
banks. Only the indicated pack's candidate rows are read. -/
def stagePin {B : Type*} {q l m w K : ℕ} (i : Fin K) :
    Input B (Fin q → Deck l) m w → PackTables B q l m w K ⊕ PriorPins B q l w
  | .inl (none,p) => .inr (.inl p)
  | .inl (some c,p) => .inl (i,c,p)
  | .inr p => .inr (.inr p)

/-- Assemble the current stage's actual inputs from its finite candidates
and the running physical and mean banks. -/
def stageAssignment {B : Type*} {q l m w K : ℕ} (z : PackTables B q l m w K → Bool)
    (prior : PriorPins B q l w → Bool) (i : Fin K) : Input B (Fin q → Deck l) m w → Bool :=
  Sum.elim z prior ∘ stagePin i

/-- Deterministic running banks, starting at zero. Out-of-range steps stop
reading candidate rows; the compiled run only uses the first K steps. -/
noncomputable def priorAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) : ℕ → PriorPins B q l w → Bool
  | 0 => fun _ => false
  | r+1 => if hr : r < K then step.eval (stageAssignment z (priorAt step z r) ⟨r,hr⟩) ∘ nextPriorPin
           else priorAt step z r

/-- Complete physical state computed at one of the valid pack indices. -/
noncomputable def stateAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (i : Fin K) : BankStatePins B q l m w → Bool :=
  step.eval (stageAssignment z (priorAt step z i.val) i)

theorem priorAt_succ {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (i : Fin K) :
    priorAt step z (i.val+1) = stateAt step z i ∘ nextPriorPin := by simp [priorAt,stateAt,i.isLt]

/-- Expected values of the trace ports after a specified prefix. -/
noncomputable def traceAssignment {B : Type*} [Fintype B] {q l m w K r : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (hr : r ≤ K) : PackTracePins B q l m w r → Bool :=
  Sum.elim (priorAt step z r) fun p => stateAt step z (Fin.castLE hr p.1) (motionPin p.2)

/-- Compile the successive pack motions as one circuit, retaining all selected
flags and keys. The K input arrays remain shared between the layers. -/
theorem traceFrame {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w)) (r : ℕ) (hr : r ≤ K) :
    ∃ f : Frame (PackTables B q l m w K) (PackTracePins B q l m w r),
      f.size ≤ 1 + r*step.size ∧ ∀ z, f.eval z = traceAssignment step z hr := by
  induction r with
  | zero =>
    let gate := (Frame.initial (Empty.elim : Empty → PackTables B q l m w K)).step (fun _ : Unit => .const false)
    let f : Frame (PackTables B q l m w K) (PackTracePins B q l m w 0) := gate.select (fun _ => ())
    have hs := Frame.step_size_le (Frame.initial (Empty.elim : Empty → PackTables B q l m w K))
      (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
    refine ⟨f,by simpa [f,gate] using hs,?_⟩
    intro z
    funext p
    rcases p with p | ⟨i,_⟩
    · simp [f,gate,traceAssignment,priorAt,StatementCircuit.Expr.eval]
    · exact i.elim0
  | succ r ih =>
    obtain ⟨old,hsize,hold⟩ := ih (by omega)
    let i : Fin K := ⟨r,by omega⟩
    let Mid := PackTables B q l m w K ⊕ PackTracePins B q l m w r
    let feed : Frame Mid (Input B (Fin q → Deck l) m w) :=
      Frame.initial (fun p => (stagePin i p).elim Sum.inl (fun a => .inr (.inl a)))
    let run := (step.subst feed).withInput
    let route : PackTracePins B q l m w (r+1) → Mid ⊕ BankStatePins B q l m w :=
      Sum.elim (fun a => .inr (nextPriorPin a))
        (fun p => Fin.lastCases (.inr (motionPin p.2)) (fun j => .inl (.inr (.inr (j,p.2)))) p.1)
    let f := (run.select route).subst old.withInput
    refine ⟨f,?_,?_⟩
    · have hh : old.withInput.size = old.size := Frame.withInput_size old
      simpa [f,run,feed,hh,Nat.succ_mul,Nat.add_assoc] using Nat.add_le_add_right hsize step.size
    · intro z
      let mid := old.withInput.eval z
      have input : feed.eval mid = stageAssignment z (priorAt step z r) i := by
        funext p
        rcases p with ⟨_|c,p⟩ | p <;> simp [feed,mid,stageAssignment,stagePin,hold,traceAssignment]
      funext p
      rcases p with p | ⟨j,b⟩
      · change f.eval z (.inl p) = priorAt step z (r+1) p
        have hnext : priorAt step z (r+1) = stateAt step z i ∘ nextPriorPin := priorAt_succ step z i
        rw [hnext]
        simp [f,run,route,← show mid = old.withInput.eval z from rfl,input,stateAt,i]
      · induction j using Fin.lastCases with
        | last =>
          have hi : Fin.castLE hr (Fin.last r) = i := by apply Fin.ext; rfl
          simp [f,run,route,← show mid = old.withInput.eval z from rfl,input,traceAssignment,stateAt,hi]
        | cast j =>
          simp only [f,Frame.subst_eval,Frame.select_eval,run,route,Sum.elim_inr,Fin.lastCases_castSucc,
            Frame.withInput_eval_inl]
          exact (Frame.withInput_eval_inr old z (.inr (j,b))).trans (congrFun (hold z) (.inr (j,b)))

/-- The full compiled tower of pack choices and the verified one-pack
transition used at every stage. -/
theorem packSequence_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ i, 0 ≤ prob i) (hsum : ∑ i, prob i = 1) :
    ∃ P D p : ℕ, 0 < P ∧ ∀ K l w : ℕ, 1 ≤ l → P < 2^w →
      ∃ (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
        (f : Frame (PackTables B q l m w K) (PackTracePins B q l m w K)),
        f.size ≤ 1 + K*(Fintype.card (Fin q → Deck l)*D*(l+w+1)^p) ∧
        (∀ x base N A, PackInputFits q l m w P N A x base →
          ∃ j h, BankState P prob x base (step.eval x) j h) ∧
        ∀ z, f.eval z = traceAssignment step z (le_rfl : K ≤ K) := by
  obtain ⟨P,D,p,hP,make⟩ := bankState_frames B q m prob hn hsum
  refine ⟨P,D,p,hP,?_⟩
  intro K l w hl hw
  obtain ⟨step,hs,he⟩ := make l w hl hw
  obtain ⟨f,hf,htrace⟩ := traceFrame step K le_rfl
  exact ⟨step,f,hf.trans (Nat.add_le_add_left (Nat.mul_le_mul_left K hs) _),he,htrace⟩

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckPackRunData.lean
section

/-! # Numerical invariants of a running physical pack bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)
open PackedDeckCandidate

/-- Actual input count for a candidate of one pack. -/
def tableCount {B : Type*} {q l m w K : ℕ} (z : PackTables B q l m w K → Bool)
    (i : Fin K) (j : Fin m) (b : B) (g : Fin q → Deck l) : ℕ :=
  ParseBatchSort.value fun s => z (i,j,b,g,s)

/-- Count at a physical tile after the indicated number of circuit steps. -/
noncomputable def bankAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (r : ℕ) (b : B) (g : Fin q → Deck l) : ℕ :=
  ParseBatchSort.value fun s => priorAt step z r (.inl (b,g,s))

/-- Cleared numerator of the running mean bank read from its actual circuit wires. -/
noncomputable def storedAt {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (r : ℕ) (b : B) : ℕ :=
  ParseBatchSort.value fun s => priorAt step z r (.inr (b,s))

/-- Sum of unconditional means of all packs already processed. -/
noncomputable def baseAt {B : Type*} {q l m w K : ℕ} (prob : Fin m → ℚ)
    (z : PackTables B q l m w K → Bool) : ℕ → B → ℚ
  | 0, _ => 0
  | r+1, b => baseAt prob z r b + if hr : r < K then
      PackedDeckMean.mean prob (tableCount z ⟨r,hr⟩) b 1 else 0

theorem baseAt_succ {B : Type*} {q l m w K : ℕ} (prob : Fin m → ℚ)
    (z : PackTables B q l m w K → Bool) (i : Fin K) (b : B) :
    baseAt prob z (i.val+1) b = baseAt prob z i.val b + PackedDeckMean.mean prob (tableCount z i) b 1 := by
  simp [baseAt,i.isLt]

/-- A convex average of counts bounded by H is bounded by H, even after
the independent uniform deck posttranslation. -/
theorem packMean_le {B J G : Type*} [Fintype J] [Fintype G] [Group G] (prob : J → ℚ)
    (hn : ∀ j, 0 ≤ prob j) (hs : ∑ j, prob j = 1) (C : J → B → G → ℕ) (H : ℕ)
    (hc : ∀ j b g, C j b g ≤ H) (b : B) (x : G) : PackedDeckMean.mean prob C b x ≤ H := by
  rw [PackedDeckMean.mean_eq]
  calc
    _ ≤ ∑ j, prob j * H := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (show (0:ℚ) < Fintype.card G by exact_mod_cast Fintype.card_pos)).mpr (by
        have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hc j b g)
        have h' : ∑ g, C j b g ≤ H * Fintype.card G := by simpa [mul_comm] using h
        exact_mod_cast h')) (hn j)
    _ = H := by rw [← Finset.sum_mul,hs,one_mul]

/-- The cumulative rational mean is bounded by the number of processed
packs times the per-cell input bound. -/
theorem baseAt_le {B : Type*} {q l m w K : ℕ} (prob : Fin m → ℚ) (hn : ∀ j, 0 ≤ prob j)
    (hs : ∑ j, prob j = 1) (z : PackTables B q l m w K → Bool) (H : ℕ)
    (hc : ∀ i j b g, tableCount z i j b g ≤ H) (r : ℕ) (b : B) :
    baseAt prob z r b ≤ (r:ℚ)*H := by
  induction r with
  | zero => simp [baseAt]
  | succ r ih =>
    have h : (if hr : r < K then PackedDeckMean.mean prob (tableCount z ⟨r,hr⟩) b 1 else 0) ≤ H := by
      split
      · exact packMean_le prob hn hs _ H (hc _) b 1
      · positivity
    simpa [baseAt,add_mul] using add_le_add ih h

private theorem value_false (w : ℕ) : ParseBatchSort.value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [ParseBatchSort.value] using ih

@[simp] theorem bankAt_zero {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (b : B) (g : Fin q → Deck l) :
    bankAt step z 0 b g = 0 := value_false w

@[simp] theorem storedAt_zero {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (b : B) : storedAt step z 0 b = 0 := value_false w

/-- Reading the count and mean banks of the next circuit stage is exactly
reading the new count and numerator ports of this stage. -/
theorem nextBank_eq {B : Type*} [Fintype B] {q l m w K : ℕ}
    (step : Frame (Input B (Fin q → Deck l) m w) (BankStatePins B q l m w))
    (z : PackTables B q l m w K → Bool) (i : Fin K) :
    (∀ b g, bankAt step z (i.val+1) b g = ParseBatchSort.value (fun s => stateAt step z i (.inr (b,g,s)))) ∧
    (∀ b, storedAt step z (i.val+1) b =
      meanNumerator (fun a => stateAt step z i (.inl (.inl (.inl (.inl a))))) b) := by
  constructor <;> intros <;> simp [bankAt,storedAt,priorAt_succ,meanNumerator,nextPriorPin]

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end
