-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.BranchChart
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
import OAI.Computability.BorderVNP.ShortenPublicRelative
import OAI.Computability.BorderVNP.PackedSewnFragmentPairSize
import OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
import OAI.Computability.BorderVNP.PackedBankPacket
import OAI.Computability.BorderVNP.CellPacketPhysical
import OAI.Computability.BorderVNP.PackedGridRepeat

-- OAI/Computability/BorderVNP/PackedInheritedLayerRead.lean
section

/-! # The layer projection reads the exact whole input words of the inherited table

The virtual-site source orders on the two generations enclose the concrete
band/port projection. Applying that projection to the current physical input
vector retrieves precisely the old table's incident cable and exterior words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals
open scoped Classical

variable {D m ne nf np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout

variable (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne)
    (nextID : (G e p bin perm positive first q).Edge ↪ Fin nf) (portID : P ↪ Fin np)

/-- The concrete packed successor inputs at the retained site's current physical
address, using the actual cable assignment and the supplied free port words. -/
noncomputable def successorInput (y : (G e p bin perm positive first q).Assignment) (x : Ports bits) :
    Fin (incoming (G e p bin perm positive first q) (.inl v)) → Bool :=
  inputWords (G e p bin perm positive first q) nextID portID (.inl v) (fun u => y u.val) (fun u => x u.val)

/-- Reassembly of the old site's complete packed input by the actual physical layer map. -/
theorem layerRead_inputs (y : (G e p bin perm positive first q).Assignment) (x : Ports bits) :
    successorInput e p bin perm positive first q v nextID portID y x ∘
      layerRead e p bin perm positive first q v oldID nextID portID =
      inputWords p.layout oldID portID v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) := by
  let G := G e p bin perm positive first q
  let O := sourceOrder p.layout oldID portID v
  let S := sourceOrder G nextID portID (.inl v)
  let z := fun u : Incident G (.inl v) => y u.val
  let t := fun u : Attached G (.inl v) => x u.val
  funext i
  obtain ⟨l,rfl⟩ := O.surjective i
  change inputWords G nextID portID (.inl v) z t
    (S (laneOfOld e p bin perm positive first q v (O.symm (O l)))) = _
  rw [O.symm_apply_apply]
  rcases l with ⟨u,k⟩ | ⟨u,k⟩
  · let b := (p.layout.bandIndex (label p.layout bin perm m) u.val).symm k
    change inputWords G nextID portID (.inl v) z t
      (S (.inl ⟨oldBandWire e p bin perm positive first q v u b.1,
        Fin.cast (oldBandWire_width e p bin perm positive first q v u b.1).symm b.2⟩)) = _
    let edge := oldBandWire e p bin perm positive first q v u b.1
    let index := Fin.cast (oldBandWire_width e p bin perm positive first q v u b.1).symm b.2
    exact (inputWords_wire G nextID portID (.inl v) z t edge index).trans
      ((oldBandWord_read e p bin perm positive first q y v u b.1 b.2).symm.trans
        (inputWords_wire p.layout oldID portID v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) u k).symm)
  · change inputWords G nextID portID (.inl v) z t (S (.inr ⟨portOfOld e p bin perm positive first q v u,k⟩)) = _
    exact (inputWords_port G nextID portID (.inl v) z t (portOfOld e p bin perm positive first q v u) k).trans
      (inputWords_port p.layout oldID portID v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) u k).symm

/-- Transfer a physical cover to a site state with the same certified input extent. -/
theorem Covers.castOld {a b n : ℕ} {cuts : List Slice} {read : Fin b → Fin n} (ha : a = b)
    (cover : Covers b n cuts read) : Covers a n cuts (read ∘ Fin.cast ha) := by
  subst a
  exact cover

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedFlatOrder.lean
section

/-! # Private incidence order on a flattened pack's free ports

The final public port has a flat copy number and its original slot. Transport
the public port row through that bijection. Its numerical ID, width and local
address then coincide with those used by the last shortening epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Flat

open Crossing Shortening Adaptive CellAddresses
open private start_equiv from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
open scoped Classical

variable {k D M np : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} (b : ℕ)
    (p : Pack D (Port k P b) (width bits k b) R) (rows : p.layout.Edge ↪ Fin M)
    (portID : Port k P b ↪ Fin np) (v : p.layout.Site)

/-- The stable exterior port IDs expressed on flat leaf and port indices. -/
def portRows (ids : Port k P b ↪ Fin np) : Fin (k^b) × P ↪ Fin np :=
  (portEquiv k P b).symm.toEmbedding.trans ids

private abbrev L := (flattenPack b p).layout

/-- Exactly the original attached words with their flat free-port labels. -/
def attached : Attached p.layout v ≃ Attached (L b p) v :=
  (portEquiv k P b).subtypeEquiv (fun u => by
    change p.layout.attach u = v ↔ p.layout.attach ((portEquiv k P b).symm (portEquiv k P b u)) = v
    rw [Equiv.symm_apply_apply])

private def supplied : Supplied p.layout id v ≃ Supplied (L b p) id v :=
  Equiv.sumCongr (Equiv.refl _) (attached b p v)

private theorem supply_width (u : Supplied p.layout id v) :
    suppliedWidth (L b p) id v (supplied b p v u) = suppliedWidth p.layout id v u := by
  rcases u with e|x
  · rfl
  · exact (width_portEquiv bits k b x.val).symm

private theorem supply_row (u : Supplied p.layout id v) :
    suppliedRow (L b p) id v rows (portRows b portID) (supplied b p v u) =
    suppliedRow p.layout id v rows portID u := by
  rcases u with e|x
  · rfl
  · have he : portRows b portID (attached b p v x).val = portID x.val :=
      congrArg portID ((portEquiv k P b).symm_apply_apply x.val)
    exact congrArg (fun j => (finSumFinEquiv (Sum.inr j : Fin (M+M) ⊕ Fin np)).val) he

variable [Fintype P] [Fintype (Port k P b)]

/-- Flat port names give the same full local incidence capacity. -/
theorem incoming_eq : incoming (flattenPack b p).layout v = incoming p.layout v := by
  unfold incoming
  congr 1
  unfold suppliedSize
  rw [←(supplied b p v).sum_comp]
  exact Finset.sum_congr rfl (fun x _ => supply_width b p v x)

private theorem supply_start (u : Supplied p.layout id v) :
    CellSlabs.start (suppliedRow (L b p) id v rows (portRows b portID)) (suppliedWidth (L b p) id v) (supplied b p v u) =
    CellSlabs.start (suppliedRow p.layout id v rows portID) (suppliedWidth p.layout id v) u :=
  start_equiv (supplied b p v) _ _ _ _ (supply_row b p rows portID v) (supply_width b p v) u

/-- Cable starts keep their old local ordinals after port flattening. -/
theorem wireStart_eq (z : Incident p.layout v) :
    wireStart (flattenPack b p).layout rows (portRows b portID) v z = wireStart p.layout rows portID v z := by
  unfold wireStart wireBase
  by_cases h : p.layout.src z.val = p.layout.dst z.val
  · rw [dite_eq_left (show id ((L b p).src z.val) = id ((L b p).dst z.val) from h),
      dite_eq_left (show id (p.layout.src z.val) = id (p.layout.dst z.val) from h)]
    rfl
  · rw [dite_eq_right (show id ((L b p).src z.val) ≠ id ((L b p).dst z.val) from h),
      dite_eq_right (show id (p.layout.src z.val) ≠ id (p.layout.dst z.val) from h)]
    exact congrArg (_ + ·) (supply_start b p rows portID v (.inl ⟨⟨z.val,h⟩,z.property⟩))

/-- The start of a port word at its flat copy-and-port label. -/
theorem portStart_eq (u : Attached p.layout v) :
    portStart (flattenPack b p).layout rows (portRows b portID) v (attached b p v u) =
    portStart p.layout rows portID v u :=
  congrArg (_ + ·) (supply_start b p rows portID v (.inr u))

end Packing.Inherited.Flat

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentSort.lean
section

/-! # Sorting sparse exterior fragments by site and predecessor offset

Each comparator moves a whole four-word record. The two leading bits distinguish padding
and disabled slots. Enabled zero-width records are disabled before sorting.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort ParseBatchCounts PackedHistogram
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord eqWord_eval eqWord_size from OAI.Computability.BorderVNP.GeometryFrameEncoding
open private zero_value from OAI.Computability.BorderVNP.ShortenPublicRelative

variable {n w : ℕ}

private abbrev bits (w : ℕ) := Fintype.card (Column w)
private abbrev rankBits (w : ℕ) := (w+w)+2
private abbrev totalBits (w : ℕ) := bits w + rankBits w
private abbrev level (n : ℕ) := Nat.clog 2 n

private def widthWord (i : Fin n) (j : Fin w) : Expr (Pin n w) := .input (i,.inr (2,j))

private def enable (i : Fin n) : Expr (Pin n w) :=
  .and (.input (i,.inl false)) (.not (eqWord (widthWord i) (fun _ => .const false)))

private def normBit : Pin n w → Expr (Pin n w)
  | (i,.inl false) => enable i
  | q => .input q

private noncomputable def normalize (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  (Frame.initial id).step normBit

private theorem norm_values (x : Pin n w → Bool) (i : Fin n) :
    let z := (normalize n w).eval x
    (active z i = true ↔ active x i = true ∧ 0 < (parse x i).run.width) ∧
      (∀ c : Column w, c ≠ .inl false → z (i,c) = x (i,c)) ∧ parse z i = parse x i := by
  intro z
  have init : (Frame.initial (id : Pin n w → _)).eval x = x := funext fun c => Frame.initial_eval id x c
  have field (c : Column w) (h : c ≠ .inl false) : z (i,c) = x (i,c) := by
    cases c with
    | inl b => cases b <;> simp_all [z,normalize,normBit,StatementCircuit.Expr.eval]
    | inr a => simp [z,normalize,normBit,init,StatementCircuit.Expr.eval]
  refine ⟨?_,field,?_⟩
  · have test := eqWord_eval (widthWord (w := w) i) (fun _ => .const false) x
    change _ ↔ (parse x i).run.width = value (fun _ : Fin w => false) at test
    rw [zero_value] at test
    simp only [active,z,normalize,Frame.step_eval,normBit,enable,init,StatementCircuit.Expr.eval,
      Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Nat.pos_iff_ne_zero]
    exact and_congr_right fun _ => not_congr test
  · simp [parse,parseRow,word,field]

private def keyBits {α : Type*} (pad dead : α) (site start : Fin w → α) : Fin (rankBits w) → α :=
  Fin.cons pad (Fin.cons dead (ParseBatchLookup.prepend site start))

private def raw (i : Fin (2^level n)) (c : Column w) : Expr (Pin n w) :=
  if h : i.val < n then .input (⟨i.val,h⟩,c) else .const false

private noncomputable def encode (i : Fin (2^level n)) : Fin (totalBits w) → Expr (Pin n w) :=
  ParseBatchLookup.prepend
    (keyBits (.const (decide (n ≤ i.val))) (.not (raw i (.inl false)))
      (fun j => raw i (.inr (0,j))) (fun j => raw i (.inr (1,j))))
    (fun j => raw i ((Fintype.equivFin (Column w)).symm j))

private noncomputable def loaded (n w : ℕ) : Frame (Pin n w) (Pins (level n) (totalBits w)) :=
  (normalize n w).step (fun q => encode q.1 q.2)

private def index (i : Fin n) : Fin (2^level n) := i.castLE (Nat.le_pow_clog (by decide) n)

/-- Sort the live sparse rectangle. All four numerical fields and the copy flag remain
attached to their original row. The enabled positive-width rows occupy its initial slots. -/
noncomputable def sortedFrame (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  (phases (level n) le_rfl (loaded n w)).select (fun q =>
    (index q.1,ParseBatchLookup.lowPin (rankBits w) (Fintype.equivFin (Column w) q.2)))

private theorem bound_prepend {α : Type*} {a l : ℕ} (P : α → Prop) (h : Fin a → α) (t : Fin l → α)
    (hh : ∀ i,P (h i)) (ht : ∀ i,P (t i)) (i : Fin (l+a)) : P (ParseBatchLookup.prepend h t i) := by
  induction a with
  | zero => exact ht i
  | succ a ih =>
    refine Fin.cases (hh 0) (fun j => ?_) i
    simpa only [ParseBatchLookup.prepend,Fin.cons_succ] using ih (fun k => h k.succ) (fun k => hh k.succ) j

private theorem encode_size (i : Fin (2^level n)) (j : Fin (totalBits w)) : (encode i j).size ≤ 2 := by
  have h (c : Column w) : (raw i c).size = 1 := by unfold raw; split <;> rfl
  apply bound_prepend (fun e : Expr (Pin n w) => e.size ≤ 2)
  · intro k
    refine Fin.cases (by decide : (1:ℕ) ≤ 2) (fun m => ?_) k
    refine Fin.cases (by change (raw i (.inl false : Column w)).size+1 ≤ 2; rw [h]) (fun a => ?_) m
    change (ParseBatchLookup.prepend (fun j => raw i (.inr (0,j))) (fun j => raw i (.inr (1,j))) a : Expr (Pin n w)).size ≤ 2
    exact bound_prepend (fun e : Expr (Pin n w) => e.size ≤ 2) _ _ (fun b => (h _).le.trans (by decide))
      (fun b => (h _).le.trans (by decide)) _
  · intro k; exact (h _).le.trans (by decide)

/-- The sort costs a linear number of rows times a polynomial in word width and
the ceiling of the binary logarithm of the number of rows, including an empty input. -/
theorem sortedFrame_size (n w : ℕ) : (sortedFrame n w).size ≤
    n*(2+4*w)*(30*w+6) + 2*(n+1)*(6*w+4)*(2) +
    (Nat.clog 2 n)^2*(2*(n+1)*(24*(6*w+4)+1)) := by
  have norms (q : Pin n w) : (normBit q).size ≤ 30*w+6 := by
    rcases q with ⟨i,b|c⟩
    · cases b
      · have h := eqWord_size (widthWord (w := w) i) (fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
        simp only [normBit,enable,StatementCircuit.Expr.size]; omega
      · change 1 ≤ _; omega
    · change 1 ≤ _; omega
  have hn := Frame.step_size_le (Frame.initial (id : Pin n w → _)) normBit _ norms
  have hl := Frame.step_size_le (normalize n w) (fun q : Pins (level n) (totalBits w) => encode q.1 q.2) 2
    (fun q => encode_size q.1 q.2)
  have hs := phases_size (level n) le_rfl (loaded n w)
  have hbits : totalBits w = 6*w+4 := by simp [totalBits,bits,rankBits,Column]; omega
  have hpad : 2^level n ≤ 2*(n+1) := by
    cases n with
    | zero => decide
    | succ m => exact (TeamSorting.padding_lt_twice (Nat.succ_pos m)).le.trans (by omega)
  simp only [Pin,Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,Frame.initial_size,
    zero_add] at hn
  change (normalize n w).size ≤ _ at hn
  simp only [Pins,Fintype.card_prod,Fintype.card_fin,hbits] at hl
  change (loaded n w).size ≤ _ at hl
  simp only [sortedFrame,Frame.select_size]
  apply hs.trans
  apply Nat.add_le_add (hl.trans (Nat.add_le_add hn (by gcongr)))
  rw [hbits]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpad)

private def rowAt (x : Pin n w → Bool) (i : Fin (2^level n)) (c : Column w) : Bool :=
  if h : i.val < n then x (⟨i.val,h⟩,c) else false

private theorem encoded (x : Pin n w → Bool) (i : Fin (2^level n)) :
    let a := rowAt ((normalize n w).eval x) i
    (fun j => (loaded n w).eval x (i,j)) =
      ParseBatchLookup.prepend (keyBits (decide (n ≤ i.val)) (!a (.inl false))
        (fun j => a (.inr (0,j))) (fun j => a (.inr (1,j)))) (a ∘ (Fintype.equivFin (Column w)).symm) := by
  intro a
  let z := (normalize n w).eval x
  let ev (e : Expr (Pin n w)) := e.eval z
  have hr (c : Column w) : ev (raw i c) = a c := by
    by_cases h : i.val < n <;> simp [ev,raw,a,rowAt,z,h,StatementCircuit.Expr.eval]
  simp only [loaded,Frame.step_eval]
  change (ev ∘ encode i) = _
  unfold encode keyBits
  rw [prepend_map,Fin.comp_cons,Fin.comp_cons,prepend_map]
  have hd : ev (.not (raw i (.inl false))) = !a (.inl false) := congrArg Bool.not (hr _)
  simp only [Function.comp_def,hr,hd]
  rfl

private theorem head_le {m : ℕ} {a b : Bool} {s t : Fin m → Bool}
    (h : value (Fin.cons a s) ≤ value (Fin.cons b t)) : a.toNat ≤ b.toNat := by
  have ht := value_lt (fun i => t i)
  cases a <;> cases b <;> simp_all [value]
  omega

private theorem strip_head {m : ℕ} {a : Bool} {s t : Fin m → Bool}
    (h : value (Fin.cons a s) ≤ value (Fin.cons a t)) : value s ≤ value t := by
  simpa only [value,Fin.cons_zero,Fin.cons_succ,Nat.add_le_add_iff_left] using h

private theorem restrict_positions {N m : ℕ} (fit : m ≤ N) (π : Equiv.Perm (Fin N))
    (initial : ∀ i j : Fin N, i ≤ j → (π j).val < m → (π i).val < m) :
    ∀ i, (π i).val < m ↔ i.val < m := by
  intro i
  constructor
  · intro h
    let f (k : Fin (i.val+1)) : Fin m := ⟨(π ⟨k.val,by have := k.isLt; have := i.isLt; omega⟩).val,
      initial _ i (by change k.val ≤ i.val; omega) h⟩
    have inj : Function.Injective f := by
      intro a b eq
      have e : π (a.castLE (Nat.succ_le_of_lt i.isLt)) = π (b.castLE (Nat.succ_le_of_lt i.isLt)) :=
        Fin.ext (congrArg (@Fin.val m) eq)
      exact Fin.castLE_injective _ (π.injective e)
    have card := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at card
    omega
  · intro hi
    by_contra h
    have small (k : Fin m) : (π.symm (k.castLE fit)).val < i.val := by
      by_contra! hh
      apply h
      exact initial i (π.symm (k.castLE fit)) hh (by simp)
    let f (k : Fin m) : Fin i.val := ⟨_,small k⟩
    have inj : Function.Injective f := by
      intro a b eq
      have e : π.symm (a.castLE fit) = π.symm (b.castLE fit) := Fin.ext (congrArg (@Fin.val i.val) eq)
      exact Fin.castLE_injective _ (π.symm.injective e)
    have card := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at card
    omega


private theorem sorted_rows (x : Pin n w → Bool) :
    let z := (normalize n w).eval x
    let y := (sortedFrame n w).eval x
    ∃ π : Equiv.Perm (Fin n), (∀ i c, y (i,c) = z (π i,c)) ∧
      Monotone (fun i : Fin n => value (Fin.cons (!active y i) (ParseBatchLookup.prepend
        (fun j => y (i,.inr (0,j))) (fun j => y (i,.inr (1,j)))))) := by
  intro z y
  let f := loaded n w
  obtain ⟨ρ,rows⟩ := phases_order f x
  let a (i : Fin (2^level n)) := rowAt z (ρ i)
  let key (i : Fin (2^level n)) := keyBits (decide (n ≤ (ρ i).val)) (!(a i (.inl false)))
    (fun j => a i (.inr (0,j))) (fun j => a i (.inr (1,j)))
  have wordAt (i : Fin (2^level n)) :
      (fun j => (phases (level n) le_rfl f).eval x (i,j)) =
        ParseBatchLookup.prepend (key i) (a i ∘ (Fintype.equivFin (Column w)).symm) :=
    (funext (rows i)).trans (encoded x (ρ i))
  have keys : Monotone (fun i => value (key i)) := by
    intro i j hij
    have h := phases_monotone f x hij
    change value _ ≤ value _ at h
    rw [wordAt,wordAt] at h
    simpa only [ordinal_of_return] using (Nat.div_le_div_right (c := 2^bits w) h)
  have fit := Nat.le_pow_clog (by decide : 1 < 2) n
  have bounds := restrict_positions fit ρ (by
    intro i j hij hj
    have h := head_le (keys hij)
    by_contra! hi
    simp only [hi,decide_true,Bool.toNat_true,not_le_of_gt hj,decide_false,Bool.toNat_false] at h
    omega)
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(ρ (index i)).val,(bounds _).2 i.isLt⟩
      invFun := fun i => ⟨(ρ.symm (index i)).val,(bounds _).1 (by rw [ρ.apply_symm_apply]; exact i.isLt)⟩
      left_inv := fun i => by apply Fin.ext; change (ρ.symm (ρ (index i))).val = i.val; simp [index]
      right_inv := fun i => by apply Fin.ext; change (ρ (ρ.symm (index i))).val = i.val; simp [index] }
  have real (i : Fin n) : (ρ (index i)).val < n := (bounds _).2 i.isLt
  have a_real (i : Fin n) (c) : a (index i) c = z (π i,c) := by simp only [a,rowAt,real,dite_true]; rfl
  have copy (i : Fin n) (c) : y (i,c) = z (π i,c) := by
    simp only [y,sortedFrame,Frame.select_eval]
    have h := congrFun (wordAt (index i)) (ParseBatchLookup.lowPin (rankBits w) (Fintype.equivFin _ c))
    simpa only [prepend_low,Function.comp_apply,Equiv.symm_apply_apply,a_real,f] using h
  refine ⟨π,copy,?_⟩
  intro i j hij
  have h := keys (show index i ≤ index j from hij)
  simp only [key,keyBits,not_le_of_gt (real _),decide_false,a_real] at h
  simp only [active,copy]
  exact strip_head h

private theorem prefix_count {α : Type*} (p : Fin n → Bool) (f : Fin n → α)
    (closed : ∀ i j, i ≤ j → p j = true → p i = true) (i : Fin n) :
    p i = true ↔ i.val < ((List.finRange n).filterMap (fun j => if p j then some (f j) else none)).length := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    by_cases h : p 0 = true
    · rw [List.finRange_succ,List.filterMap_cons]
      simp only [h,ite_true,List.filterMap_map,List.length_cons]
      refine Fin.cases (by simpa only [Fin.val_zero,h,true_iff] using Nat.succ_pos _) (fun k => ?_) i
      exact (ih (fun j => p j.succ) (fun j => f j.succ) (fun a b ab => closed _ _ (Fin.succ_le_succ_iff.mpr ab)) k).trans
        Nat.succ_lt_succ_iff.symm
    · have hn (j : Fin (m+1)) : p j ≠ true := fun hj => h (closed 0 j (Fin.zero_le j) hj)
      have hempty : (List.finRange (m+1)).filterMap (fun j => if p j then some (f j) else none) = [] :=
        List.filterMap_eq_nil_iff.mpr (fun j _ => by simp [hn j])
      rw [hempty]
      simp [hn i]

/-- The order used by the exterior interval scan. -/
def Parsed.before (a b : Parsed) : Prop :=
  a.site < b.site ∨ (a.site = b.site ∧ a.run.oldStart ≤ b.run.oldStart)

/-- Output guarantees of the physical sparse sort. The single permutation preserves every
payload bit even in disabled slots. Its enable bit also checks the original width. -/
structure Sorted (x y : Pin n w → Bool) : Prop where
  rows : ∃ π : Equiv.Perm (Fin n), ∀ i,
    (active y i = true ↔ active x (π i) = true ∧ 0 < (parse x (π i)).run.width) ∧
      (∀ c : Column w, c ≠ .inl false → y (i,c) = x (π i,c)) ∧ parse y i = parse x (π i)
  perm : (list y).Perm ((list x).filter (fun p => decide (0 < p.run.width)))
  compact : ∀ i : Fin n, active y i = true ↔ i.val < (list y).length
  ordered : (list y).Pairwise Parsed.before

/-- Actual Batcher sorting gives the positive enabled fragments in lexicographic order,
followed by the disabled tail, for every physical input and every word width. -/
theorem sortedFrame_values (x : Pin n w → Bool) : Sorted x ((sortedFrame n w).eval x) := by
  let z := (normalize n w).eval x
  let y := (sortedFrame n w).eval x
  change Sorted x y
  obtain ⟨π,copy,mono⟩ := sorted_rows x
  have act (i : Fin n) : active y i = true ↔ active x (π i) = true ∧ 0 < (parse x (π i)).run.width := by
    have he : active y i = active z (π i) := copy i _
    rw [he]
    exact (norm_values x (π i)).1
  have parsed (i : Fin n) : parse y i = parse x (π i) := by
    have he : parse y i = parse z (π i) := congrArg parseRow (funext (copy i))
    exact he.trans (norm_values x (π i)).2.2
  have closed (i j : Fin n) (hij : i ≤ j) (hj : active y j = true) : active y i = true := by
    have h := head_le (mono hij)
    change (!active y i).toNat ≤ (!active y j).toNat at h
    cases hi : active y i with
    | false => simp [hi,hj] at h
    | true => rfl
  refine ⟨⟨π,fun i => ⟨act i,fun c hc => (copy i c).trans ((norm_values x (π i)).2.1 c hc),parsed i⟩⟩,?_,
    prefix_count (active y) (parse y) closed,?_⟩
  · let source (i : Fin n) := (if active x i then some (parse x i) else none).filter (fun p => decide (0<p.run.width))
    have hv (i : Fin n) : (if active y i then some (parse y i) else none) = source (π i) := by
      by_cases ha : active x (π i) = true <;> by_cases hp : 0 < (parse x (π i)).run.width <;>
        simp [source,act,ha,hp,parsed,Option.filter]
    have perm := π.map_finRange_perm.filterMap source
    simpa only [list,List.filter_filterMap,hv,source,List.filterMap_map,Function.comp_def] using perm
  · apply List.pairwise_filterMap.mpr
    apply (List.pairwise_lt_finRange n).imp
    intro i j hij u hu v hv
    by_cases hi : active y i = true
    · by_cases hj : active y j = true
      · simp only [hi,hj,ite_true,Option.some.injEq] at hu hv
        subst u; subst v
        have h := mono hij.le
        change value (Fin.cons (!active y i) _) ≤ value (Fin.cons (!active y j) _) at h
        simp only [hi,hj,Bool.not_true] at h
        have ht := strip_head h
        have site := Nat.div_le_div_right (c := 2^w) ht
        simp only [ordinal_of_return] at site
        change (parse y i).site ≤ (parse y j).site at site
        rcases site.lt_or_eq with lt | eq
        · exact Or.inl lt
        · refine Or.inr ⟨eq,?_⟩
          simp only [ParseBatchLookup.value_prepend] at ht
          change (parse y i).site*2^w + (parse y i).run.oldStart ≤
            (parse y j).site*2^w + (parse y j).run.oldStart at ht
          rw [eq] at ht
          exact Nat.le_of_add_le_add_left ht
      · simp [hj] at hv
    · simp [hi] at hu

/-- A uniquely keyed, ordered roster of the same physical fragments is exactly the
list emitted by the sort, including the associated widths and optional source starts. -/
theorem Sorted.list_eq {x y : Pin n w → Bool} (h : Sorted x y) (roster : List Parsed)
    (same : ((list x).filter (fun p => decide (0 < p.run.width))).Perm roster)
    (ordered : roster.Pairwise Parsed.before)
    (unique : ∀ a ∈ roster, ∀ b ∈ roster, a.site = b.site → a.run.oldStart = b.run.oldStart → a = b) :
    list y = roster := by
  have perm := h.perm.trans same
  apply perm.eq_of_pairwise _ h.ordered ordered
  intro a b ha hb hab hba
  apply unique a (perm.subset ha) b hb <;> unfold Parsed.before at hab hba <;> omega

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentSortPartition.lean
section

/-! # Recovering each site's chronological interval partition after the sparse sort

Input slots may be interleaved arbitrarily across or within sites, and may include
zero-width reservations. If their descriptors form the site's genuine partition up to a
permutation, the ordered positive output is exactly that partition with empty rows removed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

variable {n w old next k : ℕ}

private theorem starts_from (runs : List Interval) (tiles : Partition old k runs) :
    ∀ p ∈ runs, k ≤ p.oldStart := by
  induction runs generalizing k with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨atStart,_,tail⟩ := tiles
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact atStart.ge
    · exact atStart.ge.trans ((Nat.le_add_right ..).trans (ih tail _ hp))

private theorem partition_order (runs : List Interval) (tiles : Partition old k runs)
    (positive : ∀ p ∈ runs, 0 < p.width) : runs.Pairwise (fun a b => a.oldStart < b.oldStart) := by
  induction runs generalizing k with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    have tail := tiles.2.2
    apply List.pairwise_cons.mpr
    refine ⟨fun b hb => ?_, ih tail (fun p hp => positive p (List.mem_cons_of_mem a hp))⟩
    exact (Nat.lt_add_of_pos_right (positive a List.mem_cons_self)).trans_le (starts_from rest tail b hb)

private theorem positive_projection (v : ℕ) (xs : List Parsed) :
    siteRuns v (xs.filter (fun p => decide (0 < p.run.width))) =
      (siteRuns v xs).filter (fun r => decide (0 < r.width)) := by
  unfold siteRuns
  rw [List.filterMap_filter,List.filter_filterMap]
  apply congrArg (fun f => xs.filterMap f)
  funext p
  by_cases hs : p.site = v <;> by_cases hp : 0 < p.run.width <;> simp [hs,hp,Option.filter]

/-- Sorted input fragments are ordered by owner and by predecessor offset within each owner. -/
theorem Sorted.siteOrder {x y : Pin n w → Bool} (h : Sorted x y) :
    (list y).Pairwise (fun a b => a.site ≤ b.site) :=
  h.ordered.imp (by intro a b hab; unfold Parsed.before at hab; omega)

private theorem projected_order {xs : List Parsed} (h : xs.Pairwise Parsed.before) (v : ℕ) :
    (siteRuns v xs).Pairwise (fun a b => a.oldStart ≤ b.oldStart) := by
  apply List.pairwise_filterMap.mpr
  apply h.imp
  intro a b hab r hr s hs
  by_cases ha : a.site = v
  · by_cases hb : b.site = v
    · simp only [ha,hb,ite_true,Option.some.injEq] at hr hs
      subst r; subst s
      unfold Parsed.before at hab
      omega
    · simp [hb] at hs
  · simp [ha] at hr

/-- The site's sorted records reproduce its exact ordered, positive-width partition.
The supplied physical roster can contain empty descriptors anywhere. -/
theorem Sorted.siteRuns_eq {x y : Pin n w → Bool} (h : Sorted x y) (v : ℕ) (roster : List Interval)
    (rows : (siteRuns v (list x)).Perm roster) (tiles : Partition old k roster) :
    siteRuns v (list y) = roster.filter (fun r => decide (0 < r.width)) := by
  let keep := fun r : Interval => decide (0 < r.width)
  let out := roster.filter keep
  have perm : (siteRuns v (list y)).Perm out := by
    have mapped := h.perm.filterMap (fun p => if p.site = v then some p.run else none)
    change (siteRuns v (list y)).Perm (siteRuns v _) at mapped
    rw [positive_projection] at mapped
    exact mapped.trans (rows.filter keep)
  have strict : out.Pairwise (fun a b => a.oldStart < b.oldStart) :=
    partition_order out (Partition.filter_positive roster k tiles)
      (fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2)
  have inject := List.inj_on_of_nodup_map (f := Interval.oldStart)
    (List.pairwise_map.mpr (strict.imp (fun a => a.ne)))
  apply perm.eq_of_pairwise _ (projected_order h.ordered v) (strict.imp (fun a => a.le))
  intro a b ha hb hab hba
  exact inject (perm.subset ha) hb (le_antisymm hab hba)

/-- The coalesced physical sort returns precisely the canonical exterior intervals of
the actual lane map. It suffices to specify each owner's sparse raw roster up to permutation. -/
theorem Sorted.coalesced_siteRuns {x y : Pin n w → Bool} (h : Sorted x y)
    (v : ℕ) (read : Fin old → Option (Fin next)) (roster : List Interval)
    (rows : (siteRuns v (list x)).Perm roster) (tiles : Partition old 0 roster)
    (good : ∀ p ∈ roster, Good read p) : siteRuns v (coalesce (list y)) = intervals read := by
  rw [project_coalesce _ _ h.siteOrder,h.siteRuns_eq v roster rows tiles]
  exact filter_localRuns_eq read roster tiles good

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentSortCover.lean
section

/-! # From unique physical coverage to the ordered sewing partition

An address in the predecessor interval belongs to one raw row occurrence. This
criterion handles repeated records, interleaved owners, and empty reservations. The
sparse sort turns it into a gap-free partition in the order consumed by the scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment



variable {n w old k : ℕ}

private def hit (j : ℕ) (p : Interval) : Bool := decide (p.oldStart ≤ j ∧ j < p.oldStart+p.width)

private theorem count_one {xs : List Interval} {j : ℕ}
    (one : ∃! i : Fin xs.length, (xs.get i).oldStart ≤ j ∧ j < (xs.get i).oldStart+(xs.get i).width) :
    xs.countP (hit j) = 1 := by
  obtain ⟨i,hi,only⟩ := one
  have e : hit j ∘ xs.get = fun a => decide (a = i) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,hit,decide_eq_true_eq]
    exact ⟨fun ha => only a ha, fun eq => eq ▸ hi⟩
  calc
    xs.countP (hit j) = ((List.finRange xs.length).map xs.get).countP (hit j) := by rw [List.map_get_finRange]
    _ = ((List.finRange xs.length).filter (fun a => decide (a=i))).length := by
      rw [List.countP_map,e,List.countP_eq_length_filter]
    _ = 1 := by simp [List.filter_eq]

private theorem partition_of_counts (xs : List Interval) (cap : k ≤ old)
    (bounds : ∀ p ∈ xs, k ≤ p.oldStart ∧ p.oldStart+p.width ≤ old)
    (pos : ∀ p ∈ xs, 0 < p.width) (order : xs.Pairwise (fun a b => a.oldStart ≤ b.oldStart))
    (one : ∀ j, k ≤ j → j < old → xs.countP (hit j) = 1) : Partition old k xs := by
  induction xs generalizing k with
  | nil =>
    change k = old
    by_contra! hn
    have h := one k le_rfl (lt_of_le_of_ne cap hn)
    simp at h
  | cons a xs ih =>
    have ⟨alo,ahi⟩ := bounds a List.mem_cons_self
    have aw := pos a List.mem_cons_self
    have hp (p) (mem : p ∈ xs) := pos p (List.mem_cons_of_mem _ mem)
    have hbound (p) (mem : p ∈ xs) := bounds p (List.mem_cons_of_mem _ mem)
    have minKey := (List.pairwise_cons.mp order).1
    have atStart : a.oldStart = k := by
      have hc := one k le_rfl (by omega)
      have nonempty : 0 < (a::xs).countP (hit k) := by omega
      obtain ⟨p,mem,contains⟩ := List.countP_pos_iff.mp nonempty
      have bound := (of_decide_eq_true contains : p.oldStart ≤ k ∧ k < p.oldStart+p.width).1
      rcases List.mem_cons.mp mem with rfl|mem
      · omega
      · exact le_antisymm ((minKey p mem).trans bound) alo
    refine ⟨atStart,ahi,ih ahi ?_ hp (List.pairwise_cons.mp order).2 ?_⟩
    · intro p mem
      refine ⟨?_,(hbound p mem).2⟩
      by_contra! overlaps
      have hmin := minKey p mem
      have pw := hp p mem
      have hc := one p.oldStart (hbound p mem).1 (by have := (hbound p mem).2; omega)
      have aHit : hit p.oldStart a = true := decide_eq_true ⟨hmin,overlaps⟩
      have pHit : hit p.oldStart p = true := decide_eq_true ⟨le_rfl,by omega⟩
      have ht := List.countP_pos_iff.mpr ⟨p,mem,pHit⟩
      rw [List.countP_cons_of_pos aHit] at hc
      omega
    · intro j lo hi
      have hc := one j (by omega) hi
      exact (List.countP_cons_of_neg (p := hit j) (a := a) (l := xs) (by simp [hit,not_lt_of_ge lo])).symm.trans hc

/-- An unordered sparse source covers every old lane exactly once by occurrence.
Zero-width rows have no occurrences and may be enabled before the sort. -/
def UniqueCover (old : ℕ) (xs : List Interval) : Prop :=
  ∀ j : Fin old, ∃! i : Fin xs.length,
    (xs.get i).oldStart ≤ j.val ∧ j.val < (xs.get i).oldStart+(xs.get i).width

/-- The owner's physical rows form a complete consecutive partition after sorting as soon
as the raw rows are in bounds and each old lane has one covering row occurrence. -/
theorem Sorted.sitePartition_of_cover {x y : Pin n w → Bool} (h : Sorted x y) (v old : ℕ)
    (fit : ∀ p ∈ siteRuns v (list x), p.oldStart+p.width ≤ old)
    (one : UniqueCover old (siteRuns v (list x))) : Partition old 0 (siteRuns v (list y)) := by
  let raw := siteRuns v (list x)
  let keep := fun p : Interval => decide (0<p.width)
  have perm : (siteRuns v (list y)).Perm (raw.filter keep) := by
    have m := h.perm.filterMap (fun p => if p.site=v then some p.run else none)
    change (siteRuns v (list y)).Perm (siteRuns v _) at m
    simpa only [positive_projection] using m
  apply partition_of_counts _ (Nat.zero_le _)
    (fun p mem => ⟨Nat.zero_le _,fit p (List.mem_filter.mp (perm.subset mem)).1⟩)
    (fun p mem => of_decide_eq_true (List.mem_filter.mp (perm.subset mem)).2) (projected_order h.ordered v)
  intro j _ hj
  have counts := perm.countP_eq (hit j)
  rw [List.countP_filter] at counts
  have keepHit : (fun p => hit j p && keep p) = hit j := by
    funext p
    by_cases h : p.oldStart ≤ j ∧ j < p.oldStart+p.width
    · have hw : 0 < p.width := by omega
      simp [hit,keep,h,hw]
    · simp [hit,h]
  rw [keepHit] at counts
  exact counts.trans (count_one (one ⟨j,hj⟩))

/-- At an authentically covered owner, coalescing the live sorted fragments computes
the canonical intervals of the full predecessor-to-source map. -/
theorem Sorted.coalesced_siteRuns_of_cover {x y : Pin n w → Bool} (h : Sorted x y) (v : ℕ)
    {next : ℕ} (read : Fin old → Option (Fin next)) (fit : ∀ p ∈ siteRuns v (list x), p.oldStart+p.width ≤ old)
    (one : UniqueCover old (siteRuns v (list x))) (good : ∀ p ∈ siteRuns v (list x), Good read p) :
    siteRuns v (coalesce (list y)) = intervals read := by
  have m := h.perm.filterMap (fun p => if p.site=v then some p.run else none)
  change (siteRuns v (list y)).Perm (siteRuns v _) at m
  rw [positive_projection] at m
  rw [project_coalesce _ _ h.siteOrder]
  exact localRuns_eq read _ (h.sitePartition_of_cover v old fit one)
    (fun p hp => of_decide_eq_true (List.mem_filter.mp (m.subset hp)).2)
    (fun p hp => good p (List.mem_filter.mp (m.subset hp)).1)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentPairTest.lean
section

/-! # Compatibility test for two physical exterior fragments

The adder may wrap on an inactive slot. Its result is tested as an address
only when the left slot is live and, for source addresses, actually sourced.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.PairGate

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord_eval from OAI.Computability.BorderVNP.GeometryFrameEncoding

variable {w : ℕ}

private theorem loaded_bit (x : Raw w → Bool) (i : Mid w) :
    (PairGate.loaded w).eval x i = (loadBit i).eval x := by
  rw [loaded, Frame.step_eval]
  exact congrArg ((loadBit i).eval) (funext (Frame.initial_eval id x))

private theorem flag_value (x : Raw w → Bool) (b t : Bool) :
    (flag b t).eval ((PairGate.loaded w).eval x) = x (b,.inl t) :=
  loaded_bit x (.inl (b,.inl t))

private theorem raw_value (x : Raw w → Bool) (b : Bool) (k : Fin 4) :
    wordValue ((PairGate.loaded w).eval x) (rawWord b k) = word (fun j => x (b,j)) k := by
  apply congrArg value
  exact funext fun j => loaded_bit x (.inl (b,.inr (k,j)))

/-- A representable staged sum decodes to the full sum of its two original fields. -/
theorem sum_value (x : Raw w → Bool) (k : Fin 3)
    (h : word (fun j => x (false,j)) k.succ + word (fun j => x (decide (k=1),j)) 2 < 2^w) :
    wordValue ((PairGate.loaded w).eval x) (sumWord k) =
      word (fun j => x (false,j)) k.succ + word (fun j => x (decide (k=1),j)) 2 := by
  calc
    _ = wordValue x (addWord (inputWord false k.succ) (inputWord (decide (k=1)) 2)) := by
      apply congrArg value
      exact funext fun j => loaded_bit x (.inr (k,j))
    _ = _ := addWord_value x _ _ h

private theorem sameSource_iff (x : Raw w → Bool)
    (fit : (parseRow (fun j => x (false,j))).Fits w) :
    sameSource.eval ((PairGate.loaded w).eval x) = true ↔
      (parseRow (fun j => x (false,j))).run.source.map
        (· + (parseRow (fun j => x (false,j))).run.width) =
      (parseRow (fun j => x (true,j))).run.source := by
  simp only [sameSource, StatementCircuit.Expr.eval, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', flag_value, eqWord_eval, raw_value, parseRow]
  by_cases hl : x (false,.inl true) = true
  · by_cases hr : x (true,.inl true) = true
    · have hs := fit.2 (word (fun j => x (false,j)) 3) (by simp [parseRow,hl])
      simp [hl,hr,sum_value x 2 hs]
    · simp [hl,hr]
  · by_cases hr : x (true,.inl true) = true <;> simp [hl,hr,Bool.eq_false_iff]

/-- The physical Boolean test recognizes exactly two live compatible fragments. -/
theorem merge_iff (x : Raw w → Bool)
    (fits : ∀ b : Bool, ∀ a ∈ read (fun j => x (b,j)), a.Fits w) :
    merge.eval ((PairGate.loaded w).eval x) = true ↔
      x (false,.inl false) = true ∧ x (true,.inl false) = true ∧
      (parseRow (fun j => x (false,j))).compatible (parseRow (fun j => x (true,j))) := by
  simp only [merge, StatementCircuit.Expr.eval, Bool.and_eq_true, flag_value, eqWord_eval,
    raw_value]
  by_cases hl : x (false,.inl false) = true
  · have hf := fits false (parseRow (fun j => x (false,j))) (by simp [read,hl])
    rw [sum_value x 0 hf.1, sameSource_iff x hf]
    rfl
  · simp [hl]

end Packing.SewnField.Fragment.PairGate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentPair.lean
section

/-! # Observable correctness of the two-fragment coalescing circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open PairGate

variable {w : ℕ}

private theorem saved (x : Raw w → Bool) (p : Raw w) : (PairGate.loaded w).eval x (.inl p) = x p := by
  simp [PairGate.loaded,loadBit,StatementCircuit.Expr.eval]

private theorem identity_of_false (x : Raw w → Bool) (hm : merge.eval ((PairGate.loaded w).eval x) = false) :
    (pair w).eval x = x := by
  funext ⟨b,c⟩
  cases b <;> rcases c with f | ⟨k,j⟩
  · cases f <;> simp [pair,outputBit,StatementCircuit.Expr.eval,saved]
  · by_cases h : k = 2 <;> simp [pair,outputBit,h,mux_eval,hm,rawWord,StatementCircuit.Expr.eval,saved]
  · cases f <;> simp [pair,outputBit,flag,hm,StatementCircuit.Expr.eval,saved]
  · simp [pair,outputBit,StatementCircuit.Expr.eval,saved]

private theorem joined_width (x : Raw w → Bool) (hm : merge.eval ((PairGate.loaded w).eval x) = true)
    (fits : word (fun j => x (false,j)) 2 + word (fun j => x (true,j)) 2 < 2^w) :
    word (fun j => (pair w).eval x (false,j)) 2 =
      word (fun j => x (false,j)) 2 + word (fun j => x (true,j)) 2 := by
  have hs := sum_value x (1 : Fin 3) (by simpa using fits)
  simp only [decide_true] at hs
  simp only [word,pair,Frame.step_eval,outputBit,ite_true,mux_eval,hm]
  exact hs

private theorem identity_absorb {l r : Column w → Bool}
    (h : ¬ (l (.inl false) = true ∧ r (.inl false) = true ∧ (parseRow l).compatible (parseRow r))) :
    absorb (read l) (read r) = (read l,read r) := by
  cases hl : l (.inl false) <;> cases hr : r (.inl false) <;> simp_all [absorb,read]

/-- For every pair of in-bounds enabled descriptors, the circuit returns the exact
joined interval in its left slot and clears its right slot precisely when the two
partial translations continue. -/
theorem pair_spec (w : ℕ) : PairSpec (pair w) := by
  intro x fits
  let l : Column w → Bool := fun j => x (false,j)
  let r : Column w → Bool := fun j => x (true,j)
  let z := (pair w).eval x
  change (read (fun j => z (false,j)),read (fun j => z (true,j))) = absorb (read l) (read r)
  have test := merge_iff x fits
  change _ ↔ l (.inl false) = true ∧ r (.inl false) = true ∧ (parseRow l).compatible (parseRow r) at test
  cases hm : merge.eval ((PairGate.loaded w).eval x) with
  | false =>
    have neg := mt test.mpr (by simp [hm])
    have h := identity_of_false x hm
    change z = x at h
    rw [h]
    exact (identity_absorb neg).symm
  | true =>
    obtain ⟨hl,hr,hc⟩ := test.mp hm
    have hb := fits true (parseRow r) (by change parseRow r ∈ read r; simp [read,hr])
    have hw := (Parsed.join_fits hc hb).1
    change word l 1 + (word l 2 + word r 2) < 2^w at hw
    have width := joined_width x hm (by change word l 2 + word r 2 < _; omega)
    have field (k : Fin 4) (h : k ≠ 2) : word (fun j => z (false,j)) k = word l k := by
      simp [z,pair,word,outputBit,h,rawWord,StatementCircuit.Expr.eval,saved,l]
    have enabled (t : Bool) : z (false,.inl t) = l (.inl t) := by
      cases t <;> simp [z,pair,outputBit,StatementCircuit.Expr.eval,saved,l]
    have disabled : z (true,.inl false) = false := by
      simp [z,pair,outputBit,hm,StatementCircuit.Expr.eval]
    change word (fun j => z (false,j)) 2 = word l 2 + word r 2 at width
    simp only [read,enabled,disabled,hl,hr,ite_true,Bool.false_eq_true,ite_false,absorb,hc]
    simp only [parseRow,Parsed.join,enabled,field 0 (by decide),field 1 (by decide),field 3 (by decide),width]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentMaximal.lean
section

/-! # Public sparse circuit for the maximal exterior sewing intervals

Starting with unordered physical fragments, the circuit removes empty rows,
sorts by site and old start, combines every continuing translation or zero
clamp, and canonicalizes the absent-source word. All fields of a maximal row
are carried in its first physical slot in the sorted order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

variable {n w old next : ℕ}

/-- Complete sparse maximal-run compiler, including physical sorting and clamp formatting. -/
noncomputable def maximal (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  ((canonical n w).subst (scan (pair w) n)).subst (sortedFrame n w)

/-- The raw gate count is linear in the number of physical fragment slots and cubic
in the public word width plus the logarithm of the sparse rectangle. -/
theorem maximal_size (n w : ℕ) : (maximal n w).size ≤
    3000*(n+1)*(w + Nat.clog 2 n + 1)^3 := by
  let W := w + Nat.clog 2 n + 1
  have pos : 1 ≤ W := by dsimp [W]; omega
  have hw : w+1 ≤ W := by dsimp [W]; omega
  have hlog : Nat.clog 2 n ≤ W := by dsimp [W]; omega
  have q : W^2 ≤ W^3 := Nat.pow_le_pow_right pos (by decide)
  have l : W ≤ W^3 := by simpa using Nat.pow_le_pow_right pos (by decide : 1≤3)
  have a : n*(2+4*w)*(30*w+6) ≤ 120*(n+1)*W^3 := by
    have row : 2+4*w ≤ 4*W := by omega
    have flag : 30*w+6 ≤ 30*W := by omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) row) flag).trans
      ((by ring : (n+1)*(4*W)*(30*W) = 120*(n+1)*W^2).trans_le (Nat.mul_le_mul_left _ q))
  have b : 2*(n+1)*(6*w+4)*2 ≤ 24*(n+1)*W^3 := by
    have row : 6*w+4 ≤ 6*W := by omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2*(n+1)) row)).trans
      ((by ring : 2*(n+1)*(6*W)*2 = 24*(n+1)*W).trans_le (Nat.mul_le_mul_left _ l))
  have c : (Nat.clog 2 n)^2 * (2*(n+1)*(24*(6*w+4)+1)) ≤ 290*(n+1)*W^3 := by
    have row : 24*(6*w+4)+1 ≤ 145*W := by omega
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hlog 2) (Nat.mul_le_mul_left _ row)).trans_eq (by ring)
  have d : n*(pair w).size ≤ 2000*(n+1)*W^3 := by
    exact (Nat.mul_le_mul (Nat.le_succ _) ((pair_size_quadratic w).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hw 2).trans q)))).trans_eq (by simp only [Nat.succ_eq_add_one]; ring)
  have f : n*(2+4*w)*3 ≤ 12*(n+1)*W^3 := by
    have row : 2+4*w ≤ 4*W := by omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) row)).trans
      ((by ring : (n+1)*(4*W)*3 = 12*(n+1)*W).trans_le (Nat.mul_le_mul_left _ l))
  unfold maximal
  rw [Frame.subst_size,Frame.subst_size]
  apply (Nat.add_le_add (sortedFrame_size n w) (Nat.add_le_add (scan_size _ n) canonical_size)).trans
  change _ ≤ 3000*(n+1)*W^3
  calc _ ≤ 120*(n+1)*W^3 + 24*(n+1)*W^3 + 290*(n+1)*W^3 + (2000*(n+1)*W^3 + 12*(n+1)*W^3) :=
             Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) (Nat.add_le_add d f)
       _ ≤ _ := by rw [show 3000*(n+1)*W^3 = 3000*((n+1)*W^3) by ring]; simp only [Nat.mul_assoc]; omega

/-- A clamped row has a zero source word on its actual public output wires. -/
theorem maximal_clamp (x : Pin n w → Bool) (i : Fin n) (off : (maximal n w).eval x (i,.inl true)=false) :
    word (fun j => (maximal n w).eval x (i,j)) 3 = 0 := by
  simp only [maximal,Frame.subst_eval] at off ⊢
  exact canonical_clamp _ i off

/-- The physical output has exactly the sparse, chronologically coalesced list. -/
theorem maximal_list (x : Pin n w → Bool) (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w) :
    list ((maximal n w).eval x) = coalesce (list ((sortedFrame n w).eval x)) := by
  let y := (sortedFrame n w).eval x
  have correct := sortedFrame_values x
  have compact : Compact y := fun i j hij live => (correct.compact i).mpr (Nat.lt_of_le_of_lt hij ((correct.compact j).mp live))
  have hfit (a) (ha : a ∈ list y) := List.mem_filter.mp (correct.perm.subset ha)
  have allFit (a) (ha : a ∈ list y) := fit a (hfit a ha).1 (of_decide_eq_true (hfit a ha).2)
  have output : (maximal n w).eval x = (canonical n w).eval ((scan (pair w) n).eval y) := by
    funext i
    simp [maximal,Frame.subst_eval,y]
  rw [output,canonical_list]
  exact (scan_state _ (pair_spec w) n y compact allFit).1

/-- Each actual site sees precisely its mathematical maximal partial translations.
The raw rectangle may interleave arbitrary owners, and empty fragments are ignored. -/
theorem maximal_siteRuns (x : Pin n w → Bool) (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w)
    (v : ℕ) (read : Fin old → Option (Fin next)) (roster : List Interval)
    (rows : (siteRuns v (list x)).Perm roster) (tiles : Partition old 0 roster)
    (good : ∀ p ∈ roster, Good read p) :
    siteRuns v (list ((maximal n w).eval x)) = intervals read := by
  rw [maximal_list x fit]
  exact (sortedFrame_values x).coalesced_siteRuns v read roster rows tiles good

/-- The true input may be supplied solely as an unordered, uniquely covering physical
roster. No predecessor bit is an input pin to the coalescing circuit. -/
theorem maximal_siteRuns_of_cover (x : Pin n w → Bool) (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w)
    (v : ℕ) (read : Fin old → Option (Fin next)) (cover : Covers (siteRuns v (list x)) read)
    (one : UniqueCover old (siteRuns v (list x))) :
    siteRuns v (list ((maximal n w).eval x)) = intervals read := by
  rw [maximal_list x fit]
  exact (sortedFrame_values x).coalesced_siteRuns_of_cover v read cover.oldFit one
    (fun p hp j hj k hk => cover.agrees p hp j hj k hk)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentOwnerBounds.lean
section

/-! # Attained owners and exclusive address bounds of the sparse sewing stream

Every enabled raw fragment is read from its site's partial map. Sorting drops empty
fragments. A merge carries the left owner and the exclusive endpoints of its continuing
right fragment, so every emitted interval has a real site and both ends fit the word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open private coalesce_sites from OAI.Computability.BorderVNP.PackedSewnFragmentPairGate

variable {V : Type*} {w n : ℕ}

/-- The enable flag identifies an actual member of the decoded chronological list. -/
theorem active_mem {x : Pin n w → Bool} {i : Fin n} (live : active x i = true) : parse x i ∈ list x := by
  apply List.mem_filterMap.mpr
  exact ⟨i,List.mem_finRange i,by simp [live]⟩

/-- A fragment in the global array occurs at its owner without changing any interval fields. -/
theorem mem_at_owner {L : List Parsed} {a : Parsed} (ha : a ∈ L) {v : ℕ} (owner : a.site=v) :
    a.run ∈ siteRuns v L := by
  apply List.mem_filterMap.mpr
  exact ⟨a,ha,by simp [owner]⟩

/-- Each merged owner was already present in the original stream. The selected witness is
an actual input occurrence; the merged interval itself may be wider than that occurrence. -/
theorem coalesce_owner {L : List Parsed} {r : Parsed} (hr : r ∈ coalesce L) :
    ∃ a ∈ L, a.site = r.site := by
  have mem := (coalesce_sites L).subset (List.mem_map.mpr ⟨r,hr,rfl⟩)
  exact List.mem_map.mp mem

/-- The two exclusive addresses used by the comparison circuit fit whenever this true
owner's old and new incidence extents fit the word. This also applies to zero-width rows. -/
theorem fits_at_owner {L : List Parsed} {a : Parsed} (ha : a ∈ L) {key old next : ℕ}
    (owner : a.site = key) {read : Fin old → Option (Fin next)}
    (cover : Covers (siteRuns key L) read) (oldRoom : old < 2^w) (newRoom : next < 2^w) : a.Fits w := by
  have mem := mem_at_owner ha owner
  exact ⟨(cover.oldFit _ mem).trans_lt oldRoom,fun j hj => (cover.newFit _ mem j hj).trans_lt newRoom⟩

variable (key : V → ℕ) (old next : V → ℕ) (read : ∀ v, Fin (old v) → Option (Fin (next v)))

/-- Pointwise fit for all enabled raw occurrences, extracted from the true per-site covers. -/
theorem raw_fits {L : List Parsed} (owned : ∀ a ∈ L, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) L) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) :
    ∀ a ∈ L, a.Fits w := by
  intro a ha
  obtain ⟨v,hv⟩ := owned a ha
  exact fits_at_owner ha hv (cover v) (oldRoom v) (newRoom v)

/-- The actual sorter exposes a positive input witness for every coalesced owner's word,
and the exclusive ends of its merged interval fit the public word width. Only the retained
positive raw fragments need valid owner keys and bounds. -/
theorem Sorted.coalesced_owner_fits {x y : Pin n w → Bool} (h : Sorted x y)
    (owned : ∀ a ∈ list x, 0 < a.run.width → ∃ v, a.site=key v)
    (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w) {r : Parsed} (hr : r ∈ coalesce (list y)) :
    (∃ a ∈ list x, 0<a.run.width ∧ a.site=r.site) ∧ (∃ v, r.site=key v) ∧ r.Fits w := by
  have real {a : Parsed} (ha : a ∈ list y) : a ∈ list x ∧ 0 < a.run.width := by
    obtain ⟨mem,on⟩ := List.mem_filter.mp (h.perm.subset ha)
    exact ⟨mem,of_decide_eq_true on⟩
  obtain ⟨a,ha,site⟩ := coalesce_owner hr
  have src := real ha
  obtain ⟨v,hv⟩ := owned a src.1 src.2
  exact ⟨⟨a,src.1,src.2,site⟩,⟨v,site.symm.trans hv⟩,coalesce_fits (fun p hp => fit p (real hp).1 (real hp).2) r hr⟩

/-- A sorted stream produced from complete physical covers needs no separate arithmetic
or owner assumptions on its coalesced output. -/
theorem Sorted.covered_owner_fits {x y : Pin n w → Bool} (h : Sorted x y)
    (owned : ∀ a ∈ list x, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) (list x)) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) {r : Parsed}
    (hr : r ∈ coalesce (list y)) : (∃ v, r.site=key v) ∧ r.Fits w :=
  (h.coalesced_owner_fits key (fun a ha _ => owned a ha)
    (fun a ha _ => raw_fits key old next read owned cover oldRoom newRoom a ha) hr).2

/-- Every enabled row of the actual sort/merge frame is owned by a genuine site and
contains two valid exclusive addresses. This is the owner condition consumed by the
frozen-tape image at the sewn state. -/
theorem maximal_active_owner_fits (x : Pin n w → Bool)
    (owned : ∀ a ∈ list x, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) (list x)) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) (i : Fin n)
    (live : active ((maximal n w).eval x) i = true) :
    let r := parse ((maximal n w).eval x) i
    (∃ v, r.site=key v) ∧ r.Fits w := by
  intro r
  have fit := raw_fits key old next read owned cover oldRoom newRoom
  have member : r ∈ list ((maximal n w).eval x) := active_mem live
  rw [maximal_list x (fun a ha _ => fit a ha)] at member
  exact (sortedFrame_values x).covered_owner_fits key old next read owned cover oldRoom newRoom member

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedPlacementWork.lean
section

/-! # The canonical complete staging tape for an arbitrary original work tape

Each original site keeps every private choice. Its additional incoming slots
have one legal filling, computed from the independently supplied cable ends
and external ports. The sparse final ties recognize exactly these complete
tapes. This gives a pointwise correspondence before contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open private slabValue extent siteFactor_eq from OAI.Computability.BorderVNP.PackedSewnFragmentScanImage
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
    (hs : ∀ v, (state v).incoming = incoming N v)

/-- Actual original work choices of all fine sites assigned to one cell. -/
abbrev Work := ∀ v : {v : N.Site // cell v = c}, Fin (state v.val).work → Bool

variable (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)

private abbrev sizes := fun v => (state v).size

/-- Insert the complete actual incident words into the physical staging tape. -/
noncomputable def install (w : Work N cell c state) : Fin (siteSize N cell c (sizes N state)) → Bool :=
  (siteWords N cell c siteID (sizes N state)).symm fun v =>
    Fin.append (w v) (canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val))

/-- The intrinsic work portion of each complete slab. -/
noncomputable def extract (a : Fin (siteSize N cell c (sizes N state)) → Bool) : Work N cell c state :=
  fun v j => siteWords N cell c siteID (sizes N state) a v (Fin.castAdd (state v.val).incoming j)

/-- The site at its real staging interval reads its old work followed by the actual incoming words. -/
theorem read_install (w : Work N cell c state) (v : {v : N.Site // cell v = c}) :
    siteWords N cell c siteID (sizes N state) (install N cell c siteID edgeID portID state hs g x w) v =
    Fin.append (w v) (canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val)) :=
  congrFun ((siteWords N cell c siteID (sizes N state)).apply_symm_apply _) v

/-- No old private choice is lost when the forced incidence bits are inserted. -/
theorem extract_install (w : Work N cell c state) :
    extract N cell c siteID state (install N cell c siteID edgeID portID state hs g x w) = w := by
  funext v j
  unfold extract
  rw [read_install,Fin.append_left]

/-- The final equality records recognize exactly the image of the installation map. -/
theorem install_iff (boxes : List (List Factor)) (a : Fin (siteSize N cell c (sizes N state)) → Bool) :
    (∀ v : {v : N.Site // cell v = c}, ∀ r ∈ ties N cell c siteID edgeID portID state v,
      r.Valid boxes (lookup (bank N cell c (sizes N state) g a x))) ↔
    install N cell c siteID edgeID portID state hs g x (extract N cell c siteID state a) = a := by
  constructor
  · intro checks
    apply (siteWords N cell c siteID (sizes N state)).injective
    funext v
    rw [read_install]
    apply funext
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · exact Fin.append_left _ _ j
    · rw [Fin.append_right]
      have h := (ties_valid N cell c siteID edgeID portID state v (hs v.val) g a x boxes).mp (checks v)
      exact (congrFun h (Fin.cast (hs v.val) j)).symm
  · intro eq v
    apply (ties_valid N cell c siteID edgeID portID state v (hs v.val) g a x boxes).mpr
    funext j
    unfold staged
    rw [←eq,read_install,Fin.append_right]
    rfl

variable {R : Type*} [CommSemiring R] (weight : N.Site → List (Bool × Option ℕ) → R)
    (merged : List (List Factor)) (base : N.Site → ℕ)
    (loc : ∀ v, (state v).Local) (fit : ∀ v r, r ∈ (state v).rows → r.BoxRefFits (state v).boxes.length)
    (span : ∀ v : {v : N.Site // cell v = c}, base v.val + (state v.val).boxes.length ≤ merged.length)
    (get : ∀ v : {v : N.Site // cell v = c}, ∀ j < (state v.val).boxes.length,
      merged.getD (base v.val+j) [] = (state v.val).boxes.getD j [])
    (fixed : ∀ v : {v : N.Site // cell v = c}, ∀ o ∈ (state v.val).directory.occurrences,
      o.factor.shift (siteBase N cell c siteID (sizes N state) v) = o.factor)

include loc fit span get fixed in
/-- On each installed tape, the physically placed program has the field contribution of
this exact earlier work tape, with neither its sign nor its selected entries discarded. -/
theorem siteFactor_install (w : Work N cell c state) (v : {v : N.Site // cell v = c}) :
    siteFactor N cell c siteID edgeID portID state weight merged base g x v
      (install N cell c siteID edgeID portID state hs g x w) =
    ((state v.val).observe (Inherited.bits (w v) (canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val)))).elim 0 (weight v.val) := by
  rw [siteFactor_eq N cell c siteID edgeID portID state weight merged base g x hs loc fit span get fixed,read_install]
  unfold slabValue
  rw [show (fun j => Fin.append (w v) (canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val))
    (Fin.natAdd (state v.val).work j)) = canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val) from
    funext (Fin.append_right _ _)]
  rw [ite_eq_left rfl]
  rfl

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridBoxBudget.lean
section

/-! # Stored metadata and expanded visits of an initial private cell

The Boolean table at a trivalent site has at most eight rows and three arguments.
A unary source uses one wire address and one external report port. The actual sparse
packet stores the one-copy factors once and the repeated physical box as one record.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) {m n s : ℕ}
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)

/-- Bounding the three actual fields of a reported-use port is sufficient for a unary
descriptor. Boolean truth tables have no named report fields. -/
def Rule.reportBound {N : Network D P bits} {v : N.Site} (U : ℕ) : Rule N v → Prop
  | .truth _ => True
  | .unary _ p => p.base ≤ U ∧ p.copyStride ≤ U ∧ p.laneStride ≤ U

/-- At degree three the one-copy comparison matrix has at most `(3+1)*(8+1)` entries. -/
theorem rule_staticMass_le (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (degree : Fintype.card (CellBox.Lane N v.val) ≤ 3) (a : Rule N v.val) :
    (ruleFactor N cell c edgeID portID v order a).staticMass ≤ 36 := by
  cases a with
  | unary => change 1 ≤ 36; decide
  | truth =>
    simp only [ruleFactor,Factor.staticMass,boolRows,List.length_ofFn]
    exact Nat.mul_le_mul (Nat.succ_le_succ degree)
      (Nat.succ_le_succ (Nat.pow_le_pow_right (by decide : 0 < 2) degree))

/-- Every transported field of one stored factor is bounded by the actual cell stride,
the bounds on its report port and the constant eight for table row counts. -/
theorem rule_factorFields (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (degree : Fintype.card (CellBox.Lane N v.val) ≤ 3) {U : ℕ}
    (h8 : 8 ≤ U) (hs : stride N cell c ≤ U) (a : Rule N v.val) (hp : a.reportBound U) :
    Packet.FactorFields (ruleFactor N cell c edgeID portID v order a) U := by
  cases a with
  | unary l p =>
    exact ⟨⟨trivial,(lane N cell c edgeID portID v l).isLt.le.trans hs,hp⟩,trivial⟩
  | truth f =>
    have hr := Nat.pow_le_pow_right (by decide : 0 < 2) degree
    refine ⟨⟨⟨?_,?_⟩,?_⟩,trivial⟩
    · simpa only [List.length_ofFn] using degree.trans (by omega : 3 ≤ U)
    · simpa only [boolRows,List.length_ofFn] using hr.trans h8
    · intro i hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      exact (lane N cell c edgeID portID v (order.symm j)).isLt.le.trans hs

/-- The sole box block has its original base, copy count, full cell stride and stored
factor list. Its expanded visit count is copies times the number of fine sites. -/
theorem directory_blocks (b : ℕ) :
    (directory N cell c siteID edgeID portID rules b).blocks =
      [⟨0,b,stride N cell c,factors N cell c siteID edgeID portID rules⟩] := rfl

/-- Number of expanded visits is exact for every copy count, including zero. -/
theorem directory_visitCount (b : ℕ) :
    (directory N cell c siteID edgeID portID rules b).visitCount =
      b*Fintype.card {v : N.Site // cell v = c} := by
  simp only [Directory.visitCount,directory_blocks,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero,factors,List.length_map,siteList_length]

set_option maxRecDepth 8000 in
/-- Static sweep size charges the one-copy factors only; copy repetition remains a
single public record. -/
theorem directory_boxMass (b : ℕ)
    (deg : ∀ v : {v : N.Site // cell v = c}, Fintype.card (CellBox.Lane N v.val) ≤ 3) :
    (directory N cell c siteID edgeID portID rules b).boxMass ≤
      5 + 360001*Fintype.card {v : N.Site // cell v = c} := by
  let vs := siteList N cell c siteID
  let fs := factors N cell c siteID edgeID portID rules
  have hh : (fs.map (fun f => 10000*f.staticMass)).sum ≤ 360000 * vs.length := by
    unfold fs factors
    rw [List.map_map]
    have hi := List.sum_le_sum (l := vs) (g := Function.const _ 360000)
      (fun v _ => Nat.mul_le_mul_left 10000 (rule_staticMass_le N cell c edgeID portID v
        (Fintype.equivFin _) (deg v) (rules v)))
    simp only [List.map_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at hi
    rw [Nat.mul_comm 360000]
    exact hi
  simp only [Directory.boxMass,sweepMass,directory_blocks,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero]
  change 4 + fs.length + (fs.map (fun f => 10000*f.staticMass)).sum + 1 ≤ _
  have hf : fs.length = vs.length := List.length_map _
  have hv : vs.length = Fintype.card {v : N.Site // cell v = c} := siteList_length N cell c siteID
  omega

/-- All original natural fields in the serialized directory, including headers of
empty boxes, meet the bound. -/
theorem directory_rawFields (b wires U : ℕ) (h8 : 8 ≤ U) (hb : b ≤ U) (hw : wires ≤ U)
    (hs : stride N cell c ≤ U) (hv : Fintype.card {v : N.Site // cell v = c} ≤ U)
    (deg : ∀ v : {v : N.Site // cell v = c}, Fintype.card (CellBox.Lane N v.val) ≤ 3)
    (hr : ∀ v, (rules v).reportBound U) :
    Packet.RawFields (directory N cell c siteID edgeID portID rules b) wires U := by
  refine ⟨hw,by simp [directory]; omega,?_,?_,?_⟩
  · intro fs hfs
    simp only [directory,List.mem_singleton] at hfs
    subst fs
    refine ⟨by simpa only [factors,List.length_map,siteList_length] using hv,?_⟩
    intro f hf
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hf
    exact rule_factorFields N cell c edgeID portID v (Fintype.equivFin _) (deg v) h8 hs (rules v) (hr v)
  · intro rec hrec
    simp only [directory,List.mem_singleton] at hrec
    subst rec
    exact ⟨trivial,Nat.zero_le _,Nat.zero_le _,hb,hs⟩
  · simp [directory]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridPadding.lean
section

/-! # Private zero factors for unused directed cable lanes

Padding is stored in the one-copy private site box. Each unused incident lane gets one
Boolean factor, at both endpoints of the public cable. This realizes the actual
`ChannelPacking.ZeroPad` constraint without exposing any private used-width field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPadding

open Crossing CellSparse
open scoped Classical
variable {D H : ℕ} {P Q : Type} {bits : P → ℕ} [Fintype Q] {N : Network D P bits}
variable {src dst : Q → N.Site} (packing : N.ChannelPacking src dst H) (v : N.Site)

/-- All local public cable bits, prior to dropping the privately used addresses. -/
abbrev LocalLane := {q : Q // src q = v ∨ dst q = v} × Fin H

/-- A padding test is needed precisely for a lane that carries no fine wire bit. -/
def unused (l : LocalLane (H := H) (src := src) (dst := dst) v) : Prop :=
  (l.1.val,l.2) ∉ Set.range packing.address

/-- Store a unary truth-table guard for the bit zero. -/
def zeroFactor (addr : ℕ) : Factor := .truth [addr] [true,false]

/-- The unary truth-table guard accepts exactly a false bit at its actual address. -/
theorem observe_zero (addr : ℕ) (bank : ℕ → Bool) (off copy : ℕ) :
    (zeroFactor addr).observe bank off copy = if bank (off+addr) then none else some (false,none) := by
  cases h : bank (off+addr) <;> simp [zeroFactor,Factor.observe,word,h]

/-- The privately stored padding portion of a single site's box. Only the bit
addresses, not the original fine wire directory, need to be read by the checker. -/
noncomputable def factors (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ) : List Factor :=
  ((Finset.univ.filter (unused packing v)).toList).map (fun l => zeroFactor (addr l))

/-- The concrete list of initial padding factors succeeds exactly when all unused bits
on all incident public cable words are zero. -/
theorem factors_pass (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ)
    (a : {q : Q // src q = v ∨ dst q = v} → Fin H → Bool)
    (bank : ℕ → Bool) (off copy : ℕ)
    (reads : ∀ l, bank (off+addr l) = a l.1 l.2) :
    ((factors packing v addr).all (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ q, packing.ZeroPad q.val (a q) := by
  simp only [List.all_eq_true, factors,List.mem_map,forall_exists_index,and_imp,Finset.mem_toList,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h q i hi
    have hh := h _ (q,i) hi rfl
    rw [observe_zero,reads] at hh
    cases hz : a q i <;> simp_all
  · rintro h _ l hu rfl
    rw [observe_zero,reads,h l.1 l.2 hu]
    rfl

/-- A sparse padding list requires at most one factor per local bit; every copy reuses
this list. A loop's two endpoint occurrences may share the same zero condition. -/
theorem factors_length_le (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ) :
    (factors packing v addr).length ≤ Fintype.card {q : Q // src q = v ∨ dst q = v} * H := by
  unfold factors
  rw [List.length_map,Finset.length_toList]
  exact Finset.card_filter_le .. |>.trans_eq (by simp [LocalLane])

/-- The packed grid's local tensor is exactly the result of checking the private
zero factors before reading the original table on its fine subwords. -/
theorem tables_eq {R : Type*} [CommSemiring R] (t : N.Tables R)
    (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ)
    (a : {q : Q // src q = v ∨ dst q = v} → Fin H → Bool)
    (x : ∀ p : {p : P // N.attach p = v}, Fin (bits p.val) → Bool)
    (bank : ℕ → Bool) (off copy : ℕ) (reads : ∀ l, bank (off+addr l) = a l.1 l.2) :
    packing.tables t v a x =
      if (factors packing v addr).all (fun f => (f.observe bank off copy).isSome) then
        Diagonal.CellEntries.unpackFactor packing t v a x else 0 := by
  have h := factors_pass packing v addr a bank off copy reads
  by_cases hp : ∀ q, packing.ZeroPad q.val (a q) <;>
    simp [Network.ChannelPacking.tables,Diagonal.CellEntries.unpackFactor,h,hp]

end Packing.GridPadding

end BorderVNP
end Computability
end OAI

end
