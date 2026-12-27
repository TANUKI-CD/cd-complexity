-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeISARowAccumDecoder
import OAI.Computability.BorderVNP.CubeISAHeaderDecodeReadout
import OAI.Computability.BorderVNP.PackedDirectoryLoop
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.TransmissionSenderCount
import OAI.Computability.BorderVNP.CubeISAOwnedVertexReadout
import OAI.Computability.BorderVNP.DiagonalRecordedApplicationTerm
import OAI.Computability.BorderVNP.BranchChartIndependent
import OAI.Computability.BorderVNP.DiagonalTallyOperandRead
import OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan
import OAI.Computability.BorderVNP.CubeGroupChargeBounds

-- OAI/Computability/BorderVNP/CubeISAHeaderSpelling.lean
section

/-! # The compact physical spelling of the cube declaration

The coordinate is followed by one fixed-width word for each genuine unordered
pair and cut. Dense lower-triangle entries consume no bits. The field positions
in this spelling are those used by the native decoder on the actual copy of
the common header, immediately following the geometry profile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA RoutingISA.CubeLengths TeamContraction.JointHeader VPVNP.BurstRAM

variable {n d cap w : ℕ}

/-- The little-endian word of one genuine symbol-pair entry at a dense index. -/
def field (f : Broadcast n d cap) (t : Fin (d*d*(n+1))) : Physical.Code (cap+1) :=
  let p := (entryOrder d (n+1)).symm t
  f.2 (Sym2.mk p.1.1 p.1.2) p.2

/-- Bits emitted at one dense index, with an empty block below the diagonal. -/
def chunk (f : Broadcast n d cap) (t : Fin (d*d*(n+1))) : List Bool :=
  if upper d (n+1) t.val then List.ofFn (field f t) else []

/-- The concatenation of the first `k` row-major entry chunks. -/
def rowBits (f : Broadcast n d cap) : ℕ → List Bool
  | 0 => []
  | k+1 => rowBits f k ++ if hk : k < d*d*(n+1) then chunk f ⟨k,hk⟩ else []

/-- Compact bit spelling of one raw cube broadcast. -/
def spelling (f : Broadcast n d cap) : List Bool :=
  List.ofFn f.1 ++ rowBits f (d*d*(n+1))

/-- The prefix bit length counts exactly the genuine upper-triangle fields. -/
theorem length_rowBits (f : Broadcast n d cap) (k : ℕ) (hk : k ≤ d*d*(n+1)) :
    (rowBits f k).length = fieldsBefore d (n+1) k * Nat.clog 2 (cap+1) := by
  induction k with
  | zero => simp [rowBits, fieldsBefore]
  | succ k ih =>
    have hlt : k < d*d*(n+1) := hk
    by_cases h : upper d (n+1) k <;> simp [rowBits,hlt,chunk,h,ih hlt.le,fieldsBefore,Nat.add_mul]

private theorem earlier {f : Broadcast n d cap} {k l : ℕ} (hkl : k ≤ l) {m : Memory w} {base : ℕ}
    (h : FlatAt m base (rowBits f l)) : FlatAt m base (rowBits f k) := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih h.left

private theorem ofFn_bit (hw : 0 < w) {m : Memory w} {source len : ℕ} {bits : Fin len → Bool}
    (h : FlatAt m source (List.ofFn bits)) (j : Fin len) :
    readings m (source+j.val) = (bits j).toNat := by
  have e := h ⟨j.val,by simp⟩
  change (m _).val = _
  rw [show m (source+j.val) = DiagonalResidueRAM.word w (bits j).toNat by simpa using e]
  exact DiagonalResidueRAM.word_val w _ ((Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow hw.ne'))

/-- Actual copied physical bits of the leading coordinate field. -/
theorem coordinate_bits (hw : 0 < w) {f : Broadcast n d cap} {m : Memory w} {source : ℕ}
    (h : FlatAt m source (spelling f)) (j : Fin (Nat.clog 2 (n+1))) :
    readings m (source+j.val) = (f.1 j).toNat :=
  ofFn_bit hw h.left j

/-- Actual copied physical bits of a row field, read by the native cursor. -/
theorem row_bits (hw : 0 < w) {f : Broadcast n d cap} {m : Memory w} {source : ℕ}
    (h : FlatAt m source (spelling f)) (t : Fin (d*d*(n+1))) (hu : upper d (n+1) t.val)
    (j : Fin (Nat.clog 2 (cap+1))) :
    readings m (fieldStart source d (n+1) (Nat.clog 2 (n+1)) (Nat.clog 2 (cap+1)) t.val+j.val) =
      (field f t j).toNat := by
  have hrows : FlatAt m (source+Nat.clog 2 (n+1)) (rowBits f (d*d*(n+1))) := by
    simpa only [List.length_ofFn] using (FlatAt.right (xs := List.ofFn f.1) (ys := rowBits f _) h)
  have hp := earlier (k := t.val+1) t.isLt hrows
  rw [rowBits, dite_eq_left t.isLt] at hp
  have hc := FlatAt.right hp
  simpa only [chunk,ite_eq_left hu,length_rowBits f t.val t.isLt.le,fieldStart] using ofFn_bit hw
    (show FlatAt m ((source+Nat.clog 2 (n+1))+(rowBits f t.val).length) (List.ofFn (field f t)) by
      simpa only [chunk,ite_eq_left hu] using hc) j

/-- The native unsigned decoder recovers exactly the corresponding raw code. -/
theorem read_bits {mem : ℕ → ℕ} {source limit : ℕ} {code : Physical.Code limit}
    (h : ∀ j, mem (source+j.val) = (code j).toNat) :
    (SelectorRead.decoded mem source (Nat.clog 2 limit)).val = readCode limit code := by
  have e : (fun j : Fin (Nat.clog 2 limit) => decide (mem (source+j.val) = 1)) = code := by
    funext j
    rw [h]
    cases code j <;> rfl
  simp only [SelectorRead.decoded,readCode,e]

/-- The dynamic bit decoder is reading the copied evaluation-mode header after
the geometry prefix and before the terminal subtotal fields. -/
theorem from_common_header {f : Broadcast n d cap} {m : Memory w} {base : ℕ} (geometry : List Bool)
    (claims : List (List Bool)) (extra : ℕ)
    (h : FlatAt m base (TeamContraction.JointHeader.padded
      (TeamContraction.JointHeader.spelling (geometry++spelling f) claims) extra)) :
    FlatAt m (base+1+geometry.length) (spelling f) := by
  have h₁ := FlatAt.left (xs := TeamContraction.JointHeader.spelling (geometry++spelling f) claims) h
  have h₂ : FlatAt m (base+1) ((geometry++spelling f)++claims.flatten) :=
    FlatAt.right (xs := [true]) h₁
  exact h₂.left.right

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderSpellingCard.lean
section

/-! # Completeness of the compact cube broadcast representation

Sorting an unordered symbol pair supplies one upper-triangle row. Thus
the compact stream has exactly one bit position per broadcast bit, and
all raw streams of its fixed length correspond bijectively to raw broadcasts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open RoutingISA RoutingISA.CubeLengths Physical Finset VPVNP.BurstRAM

variable {n d cap : ℕ}

/-- Dense indices in the upper triangle index exactly the unordered pairs
and all of their coordinate entries. -/
def upperEntries (d a : ℕ) : {k : Fin (d*d*a) // upper d a k.val} ≃ Sym2 (Fin d) × Fin a :=
  let group : {p : (Fin d × Fin d) × Fin a // p.1.1 ≤ p.1.2} ≃
      {st : Fin d × Fin d // st.1 ≤ st.2} × Fin a :=
    ⟨fun x => (⟨x.val.1,x.property⟩,x.val.2), fun x => ⟨(x.1.val,x.2),x.1.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  ((Equiv.subtypeEquiv (entryOrder d a).symm (fun k => upper_iff k)).trans group).trans
    (Sym2.sortEquiv.symm.prodCongr (Equiv.refl _))

private theorem fieldsBefore_sum (d a k : ℕ) :
    fieldsBefore d a k = ∑ j ∈ range k, if upper d a j then 1 else 0 := by
  induction k with
  | zero => simp [fieldsBefore]
  | succ k ih =>
    rw [fieldsBefore, sum_range_succ, ih]
    by_cases h : upper d a k <;> simp [h]

/-- There is one emitted field per cut for every unordered symbol pair, including diagonal pairs. -/
theorem fieldsBefore_last (d a : ℕ) :
    fieldsBefore d a (d*d*a) = Fintype.card (Sym2 (Fin d))*a := by
  rw [fieldsBefore_sum,← Fin.sum_univ_eq_sum_range]
  calc
    _ = (univ.filter fun k : Fin (d*d*a) => upper d a k.val).card := by simp
    _ = Fintype.card {k : Fin (d*d*a) // upper d a k.val} := (Fintype.card_subtype _).symm
    _ = _ := by simpa using Fintype.card_congr (upperEntries d a)

/-- Exact physical length, omitting unused square-table entries. -/
def length (n d cap : ℕ) : ℕ :=
  Nat.clog 2 (n+1) + Fintype.card (Sym2 (Fin d))*(n+1)*Nat.clog 2 (cap+1)

/-- Every raw broadcast uses the same physical length. -/
theorem spelling_length (f : Broadcast n d cap) : (spelling f).length = length n d cap := by
  simp [spelling,length,length_rowBits f _ le_rfl,fieldsBefore_last]

private theorem pack_flat (xs : List Bool) :
    TeamContraction.JointHeader.FlatAt (w := 1)
      (fun j => DiagonalResidueRAM.word 1 (xs[j]?.getD false).toNat) 0 xs := by
  intro i
  simp

/-- Equality of the compact input words recovers every raw bit of the original
broadcast, regardless of whether its encoded integers are in range. -/
theorem spelling_injective : Function.Injective (spelling (n := n) (d := d) (cap := cap)) := by
  intro f g eqn
  let m : Memory 1 := fun j => DiagonalResidueRAM.word 1 ((spelling f)[j]?.getD false).toNat
  have hf : TeamContraction.JointHeader.FlatAt m 0 (spelling f) := pack_flat _
  have hg : TeamContraction.JointHeader.FlatAt m 0 (spelling g) := eqn ▸ hf
  have bi : Function.Injective Bool.toNat := by decide
  apply Prod.ext
  · funext j
    exact bi (((coordinate_bits (by decide) hf j).symm).trans (coordinate_bits (by decide) hg j))
  · funext pair j bit
    let st := Sym2.sortEquiv pair
    let k := entryOrder d (n+1) (st.val,j)
    have hu : upper d (n+1) k.val := (upper_iff _).mpr (by simpa only [k,Equiv.symm_apply_apply] using st.property)
    have ef : field f k = f.2 pair j := by
      simp only [field,k,Equiv.symm_apply_apply]
      rw [show Sym2.mk st.val.1 st.val.2 = pair from Sym2.sortEquiv.symm_apply_apply pair]
    have eg : field g k = g.2 pair j := by
      simp only [field,k,Equiv.symm_apply_apply]
      rw [show Sym2.mk st.val.1 st.val.2 = pair from Sym2.sortEquiv.symm_apply_apply pair]
    have h := ((row_bits (by decide) hf k hu bit).symm).trans (row_bits (by decide) hg k hu bit)
    rw [ef,eg] at h
    exact bi h

/-- The compact spelling as a fixed-width physical Boolean bank. -/
def spellingWord (f : Broadcast n d cap) (j : Fin (length n d cap)) : Bool :=
  (spelling f)[j.val]'(by simpa only [spelling_length] using j.isLt)

/-- Raw broadcasts and fixed-length header segments correspond in both directions.
Consequently the compact encoding introduces no additional guessed bits. -/
noncomputable def wordEquiv (n d cap : ℕ) : Broadcast n d cap ≃ (Fin (length n d cap) → Bool) := by
  let e := spellingWord (n := n) (d := d) (cap := cap)
  apply Equiv.ofBijective e
  apply (Fintype.bijective_iff_injective_and_card e).mpr
  constructor
  · intro f g he
    apply spelling_injective
    apply List.ext_getElem (by simp [spelling_length])
    intro i hi _
    exact congrFun he ⟨i, by simpa only [spelling_length] using hi⟩
  · classical
    have dom : Fintype.card (Broadcast n d cap) =
        2^(Nat.clog 2 (n+1)) * (2^(Nat.clog 2 (cap+1)*(n+1)*Fintype.card (Sym2 (Fin d)))) := by
      simp only [Broadcast,Physical.Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_bool,← pow_mul]
    have cod : Fintype.card (Fin (length n d cap) → Bool) = 2^(length n d cap) := by simp
    rw [dom,cod,length,pow_add]
    congr 2
    ac_rfl

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteHeaderCapacity.lean
section

/-! # Capacity of the complete emitted common header

The native prefix consists of the branch bit, the reserved profile bits, the
upper-triangle cube declaration and the team subtotal fields. The actual
reader packet bounds its word width and the subtotal tail. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical TeamScales TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Filter

private theorem unordered_le_square (d : ℕ) : Fintype.card (Sym2 (Fin d)) ≤ d^2 := by
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
    Fintype.card_le_of_surjective (Sym2.mk (α := Fin d)).uncurry Sym2.mk_surjective

/-- Count the actual binary positions of the compact declaration using the
word width admitted by its native decoder. -/
theorem declaration_length_le_word (a d cap w : ℕ) (fit : cap < 2^w) :
    DeclarationBits.length a d cap ≤ Nat.clog 2 (a+1) + d^2*(a+1)*w := by
  have digit := Nat.clog_le_of_le_pow (show cap+1 ≤ 2^w from fit)
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_right _ (unordered_le_square d)) digit) _

/-- The exact common header used by evaluation, with an optional fixed zero tail. -/
def emittedHeader {a d cap teams dim reserve : ℕ} (profile : Fin reserve → Bool) (raw : Broadcast a d cap)
    (tally : ℕ) (claims : Fin teams → Fin dim → ℕ) (extra : ℕ) : List Bool :=
  JointHeader.padded (evaluation (List.ofFn profile ++ DeclarationBits.spelling raw) tally claims) extra

/-- All term-dependent bit values have the same declared physical width. -/
theorem emittedHeader_length {a d cap teams dim reserve : ℕ} (profile : Fin reserve → Bool)
    (raw : Broadcast a d cap) (tally : ℕ) (claims : Fin teams → Fin dim → ℕ) (extra : ℕ) :
    (emittedHeader profile raw tally claims extra).length =
      reserve + DeclarationBits.length a d cap + (1+teams*dim*tally+extra) := by
  simp only [emittedHeader,JointHeader.padded,List.length_append,List.length_replicate,evaluation_length,List.length_ofFn,DeclarationBits.spelling_length]
  omega

/-- The actual reference packet's bit allocation and subtotal-prefix estimate
also bound the machine word width, because the packet carries all extended
frame words. -/
theorem header_room_of_packet {w pin teams dim tally r rest : ℕ} (packet : ReferencePacket w pin)
    (room : packet.bits.length+rest+1+teams*(dim*tally) ≤ r) :
    w ≤ r ∧ 1+teams*dim*tally ≤ r := by
  have hw : w ≤ packet.bits.length := by
    rw [ReferencePacket.bits_length,ReferencePacket.offset]
    exact (Nat.le_mul_of_pos_right w (by omega)).trans (Nat.le_add_right _ _)
  rw [← Nat.mul_assoc] at room
  omega

/-- At each permitted length, the combined emitted bits fit the actual real
header budget for the links; the profile can use its full stated reservation. -/
def HeaderFitsAt (α : ℝ) (a n : ℕ) : Prop :=
  ∀ {r reserve teams dim tally extra w cap : ℕ}, 1 ≤ r →
    ((reserve+extra:ℕ):ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) → cap < 2^w → w ≤ r → 1+teams*dim*tally ≤ r →
    ∀ (profile : Fin reserve → Bool) (raw : Broadcast a (alphabet α n) cap) (claims : Fin teams → Fin dim → ℕ),
      ((emittedHeader profile raw tally claims extra).length:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ)

/-- A single threshold accommodates every admitted profile, cube declaration
and subtotal choice. The alphabet is the one the native label scan uses. -/
theorem eventually_emitted_headers (a : ℕ) {α : ℝ} (pos : 0 < α) (small : 8*α ≤ 19/20) :
    ∀ᶠ n : ℕ in atTop, HeaderFitsAt α a n := by
  let C := Nat.clog 2 (a+1)+(a+1)+2
  filter_upwards [eventually_labelCount_power pos 1 2,
    TeamScales.eventually_rpow_gap (by norm_num : (19/20:ℝ) < 24/25) C,eventually_ge_atTop 1]
    with n labels gap hn
  intro r reserve teams dim tally extra w cap hr profileFit capFit word subtotal profile raw claims
  let M := (n:ℝ)^(19/20:ℝ)
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Mone : 1 ≤ M := Real.one_le_rpow nn (by norm_num)
  have room : 1 ≤ (r:ℝ)*M := one_le_mul_of_one_le_of_one_le rr Mone
  have sq : ((alphabet α n:ℕ):ℝ)^2 ≤ M := by
    have h : ((alphabet α n:ℕ):ℝ)^2 ≤ (n:ℝ)^(8*α) := by
      simpa only [labelCount,pow_one,Nat.cast_one,Nat.cast_ofNat,mul_one,show 4*α*2=8*α by ring] using labels
    exact h.trans (Real.rpow_le_rpow_of_exponent_le nn small)
  have declared := declaration_length_le_word a (alphabet α n) cap w capFit
  have decl : (DeclarationBits.length a (alphabet α n) cap:ℝ) ≤
      (Nat.clog 2 (a+1):ℝ) + ((alphabet α n:ℕ):ℝ)^2*((a+1:ℕ):ℝ)*(w:ℝ) := by exact_mod_cast declared
  have cut : (DeclarationBits.length a (alphabet α n) cap:ℝ) ≤
      ((Nat.clog 2 (a+1):ℝ)+((a+1:ℕ):ℝ))*((r:ℝ)*M) := by
    have ww : (w:ℝ) ≤ r := by exact_mod_cast word
    calc
      _ ≤ _ := decl
      _ ≤ (Nat.clog 2 (a+1):ℝ)*((r:ℝ)*M) + M*((a+1:ℕ):ℝ)*r := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) room
      _ = _ := by ring
  have tail : ((1+teams*dim*tally:ℕ):ℝ) ≤ (r:ℝ)*M :=
    (show ((1+teams*dim*tally:ℕ):ℝ) ≤ (r:ℝ) by exact_mod_cast subtotal).trans
      (le_mul_of_one_le_right (by positivity) Mone)
  rw [emittedHeader_length]
  push_cast only [Nat.cast_add] at profileFit cut tail ⊢
  have sum : (reserve:ℝ) + (DeclarationBits.length a (alphabet α n) cap:ℝ) +
      ((1:ℝ)+(teams*dim*tally:ℕ)+extra) ≤ (C:ℝ)*(r*M) := by
    dsimp only [C]; push_cast
    dsimp only [M] at *
    push_cast at *
    nlinarith only [profileFit,cut,tail]
  calc
    _ ≤ (C:ℝ)*(r*M) := by simpa only [Nat.cast_one,Nat.cast_mul] using sum
    _ = (r:ℝ)*(C*M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (by positivity)

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALengthVerified.lean
section

/-! # Distributed declaration checks with untrusted public totals

Each pair can verify its own row. The common public scan checks the natural
column sums of all advertised rows, including padding, before it checks the
minimum. Therefore any tuple of passing local checks and any passing public
check force the unique physical declaration and every auxiliary total word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM VPVNP.MotifBase Cube Cube.Physical Finset

variable {n d blocks K h : ℕ}

/-- The physical row-major column sum counts each unordered row exactly once. -/
theorem StoredRows.column_sum {l : Layout} {mem : ℕ → ℕ} {rows : Sym2 (Fin d) → Fin (n+1) → ℕ}
    (image : StoredRows mem l.claimed rows) (dim : l.coordinates = n+1) (j : Fin (n+1)) :
    columnPrefix l mem j.val (d*d) = ∑ r, rows r j := by
  classical
  let sorted (p : Fin d × Fin d) := p.1 ≤ p.2
  let value (p : Fin d × Fin d) := rows (Sym2.mk p.1 p.2) j
  let rowValue (k : Fin (d*d)) := mem (l.claimed+(k.val*l.coordinates+j.val))
  have hit (p : Fin d × Fin d) : rowValue (finProdFinEquiv p) =
      if sorted p then value p else 0 := by
    have offset : (entryOrder d (n+1) (p,j)).val = (finProdFinEquiv p).val*l.coordinates+j.val := by
      rw [dim]
      change j.val + (n+1)*(finProdFinEquiv p).val = (finProdFinEquiv p).val*(n+1)+j.val
      ac_rfl
    simpa only [rowValue,← offset] using image p.1 p.2 j
  calc
    columnPrefix l mem j.val (d*d) = ∑ k, rowValue k :=
      (Fin.sum_univ_eq_sum_range (fun k => mem (l.claimed+(k*l.coordinates+j.val))) (d*d)).symm
    _ = ∑ p, rowValue (finProdFinEquiv p) := (Equiv.sum_comp finProdFinEquiv rowValue).symm
    _ = ∑ p, if sorted p then value p else 0 := sum_congr rfl (fun p _ => hit p)
    _ = ∑ p : {p // sorted p}, value p.val := by
      rw [← sum_filter, sum_subtype (p := sorted) (univ.filter sorted) (fun _ => by simp) value]
    _ = ∑ r, rows r j := Fintype.sum_equiv Sym2.sortEquiv.symm _ _ fun _ => rfl

/-- Public acceptance pins every auxiliary total word to the actual declared
column sum, and selects the exact first minimum of these mathematical sums. -/
theorem public_iff {l : Layout} {mem : ℕ → ℕ} {D : LengthDeclaration n d}
    (stored : StoredRows mem l.claimed D.2) (dim : l.coordinates = n+1) (index : l.chosen = D.1.val) :
    ColumnsAgree l mem (d*d) ∧ Least l mem ↔
      (∀ j : Fin (n+1), mem (l.totals+j.val) = ∑ r, D.2 r j) ∧
      D.1 = firstMinimum (fun j => ∑ r, D.2 r j) := by
  have col : ColumnsAgree l mem (d*d) ↔ ∀ j : Fin (n+1), mem (l.totals+j.val) = ∑ r, D.2 r j := by
    constructor
    · intro ok j
      exact (ok j.val (by rw [dim]; exact j.isLt)).trans (stored.column_sum dim j)
    · intro ok j hj
      let k : Fin (n+1) := ⟨j,dim ▸ hj⟩
      exact (ok k).trans (stored.column_sum dim k).symm
  rw [col,least_iff_first l mem dim,index,Fin.val_inj]
  constructor <;> rintro ⟨table,i⟩ <;> refine ⟨table,?_⟩ <;>
    simpa only [table] using i

/-- Check the columns and minimum on the common declaration, and the actual
pair rows on the recomputed selector data. -/
def verified : RoutingISA.Code := .seq rows publicMinimum

/-- All local rows and the global declaration pass precisely when the paper's
predicate passes and the auxiliary totals equal its forced column sums. This
statement imposes no assumption on the values of the supplied total words. -/
theorem verified_run {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (regs : Bank w) (m : Memory w) (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (fit : Fits w (readings pub) (readings m))
    (shape : (layout (readings pub) (readings m)).entries = d*d*(n+1))
    (dim : (layout (readings pub) (readings m)).coordinates = n+1)
    (index : (layout (readings pub) (readings m)).chosen = D.1.val)
    (actual : StoredRows (readings m) (layout (readings pub) (readings m)).actual
      (Cube.subtotals itemRow (crossCount b s select) D.1))
    (declared : StoredRows (readings m) (layout (readings pub) (readings m)).claimed D.2) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac verified regs m
      (rowSetup.slots + d*d*(n+1)*(rowBody.slots+1)+1 +
        (columnSetup.slots+(n+1)*(columnCost (d*d)+1)+1 +
          (minSetup.slots+pivot.slots+(n+1)*(minBody.slots+1)+2)))
      (passesLengths b s select D ∧ ∀ j : Fin (n+1), readings m (l.totals+j.val) = ∑ r, D.2 r j)
      (Kept (readings regs) (readings m)) := by
  let l := layout (readings pub) (readings m)
  have row : RowsAgree l (readings m) ↔ ∀ r j, D.2 r j = Cube.subtotals itemRow (crossCount b s select) D.1 r j :=
    rowsAgree_iff l (readings m) shape actual declared
  have stage (t : Bank w) (mt : Memory w) (kept : Kept (readings regs) (readings m) (.ofWords t mt)) := by
    have hm : readings mt = readings m := kept.1
    have shape' : (layout (readings pub) (readings mt)).entries =
        d*d*(layout (readings pub) (readings mt)).coordinates := by rw [hm,shape,dim]
    have pos : 0 < (layout (readings pub) (readings mt)).coordinates := by rw [hm,dim]; omega
    have run := publicMinimum_run (mac := mac) t mt (hm ▸ fit) (d*d) shape' pos
    refine run.mono (ok' := ColumnsAgree l (readings m) (d*d) ∧ Least l (readings m))
      (Q := Kept (readings regs) (readings m))
      (cost' := columnSetup.slots+(n+1)*(columnCost (d*d)+1)+1 +
          (minSetup.slots+pivot.slots+(n+1)*(minBody.slots+1)+2))
      (by rw [hm,dim]) (by rw [hm]) ?_
    intro z hz
    exact ⟨hz.1.trans hm,fun j hj => (hz.2 j hj).trans (kept.2 j hj)⟩
  apply ((rows_run regs m fit).seq stage).mono (by rw [shape]) ?_ (fun _ hp => hp)
  rw [row,public_iff declared dim index]
  change (_ ∧ (_ ∧ _)) ↔ (_ ∧ _) ∧ _
  tauto

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderBroadcast.lean
section

/-! # The native common-header decoder computes the physical cube broadcast

Each field value below is the formal little-endian value in the manuscript's
raw declaration. The bounds checked by the machine accept every passing raw
declaration. Dense claimed rows and every column total have their mathematical
values after the ordinary word program, including empty or zero-valued fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA VPVNP.BurstRAM TeamContraction.JointHeader

variable {n d cap w : ℕ}

/-- Instantiate the native layout with the fixed widths of the physical cube broadcast. -/
def layout (n d cap header source dense totals : ℕ) : HeaderDecode.Layout :=
  ⟨header,source,d,n+1,Nat.clog 2 (n+1),Nat.clog 2 (cap+1),cap,dense,totals⟩

/-- The source fields are binary, and the only additional native input tests
are the legal ranges for the grouping coordinate and for the actual row words. -/
theorem valid_iff {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f)) :
    HeaderDecode.Valid (layout n d cap header source dense totals) (readings m) ↔
      readCode (n+1) f.1 < n+1 ∧ ∀ r j, readCode (cap+1) (f.2 r j) < cap+1 := by
  let l := layout n d cap header source dense totals
  have coord := read_bits (coordinate_bits hw hs)
  have check (k : Fin (d*d*(n+1))) (h : upper d (n+1) k.val) :
      SelectorRead.Valid (readings m) (l.start k.val) l.rw (cap+1) ↔ readCode (cap+1) (field f k) < cap+1 := by
    have digits := row_bits hw hs k h
    have hd := read_bits digits
    exact ⟨fun ok => hd ▸ ok.2, fun hr =>
      ⟨fun j hj => (digits ⟨j,hj⟩).trans_lt (Nat.lt_succ_of_le (Bool.toNat_le _)), hd.symm ▸ hr⟩⟩
  constructor
  · rintro ⟨hc,hr⟩
    refine ⟨coord ▸ hc.2, fun pair j => ?_⟩
    let st := Sym2.sortEquiv pair
    let k := CubeLengths.entryOrder d (n+1) (st.val,j)
    have h : upper d (n+1) k.val := (upper_iff _).mpr (by simpa [k] using st.property)
    have hh := (check k h).mp (hr k.val k.isLt h)
    simpa only [field,k,Equiv.symm_apply_apply,show Sym2.mk st.val.1 st.val.2 = pair from
      Sym2.sortEquiv.symm_apply_apply pair] using hh
  · rintro ⟨hc,hr⟩
    exact ⟨⟨fun j hj => (coordinate_bits hw hs ⟨j,hj⟩).trans_lt (Nat.lt_succ_of_le (Bool.toNat_le _)),
      coord.symm ▸ hc⟩, fun k hk h => (check ⟨k,hk⟩ h).mpr (hr _ _)⟩

/-- The row values of the decoder's actual shared-memory image agree with
all of the compact input words, with canonical zero padding below the diagonal. -/
theorem final_rows {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f))
    (apart : dense+d*d*(n+1) ≤ totals ∨ totals+(n+1) ≤ dense) :
    let l := layout n d cap header source dense totals
    CubeLengths.StoredRows (l.finalImage (readings m)) dense (fun r j => readCode _ (f.2 r j)) := by
  intro l a b j
  let k := CubeLengths.entryOrder d (n+1) ((a,b),j)
  change l.finalImage (readings m) (l.dense+k.val) = _
  rw [l.finalEntry (readings m) k.isLt apart]
  have hu : upper d (n+1) k.val ↔ a ≤ b := by simpa only [k,Equiv.symm_apply_apply] using upper_iff k
  by_cases hab : a ≤ b
  · have h := hu.mpr hab
    have he := read_bits (row_bits hw hs k h)
    change (if upper d (n+1) k.val then _ else 0) = if a ≤ b then _ else _
    rw [ite_eq_left h, ite_eq_left hab]
    simpa only [l,layout,HeaderDecode.Layout.start,field,k,Equiv.symm_apply_apply] using he
  · change (if upper d (n+1) k.val then _ else 0) = if a ≤ b then _ else _
    rw [ite_eq_right (mt hu.mp hab),ite_eq_right hab]

/-- The columns built by the word program are the genuine sums over unordered
physical row declarations, counted once even on the diagonal. -/
theorem final_totals {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f))
    (apart : dense+d*d*(n+1) ≤ totals ∨ totals+(n+1) ≤ dense) (j : Fin (n+1)) :
    let l := layout n d cap header source dense totals
    l.finalImage (readings m) (totals+j.val) = ∑ r, readCode _ (f.2 r j) := by
  intro l
  let z : CubeLengths.Layout := ⟨0,dense,l.entries,totals,n+1,0⟩
  have col := (final_rows header source dense totals hw hs apart).column_sum (l := z) rfl j
  change l.finalImage (readings m) (l.totals+j.val) = _
  rw [l.finalTotal (readings m) j.isLt,← col]
  apply Finset.sum_congr rfl
  intro k hk
  have lt : k*(n+1)+j.val < l.entries := by
    have h := Finset.mem_range.mp hk
    change k < d*d at h
    change k*(n+1)+j.val < (d*d)*(n+1)
    exact (Nat.add_lt_add_left j.isLt _).trans_le (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (n+1) h)
  exact (l.finalEntry (readings m) lt apart).symm

/-- A physically passing declaration always meets the native decoder's range
tests, because its entries are bounded by the actual column widths. -/
theorem valid_of_passing {blocks B K h s : ℕ} (select : Packet n d blocks → Selector n K h)
    (f : Broadcast n d (declarationCap n d blocks B h s)) (hf : passesBroadcast B s select f)
    (header source dense totals : ℕ) (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f)) :
    HeaderDecode.Valid (layout n d (declarationCap n d blocks B h s) header source dense totals) (readings m) := by
  apply (valid_iff header source dense totals hw hs).mpr
  obtain ⟨i,hi,hr⟩ := hf
  exact ⟨hi ▸ i.isLt,fun r j => Nat.lt_succ_of_le
    ((declared_entry_le B s select _ hr r j).trans (cutWidth_le_cap B s select j))⟩

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderBroadcastRun.lean
section

/-! # Physical execution of the compact cube header parser

The mode bit, geometry profile, and previous saved common-header copy fix the
source addresses. On a physical broadcast segment the native decoder rejects
precisely the out-of-range fields. Every returned row and total is read from
the shared memory produced by the actual ordinary team instruction sequence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA VPVNP.BurstRAM TeamContraction.JointHeader

variable {n d cap w : ℕ}

/-- Execute the parser on the actual copied common header. The native test
accepts exactly the legal raw coordinate and entry values, and its concrete
memory image supplies the physical declaration arrays and their sums. -/
theorem program_from_copy (f : Broadcast n d cap) (geometry : List Bool) (claims : List (List Bool))
    (extra header saved dense totals : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w)
    (copied : FlatAt m saved (TeamContraction.JointHeader.padded
      (TeamContraction.JointHeader.spelling (geometry++spelling f) claims) extra)) :
    let source := saved+1+geometry.length
    let l := layout n d cap header source dense totals
    0 < w → HeaderDecode.Fits l w → HeaderDecode.AtFrame l (readings pub) (readings m) →
      (pub 0).val+63 < 2^w → header+12 < 2^w → totals+(n+1) ≤ 2^w →
      (dense+l.entries ≤ totals ∨ totals+(n+1) ≤ dense) →
      (header+5 < totals ∨ totals+(n+1) ≤ header+5) → d*d*cap < 2^w →
      TestRun pub mac HeaderDecode.program r m (HeaderDecode.cost l + HeaderTotals.cost (n+1) (d*d))
        (readCode (n+1) f.1 < n+1 ∧ ∀ pair j, readCode (cap+1) (f.2 pair j) < cap+1)
        (fun z => z.mem = l.finalImage (readings m) ∧ z.mem (header+5) = readCode (n+1) f.1 ∧
          CubeLengths.StoredRows z.mem dense (fun pair j => readCode (cap+1) (f.2 pair j)) ∧
          ∀ j : Fin (n+1), z.mem (totals+j.val) = ∑ pair, readCode (cap+1) (f.2 pair j)) := by
  intro source l hw fit atFrame primary head dst apart different sum
  have raw : FlatAt m source (spelling f) := from_common_header geometry claims extra copied
  apply (HeaderDecode.program_run (mac := mac) l r m fit atFrame primary head dst apart sum).mono le_rfl
    (valid_iff header source dense totals hw raw)
  intro z image
  rw [image]
  exact ⟨rfl,(l.finalCoordinate _ fit.different different).trans (read_bits (coordinate_bits hw raw)),
    final_rows header source dense totals hw raw apart,final_totals header source dense totals hw raw apart⟩

/-- Only the paper's unique passing raw word can represent a successful cube
length declaration. Conversely that word gives a successful length declaration. -/
theorem word_passes_iff {blocks B K h s : ℕ} (select : Packet n d blocks → Selector n K h)
    (raw : Fin (length n d (declarationCap n d blocks B h s)) → Bool) :
    passesBroadcast B s select ((wordEquiv n d _).symm raw) ↔
      raw = spellingWord (broadcast B s select) := by
  rw [passesBroadcast_iff,Equiv.symm_apply_eq]
  rfl

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamPublicMinimumReturn.lean
section

/-! # Recovering the advertised minimum and every total from a public return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CubeLengths Cube.Physical VPVNP.BurstRAM

/-- A returned public verifier forces the advertised first minimum and the exact sum
in each physical totals cell, including when the incoming totals were untrusted. -/
theorem publicMinimum_return {w n d : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {es t mt} (decl : LengthDeclaration n d)
    (run : Runs pub mac publicMinimum r m es t mt) (fit : Fits w (readings pub) (readings m))
    (shape : (layout (readings pub) (readings m)).entries = d*d*(n+1))
    (dim : (layout (readings pub) (readings m)).coordinates = n+1)
    (index : (layout (readings pub) (readings m)).chosen = decl.1.val)
    (table : StoredRows (readings m) (layout (readings pub) (readings m)).claimed decl.2) :
    decl.1 = firstMinimum (fun j => ∑ row, decl.2 row j) ∧
      ∀ j : Fin (n+1), readings m ((layout (readings pub) (readings m)).totals+j.val) = ∑ row, decl.2 row j := by
  have checked := ((publicMinimum_run (mac := mac) r m fit (d*d) (by rw [dim,shape])
    (by rw [dim]; omega)).sound run).1
  exact ((public_iff table dim index).mp checked).symm

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeVisits.lean
section

/-! # The actual packet and vertex ordinals of a native team directory

Strict grouping rows enumerate dense successful packet-trial ranks followed
by the local half-cube vertex rank. The team's square traversal keeps exactly
the directed rows whose first symbol it owns. A co-located pair visits the
two disjoint half-cubes in their corresponding ordered rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeVisits

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Physical.VertexIndex RoutingISA.OwnedVertex
open scoped Classical

variable {n d : ℕ}

/-- Number of successfully decoded packet trials on a strict symbol pair. -/
def packets (n d blocks : ℕ) := 2*blocks*(d.choose 2)^n

/-- Chronological dense packet rank of the executable row, in both directions. -/
noncomputable def packet (axis : Fin (n+1)) (pair : Symbols d) (blocks : ℕ) :
    Fin (packets n d blocks) ≃ {p : Packet n d blocks // p.1.1 axis=pair} :=
  (densePacketEquiv axis pair).symm.trans (packetRowEquiv axis pair)

private def vertexPair (axis : Fin (n+1)) (high : Bool) {blocks : ℕ} (p : Packet n d blocks) (j : Fin (2^n)) :=
  (p,(owned p axis high j).val)

private noncomputable def atPair (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (xy : Fin (packets n d blocks) × Fin (2^n)) :=
  vertexPair axis high (packet axis pair blocks xy.1).val xy.2

/-- The emitted triple at a fixed compact packet/vertex rank. -/
noncomputable def atRank (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (i : Fin (packets n d blocks * 2^n)) : Packet n d blocks × Vertex (n+1) :=
  atPair axis pair high blocks (finProdFinEquiv.symm i)

private theorem at_coordinates (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (x : Fin (packets n d blocks)) (u : Fin (2^n)) :
    atRank axis pair high blocks (finProdFinEquiv (x,u)) = vertexPair axis high (packet axis pair blocks x).val u := by
  unfold atRank
  rw [Equiv.symm_apply_apply]
  rfl

/-- The exact fixed-length list appended by the strict native vertex emitter. -/
noncomputable def row (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ) :
    List (Packet n d blocks × Vertex (n+1)) := List.ofFn (atRank axis pair high blocks)

/-- Recover the genuine local rank from a packet and vertex in this directed row. -/
noncomputable def rank (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (p : Packet n d blocks) (v : Vertex (n+1)) (hp : p.1.1 axis = pair)
    (hv : vertexLabel p v axis = groupSymbol p axis high) : Fin (packets n d blocks * 2^n) :=
  finProdFinEquiv ((packet axis pair blocks).symm ⟨p,hp⟩,(owned p axis high).symm ⟨v,hv⟩)

private theorem at_rank (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (p : Packet n d blocks) (v : Vertex (n+1)) (hp : p.1.1 axis = pair)
    (hv : vertexLabel p v axis = groupSymbol p axis high) :
    atRank axis pair high blocks (rank axis pair high blocks p v hp hv) = (p,v) := by
  unfold rank
  rw [at_coordinates,(packet axis pair blocks).apply_symm_apply,vertexPair,(owned p axis high).apply_symm_apply]

/-- This local list contains the true vertex exactly on its packet's grouping
pair and the selected side, regardless of the orientation bit. -/
theorem mem_row (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ row axis pair high blocks ↔ pv.1.1.1 axis=pair ∧ vertexLabel pv.1 pv.2 axis=groupSymbol pv.1 axis high := by
  rw [row,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    let parts := finProdFinEquiv.symm i
    let p := packet axis pair blocks parts.1
    exact ⟨p.property,(owned p.val axis high parts.2).property⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨_,at_rank axis pair high blocks pv.1 pv.2 h₁ h₂⟩

theorem row_nodup (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ) :
    (row axis pair high blocks).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j hij
  -- Reindex the source indices by the actual product order used by the loop.
  obtain ⟨i',rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j',rfl⟩ := finProdFinEquiv.surjective j
  rcases i' with ⟨x,u⟩; rcases j' with ⟨y,v⟩
  rw [at_coordinates,at_coordinates] at hij
  simp only [vertexPair,Prod.mk.injEq] at hij
  obtain ⟨px,pv⟩ := hij
  obtain rfl : x=y := (packet axis pair blocks).injective (Subtype.ext px)
  obtain rfl : u=v := (owned _ axis high).injective (Subtype.ext pv)
  rfl

/-- The unique ordered grouping pair assigned to the given packet vertex. -/
def key (axis : Fin (n+1)) {blocks : ℕ} (pv : Packet n d blocks × Vertex (n+1)) : Fin d × Fin d :=
  if cornerBits pv.1 pv.2 axis then (pv.1.1.1 axis).val.swap else (pv.1.1.1 axis).val

theorem key_fst (axis : Fin (n+1)) {blocks : ℕ} (pv : Packet n d blocks × Vertex (n+1)) :
    (key axis pv).1 = vertexLabel pv.1 pv.2 axis := by simp [key,vertexLabel]; split <;> rfl

private theorem key_pair (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) {blocks : ℕ}
    (pv : Packet n d blocks × Vertex (n+1)) :
    key axis pv = (if high then pair.val.swap else pair.val) ↔
      pv.1.1.1 axis=pair ∧ vertexLabel pv.1 pv.2 axis = groupSymbol pv.1 axis high := by
  let z := pv.1.1.1 axis
  change (if cornerBits pv.1 pv.2 axis then z.val.swap else z.val) = (if high then pair.val.swap else pair.val) ↔
    z=pair ∧ (if cornerBits pv.1 pv.2 axis then z.val.2 else z.val.1) = (if high then z.val.2 else z.val.1)
  have zlt := z.property
  have plt := pair.property
  cases hb : cornerBits pv.1 pv.2 axis <;> cases high <;> simp only [Bool.false_eq_true,ite_false,ite_true, and_true]
  · exact Subtype.val_inj
  · constructor
    · intro e
      have bad := congrArg (fun v : Fin d × Fin d => v.1<v.2) e
      change (z.val.1 < z.val.2) = (pair.val.2 < pair.val.1) at bad
      exact (plt.not_gt (bad.mp zlt)).elim
    · exact fun hh => (zlt.ne hh.2).elim
  · constructor
    · intro e
      have bad := congrArg (fun v : Fin d × Fin d => v.1<v.2) e
      change (z.val.2 < z.val.1) = (pair.val.1 < pair.val.2) at bad
      exact (zlt.not_gt (bad.mpr plt)).elim
    · exact fun hh => (zlt.ne hh.2.symm).elim
  · exact Prod.swap_injective.eq_iff.trans Subtype.val_inj

/-- The actual two possible strict emitter roles, with no vertices on a diagonal row. -/
noncomputable def orderedRow (axis : Fin (n+1)) (blocks : ℕ) (lo hi : Fin d) : List (Packet n d blocks × Vertex (n+1)) :=
  if h : lo<hi then row axis ⟨(lo,hi),h⟩ false blocks
  else if h : hi<lo then row axis ⟨(hi,lo),h⟩ true blocks else []

/-- Each emitted vertex has precisely this ordered pair of grouping symbols. -/
theorem mem_orderedRow (axis : Fin (n+1)) (blocks : ℕ) (lo hi : Fin d)
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ orderedRow axis blocks lo hi ↔ key axis pv = (lo,hi) := by
  rcases lt_trichotomy lo hi with less | rfl | greater
  · rw [orderedRow,dite_eq_left less,mem_row]
    exact (key_pair axis ⟨(lo,hi),less⟩ false pv).symm
  · simp only [orderedRow,lt_self_iff_false,dite_false,List.not_mem_nil,false_iff]
    intro h
    have diff : (key axis pv).1 ≠ (key axis pv).2 := by
      unfold key; split
      · exact (pv.1.1.1 axis).property.ne.symm
      · exact (pv.1.1.1 axis).property.ne
    exact diff ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  · rw [orderedRow,dite_eq_right greater.not_gt,dite_eq_left greater,mem_row]
    exact (key_pair axis ⟨(hi,lo),greater⟩ true pv).symm

private theorem ordered_nodup (axis : Fin (n+1)) (blocks : ℕ) (lo hi : Fin d) :
    (orderedRow axis blocks lo hi).Nodup := by unfold orderedRow; split <;> first | exact row_nodup .. | (split <;> first | exact row_nodup .. | exact List.nodup_nil)

end FiniteEvaluator.CubeVisits

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeVisitTeams.lean
section

/-! # The full cube product from actual ordered team vertex lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeVisits

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.VertexIndex
open FiniteDiagonal
open scoped Classical BigOperators


variable {n d : ℕ} {Team : Type*} [DecidableEq Team]

/-- The row appended at a true square-table ordinal when the team owns the first symbol. -/
noncomputable def teamRow (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) (q : Fin (d*d)) :
    List (Packet n d blocks × Vertex (n+1)) :=
  let v := TeamRows.pairAt d q
  if owner v.1=t then orderedRow axis blocks v.1 v.2 else []

/-- The exact list of vertices written by the team scan in successive directed row order. -/
noncomputable def teamList (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) :
    List (Packet n d blocks × Vertex (n+1)) :=
  (List.finRange (d*d)).flatMap (teamRow axis blocks owner t)

theorem mem_teamRow (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) (q : Fin (d*d))
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ teamRow axis blocks owner t q ↔ key axis pv=TeamRows.pairAt d q ∧ owner (TeamRows.pairAt d q).1=t := by
  by_cases h : owner (TeamRows.pairAt d q).1=t <;> simp [teamRow,h,mem_orderedRow]

/-- The list is exhaustive on the true grouping-symbol ownership fiber. -/
theorem mem_teamList (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team)
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ teamList axis blocks owner t ↔ owner (vertexLabel pv.1 pv.2 axis)=t := by
  simp only [teamList,List.mem_flatMap,List.mem_finRange,true_and,mem_teamRow]
  constructor
  · rintro ⟨q,keyEq,who⟩
    rwa [← keyEq,key_fst] at who
  · intro who
    let q := finProdFinEquiv (key axis pv)
    have keyEq : key axis pv=TeamRows.pairAt d q := (finProdFinEquiv.symm_apply_apply (key axis pv)).symm
    exact ⟨q,keyEq,by rwa [← keyEq,key_fst]⟩

/-- A packet vertex cannot reappear in a different directed row or at a different
dense rank in the same row. This includes the co-located case. -/
theorem teamList_nodup (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) :
    (teamList axis blocks owner t).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun q _ => ?_,(List.nodup_finRange (d*d)).imp ?_⟩
  · by_cases h : owner (TeamRows.pairAt d q).1=t
    · simpa only [teamRow,h,ite_true] using ordered_nodup axis blocks (TeamRows.pairAt d q).1 (TeamRows.pairAt d q).2
    · simp [teamRow,h]
  · intro q r ne
    exact List.disjoint_left.mpr fun pv hq hr => ne (finProdFinEquiv.symm.injective
      (((mem_teamRow ..).mp hq).1.symm.trans ((mem_teamRow ..).mp hr).1))

/-- The emitted ordinal is a bijective numbering of the true owned vertex fiber. -/
noncomputable def teamEquiv (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) :
    Fin (teamList axis blocks owner t).length ≃ {pv : Packet n d blocks × Vertex (n+1) // owner (vertexLabel pv.1 pv.2 axis)=t} := by
  let xs := teamList axis blocks owner t
  let f (j : Fin xs.length) : {pv : Packet n d blocks × Vertex (n+1) // owner (vertexLabel pv.1 pv.2 axis)=t} :=
    ⟨xs.get j,(mem_teamList ..).mp (List.get_mem xs j)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    exact (teamList_nodup axis blocks owner t).injective_get (congrArg Subtype.val h)
  · intro pv
    obtain ⟨j,hj⟩ := List.get_of_mem ((mem_teamList axis blocks owner t pv.val).mpr pv.property)
    exact ⟨j,Subtype.ext hj⟩

/-- Product over the genuine distributed directory, preserving every field entry
at the packet and vertex reached by its true native scan ordinal. -/
theorem team_product [Fintype Team] {R : Type*} [CommMonoid R]
    (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (val : Packet n d blocks × Vertex (n+1) → R) :
    (∏ t : Team, ∏ j : Fin (teamList axis blocks owner t).length, val ((teamList axis blocks owner t).get j)) =
      ∏ pv : Packet n d blocks × Vertex (n+1), val pv := by
  refine Eq.trans (Finset.prod_congr rfl (fun t _ => (teamEquiv axis blocks owner t).prod_comp (fun pv => val pv.val))) ?_
  exact Fintype.prod_fiberwise (fun pv : Packet n d blocks × Vertex (n+1) => owner (vertexLabel pv.1 pv.2 axis)) val

variable {b h K s D blocks : ℕ} {F Sing : Type*} [CommRing F] [Fintype Team]

/-- The scalar actually stored for each owned visit at a fully assigned post-cube term. -/
def selected (entry : TableEntry n b h K s → F) (a : CubeTerm (Packet n d blocks) Sing n b h K s D)
    (pv : Packet n d blocks × Vertex (n+1)) : F :=
  entry (Tally.packetEntry D b s (a.2.2.1 pv.1) pv.2 (a.2.1 pv.1) (a.2.2.2 pv.1))

/-- On the actual selected cube term, the native team products are exactly all the
selected vertex-table factors. The axis and owner can be the public greedy allocation
computed from this term's selectors. -/
theorem cube_product (axis : Fin (n+1)) (owner : Fin d → Team) (entry : TableEntry n b h K s → F)
    (a : CubeTerm (Packet n d blocks) Sing n b h K s D) :
    (∏ t : Team, ∏ j : Fin (teamList axis blocks owner t).length, selected entry a ((teamList axis blocks owner t).get j)) =
      cubeTermWeight (fun _ => entry) (fun _ _ => 1) a := by
  rw [team_product,Fintype.prod_prod_type]
  simp only [cubeTermWeight,one_mul]
  rfl

end FiniteEvaluator.CubeVisits

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowPrime.lean
section

/-! # Installing both scalar and packet trial parameters for a local declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical.Owned
open OwnedRowSetup

/-- Native setup keeps both radix systems, their common endpoints, the
caller vertex cursor and the selector metadata used in the eight-word header. -/
structure Primed (l : Layout) (n b h K s i lo hi vertex : ℕ) (r : Reg → ℕ) : Prop where
  zero : r 0 = 0
  one : r 1 = 1
  two : r 2 = 2
  dim : r 5 = n
  tail : r 6 = l.d^n
  place : r 7 = l.d^i
  width : r 8 = selectorWidth n K h
  count : r 9 = Fintype.card (Selector n K h)
  radix : r 10 = l.d
  square : r 11 = l.d*l.d
  squarePlace : r 12 = (l.d*l.d)^i
  blocks : r 13 = l.blocks
  left : r 14 = lo
  right : r 15 = hi
  stride : r 16 = bankWidth n b h K s
  bank : r 17 = l.bank
  cursor : r 18 = 0
  trials : r 19 = packetTrials n l.d l.blocks
  bits : r 21 = l.blocks*l.bc
  literalOne : r 57 = 1
  saved : r 61 = vertex

private theorem parametersOne {w n b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {v y : Bank w} {mv my : Memory w} {es : List (TeamRAM.Event w)}
    (run : Runs pub mac (parameters n b h K s) v mv es y my) (hw : 1 < 2^w) : readings y 57 = 1 := by
  let tail := Code.block [Constants.literal (Constants.digits (selectorWidth n K h)),.copy 8 58,
    Constants.literal (Constants.digits (Fintype.card (Selector n K h))),.copy 9 58,
    Constants.literal (Constants.digits (bankWidth n b h K s)),.copy 16 58]
  have keep (ds : List Bool) : (Constants.literal ds).keeps 57 = true := by
    induction ds with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [Constants.literal,Code.keeps,ih]
  have kt : tail.keeps 57 = true := by simp (config := {decide := true}) [tail,Code.block,Code.keeps,keep]
  change Runs pub mac (.seq (.constant 57 1) tail) _ _ _ _ _ at run
  cases run with
  | atom ha _ _ => cases ha
  | seq f t =>
    have fixed := ((Code.constant 57 1).runFixed pub mac v mv hw).asTest (by decide)
    have e := (fixed.sound f).2
    exact (congrArg Fin.val (t.keepsReg kt)).trans (by simpa [Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using
      (congrArg (fun z : NatState => z.reg 57) e))

/-- Native execution of the common prefix for strict and diagonal rows. -/
theorem prime_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d) (b h K s : ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (trials : packetTrials n l.d l.blocks < 2^w) (widthFit : selectorWidth n K h < 2^w)
    (countFit : Fintype.card (Selector n K h) < 2^w) (strideFit : bankWidth n b h K s < 2^w)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = lo.val) (right : readings r 15 = hi.val) :
    BoundedRun pub mac (prime n b h K s) r m (prime n b h K s).slots
      (fun z => Primed l n b h K s i.val lo.val hi.val (readings r 7) z.reg ∧ z.mem = readings m) := by
  apply (prepare_run pub mac r m l i loaded fit h0 h1 axis).seq
  rintro t mt ⟨hp,hold,hm⟩
  apply (snapshot.runFixed pub mac t mt (by simp [snapshot,Code.block,Code.fixedSafe,Code.safeReadOnly])).seq
  rintro u mu hu
  have moved : readings u = (snapshot.fixedEval (readings pub) (.ofWords t mt)).reg := congrArg NatState.reg hu
  have mm : readings mu = readings mt := congrArg NatState.mem hu
  have keep (j : Reg) (h61 : j ≠ 61) (h6 : j ≠ 6) (h7 : j ≠ 7) : readings u j = readings t j := by
    simp [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,h61,h6,h7]
  have u6 : readings u 6 = l.d^n := by simpa (config := {decide := true})
    [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords] using hp.labels
  have u7 : readings u 7 = l.d^i.val := by simpa (config := {decide := true})
    [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords] using hp.place
  have u61 : readings u 61 = readings r 7 := by simpa (config := {decide := true})
    [moved,snapshot,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords] using hold 7 (by decide)
  have hiPow := Nat.pow_le_pow_right (Nat.zero_lt_of_lt lo.isLt) (by omega : i.val ≤ n)
  have place : l.d^i.val*l.d^i.val < 2^w := (Nat.mul_le_mul hiPow hiPow).trans_lt fit.endpoints
  have bound : singlePairTrials n l.d*l.blocks*2 = packetTrials n l.d l.blocks := by
    simp only [singlePairTrials,packetTrials,mul_pow]; ac_rfl
  have cnt : singlePairTrials n l.d*l.blocks*2 < 2^w := bound ▸ trials
  have h10 := (keep 10 (by decide) (by decide) (by decide)).trans hp.radix
  have h12 := (keep 12 (by decide) (by decide) (by decide)).trans hp.place
  have h13 := (keep 13 (by decide) (by decide) (by decide)).trans hp.blocks
  have h19 := (keep 19 (by decide) (by decide) (by decide)).trans hp.trials
  have h2 := (keep 2 (by decide) (by decide) (by decide)).trans hp.two
  have safe : packetRadices.fixedSafe w (readings pub) (.ofWords u mu) := by
    simp (config := {decide := true}) [packetRadices,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
      Code.safeReadOnly,addressOp,addressOpFits,NatState.ofWords,h10,h12,h13,h19,h2,place,fit.square,cnt]
    omega
  apply (packetRadices.runFixed pub mac u mu safe).seq
  rintro v mv hv
  have regs : readings v = (packetRadices.fixedEval (readings pub) (.ofWords u mu)).reg :=
    congrArg NatState.reg hv
  have vm : readings mv = readings mu := congrArg NatState.mem hv
  have kv (j : Reg) (j11 : j ≠ 11) (j12 : j ≠ 12) (j19 : j ≠ 19) : readings v j = readings u j := by
    simp [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,j11,j12,j19]
  have v11 : readings v 11 = l.d*l.d := by
    simp (config := {decide := true}) [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,h10]
  have v12 : readings v 12 = (l.d*l.d)^i.val := by
    simp (config := {decide := true}) [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,h12,mul_pow]
  have v19 : readings v 19 = packetTrials n l.d l.blocks := by
    simp (config := {decide := true}) [regs,packetRadices,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,h19,h13,h2,bound]
  have hw : 1 < 2^w := by have := fit.primary; omega
  obtain ⟨es,y,my,run,cap,res⟩ := parameters_run pub mac v mv n b h K s widthFit countFit strideFit hw
  obtain ⟨width,count,stride,ky,ym⟩ := res
  have litOne : readings y 57 = 1 := by
    exact parametersOne run hw
  refine ⟨es,y,my,run,cap,?_,ym.trans (vm.trans (mm.trans hm))⟩
  constructor
  all_goals first | exact width | exact count | exact stride | exact litOne | skip
  all_goals rw [ky _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  all_goals first | exact v11 | exact v12 | exact v19 | skip
  all_goals rw [kv _ (by decide) (by decide) (by decide)]
  all_goals first | exact u6 | exact u7 | exact u61 | skip
  all_goals rw [keep _ (by decide) (by decide) (by decide)]
  all_goals first
    | exact hp.two | exact hp.dim | exact hp.radix | exact hp.blocks | exact hp.bank
    | exact hp.cursor | exact hp.bits | exact (hold _ (by decide)).trans h0 | exact (hold _ (by decide)).trans h1
    | exact (hold _ (by decide)).trans left | exact (hold _ (by decide)).trans right

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowAddress.lean
section

/-! # Addressing the declared coordinate row and bounding the actual workspaces -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical.Owned
open OwnedRowSetup

/-- Beginning of the temporary descriptor immediately after the global packet bank. -/
def head (l : Layout) (n b h K s : ℕ) : ℕ :=
  metadataHead l.bank (packetTrials n l.d l.blocks) (l.d*l.d) (bankWidth n b h K s)

/-- Native row-major address of one ordered group pair. -/
def atPair (base d n lo hi : ℕ) := base + (lo*d+hi)*(n+1)

/-- Address and arithmetic constraints on the actual primary and secondary arrays,
physical packet reservation, and fixed local template. -/
structure Space (l : Layout) (w n b h K s frame actual claimed : ℕ) : Prop where
  frameFit : l.Fits w n frame
  beforeHeader : frame+63 < l.header
  beforeActual : l.header+8 < actual
  beforeClaim : actual+(n+1) ≤ claimed
  beforeBank : claimed+l.d*l.d*(n+1) ≤ l.bank
  endRoom : head l n b h K s+8+h < 2^w
  trials : packetTrials n l.d l.blocks < 2^w
  width : selectorWidth n K h < 2^w
  count : Fintype.card (Selector n K h) < 2^w
  stride : bankWidth n b h K s < 2^w
  positive : 0 < bankWidth n b h K s
  edges : Fintype.card (Edge (n+1)) < 2^w
  dimension : n+1 < 2^w
  edgeWidth : s < 2^w

theorem bank_le_head (l : Layout) (n b h K s : ℕ) : l.bank ≤ head l n b h K s := by
  simp [head,metadataHead]

/-- Every addressed coordinate of the given group pair is before the packet reservation. -/
theorem row_before_bank {l : Layout} {w n b h K s frame actual claimed : ℕ}
    (space : Space l w n b h K s frame actual claimed) (lo hi : Fin l.d) :
    atPair claimed l.d n lo.val hi.val + (n+1) ≤ l.bank := by
  have key : lo.val*l.d+hi.val+1 ≤ l.d*l.d := by
    calc
      _ ≤ (lo.val+1)*l.d := by have := hi.isLt; rw [Nat.add_mul,one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ lo.isLt
  have hle := Nat.mul_le_mul_right (n+1) key
  rw [Nat.add_mul,one_mul] at hle
  have bound := space.beforeBank
  unfold atPair
  omega

/-- Any register kept syntactically by a native fragment is unchanged on its
actual bounded return, alongside the full stated return predicate. -/
theorem withKeptRegs {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {r : Bank w} {m : Memory w} {cost : ℕ} {P : NatState → Prop}
    (ret : BoundedRun pub mac c r m cost P) :
    BoundedRun pub mac c r m cost (fun z => P z ∧ ∀ k, c.keeps k = true → z.reg k = readings r k) := by
  obtain ⟨es,t,mt,run,hcost,ok⟩ := ret
  exact ⟨es,t,mt,run,hcost,ok,fun k hk => congrArg Fin.val (run.keepsReg hk)⟩

/-- The local address setup reads the physical H[1] word and calculates exactly
the row declared for the two sorted group symbols. -/
theorem rowAddress_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (d actual claimed header : ℕ) (lo hi : Fin d)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (h5 : readings r 5 = n)
    (h9 : readings r 9 = actual) (h10 : readings r 10 = d)
    (h14 : readings r 14 = lo.val) (h15 : readings r 15 = hi.val)
    (pH : frameField (readings pub) (readings m) 63 = header) (hD : readings m (header+1) = claimed)
    (primary : readings pub 0+63 < 2^w) (secondary : header+1 < 2^w) (dim : n+1 < 2^w)
    (room : atPair claimed d n lo.val hi.val+(n+1) ≤ 2^w) :
    BoundedRun pub mac rowAddress r m rowAddress.slots (fun z =>
      z.reg 56 = 0 ∧ z.reg 57 = n+1 ∧ z.reg 58 = actual ∧ z.reg 59 = atPair claimed d n lo.val hi.val ∧
      z.mem = readings m ∧ ∀ k : Reg, rowAddress.keeps k = true → z.reg k = readings r k) := by
  have sa := CubeLengths.fieldSafe (w := w) 59 1 (readings pub) (readings m) (readings r) primary
    (by rw [pH,show (1 : Word 8).val = 1 by decide]; exact secondary)
  have num : lo.val*d+hi.val ≤ (lo.val*d+hi.val)*(n+1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (lo.val*d+hi.val) (by omega : 1 ≤ n+1)
  have safe : rowAddress.safeReadOnly w (readings pub) (readings m) (readings r) := by
    simp (config := {decide := true}) [rowAddress,Code.block,Code.safeReadOnly,Code.evalNat,
      CubeLengths.fieldValue,addressOpFits,addressOp,sa,pH,hD,h1,h5,h10,h14,h15]
    unfold atPair at room
    omega
  obtain ⟨es,t,run,cap,e⟩ := rowAddress.runReadOnly pub mac m r safe
  refine ⟨es,t,m,run,cap,?_,?_,?_,?_,rfl,fun k hk => congrArg Fin.val (run.keepsReg hk)⟩ <;>
    change readings t _ = _ <;>
    simp (config := {decide := true}) [e,rowAddress,Code.block,Code.evalNat,CubeLengths.fieldValue,
      atPair,addressOp,pH,hD,h0,h1,h5,h9,h10,h14,h15]

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowSpace.lean
section

/-! # Address separation and arithmetic bounds for the physical per-role tally -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally OwnedRowSetup

variable {l : Layout} {w n b h K s frame actual claimed : ℕ}

/-- The descriptor starts at the exclusive end of the global packet allocation. -/
theorem head_eq (l : Layout) (n b h K s : ℕ) : head l n b h K s =
    l.bank + (l.d*l.d)^(n+1)*2*l.blocks*bankWidth n b h K s := by
  unfold head metadataHead packetTrials
  rw [pow_succ]
  ring

/-- A legal selector prefix fits its physical packet's reservation. -/
theorem selector_room (n b h K s : ℕ) : selectorWidth n K h ≤ bankWidth n b h K s := by
  unfold bankWidth supplyBase
  omega

/-- Every packet ordinal occupies a position in the reserved oriented rectangular bank. -/
theorem index_lt {d blocks : ℕ} (p : Packet n d blocks) : packetIndex p < (d*d)^(n+1)*2*blocks := by
  let x := finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)
  have hx : x.val < (d*d)^(n+1) := x.isLt
  have hb := Bool.toNat_le p.1.2
  have up : x.val*2+p.1.2.toNat+1 ≤ (d*d)^(n+1)*2 := by omega
  have mul := Nat.mul_le_mul_right blocks up
  rw [Nat.add_mul,one_mul] at mul
  change (x.val*2+p.1.2.toNat)*blocks+p.2.val < _
  have := p.2.isLt
  omega

/-- Every actual selector bit lies after the shared declaration array and before
the temporary native descriptor. -/
theorem packetWord_between (p : Packet n l.d l.blocks) (j : Fin (selectorWidth n K h)) :
    let x := l.bank+packetIndex p*bankWidth n b h K s+j.val
    l.bank ≤ x ∧ x < head l n b h K s := by
  intro x
  have hp := Nat.mul_le_mul_right (bankWidth n b h K s) (index_lt p)
  rw [Nat.succ_mul] at hp
  have hj := j.isLt.trans_le (selector_room n b h K s)
  dsimp only [x]
  rw [head_eq]
  omega

/-- Actual nonoverlapping reservations furnish all packet-tallier room and
preservation facts, including its full metadata and rectangular bank. -/
theorem packetRooms (space : Space l w n b h K s frame actual claimed) :
    PacketTally.Rooms w n l.d l.blocks K h actual (head l n b h K s+8) (head l n b h K s)
      l.bank (bankWidth n b h K s) := by
  have bound := space.endRoom
  have bank := bank_le_head l n b h K s
  have ac := space.beforeClaim
  have cl := space.beforeBank
  refine ⟨by omega,space.trials,space.positive,selector_room ..,(head_eq l n b h K s) ▸ (by omega),
    by omega,by omega,.inr (by omega),?_,?_⟩
  · intro k hk
    exact ⟨.inr (by omega),.inl (by omega)⟩
  · intro a left right
    rw [← head_eq] at right
    exact ⟨.inr (by omega),.inl (by omega)⟩

/-- Claims are protected from the local subtotal and the packet decoder's digit writes. -/
theorem claimOutside (space : Space l w n b h K s frame actual claimed) (lo hi : Fin l.d)
    (j : Fin (n+1)) :
    PacketTally.Outside n h actual (head l n b h K s+8) (atPair claimed l.d n lo.val hi.val+j.val) := by
  have bank := row_before_bank space lo hi
  have bankEnd := bank_le_head l n b h K s
  have ac := space.beforeClaim
  have start : claimed ≤ atPair claimed l.d n lo.val hi.val := by simp [atPair]
  have hi := j.isLt
  exact ⟨.inr (by omega),.inl (by omega)⟩

/-- The numerical declaration cap bounds every recomputed incident subtotal at
every grouping coordinate, even before the least-coordinate check. -/
theorem subtotal_le_cap {d blocks : ℕ} (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (pair : Sym2 (Fin d)) :
    subtotals itemRow (crossCount b s select) i pair j ≤ declarationCap n d blocks b h s := by
  apply le_trans _ (cutWidth_le_cap b s select j)
  rw [← sum_pair_lengths b s select i j]
  exact Finset.single_le_sum (f := fun row => subtotals itemRow (crossCount b s select) i row j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ pair)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowSetup.lean
section

/-! # Complete physical setup for verifying one owned cube declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally OwnedRowSetup

/-- Shape registers, real temporary descriptor and addressed declaration produced
by local setup. The strict iterator is available precisely for distinct endpoints. -/
structure Ready (l : Layout) {n : ℕ} (b h K s actual claim vertex : ℕ) (i : Fin (n+1))
    (lo hi : Fin l.d) (z : NatState) : Prop where
  cfg : SingleTally.Config i lo hi actual (l.blocks*l.bc) z
  packet : ∀ eqn : lo < hi, Owned.packetReady (blocks := l.blocks) i ⟨(lo,hi),eqn⟩ (bankWidth n b h K s) l.bank 0 z
  descriptor : z.reg 8 = head l n b h K s
  header : PacketTally.Header z.mem (head l n b h K s) n K h actual (head l n b h K s+8) s
  zero : z.reg 56 = 0
  dim : z.reg 57 = n+1
  base : z.reg 58 = actual
  declared : z.reg 59 = claim
  saved : z.reg 61 = vertex

/-- The native setup produces the full addressed input for tallying and leaves
every other memory word, including all claims and packet bits, unchanged. -/
theorem setup_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d)
    (b h K s actual claimed : ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (space : Space l w n b h K s (readings pub 0) actual claimed)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = lo.val) (right : readings r 15 = hi.val) :
    let hd := head l n b h K s
    let claim := atPair claimed l.d n lo.val hi.val
    BoundedRun pub mac (setup n b h K s) r m (setup n b h K s).slots (fun z =>
      Ready l b h K s actual claim (readings r 7) i lo hi z ∧
      ∀ x, x < hd ∨ hd+8 ≤ x → z.mem x = readings m x) := by
  intro hd claim
  have bank := bank_le_head l n b h K s
  have fr := space.beforeHeader
  have hA := space.beforeActual
  have hD := space.beforeClaim
  have hB := space.beforeBank
  have small := space.endRoom
  have H : l.header+8 < hd := by dsimp only [hd]; omega
  have F : (pub 0).val+63 < hd := by change readings pub 0+63 < hd; omega
  have lim := row_before_bank space lo hi
  have stride := space.positive
  have prod : packetTrials n l.d l.blocks*(l.d*l.d) < 2^w := by
    let k := packetTrials n l.d l.blocks*(l.d*l.d)
    have hk : k ≤ k * bankWidth n b h K s := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k stride
    change l.bank + k*bankWidth n b h K s + 8 + h < 2^w at small
    change k < 2^w
    omega
  apply (prime_run pub mac r m l i lo hi b h K s loaded space.frameFit space.trials space.width
    space.count space.stride h0 h1 axis left right).seq
  rintro u mu ⟨pr,pm⟩
  change readings mu = readings m at pm
  have pH : readings mu ((pub 0).val+63) = l.header := by rw [pm]; exact loaded.header
  have aH : readings mu l.header = actual := by rw [pm,A]
  apply (metadata_run pub mac u mu n K h s l.bank (packetTrials n l.d l.blocks) (l.d*l.d)
    (bankWidth n b h K s) l.header actual pr.one pr.dim pr.width pr.count pr.square pr.stride
    pr.bank pr.trials pr.literalOne pH aH F (by omega : l.header < hd) prod space.endRoom
    space.edges space.dimension space.edgeWidth).seq
  rintro v mv ⟨vr8,vr9,desc,mem,regs⟩
  have pH' : frameField (readings pub) (readings mv) 63 = l.header :=
    (mem ((pub 0).val+63) (.inl F)).trans pH
  have dH' : readings mv (l.header+1) = claimed :=
    (mem _ (.inl (by omega : l.header+1 < hd))).trans ((congrFun pm _).trans D)
  have value (j : Reg) (hj : j ∉ ([8,9,50,51,53,58,62,63] : List Reg)) : readings v j = readings u j :=
    regs j hj
  apply (rowAddress_run pub mac v mv l.d actual claimed l.header lo hi
    ((value 0 (by decide)).trans pr.zero) ((value 1 (by decide)).trans pr.one) ((value 5 (by decide)).trans pr.dim)
    vr9 ((value 10 (by decide)).trans pr.radix) ((value 14 (by decide)).trans pr.left)
    ((value 15 (by decide)).trans pr.right) pH' dH' space.frameFit.primary (by have := space.frameFit.header; omega)
    space.dimension (by omega)).mono le_rfl
  rintro z ⟨start,dim,base,declared,zm,keep⟩
  have preserved (j : Reg) (hj : rowAddress.keeps j = true)
      (j' : j ∉ ([8,9,50,51,53,58,62,63] : List Reg)) : z.reg j = readings u j := (keep j hj).trans (value j j')
  refine ⟨⟨?_,?_,(keep 8 (by decide)).trans vr8,zm ▸ desc,start,dim,base,declared,
    (preserved 61 (by decide) (by decide)).trans pr.saved⟩,fun x hx => (congrFun zm x).trans
    ((mem x hx).trans (congrFun pm x))⟩
  · constructor
    all_goals first | exact (keep 9 (by decide)).trans vr9 | apply (preserved _ (by decide) (by decide)).trans
    all_goals first | exact pr.zero | exact pr.one | exact pr.dim | exact pr.tail | exact pr.place | exact pr.radix
                    | exact pr.left | exact pr.right | exact pr.bits
  · intro good
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply (preserved _ (by decide) (by decide)).trans
    all_goals first | exact pr.zero | exact pr.one | exact pr.two | exact pr.radix | exact pr.square
                    | exact pr.squarePlace | exact pr.blocks | exact pr.left | exact pr.right
                    | exact pr.stride | exact pr.bank | exact pr.cursor | exact pr.trials

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowCleared.lean
section

/-! # Preserving the actual descriptor while clearing a local declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally OwnedRowSetup

/-- Register and memory facts supplied to the full local tally after its zero fill. -/
structure Cleared (l : Layout) {n : ℕ} (b h K s actual claim vertex : ℕ) (i : Fin (n+1))
    (lo hi : Fin l.d) (z : NatState) : Prop where
  cfg : SingleTally.Config i lo hi actual (l.blocks*l.bc) z
  packet : ∀ eqn : lo < hi, Owned.packetReady (blocks := l.blocks) i ⟨(lo,hi),eqn⟩ (bankWidth n b h K s) l.bank 0 z
  descriptor : z.reg 8 = head l n b h K s
  header : PacketTally.Header z.mem (head l n b h K s) n K h actual (head l n b h K s+8) s
  declared : z.reg 59 = claim
  saved : z.reg 61 = vertex
  zeros : ∀ j : Fin (n+1), z.mem (actual+j.val) = 0

/-- Clearing from the addressed setup zeros this role's own subtotal and leaves
the eight-word descriptor, all packet selectors and the true declaration intact. -/
theorem clearReady_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d)
    (b h K s actual claim vertex : ℕ)
    (ready : Ready l b h K s actual claim vertex i lo hi (.ofWords r m))
    (before : actual+(n+1) ≤ head l n b h K s) (endRoom : actual+(n+1) ≤ 2^w) :
    BoundedRun pub mac clear r m (4*(n+1)+1) (fun z =>
      Cleared l b h K s actual claim vertex i lo hi z ∧
      ∀ x, x < actual ∨ actual+(n+1) ≤ x → z.mem x = readings m x) := by
  apply (withKeptRegs (clear_run pub mac r m actual (n+1) ready.cfg.zero ready.cfg.one ready.zero
    ready.dim ready.base endRoom)).mono le_rfl
  rintro z ⟨mem,reg⟩
  have old (x : ℕ) (hx : x < actual ∨ actual+(n+1) ≤ x) : z.mem x = readings m x := by
    rw [mem]
    simp [zeroPrefix,show ¬(actual ≤ x ∧ x < actual+(n+1)) by omega]
  have retain (k : ℕ) : z.mem (head l n b h K s+k) = readings m (head l n b h K s+k) := old _ (.inr (by omega))
  refine ⟨⟨?_,?_,(reg 8 (by decide)).trans ready.descriptor,?_,
    (reg 59 (by decide)).trans ready.declared,(reg 61 (by decide)).trans ready.saved,?_⟩,old⟩
  · apply ready.cfg.transfer
    intro k hk _ _
    exact reg k ((by decide : ∀ k : Reg, k.val < 24 → clear.keeps k = true) k hk)
  · intro good
    obtain ⟨e0,e1,e2,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19⟩ := ready.packet good
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply (reg _ (by decide)).trans
    all_goals assumption
  · obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩ := ready.header
    exact ⟨(retain 0).trans e0,(retain 1).trans e1,(retain 2).trans e2,(retain 3).trans e3,
      (retain 4).trans e4,(retain 5).trans e5,(retain 6).trans e6,(retain 7).trans e7⟩
  · intro j
    rw [mem]
    simp [zeroPrefix,j.isLt]

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end
