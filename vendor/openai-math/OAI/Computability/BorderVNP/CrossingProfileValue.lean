-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.TransmissionExteriorWire
import OAI.Computability.BorderVNP.RoutingISALoops
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic
import OAI.Computability.BorderVNP.ParseBatchRecordsValid
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Finset.Card
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.DiagonalRemainingRequest
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import OAI.Computability.BorderVNP.ParseBatchScalarExtension

-- OAI/Computability/BorderVNP/TransmissionSources.lean
section

/-!
# Literal and substituted-index sources in the seven-word delivery table

A literal row addresses the original processor input, including the program prefix and
private description suffix. A row for the extra field addresses the independently
prepared substitution array. Its source does not read the live matrix-column pin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open BorderVNP.RoutingISA VPVNP.BurstRAM

/-- Absolute source base of a data transmission obtained from a public delivery row. -/
def Row.sourceBase (r : Row) (L : Pins.Layout) : ℕ :=
  if r.field = 0 then r.processor*L.stride + r.offset
  else L.ibase + r.processor*L.literal + r.offset

private theorem literal_address_lt (L : Pins.Layout) {p off : ℕ} (hp : p < L.processors)
    (ho : off < L.literal) : p * L.stride + off < L.processors * L.stride := by
  have h : L.literal ≤ L.stride := by unfold Pins.Layout.stride Pins.Layout.offset; omega
  exact (Nat.add_lt_add_left (ho.trans_le h) _).trans_le
    ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right L.stride hp)

/-- After pin preparation, reading a literal-row source at offset `e` still returns
the actual programmed input bit. This applies equally to code, scalar advice and private
site strings placed in the literal suffix. -/
theorem Row.literal_source {w : ℕ} (r : Row) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (guess : ℕ → Bool) (m : Memory w) (hm : P.ContainsInput m) (e : ℕ)
    (hf : r.field = 0) (hp : r.processor < L.processors) (ho : r.offset+e < L.literal)
    (hi : L.processors * L.stride ≤ L.ibase) (hh : L.processors * L.stride ≤ L.hbase) :
    Pins.preparedMemory L guess m L.count (r.sourceBase L + e) =
      TeamTapeInputEmit.headerWord w (P.literal ⟨r.processor,hp⟩) (r.offset+e) := by
  have ha := literal_address_lt L hp ho
  simp only [Row.sourceBase,hf,ite_true,Nat.add_assoc]
  rw [Pins.preparedMemory_other]
  · exact hm.literal ⟨r.processor,hp⟩ ⟨r.offset+e,ho⟩
  · intro j _; omega
  · intro j _ _; omega

/-- An extra-field delivery returns the independently guessed substitution bit on the
index team, and returns zero for each padding position and each other team. -/
theorem Row.pin_source {w : ℕ} (r : Row) (L : Pins.Layout) (guess : ℕ → Bool) (m : Memory w)
    (sep : Pins.Separated L) (e : ℕ) (hf : r.field = 1) (hp : r.processor < L.processors)
    (ho : r.offset+e < L.literal) :
    let i := r.processor * L.literal + (r.offset+e)
    Pins.preparedMemory L guess m L.count (r.sourceBase L + e) =
      if L.active i then Fin.ofNat _ (guess i).toNat else 0 := by
  have hpos : r.processor * L.literal + (r.offset+e) < L.count :=
    (Nat.add_lt_add_left ho _).trans_le ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right L.literal hp)
  simp only [Row.sourceBase,hf,Nat.one_ne_zero,ite_false,Nat.add_assoc]
  exact Pins.preparedMemory_substitute L guess m sep le_rfl hpos

/-- A bit in the ordinary literal appears in an enumerated directory row and that row's
actual addressed source word equals the original bit. -/
theorem Layout.deliver_literal_source {w : ℕ} (d : Layout) (pp lp : ℕ → ℕ × ℕ) (t : Fin d.teams)
    (p : Fin d.processors) (b : Fin d.literal) (hb : 0 < d.block) (hf : 0 < d.fields)
    (L : Pins.Layout) (P : Pins.ProcessorFields L) (hl : d.literal = L.literal)
    (hproc : d.processors = L.processors) (guess : ℕ → Bool) (m : Memory w)
    (hm : P.ContainsInput m) (hi : L.processors*L.stride ≤ L.ibase) (hh : L.processors*L.stride ≤ L.hbase) :
    let pos := p.val * d.stride + b.val
    let dst := lp (t.val * d.sites + pos/d.block)
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.team = t.val ∧ r.cell = dst.1 ∧
      r.slot+e = dst.2+pos%d.block ∧
      Pins.preparedMemory L guess m L.count (r.sourceBase L + e) =
        TeamTapeInputEmit.headerWord w (P.literal (p.cast hproc)) b.val := by
  obtain ⟨r,hr,e,he,ht,hp,field,hoff,hcell,hslot⟩ := d.live_delivered pp lp t p ⟨0,hf⟩ hb b
  have hproc' : r.processor < L.processors := hp ▸ (hproc ▸ p.isLt)
  have ho : r.offset+e < L.literal := hoff ▸ (hl ▸ b.isLt)
  refine ⟨r,hr,e,he,ht,by simpa using hcell,by simpa using hslot,?_⟩
  rw [r.literal_source L P guess m hm e field hproc' ho hi hh,hoff]
  congr 2
  exact Fin.ext hp

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSiteStrings.lean
section

/-!
# The private site-description suffix in the live literal

An original description bit is assigned a consecutive tail index. The packing
program's public range identifies the same team, processor and literal offset.
This establishes the actual RAM source for every bit of every site description.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open VPVNP.BurstRAM BorderVNP.RoutingISA

/-- All programmed bits preceding the reserved suffix can be selected independently.
Inside the suffix, concatenate the actual descriptions and zero the unused capacity. -/
def Layout.literalBit (d : Layout) (literalHead : ℕ → ℕ → ℕ → Bool)
    (strings : Fin d.entries → Fin d.description → Bool) (team processor offset : ℕ) : Bool :=
  let head := d.literal-d.literal/2
  let linear := (team*d.processors+processor)*(d.literal/2) + (offset-head)
  if offset < head then literalHead team processor offset
  else if h : linear / d.description < d.entries ∧ linear % d.description < d.description then
    strings ⟨linear/d.description,h.1⟩ ⟨linear%d.description,h.2⟩
  else false

/-- The first portion of the physical literal retains the supplied program and its public
parameters verbatim. -/
theorem Layout.literalBit_head (d : Layout) (literalHead : ℕ → ℕ → ℕ → Bool)
    (strings : Fin d.entries → Fin d.description → Bool) (team processor offset : ℕ)
    (h : offset < d.literal - d.literal/2) :
    d.literalBit literalHead strings team processor offset = literalHead team processor offset := by
  simp [literalBit,h]

private theorem tail_field_bounds (d : Layout) (pp : ℕ → ℕ × ℕ) (j k e : ℕ)
    (he : e < (d.privateRow pp j k).width) :
    d.literal - d.literal/2 ≤ (d.privateRow pp j k).offset+e ∧
      (d.privateRow pp j k).offset+e < d.literal := by
  let t := d.literal/2
  let pos := j*d.description
  let p := slice pos d.description t k
  let u := pos/t+k
  change e < p.2 at he
  have h := (mem_slice_iff pos d.description t k (p.1+e)).mp (show p.1 ≤ p.1+e ∧ p.1+e < p.1+p.2 from ⟨by omega,by omega⟩)
  change pos ≤ p.1+e ∧ _ ∧ u*t ≤ p.1+e ∧ p.1+e < u*t+t at h
  have hl : u*t ≤ p.1 := by simp [p,u,slice]
  change d.literal-t ≤ (d.literal-t+(p.1-u*t))+e ∧ _ < _
  change d.literal-t ≤ (d.literal-t+(p.1-u*t))+e ∧ (d.literal-t+(p.1-u*t))+e < d.literal
  have ht : t ≤ d.literal := Nat.div_le_self _ _
  omega

/-- Every original private bit has an actual delivery row with a valid processor source
field; the encoded live literal at that position is precisely the original string bit. -/
theorem Layout.private_literal_row (d : Layout) (pp lp : ℕ → ℕ × ℕ) (literalHead : ℕ → ℕ → ℕ → Bool)
    (strings : Fin d.entries → Fin d.description → Bool) (j : Fin d.entries) (b : Fin d.description)
    (hp : 0 < d.processors) (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2)) :
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.field = 0 ∧ r.team < d.teams ∧
      r.processor < d.processors ∧ r.offset+e < d.literal ∧
      r.cell = (pp j).1 ∧ r.slot+e = (pp j).2+b ∧
      d.literalBit literalHead strings r.team r.processor (r.offset+e) = strings j b := by
  obtain ⟨k,⟨e,he,hc,hslot,hsrc⟩,_⟩ := d.private_bit pp j ht short b
  let r := d.privateRow pp j k
  have hm : r ∈ d.directory pp lp := by
    obtain ⟨hindex,hrow⟩ := d.row_privateIndex pp lp j k
    exact (d.mem_directory_iff ..).mpr ⟨_,hindex,hrow,Nat.zero_lt_of_lt he⟩
  obtain ⟨hlo,hhi⟩ := tail_field_bounds d pp j k e he
  change d.literal-d.literal/2 ≤ r.offset+e at hlo
  change (r.team*d.processors+r.processor)*(d.literal/2)+(r.offset+e-(d.literal-d.literal/2)) = j.val*d.description+b.val at hsrc
  have hproc : r.processor < d.processors := Nat.mod_lt _ hp
  have hcap : j.val*d.description+b.val < d.teams*d.processors*(d.literal/2) :=
    ((Nat.add_lt_add_left b.isLt _).trans_le ((Nat.succ_mul _ _).symm ▸
      Nat.mul_le_mul_right d.description j.isLt)).trans_le fits
  have hteam : r.team < d.teams := by
    by_contra! no
    have h := (Nat.mul_le_mul_right d.processors no).trans (Nat.le_add_right _ r.processor)
    have hr := Nat.mul_le_mul_right (d.literal/2) h
    change (r.team*d.processors+r.processor)*(d.literal/2)+_ = j.val*d.description+b at hsrc
    omega
  refine ⟨r,hm,e,he,rfl,hteam,hproc,hhi,hc,hslot,?_⟩
  have hdiv : (j.val*d.description+b.val)/d.description = j.val := by
    rw [Nat.mul_comm j.val d.description, Nat.mul_add_div (Nat.zero_lt_of_lt b.isLt),Nat.div_eq_of_lt b.isLt,Nat.add_zero]
  have hmod : (j.val*d.description+b.val)%d.description = b.val := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt b.isLt]
  change d.literalBit literalHead strings r.team r.processor (r.offset+e) = _
  simp only [literalBit,ite_eq_right (Nat.not_lt_of_ge hlo),hsrc,hdiv,hmod,
    dite_eq_left (And.intro j.isLt b.isLt)]

/-- The real source word at each site-description delivery is the bit of the original
private network. The processor inputs may contain arbitrary code and public parameters
before the reserved tail. -/
theorem Layout.private_source_word {w : ℕ} (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (literalHead : ℕ → ℕ → ℕ → Bool) (strings : Fin d.entries → Fin d.description → Bool)
    (j : Fin d.entries) (b : Fin d.description) (hp : 0 < d.processors)
    (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (L : ℕ → Pins.Layout) (P : ∀ t, Pins.ProcessorFields (L t))
    (hlit : ∀ t, d.literal = (L t).literal) (hproc : ∀ t, d.processors = (L t).processors)
    (guess : ℕ → ℕ → Bool) (mem : ℕ → Memory w) (loaded : ∀ t, (P t).ContainsInput (mem t))
    (scratchI : ∀ t, (L t).processors*(L t).stride ≤ (L t).ibase)
    (scratchH : ∀ t, (L t).processors*(L t).stride ≤ (L t).hbase)
    (literals : ∀ t p, (P t).literal p =
      List.ofFn (fun i : Fin d.literal => d.literalBit literalHead strings t p.val i.val)) :
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.team < d.teams ∧ r.cell = (pp j).1 ∧
      r.slot+e = (pp j).2+b ∧
      Pins.preparedMemory (L r.team) (guess r.team) (mem r.team) (L r.team).count
        (r.sourceBase (L r.team)+e) = Fin.ofNat _ (strings j b).toNat := by
  obtain ⟨r,hm,e,he,hf,hteam,hp',ho,hc,hslot,hs⟩ :=
    d.private_literal_row pp lp literalHead strings j b hp ht short fits
  refine ⟨r,hm,e,he,hteam,hc,hslot,?_⟩
  have read := r.literal_source (L r.team) (P r.team) (guess r.team) (mem r.team)
    (loaded r.team) e hf (hproc r.team ▸ hp') (hlit r.team ▸ ho) (scratchI _) (scratchH _)
  rw [read,literals]
  simp [TeamTapeInputEmit.headerWord,ho,hs]

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSourceRegion.lean
section

/-! # Every populated literal or pin source is in its initialized processor array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open BorderVNP.RoutingISA



private theorem live_offset (d : Layout) (lp : ℕ → ℕ × ℕ) (t p f k e : ℕ)
    (he : e < (d.liveRow lp t p f k).width) : (d.liveRow lp t p f k).offset + e < d.literal := by
  let a := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
  let s := slice a d.literal d.block k
  change e < s.2 at he
  obtain ⟨_,hi,_,_⟩ := (mem_slice_iff a d.literal d.block k (s.1+e)).mp
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left he _⟩
  change s.1+e < a+d.literal at hi
  change s.1-a+e < d.literal
  have h : a ≤ s.1 := le_max_left ..
  omega

/-- Compaction can remove empty slices, but every represented bit refers to a true
processor and to a fitted lane of its source field. -/
theorem Layout.populated_source_bounds (d : Layout) (pp lp : ℕ → ℕ × ℕ) {r : Row}
    (hr : r ∈ d.directory pp lp) (hp : 0 < d.processors) {e : ℕ} (he : e < r.width) :
    r.processor < d.processors ∧ r.offset+e < d.literal := by
  obtain ⟨i,_,rfl,_⟩ := (d.mem_directory_iff pp lp r).mp hr
  by_cases part : i < 2*d.entries <;> simp only [row,part,ite_true,ite_false] at he ⊢
  · exact ⟨Nat.mod_lt _ hp,(tail_field_bounds d pp _ _ _ he).2⟩
  · exact ⟨Nat.mod_lt _ hp,live_offset d lp _ _ _ _ _ he⟩

/-- Source-address protection requires just the ends of the processor input and
substitution arrays, uniformly in all populated data rows. -/
theorem Layout.source_below (d : Layout) (pp lp : ℕ → ℕ × ℕ) {r : Row}
    (hr : r ∈ d.directory pp lp) (hp : 0 < d.processors) {e : ℕ} (he : e < r.width)
    (L : Pins.Layout) (processors : d.processors = L.processors) (literal : d.literal = L.literal)
    (origin : ℕ) (input : L.processors*L.stride ≤ origin) (substitute : L.ibase+L.count ≤ origin) :
    r.sourceBase L + e < origin := by
  obtain ⟨pproc,off⟩ := d.populated_source_bounds pp lp hr hp he
  rw [processors] at pproc
  rw [literal] at off
  by_cases fld : r.field = 0
  · simpa [Row.sourceBase,fld,Nat.add_assoc] using (literal_address_lt L pproc off).trans_le input
  · have h : r.processor*L.literal+(r.offset+e) < L.count :=
      (Nat.add_lt_add_left off _).trans_le ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right L.literal pproc)
    simpa [Row.sourceBase,fld,Nat.add_assoc] using (Nat.add_lt_add_left h L.ibase).trans_le substitute

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchGridExtension.lean
section

/-! # A common finite field for branch choices

The fixed points of an iterated Frobenius give an extension inside the specified
algebraically closed field. Its cardinality can be chosen between the forbidden
degree and that degree times the ground-field cardinality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

variable (E₀ K : Type*) [Field E₀] [Fintype E₀] [Field K] [Algebra E₀ K]

/-- The field of constants in the algebraic closure fixed by the indicated Frobenius power. -/
noncomputable def gridExtension (m : ℕ) : IntermediateField E₀ K where
  __ := ((FiniteField.frobeniusAlgHom E₀ K ^ m).toRingHom).eqLocusField (RingHom.id K)
  algebraMap_mem' x := (FiniteField.frobeniusAlgHom E₀ K ^ m).commutes x

/-- Membership in the grid extension is tested by a single Frobenius equation. -/
theorem mem_gridExtension {m : ℕ} (x : K) :
    x ∈ gridExtension E₀ K m ↔ x ^ (Fintype.card E₀ ^ m) = x := by
  change (FiniteField.frobeniusAlgHom E₀ K ^ m) x = x ↔ _
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

/-- There are exactly `|E₀|^m` elements in the fixed field for `m > 0`. -/
theorem card_gridExtension [IsAlgClosed K] {m : ℕ} (hm : m ≠ 0) :
    Nat.card (gridExtension E₀ K m) = Fintype.card E₀ ^ m := by
  classical
  let g := (Polynomial.X ^ (Fintype.card E₀ ^ m) - Polynomial.X : Polynomial E₀)
  have hne : g ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero E₀ hm Fintype.one_lt_card
  obtain ⟨p, hp, k, _, hcard⟩ := FiniteField.card' E₀
  let := hp
  have hdiv : p ∣ Fintype.card E₀ ^ m := by
    rw [hcard, ← pow_mul]
    exact dvd_pow_self _ (Nat.mul_ne_zero k.pos.ne' hm)
  have hroots : Fintype.card (g.rootSet K) = Fintype.card E₀ ^ m := by
    rw [Polynomial.card_rootSet_eq_natDegree (galois_poly_separable p _ hdiv)
      (IsAlgClosed.splits _)]
    exact FiniteField.X_pow_card_pow_sub_X_natDegree_eq E₀ hm Fintype.one_lt_card
  have hset : (↑(gridExtension E₀ K m) : Set K) = g.rootSet K := by
    ext x
    rw [SetLike.mem_coe, mem_gridExtension, Polynomial.mem_rootSet_of_ne hne]
    simp [g, sub_eq_zero]
  calc
    Nat.card (gridExtension E₀ K m) = Nat.card (g.rootSet K) := by
      change Nat.card (↑(gridExtension E₀ K m) : Set K) = _
      rw [hset]
    _ = _ := (Nat.card_eq_fintype_card).trans hroots

/-- A finite extension inside the ambient closure whose size exceeds the degree budget.
Its size increases by at most one factor of `|E₀|` beyond that budget. -/
theorem exists_gridExtension [IsAlgClosed K] (D : ℕ) :
    ∃ E : IntermediateField E₀ K, Finite E ∧
      D < Nat.card E ∧ Nat.card E ≤ Fintype.card E₀ * max D 1 := by
  let q := Fintype.card E₀
  let m := Nat.log q D + 1
  let E := gridExtension E₀ K m
  have hc : Nat.card E = q ^ m := card_gridExtension E₀ K (Nat.succ_ne_zero _)
  have hd : D < q ^ m := Nat.lt_pow_succ_log_self Fintype.one_lt_card D
  refine ⟨E, (Nat.card_pos_iff.mp (hc ▸ Nat.zero_lt_of_lt hd)).2, hc ▸ hd, ?_⟩
  rw [hc, show m = Nat.log q D + 1 from rfl, pow_succ', ← show Fintype.card E₀ = q from rfl]
  gcongr
  rcases D with _ | d
  · simp
  · exact (Nat.pow_log_le_self q (Nat.succ_ne_zero _)).trans (le_max_left ..)

/-- A singly exponential degree bound needs only its bit length plus the ground-field
bit length to encode each chosen constant. -/
theorem size_grid_card_le {D e q : ℕ} (h : e ≤ q * max D 1) :
    e.size ≤ q.size + (max D 1).size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact h.trans_lt <| Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self q)
    (Nat.lt_size_self (max D 1)).le (Nat.two_pow_pos _)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueFourierEntry.lean
section

/-!
# Evaluating the matrix-entry interpolation summands

For the specific product in (10.3), a grid summand only evaluates the input chart
equations, monomials, and powers in a finite field. The extraction includes the
zero case when the requested exponent falls outside the shifted interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open ResidueBox
open scoped BigOperators Classical

variable {σ ι E K : Type*} [Fintype σ] [Fintype ι] [Field E] [Field K]

private def gridCharacter (x : Option σ → Kˣ) : Multiplicative (Exponent σ) →* K where
  toFun a := monomialValue x a.toAdd
  map_one' := by simp [monomialValue]
  map_mul' a b := by
    change (∏ i, (x i : K) ^ (a.toAdd i + b.toAdd i)) = _
    simp only [zpow_add₀ (Units.ne_zero _), Finset.prod_mul_distrib]
    rfl

private noncomputable def gridHom (φ : E →+* K) (x : Option σ → Kˣ) : Laurent σ E →+* K :=
  AddMonoidAlgebra.liftNCRingHom φ (gridCharacter x) fun _ _ => Commute.all _ _

private theorem gridHom_toLaurent (φ : E →+* K) (x : Option σ → Kˣ) :
    (gridHom φ x).comp toLaurent = MvPolynomial.eval₂Hom φ (fun i => (x i : K)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [MvPolynomial.eval₂Hom_C]
    change gridHom φ x (AddMonoidAlgebra.mapDomain (polynomialExponents _) (.single 0 c)) = φ c
    simp [gridHom, gridCharacter, monomialValue]
  · intro k
    rw [MvPolynomial.eval₂Hom_X']
    change gridHom φ x (AddMonoidAlgebra.mapDomain (polynomialExponents _)
      (.single (Finsupp.single k 1) 1)) = (x k : K)
    simp only [AddMonoidAlgebra.mapDomain_single, gridHom, AddMonoidAlgebra.liftNCRingHom_single,
      map_one, one_mul, gridCharacter, MonoidHom.coe_mk, OneHom.coe_mk, monomialValue,
      polynomialExponents, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hj
      simp [Finsupp.single_eq_of_ne hj]
    · simp

/-- Evaluation of the source product by evaluating its chart factors separately. -/
theorem gridValue_source_product (φ : E →+* K) (x : Option σ → Kˣ) (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (e : Exponent σ) (b : E) :
    gridValue φ (AddMonoidAlgebra.single e b * equationProduct q g).coeff x =
      (φ b * monomialValue x e) * ∏ k, (MvPolynomial.eval₂ φ (fun i => (x i : K)) (g k)) ^
        (q - 1) := by
  change gridHom φ x (AddMonoidAlgebra.single e b * toLaurent (∏ k, g k ^ (q - 1))) = _
  rw [map_mul, ← RingHom.comp_apply, gridHom_toLaurent, map_prod]
  simp only [map_pow, gridHom, AddMonoidAlgebra.liftNCRingHom_single, gridCharacter,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rfl

/-- Membership in the exact interval where the unextracted coefficient may be nonzero. -/
def inShiftedBox (e j : Exponent σ) (width : ℕ) : Prop :=
  ∀ i, e i ≤ j i ∧ j i ≤ e i + width

variable [Fintype K]

/-- The actual §10.2 coefficient reader. The tests use the identity as inverse Frobenius
when the extraction power is a power of the coefficient-field cardinality. -/
theorem entry_on_grid (φ : E →+* K) (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ)
    (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    let j := sourceIndex q (k - μ)
    let width := (q - 1) * ∑ t, (g t).totalDegree
    φ ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      if inShiftedBox e j width then
        φ a * (((Fintype.card Kˣ : K) ^ Fintype.card (Option σ))⁻¹ *
          ∑ x : Option σ → Kˣ, ((φ b * monomialValue x e) *
            ∏ t, (MvPolynomial.eval₂ φ (fun i => (x i : K)) (g t)) ^ (q - 1)) *
            monomialValue x (-j))
      else 0 := by
  classical
  dsimp only
  let V := AddMonoidAlgebra.single e b * equationProduct q g
  let j := sourceIndex q (k - μ)
  let w := (q - 1) * ∑ t, (g t).totalDegree
  have bounds (s : Exponent σ) (hs : s ∈ V.coeff.support) : inShiftedBox e s w := by
    obtain ⟨f, hf, h⟩ := before_extraction_bounds q g (.single e b) hs
    have : f = e := Finset.mem_singleton.mp (Finsupp.support_single_subset hf)
    rw [this] at h
    exact h
  rw [rowPolynomial_coeff, RingHom.id_apply, map_mul]
  change φ a * φ (V.coeff j) = if inShiftedBox e j w then _ else 0
  by_cases hj : inShiftedBox e j w
  · rw [ite_eq_left hj, coefficient_on_box φ V.coeff j e w hwidth hj bounds]
    simp_rw [V, gridValue_source_product]
    congr 2
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro x _
    rfl
  · have hzero : V.coeff j = 0 :=
      Finsupp.notMem_support_iff.mp fun h => hj (bounds j h)
    rw [ite_eq_right hj, hzero, map_zero, mul_zero]

/-- A single interpolation field inside the algebraic closure works for all translated boxes
of width at most the requested width. Its cardinality has a multiplicative upper bound. -/
theorem exists_interpolation_field (E : Type*) [Field E] [Fintype E] (width : ℕ) :
    ∃ K : IntermediateField E (AlgebraicClosure E), Finite K ∧
      width < Nat.card Kˣ ∧ Nat.card K ≤ Fintype.card E * (width + 1) := by
  obtain ⟨K, hfinite, hlarge, hsmall⟩ :=
    Branch.exists_gridExtension E (AlgebraicClosure E) (width + 1)
  refine ⟨K, hfinite, ?_, ?_⟩
  · rw [Nat.card_units]
    omega
  · simpa only [max_eq_left (Nat.le_add_left 1 width)] using hsmall

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueFourierCount.lean
section

/-!
# Binary counting of an interpolation entry

Section 10.2 sums over canonical encodings of field elements. Invalid encodings and
zero field elements are rejected. After a prime-field linear coordinate projection,
the final binary guess realizes a prime-field weight by that many accepting paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open ResidueBox
open scoped BigOperators Classical

variable {ι σ E K : Type*} [Fintype ι] [Fintype σ] [Field E] [Field K] [Fintype K]

/-- The local field expression contributed by a valid tuple to the coefficient reader. -/
noncomputable def pathSummand (φ : E →+* K) (q : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ) (x : Option σ → Kˣ) : K :=
  let j := sourceIndex q (k - μ)
  if inShiftedBox e j ((q - 1) * ∑ t, (g t).totalDegree) then
    (φ a * ((Fintype.card Kˣ : K) ^ Fintype.card (Option σ))⁻¹) *
      ((φ b * monomialValue x e * ∏ t, MvPolynomial.eval₂ φ (fun i => (x i : K)) (g t) ^
        (q - 1)) * monomialValue x (-j))
  else 0

/-- The sum of the local field expressions is the embedded row coefficient. -/
theorem entry_eq_pathSum (φ : E →+* K) (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (a b : E) (e μ k : Exponent σ)
    (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    φ ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      ∑ x : Option σ → Kˣ, pathSummand φ q g a b e μ k x := by
  rw [entry_on_grid φ q hq g a b e μ k hwidth]
  by_cases h : inShiftedBox e (sourceIndex q (k - μ)) ((q - 1) * ∑ t, (g t).totalDegree)
  · simp only [pathSummand, h, ite_true, ← Finset.mul_sum, mul_assoc]
  · simp [pathSummand, h]

/-- A binary field word has just enough bits to represent all field elements. -/
abbrev FieldWord (K : Type*) [Fintype K] := Fin (2 ^ Nat.clog 2 (Fintype.card K))

/-- Decode a canonical field word. Out-of-range words decode to zero, which the
multiplicative-grid test rejects. -/
def decodeWord (enc : K ≃ Fin (Fintype.card K)) (w : FieldWord K) : K :=
  if h : w.val < Fintype.card K then enc.symm ⟨w.val, h⟩ else 0

private def encodeUnit (enc : K ≃ Fin (Fintype.card K)) (x : Kˣ) : FieldWord K :=
  (enc x.val).castLE (Nat.le_pow_clog (by decide) _)

private theorem decode_encode (enc : K ≃ Fin (Fintype.card K)) (x : Kˣ) :
    decodeWord enc (encodeUnit enc x) = x.val := by
  simp [decodeWord, encodeUnit]

private theorem encode_decode (enc : K ≃ Fin (Fintype.card K)) (w : FieldWord K)
    (h : decodeWord enc w ≠ 0) : encodeUnit enc (Units.mk0 _ h) = w := by
  have hlt : w.val < Fintype.card K := by
    by_contra hlt
    exact h (by simp [decodeWord, hlt])
  apply Fin.ext
  simp [encodeUnit, decodeWord, hlt]

private def encodeGrid (enc : K ≃ Fin (Fintype.card K)) : (ι → Kˣ) ↪ (ι → FieldWord K) where
  toFun x i := encodeUnit enc (x i)
  inj' := by
    intro x y he
    funext i
    apply Units.ext
    simpa only [decode_encode] using congrArg (decodeWord enc) (congrFun he i)

/-- Extend the grid summand by zero to all tuples of binary words. -/
def wordValue {R : Type*} [Zero R] (enc : K ≃ Fin (Fintype.card K))
    (f : (ι → Kˣ) → R) (w : ι → FieldWord K) : R :=
  let _ : DecidableEq K := enc.decidableEq
  let _ : Decidable (∀ i, decodeWord enc (w i) ≠ 0) := Fintype.decidableForallFintype
  if h : ∀ i, decodeWord enc (w i) ≠ 0 then f (fun i => Units.mk0 _ (h i)) else 0

/-- Rejection of invalid or zero entries leaves each multiplicative-grid tuple exactly once. -/
theorem sum_wordValue {R : Type*} [AddCommMonoid R] (enc : K ≃ Fin (Fintype.card K))
    (f : (ι → Kˣ) → R) :
    ∑ w : ι → FieldWord K, wordValue enc f w = ∑ x : ι → Kˣ, f x := by
  classical
  let c := encodeGrid (ι := ι) enc
  have henc (x : ι → Kˣ) : wordValue enc f (c x) = f x := by
    have h (i : ι) : decodeWord enc (c x i) ≠ 0 := by
      change decodeWord enc (encodeUnit enc (x i)) ≠ 0
      rw [decode_encode]
      exact (x i).ne_zero
    rw [wordValue, dite_eq_left h]
    congr 1
    funext i
    apply Units.ext
    exact decode_encode enc (x i)
  calc
    _ = ∑ w ∈ Finset.univ.map c, wordValue enc f w := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro w _ hw
      have hn : ¬∀ i, decodeWord enc (w i) ≠ 0 := by
        intro h
        apply hw
        refine Finset.mem_map.mpr ⟨fun i => Units.mk0 _ (h i), Finset.mem_univ _, ?_⟩
        funext i
        exact encode_decode enc (w i) (h i)
      simp [wordValue, hn]
    _ = _ := by simp only [Finset.sum_map, henc]

/-- The final word guess realizes an arbitrary prime-field element by Boolean outputs. -/
theorem count_prime_weight (p : ℕ) [Fact p.Prime] (v : ZMod p) :
    (∑ y : Fin (2 ^ Nat.clog 2 p), if y.val < v.val then (1 : ZMod p) else 0) = v := by
  rw [Finset.sum_boole, ← Fintype.card_subtype (fun y : Fin (2 ^ Nat.clog 2 p) => y.val < v.val),
    Fintype.card_fin_lt_of_le ((ZMod.val_lt v).le.trans (Nat.le_pow_clog (by decide) _)),
    ZMod.natCast_zmod_val]

omit [Fintype K] in
/-- Each base-field coordinate extends to a prime-field linear map on the grid field. -/
theorem exists_coordinate_extension (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) E] [Algebra (ZMod p) K] (φ : E →ₐ[ZMod p] K)
    (π : E →ₗ[ZMod p] ZMod p) :
    ∃ π' : K →ₗ[ZMod p] ZMod p, π'.comp φ.toLinearMap = π := by
  obtain ⟨r, hr⟩ := φ.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr φ.injective)
  refine ⟨π.comp r, ?_⟩
  rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]

/-- The specified prime-field coordinate of (10.3) is the sum of the actual zero/one
outputs, using one binary word per field coordinate and one for the final threshold test. -/
theorem entry_binary_count (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]
    (φ : E →ₐ[ZMod p] K) (π : E →ₗ[ZMod p] ZMod p) (enc : K ≃ Fin (Fintype.card K)) :
    ∃ π' : K →ₗ[ZMod p] ZMod p, π'.comp φ.toLinearMap = π ∧
      ∀ (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
        (a b : E) (e μ k : Exponent σ),
        (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ →
        π ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
          ∑ w : Option σ → FieldWord K, ∑ y : Fin (2 ^ Nat.clog 2 p),
            if y.val < (wordValue enc (fun x => π' (pathSummand φ q g a b e μ k x)) w).val
            then 1 else 0 := by
  obtain ⟨π', hπ⟩ := exists_coordinate_extension p φ π
  refine ⟨π', hπ, ?_⟩
  intro q hq g a b e μ k hwidth
  simp_rw [count_prime_weight]
  rw [← hπ, LinearMap.comp_apply]
  change π' (φ.toRingHom _) = _
  rw [entry_eq_pathSum φ.toRingHom q hq g a b e μ k hwidth, map_sum]
  convert! (sum_wordValue enc (fun x => π' (pathSummand φ q g a b e μ k x))).symm using 1 <;>
    apply Finset.sum_congr (Finset.ext fun _ => by simp) <;> intros <;> rfl

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResiduePackedGuess.lean
section

/-!
# Power-basis limb encoding of the guessed interpolation points

A processor may guess one fixed-width binary word for each prime-field coordinate of
each grid point. It rejects out-of-range limbs and the all-zero field element. Thus
each tuple of units occurs exactly once in the sum, including when the prime is odd
and the word capacity strictly exceeds the characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open Module ResidueBox
open scoped BigOperators Classical

variable {p d w : ℕ} [Fact p.Prime] {K E ι σ : Type*} [Field K] [Algebra (ZMod p) K]

/-- A fixed-width word per basis coordinate of a grid field element. -/
abbrev LimbWords (d w : ℕ) := Fin d → Fin (2 ^ w)

/-- Decode the prime-field coordinates of a guessed element in the supplied basis. -/
noncomputable def unpackScalar (B : Basis (Fin d) (ZMod p) K) (a : LimbWords d w) : K :=
  B.equivFun.symm fun j => ((a j).val : ZMod p)

/-- A valid nonzero field word has all limbs in range and at least one nonzero limb. -/
def validLimbs (p : ℕ) (a : LimbWords d w) : Prop :=
  (∀ j, (a j).val < p) ∧ ∃ j, (a j).val ≠ 0

private noncomputable def packScalar (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w)
    (a : K) : LimbWords d w :=
  fun j => ⟨(B.equivFun a j).val, (ZMod.val_lt _).trans_le hw⟩

private theorem unpack_pack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (a : K) :
    unpackScalar B (packScalar B hw a) = a := by
  apply B.equivFun.injective
  simp [unpackScalar, packScalar]

private theorem pack_unpack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w)
    (a : LimbWords d w) (h : ∀ j, (a j).val < p) :
    packScalar B hw (unpackScalar B a) = a := by
  funext j
  apply Fin.ext
  simp only [packScalar, unpackScalar, LinearEquiv.apply_symm_apply]
  exact ZMod.val_natCast_of_lt (h j)

private theorem valid_pack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (a : Kˣ) :
    validLimbs p (packScalar B hw a.val) := by
  refine ⟨fun j => ZMod.val_lt _, ?_⟩
  by_contra! h
  apply a.ne_zero
  apply B.equivFun.injective
  funext j
  have := h j
  change (B.equivFun a.val j).val = 0 at this
  simpa using ((ZMod.val_eq_zero _).mp this)

private theorem unpack_ne_zero (B : Basis (Fin d) (ZMod p) K) (a : LimbWords d w)
    (h : validLimbs p a) : unpackScalar B a ≠ 0 := by
  obtain ⟨j, hj⟩ := h.2
  intro hzero
  apply hj
  have e := congrFun (congrArg B.equivFun hzero) j
  simp only [unpackScalar, LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply] at e
  simpa [ZMod.val_natCast_of_lt (h.1 j)] using congrArg ZMod.val e

/-- Evaluate a grid-tuple function on packed words, returning zero on rejected encodings. -/
noncomputable def packedValue [Fintype ι] {R : Type*} [Zero R] (B : Basis (Fin d) (ZMod p) K)
    (f : (ι → Kˣ) → R) (a : ι → LimbWords d w) : R :=
  if h : ∀ i, validLimbs p (a i) then f (fun i => Units.mk0 _ (unpack_ne_zero B _ (h i))) else 0

/-- Summing over all packed word guesses is equivalent to summing over the multiplicative
grid. No bound or table indexed by the number of grid elements is involved. -/
theorem sum_packedValue [Fintype ι] [Fintype K] {R : Type*} [AddCommMonoid R]
    (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (f : (ι → Kˣ) → R) :
    ∑ a : ι → LimbWords d w, packedValue B f a = ∑ x : ι → Kˣ, f x := by
  let c : (ι → Kˣ) ↪ (ι → LimbWords d w) :=
    ⟨fun x i => packScalar B hw (x i), fun x y h => funext fun i => Units.ext <| by
      simpa only [unpack_pack] using congrArg (unpackScalar B) (congrFun h i)⟩
  have henc (x : ι → Kˣ) : packedValue B f (c x) = f x := by
    have h (i : ι) : validLimbs p (c x i) := valid_pack B hw (x i)
    rw [packedValue, dite_eq_left h]
    congr 1
    funext i
    apply Units.ext
    exact unpack_pack B hw (x i)
  calc
    _ = ∑ a ∈ Finset.univ.map c, packedValue B f a := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro a _ ha
      have hn : ¬∀ i, validLimbs p (a i) := by
        intro h
        apply ha
        refine Finset.mem_map.mpr ⟨fun i => Units.mk0 _ (unpack_ne_zero B _ (h i)), Finset.mem_univ _, ?_⟩
        funext i
        exact pack_unpack B hw (a i) (h i).1
      simp [packedValue, hn]
    _ = _ := by simp only [Finset.sum_map, henc]

/-- A concrete prime-field coordinate of a residue row is the count of successful
power-basis limb guesses and final threshold guesses. -/
theorem packed_entry_count [Fintype σ] [Fintype ι] [Field E] [Algebra (ZMod p) E] [Fintype K]
    (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (φ : E →ₐ[ZMod p] K)
    (π : E →ₗ[ZMod p] ZMod p) (π' : K →ₗ[ZMod p] ZMod p) (hπ : π'.comp φ.toLinearMap = π)
    (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ) (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    π ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      ∑ u : Option σ → LimbWords d w, ∑ y : Fin (2 ^ Nat.clog 2 p),
        if y.val < (packedValue B (fun x => π' (pathSummand φ q g a b e μ k x)) u).val then 1 else 0 := by
  simp_rw [count_prime_weight]
  have hm := entry_eq_pathSum φ.toRingHom q hq g a b e μ k hwidth
  rw [← hπ, LinearMap.comp_apply]
  change π' (φ.toRingHom _) = _
  rw [hm, map_sum]
  convert! (sum_packedValue B hw (fun x => π' (pathSummand φ q g a b e μ k x))).symm using 1 <;>
    apply Finset.sum_congr (Finset.ext fun _ => by simp) <;> intros <;> rfl

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEntry.lean
section

/-!
# One residue entry per expanded contraction assignment

The final private guess in §11 produces a zero/one path count in the prime
field, even when the gadget value belongs to a larger finite field. A single
choice of coordinate extensions works for all substituted pins, live pins,
gadget coefficients and parameter exponents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResidueBox ResidueFourier ResiduePins Module
open scoped BigOperators Classical

variable {σ β ι E K : Type*} [Fintype σ] [Fintype β] [Fintype ι]
    [Field E] [Field K] [Fintype K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- A parameter monomial carries no power of the distinguished curve coordinate `t`. -/
def parameterShift (μ : σ →₀ ℕ) : Exponent σ := Option.elim' 0 (fun i => (μ i : ℤ))

/-- Additive entry of the actual residue matrix at a chosen substituted row
and live column. Its parameter argument is the formal polynomial exponent. -/
noncomputable def entryWeight (B : Basis β (ZMod p) E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (μ : σ →₀ ℕ) (i j : Index β σ H) : E →+ ZMod p where
  toFun a := weights B H q hq g (.id E) (parameterShift μ) a i j
  map_zero' := by simp
  map_add' a b := by simp

variable {p}

/-- Binary guesses for the interpolation grid and final prime-residue
threshold, with invalid grid words contributing zero. -/
abbrev EntryChoices (σ K : Type*) [Fintype K] (p : ℕ) :=
  (Option σ → FieldWord K) × Fin (2 ^ Nat.clog 2 p)

/-- The contribution on a single branch of the entry reader, before
reduction modulo the characteristic. -/
noncomputable def entryBranch (B : Basis β (ZMod p) E)
    (φ : E →ₐ[ZMod p] K) (enc : K ≃ Fin (Fintype.card K))
    (projection : β → K →ₗ[ZMod p] ZMod p) {H : ℕ} (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (a : E) (μ : σ →₀ ℕ)
    (i j : Index β σ H) (guess : EntryChoices σ K p) : ℤ :=
  let v := wordValue enc (fun x => projection j.1
    (pathSummand φ.toRingHom q g a (B i.1) i.2.val (parameterShift μ) j.2.val x)) guess.1
  if guess.2.val < v.val then 1 else 0

omit [Fintype β] in
/-- The projected residue matrix entry equals the reduction of the signed
sum of its private entry branches. The coordinate extensions are selected
once, before the program is supplied with the two pin indices. -/
theorem exists_entry_reader (B : Basis β (ZMod p) E) (φ : E →ₐ[ZMod p] K)
    (enc : K ≃ Fin (Fintype.card K)) :
    ∃ projection : β → K →ₗ[ZMod p] ZMod p,
      (∀ j, (projection j).comp φ.toLinearMap = B.coord j) ∧
      ∀ (H q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
        (_ : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ)
        (a : E) (μ : σ →₀ ℕ) (i j : Index β σ H),
        entryWeight p B H q hq g μ i j a =
          ((∑ guess, entryBranch B φ enc projection q g a μ i j guess : ℤ) : ZMod p) := by
  choose projection hproj hcount using fun j => entry_binary_count (ι := ι) (σ := σ) p φ (B.coord j) enc
  refine ⟨projection, hproj, ?_⟩
  intro H q hq g hwidth a μ i j
  change B.coord j.1 ((rowPolynomial q hq g _ a (B i.1) i.2.val (parameterShift μ)).coeff j.2.val) = _
  rw [hcount j.1 q hq g a (B i.1) i.2.val (parameterShift μ) j.2.val hwidth]
  rw [Fintype.sum_prod_type]
  push_cast
  simp only [entryBranch, Int.cast_ite, Int.cast_one, Int.cast_zero]
  rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEvaluator.lean
section

/-!
# The evaluator with independent substituted and live indices

Section 11 first guesses the substituted index and one assigned network term.
Only after aggregating the team's gadget and parameter counts does it read
one Fourier matrix entry. This module computes the integer path sum of these
choices and proves its reduction is the corresponding column of the matrix.
Unassigned binary index codes contribute zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResiduePins ResidueFourier Module
open scoped BigOperators Classical

variable {σ β ι Team Gadget E K : Type*} [Fintype σ] [Fintype β] [Fintype ι]
    [Fintype Team] [Fintype Gadget] [Field E] [Field K] [Fintype K]
    {p H q b pinBits : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- A fully assigned term supplies each individual unary use bit and each
team's count of every fixed gadget position. -/
structure Tally (Team Param Gadget : Type*) (b : ℕ) where
  /-- Selected parameter powers, separated by substituted batch. -/
  powers : Team → Param → Fin b → Bool
  /-- Occurrence counts for gadget entries, including zero-valued entries. -/
  counts : Team → Gadget → ℕ

/-- Sum the parameter exponents across the teams exactly once. -/
noncomputable def Tally.exponents (t : Tally Team σ Gadget b) : σ →₀ ℕ :=
  ∑ team, batchExponent (t.powers team)

/-- Reconstruct the coefficient of a fully assigned term from the scalar subtotals. -/
noncomputable def Tally.coefficient (values : Gadget → E) (t : Tally Team σ Gadget b) : E :=
  ∏ g, values g ^ (∑ team, t.counts team g)

/-- The finite integer evaluation mode for a supplied live pin. Its physical
branches choose the row, assigned term, interpolation grid, and threshold. -/
noncomputable def evaluationMode (B : Basis β (ZMod p) E) (φ : E →ₐ[ZMod p] K)
    (enc : K ≃ Fin (Fintype.card K)) (projection : β → K →ₗ[ZMod p] ZMod p)
    (g : ι → MvPolynomial (Option σ) E) (values : Gadget → E)
    {Path : Index β σ H → Type*} [∀ i, Fintype (Path i)]
    (assigned : ∀ i, Path i → Tally Team σ Gadget b) (q : ℕ)
    (codec : PinCodec (Index β σ H) pinBits) (h : Index β σ H) : ℤ :=
  ∑ bin, (codec.decode bin).elim 0 (fun i => ∑ path, ∑ guess : EntryChoices σ K p,
    let t := assigned i path
    entryBranch B φ enc projection q g (t.coefficient values) t.exponents i h guess)

/-- For every live pin, reduction of the full evaluation mode is the sum
of the selected entries of the actual substituted row polynomials. The
coordinate advice is independent of all expansion and pin guesses. -/
theorem evaluationMode_reduction (B : Basis β (ZMod p) E) (φ : E →ₐ[ZMod p] K)
    (enc : K ≃ Fin (Fintype.card K)) (g : ι → MvPolynomial (Option σ) E)
    (hq : 0 < q) (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ)
    (values : Gadget → E) {Path : Index β σ H → Type*} [∀ i, Fintype (Path i)]
    (assigned : ∀ i, Path i → Tally Team σ Gadget b) (codec : PinCodec (Index β σ H) pinBits) :
    ∃ projection : β → K →ₗ[ZMod p] ZMod p, ∀ h,
      (evaluationMode B φ enc projection g values assigned q codec h : ZMod p) =
        ∑ i, pinEntry (entryWeight p B H q hq g) i h
          (∑ path, MvPolynomial.monomial (assigned i path).exponents
            ((assigned i path).coefficient values)) := by
  obtain ⟨projection, _, correct⟩ := exists_entry_reader (σ := σ) (ι := ι) B φ enc
  refine ⟨projection, fun h => ?_⟩
  rw [evaluationMode, codec.sum_decode]
  simp only [map_sum, pinEntry_monomial, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun path _ => ?_
  simpa only [Int.cast_sum] using
    (correct H q hq g hwidth ((assigned i path).coefficient values)
      (assigned i path).exponents i h).symm

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingSelectorProfile.lean
section

/-!
# Histogram wiring for a sum of network tensors

For a fixed histogram, each term has its own bank of copies. Within that
bank both ends of each cable use the increasing order of occurrences.
A binary selector specifies the word once and is copied on every spoke
from the origin. This section verifies the contraction of this wiring
in Definition 3.1 and Lemma 3.3 of the border-circuit manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j : ℕ} {P : Type*}

/-- Copies assigned to the selected term. -/
def positions (w : Fin j → Fin A) (a : Fin A) : Finset (Fin j) :=
  Finset.univ.filter fun i => w i = a

/-- Multiplicity of each term in the selector word. -/
def histogram (w : Fin j → Fin A) (a : Fin A) : ℕ := (positions w a).card

/-- The external slots for term `a`, indexed in increasing occurrence order.
All internal ports of this term use the same ordinal indices. -/
def slots (w : Fin j → Fin A) (a : Fin A) {p : Fin A → ℕ} (h : histogram w = p) :
    Fin (p a) ≃o positions w a :=
  (positions w a).orderIsoOfFin (congrFun h a)

/-- The total width of any family of term cables is an integral linear
function of the specified histogram. -/
theorem cableWidth (w : Fin j → Fin A) {p : Fin A → ℕ} (h : histogram w = p)
    (width : Fin A → ℕ) :
    ∑ i, width (w i) = ∑ a, p a * width a := by
  subst p
  simpa [histogram, positions, nsmul_eq_mul] using
    (Finset.sum_fiberwise' Finset.univ w width).symm

/-- A fixed-width selector code using ordinary binary digits. -/
def encode (a : Fin A) : Fin (Nat.clog 2 A) → Fin 2 :=
  finFunctionFinEquiv.symm (a.castLE (Nat.le_pow_clog (by decide : 1 < 2) A))

/-- Reject a word if any block decodes to an unused term number. -/
def decode (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) : Option (Fin j → Fin A) :=
  if h : ∀ i, (finFunctionFinEquiv (s i)).val < A then
    some (fun i => ⟨_, h i⟩)
  else none

/-- Each word has a unique valid fixed-width bit encoding. -/
theorem decode_eq_some_iff (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (w : Fin j → Fin A) :
    decode s = some w ↔ s = fun i => encode (w i) := by
  constructor
  · intro hs
    unfold decode at hs
    split at hs
    next h =>
      have heq := Option.some.inj hs
      funext i
      apply finFunctionFinEquiv.injective
      apply Fin.ext
      simpa [encode] using congrArg Fin.val (congrFun heq i)
    next => contradiction
  · rintro rfl
    simp [decode, encode]

/-- Broadcast the same valid bit word from the origin to every terminal. -/
def broadcast (w : Fin j → Fin A) : P → Fin j → Fin (Nat.clog 2 A) → Fin 2 :=
  fun _ i => encode (w i)

/-- The origin checks equality of the selector spokes and decodes one of them. -/
def readSpokes [Fintype P] (first : P) (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    Option (Fin j → Fin A) :=
  if ∀ u, s u = s first then decode (s first) else none

/-- The origin accepts precisely one assignment of selector bits per word. -/
theorem readSpokes_eq_some_iff [Fintype P] (first : P)
    (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) (w : Fin j → Fin A) :
    readSpokes first s = some w ↔ s = broadcast w := by
  constructor
  · intro h
    unfold readSpokes at h
    split at h
    next hs => exact funext fun u => (hs u).trans ((decode_eq_some_iff _ _).mp h)
    next => contradiction
  · rintro rfl
    rw [readSpokes, ite_eq_left (show ∀ u, broadcast w u = broadcast w first from fun _ => rfl)]
    exact (decode_eq_some_iff _ _).mpr rfl

open scoped Classical in
/-- Contraction over all binary spokes sums each word once, even when
some field-valued local weights cancel. Unused codes contribute zero. -/
theorem sum_readSpokes [Fintype P] {R : Type*} [AddCommMonoid R] (first : P)
    (weight : (Fin j → Fin A) → R) :
    (∑ s, (readSpokes first s).elim 0 weight) = ∑ w, weight w := by
  classical
  have heq (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
      (readSpokes first s).elim 0 weight =
        ∑ w : Fin j → Fin A, if s = broadcast w then weight w else 0 := by
    cases h : readSpokes first s with
    | none =>
      have hn (w : Fin j → Fin A) : s ≠ broadcast w := fun hs =>
        (by simpa [h] using (readSpokes_eq_some_iff first s w).2 hs)
      simp [hn]
    | some w =>
      have htest (u : Fin j → Fin A) : s = broadcast u ↔ w = u := by
        rw [← readSpokes_eq_some_iff first, h, Option.some.injEq]
      simp [htest]
  simp_rw [heq]
  rw [Finset.sum_comm]
  simp

variable {X R : Type*} [CommSemiring R]

/-- With a fixed histogram each bank contracts its own internal assignments
using the external slots selected by the ordered occurrences. -/
def bankContraction {I : Fin A → Type*} [∀ a, Fintype (I a)] (p : Fin A → ℕ)
    (x : Fin j → X) (table : ∀ a, X → I a → R) (w : Fin j → Fin A) : R :=
  if h : histogram w = p then
    ∑ z : ∀ a, Fin (p a) → I a, ∏ a, ∏ i, table a (x (slots w a h i)) (z a i)
  else 0

/-- The contraction equals the ordinary product of the `j` selected
network tensors on their original external slots. -/
theorem bankContraction_eq {I : Fin A → Type*} [∀ a, Fintype (I a)] (p : Fin A → ℕ)
    (x : Fin j → X) (table : ∀ a, X → I a → R) (w : Fin j → Fin A) :
    bankContraction p x table w =
      if histogram w = p then ∏ i, ∑ z, table (w i) (x i) z else 0 := by
  classical
  unfold bankContraction
  split
  next h =>
    rw [← Fintype.prod_sum (fun (a : Fin A) (z : Fin (p a) → I a) =>
      ∏ i, table a (x (slots w a h i)) (z i))]
    calc
      _ = ∏ a, ∏ i, ∑ z, table a (x (slots w a h i)) z := by
        apply Finset.prod_congr rfl
        intro a _
        exact (Fintype.prod_sum _).symm
      _ = ∏ a, ∏ i ∈ (positions w a), ∑ z, table (w i) (x i) z := by
        apply Finset.prod_congr rfl
        intro a _
        rw [← Finset.prod_coe_sort (positions w a) (fun i => ∑ z, table (w i) (x i) z)]
        apply Fintype.prod_equiv (slots w a h).toEquiv
        intro i
        have hw : w (slots w a h i) = a := (Finset.mem_filter.mp (slots w a h i).property).2
        exact congrArg (fun b => ∑ z, table b (x (slots w a h i)) z) hw.symm
      _ = _ := Finset.prod_fiberwise Finset.univ w _
  next => rfl

open scoped Classical in
/-- The histogram network, including all binary selector spokes and the
ordinal banks of internal assignments, realizes the profile tensor of
Definition 3.1 with no multiplicity factors. -/
theorem profileContraction [Fintype P] {I : Fin A → Type*} [∀ a, Fintype (I a)]
    (first : P) (p : Fin A → ℕ) (x : Fin j → X) (table : ∀ a, X → I a → R) :
    (∑ s, (readSpokes first s).elim 0 (bankContraction p x table)) =
      ∑ w : Fin j → Fin A with histogram w = p, ∏ i, ∑ z, table (w i) (x i) z := by
  rw [sum_readSpokes]
  simp_rw [bankContraction_eq]
  rw [Finset.sum_filter]

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingProfileNetwork.lean
section

/-!
# The fixed profile network

A selector cable runs from the origin to every terminal. Each terminal
sends the selected external blocks to the banks on zero-length cables.
The remaining cables are copies of the term cables, scaled by the term's
histogram entry. Sites, edge endpoints and positions are independent of
the word length and histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Split a concatenation of equally long bit strings into its consecutive blocks. -/
def blocks {b n : ℕ} : (Fin (n * b) → Bool) ≃ (Fin n → Fin b → Bool) where
  toFun x i q := x (finProdFinEquiv (i, q))
  invFun y k := y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by funext k; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  right_inv y := by funext i q; simp

/-- Unpack a whole word of binary selectors into `j` fixed-width codes. -/
def spokeBlocks {b n : ℕ} : (Fin (n * b) → Bool) ≃ (Fin n → Fin b → Fin 2) where
  toFun x i q := finTwoEquiv.symm (blocks x i q)
  invFun y := blocks.symm (fun i q => finTwoEquiv (y i q))
  left_inv x := by simp
  right_inv y := by simp

/-- External input for the `i`-th copy. -/
def externalBlock (x : Ports (fun p => j * bits p)) (i : Fin j) : Ports bits :=
  fun u => blocks (x u) i

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

/-- Physical layout of the histogram network. Only cable widths and the
external bundle size depend on the number of copies and histogram. -/
def network (j : ℕ) (p : Fin A → ℕ) : Network D P (fun u => j * bits u) where
  Site := Unit ⊕ P ⊕ (Σ a, (N a).Site)
  Edge := P ⊕ ((Fin A × P) ⊕ (Σ a, (N a).Edge))
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src
    | .inl _ => .inl ()
    | .inr (.inl (_, u)) => .inr (.inl u)
    | .inr (.inr ⟨a, e⟩) => .inr (.inr ⟨a, (N a).src e⟩)
  dst
    | .inl u => .inr (.inl u)
    | .inr (.inl (a, u)) => .inr (.inr ⟨a, (N a).attach u⟩)
    | .inr (.inr ⟨a, e⟩) => .inr (.inr ⟨a, (N a).dst e⟩)
  width
    | .inl _ => j * Nat.clog 2 A
    | .inr (.inl (a, u)) => p a * bits u
    | .inr (.inr ⟨a, e⟩) => p a * (N a).width e
  attach u := .inr (.inl u)
  position
    | .inl () => 0
    | .inr (.inl u) => place u
    | .inr (.inr ⟨a, v⟩) => (N a).position v
  in_ball
    | .inl () => by simp
    | .inr (.inl u) => hball u
    | .inr (.inr ⟨a, v⟩) => (N a).in_ball v

/-- All external ports occupy their prescribed locations. -/
theorem network_placedAt (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).PlacedAt place := fun _ => rfl

/-- Exact cost of the physical profile network, including the selector
spokes. The feeder cables have zero length. -/
theorem network_cost (hp : ∀ a, (N a).PlacedAt place) (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).cost =
      (j * Nat.clog 2 A : ℝ) * (∑ u, ‖place u‖) + ∑ a, (p a : ℝ) * (N a).cost := by
  classical
  have hplace (a : Fin A) (u : P) : (N a).position ((N a).attach u) = place u := hp a u
  unfold Network.cost
  dsimp (config := { instances := true }) only [network]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  dsimp only
  simp [hplace, Nat.cast_mul, ← Finset.mul_sum, mul_assoc]

/-- Cost bound using the paper's per-term cap and the unit-ball placement
of the terminals. -/
theorem network_cost_le (hp : ∀ a, (N a).PlacedAt place) (j : ℕ) (p : Fin A → ℕ)
    (htotal : ∑ a, p a = j) (c : ℝ) (hc : ∀ a, (N a).cost ≤ c) :
    (network N place hball j p).cost ≤ j * (c + Fintype.card P * Nat.clog 2 A) := by
  rw [network_cost N place hball hp]
  have hnorm : ∑ u, ‖place u‖ ≤ (Fintype.card P : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun u _ => hball u)
  have hbank : ∑ a, (p a : ℝ) * (N a).cost ≤ (j : ℝ) * c := by
    calc
      _ ≤ ∑ a, (p a : ℝ) * c := by gcongr with a; exact hc a
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, htotal]
  have hsel := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ (j : ℝ) * Nat.clog 2 A)
  linarith only [hsel, hbank]

/-- Classify every assignment of the layout into selector spokes, feeders
at the terminals, and copies of the original internal cable assignments. -/
def assignmentEquiv (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).Assignment ≃
      ((P → Fin j → Fin (Nat.clog 2 A) → Fin 2) ×
        (∀ a, Fin (p a) → Ports bits) × (∀ a, Fin (p a) → (N a).Assignment)) where
  toFun y := (fun u => spokeBlocks (y (.inl u)),
    (fun a i u => blocks (y (.inr (.inl (a, u)))) i,
     fun a i e => blocks (y (.inr (.inr ⟨a, e⟩))) i))
  invFun z
    | .inl u => spokeBlocks.symm (z.1 u)
    | .inr (.inl (a, u)) => blocks.symm (fun i => z.2.1 a i u)
    | .inr (.inr ⟨a, e⟩) => blocks.symm (fun i => z.2.2 a i e)
  left_inv y := by
    funext e
    rcases e with u | ⟨a, u⟩ | ⟨a, e⟩
    · exact spokeBlocks.symm_apply_apply _
    · exact blocks.symm_apply_apply _
    · exact blocks.symm_apply_apply _
  right_inv := by
    rintro ⟨s, f, z⟩
    simp

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingProfileValue.lean
section

/-!
# Local tables and contraction of the physical histogram network

The origin checks the common selector. A terminal reads only its own
selector, its external bundle and its zero-length feeders. Inside a term
bank each site evaluates copies of its original local table on its
incident cable blocks. No internal site reads the selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {K : Type*}

/-- The center rejects unequal spokes, unused codes and the wrong histogram. -/
def originTest (first : P) (p : Fin A → ℕ) (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    Prop := ∃ w, readSpokes first s = some w ∧ histogram w = p

/-- A terminal checks its own feeders in the order prescribed by its
selector. The external block for each copy is supplied on exactly one feeder. -/
def terminalTest {b : ℕ} (p : Fin A → ℕ) (s : Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Fin b → Bool) (x : Fin (j * b) → Bool) : Prop :=
  ∃ (w : Fin j → Fin A) (hp : histogram w = p),
    decode s = some w ∧ ∀ a i, f a i = blocks x (slots w a hp i)

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

section Tables

variable [CommMonoidWithZero K]

/-- Local tables of the profile layout. The incidence constraints in
`Network.Tables` enforce the locality of every lookup. -/
noncomputable def tables (j : ℕ) (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K) :
    (network N place hball j p).Tables K := by
  classical
  intro site y x
  rcases site with ⟨⟩ | u | ⟨a,v⟩
  · exact if originTest first p (fun u => spokeBlocks (y ⟨.inl u, Or.inl rfl⟩)) then 1 else 0
  · exact if terminalTest p (spokeBlocks (y ⟨.inl u, Or.inr rfl⟩))
      (fun a i => blocks (y ⟨.inr (.inl (a, u)), Or.inl rfl⟩) i) (x ⟨u, rfl⟩) then 1 else 0
  · exact ∏ i : Fin (p a), T a v
      (fun e => blocks (y ⟨.inr (.inr ⟨a, e.val⟩), e.property.imp
        (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))))
        (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))))⟩) i)
      (fun u => blocks (y ⟨.inr (.inl (a, u.val)),
        Or.inr (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))) u.property)⟩) i)

/-- A multiplicative map preserving zero sends every local profile entry to the profile
entry of the mapped tables. The selectors and their zero-one guards agree on both sides. -/
theorem map_tables {L : Type*} [CommMonoidWithZero L] (j : ℕ) (p : Fin A → ℕ)
    (first : P) (T : ∀ a, (N a).Tables K) (f : K →*₀ L)
    (site : (network N place hball j p).Site) (y x) :
    f (tables N place hball j p first T site y x) =
      tables N place hball j p first (fun a v z e => f (T a v z e)) site y x := by
  classical
  rcases site with ⟨⟩ | u | ⟨a, v⟩ <;> dsimp only [tables]
  · split <;> simp_all
  · split <;> simp_all
  · exact map_prod f _ _

end Tables

variable [CommSemiring K]
variable (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K)
variable (x : Ports (fun u => j * bits u))

private noncomputable def weight (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Ports bits) (z : ∀ a, Fin (p a) → (N a).Assignment) : K := by
  classical
  exact (if originTest first p s then 1 else 0) *
    ((∏ u, if terminalTest p (s u) (fun a i => f a i u) (x u) then 1 else 0) *
      ∏ a, ∏ i, ∏ v, (N a).read (T a) (z a i) (f a i) v)

private theorem localProduct (y : (network N place hball j p).Assignment) :
    (∏ site, (network N place hball j p).read (tables N place hball j p first T) y x site) =
      let u := assignmentEquiv N place hball j p y
      weight N p first T x u.1 u.2.1 u.2.2 := by
  classical
  let R := network N place hball j p
  let V := fun site : Unit ⊕ P ⊕ (Σ a, (N a).Site) => R.read (tables N place hball j p first T) y x site
  change ∏ site : Unit ⊕ P ⊕ (Σ a, (N a).Site), V site = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sigma]
  dsimp only [weight]
  congr 2
  apply Finset.prod_congr rfl
  intro a _
  rw [← Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (v : (N a).Site) (i : Fin (p a)) =>
    (N a).read (T a) ((assignmentEquiv N place hball j p y).2.2 a i)
      ((assignmentEquiv N place hball j p y).2.1 a i) v)]
  rfl

omit [Fintype P] in
private theorem routed_iff (w : Fin j → Fin A) (hw : histogram w = p)
    (f : ∀ a, Fin (p a) → Ports bits) :
    (∀ u, terminalTest p ((broadcast (P := P) w) u) (fun a i => f a i u) (x u)) ↔
      f = fun a i => externalBlock x (slots w a hw i) := by
  constructor
  · intro h
    funext a i u
    obtain ⟨w', hwp, hc, hf⟩ := h u
    have hd := (decode_eq_some_iff ((broadcast (P := P) w) u) w).2 rfl
    have e := Option.some.inj (hc.symm.trans hd)
    subst w'
    exact hf a i
  · rintro rfl u
    exact ⟨w, hw, (decode_eq_some_iff _ _).2 rfl, fun _ _ => rfl⟩

open scoped Classical in
private theorem sum_feeders (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    (∑ f : ∀ a, Fin (p a) → Ports bits, ∑ z : ∀ a, Fin (p a) → (N a).Assignment,
      weight N p first T x s f z) =
      (readSpokes first s).elim 0
        (bankContraction p (externalBlock x) (fun a input z => ∏ v, (N a).read (T a) z input v)) := by
  classical
  cases hs : readSpokes first s with
  | none =>
    have hn : ¬ originTest first p s := by rintro ⟨w, h, _⟩; simp [hs] at h
    simp [weight, hn]
  | some w =>
    by_cases hw : histogram w = p
    · have ho : originTest first p s := ⟨w, hs, hw⟩
      have hb : s = broadcast w := (readSpokes_eq_some_iff first _ _).1 hs
      subst s
      simp only [weight, ho, ite_true, one_mul, Fintype.prod_ite_zero, Finset.prod_const_one,
        routed_iff p x w hw, Option.elim_some, bankContraction, hw, dite_true]
      simp [ite_mul, Finset.sum_ite_irrel]
    · have hn : ¬ originTest first p s := by
        rintro ⟨w', hd, hwp⟩
        exact hw ((Option.some.inj (hs.symm.trans hd)) ▸ hwp)
      simp [weight, hn, bankContraction, hw]

/-- The physical histogram network computes the sum of the tensor products
of the original network values, over exactly the words of the specified
profile. Both the selector and internal bank assignments are summed in
`Network.value`. -/
theorem network_value :
    (network N place hball j p).value (tables N place hball j p first T) x =
      ∑ w : Fin j → Fin A with histogram w = p, ∏ i, (N (w i)).value (T (w i)) (externalBlock x i) := by
  classical
  unfold Network.value
  calc
    _ = ∑ y, weight N p first T x y.1 y.2.1 y.2.2 :=
      Fintype.sum_equiv (assignmentEquiv N place hball j p) _ _ (localProduct N place hball p first T x)
    _ = ∑ s, (readSpokes first s).elim 0
        (bankContraction p (externalBlock x) (fun a input z => ∏ v, (N a).read (T a) z input v)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      exact sum_feeders N p first T x s
    _ = _ := profileContraction first p (externalBlock x) _

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end
