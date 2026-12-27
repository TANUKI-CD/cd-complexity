-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ParseBatchPrewireBudget
import OAI.Computability.BorderVNP.TransmissionExteriorWire
import OAI.Computability.VPVNP.FlatteningBlockRank
import OAI.Computability.BorderVNP.ModelExtension
import OAI.Computability.VPVNP.SpectralPolynomialBound
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.RoutingISACallInversion
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.BranchIncidenceCount

-- OAI/Computability/BorderVNP/ParseBatchPrewireValue.lean
section

/-! # Summation of the physical within-team variables before placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Prewire

open VPVNP BooleanTranscript
open scoped BigOperators Classical

variable {X Y I W J A : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype W] [Fintype J]
    [CommSemiring A] {s : ℕ} (f : X → (Y ⊕ I) ⊕ Bool) (c : BooleanTranscript.Circuit (X ⊕ W) s)
    (weighted : J → W) (weight : J → Bool → A)

/-- Free public slots, private team links and clamps assign each original query bit. -/
def readInput (y : Y → Bool) (privateBits : I → Bool) (x : X) : Bool :=
  (f x).elim (Sum.elim y privateBits) id

/-- The rewired physical network sums each interior wire assignment exactly once.
Repeated uses in the old query refer to the same bit of that assignment. -/
theorem rewire_value (y : Y → Bool) :
    let c' := circuit (projection f) c
    let w' : J → I ⊕ W := fun j => Sum.inr (weighted j)
    (BooleanLayout.layout c' w').network.value
      ((BooleanLayout.layout c' w').tables (BooleanLayout.factor c' weight)) (fun i _ => y i) =
    ∑ h : I → Bool, (BooleanLayout.layout c weighted).network.value
      ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c weight))
      (fun i _ => readInput f y h i) := by
  dsimp only
  rw [BooleanLayout.value_eq]
  simp_rw [BooleanLayout.value_eq]
  let term (p : (I → Bool) × (W → Bool)) :=
    if c.eval (Sum.elim (readInput f y p.1) p.2) then ∏ j, weight j (p.2 (weighted j)) else 0
  trans ∑ p, term p
  · apply Finset.sum_equiv (Equiv.sumArrowEquivProdArrow I W Bool) (fun _ => by simp)
    intro z _
    rw [circuit_eval]
    have he : (fun i : X ⊕ W => (projection f i).elim (Sum.elim y z) id) =
        Sum.elim (readInput f y (z ∘ Sum.inl)) (z ∘ Sum.inr) := by
      funext i
      rcases i with x | w
      · rcases h : f x with yi | b
        · rcases yi with y' | p <;> simp [projection,readInput,h]
        · simp [projection,readInput,h]
      · rfl
    rw [he]
    rfl
  · rw [Fintype.sum_prod_type]

end ParseBatch.Prewire

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewPortReads.lean
section

/-! # Reading the three public fields of a processor

The coordinates are the physical bit offsets in the prewired Boolean input.
Exterior partners are enumerated in the local order that skips the current team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamContraction ParseBatch

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
  (team : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (j : Fin r)

private theorem lookup (i : Fin (Prewire.publicWidth G)) :
    some (Prewire.publicBits G team pin ext (j,i)) =
      (((G.program ++ List.ofFn (G.literal team j)) ++
        List.ofFn (fun off : Fin (R*link) =>
          let kb := finProdFinEquiv.symm off
          ext (Layout.blockOf team (team.succAbove kb.1) (team.ne_succAbove kb.1), j, kb.2))) ++
        List.ofFn (fun a : Fin (G.program.length+t) => liveBit team pin (finProdFinEquiv (j,a)).val))[i.val]? := by
  let fields := G.processorFields team pin ext 0 0 0
  have hi : i.val < (fields.row j).length := by
    rw [fields.row_length j]
    simpa [Prewire.publicWidth, Wiring.pinLayout, RoutingISA.Pins.Layout.stride,
      RoutingISA.Pins.Layout.offset, two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using i.isLt
  change some ((fields.row j)[i.val]'hi) = _
  rw [← List.getElem?_eq_getElem hi]
  apply congrArg (fun l : List Bool => l[i.val]?)
  change (((G.program ++ List.ofFn (G.literal team j)) ++
    (Layout.exteriorRows team j (assignments ext (fun _ (_ : Edge) => false))).flatten) ++ _) = _
  rw [Layout.flatten_exteriorRows team j _ pin]
  rfl

/-- The first field reads a bit of the processor's program followed by its literal tail. -/
theorem publicBits_literal (a : Fin (G.program.length+t)) :
    Prewire.publicBits G team pin ext (j, ⟨a.val, by
      unfold Prewire.publicWidth
      have := a.isLt
      omega⟩) =
      (G.program ++ List.ofFn (G.literal team j))[a.val]'(by simp) := by
  apply Option.some.inj
  rw [lookup]
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
    List.getElem?_append_left (by simp), List.getElem?_eq_getElem (by simp)]

private theorem exterior_lt (k : Fin R) (b : Fin link) : k.val*link+b.val < R*link := by
  simpa [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm] using (finProdFinEquiv (k,b)).isLt

/-- A partner field reads the common exterior wire of the two teams at the same
processor and the same within-link bit. -/
theorem publicBits_exterior (k : Fin R) (b : Fin link) :
    Prewire.publicBits G team pin ext (j, ⟨G.program.length+t+(k.val*link+b.val), by
      unfold Prewire.publicWidth
      have := exterior_lt k b
      omega⟩) =
      ext (Layout.blockOf team (team.succAbove k) (team.ne_succAbove k), j, b) := by
  have hk := exterior_lt k b
  have pos : (finProdFinEquiv (k,b)).val = k.val*link+b.val := by
    simp only [finProdFinEquiv_apply_val]
    ac_rfl
  apply Option.some.inj
  rw [lookup, List.getElem?_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
    List.getElem?_append_right (by simp only [List.length_append, List.length_ofFn]; omega)]
  simp only [List.length_append, List.length_ofFn, Nat.add_sub_cancel_left]
  rw [← pos, List.getElem?_eq_getElem (by
    simp only [List.length_ofFn]
    exact (finProdFinEquiv (k,b)).isLt), List.getElem_ofFn]
  simp only [Fin.eta, Equiv.symm_apply_apply]

/-- The final field reads the flat live-pin coordinate for this processor. -/
theorem publicBits_pin (a : Fin (G.program.length+t)) :
    Prewire.publicBits G team pin ext (j, ⟨G.program.length+t+R*link+a.val, by
      unfold Prewire.publicWidth
      have := a.isLt
      omega⟩) =
      liveBit team pin (finProdFinEquiv (j,a)).val := by
  apply Option.some.inj
  rw [lookup, List.getElem?_append_right (by simp only [List.length_append, List.length_ofFn]; omega)]
  simp only [List.length_append, List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewPorts.lean
section

/-! # The literal, exterior and pin slots of a physical public port

A bit of an unordered exterior cable has two ends. The team at either end
reads it in the row for the same processor, at the skipped rank of the other
team. Literal and pin slots retain their individual processor addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamContraction

/-- Each processor keeps two distinct fields of width `w`, for the literal
(left summand) and the additional pin input (right summand). -/
abbrev FreePort (R r w : ℕ) := Fin (R+1) × Fin r × (Fin w ⊕ Fin w)

/-- Team, processor and bit position of the physical public input. -/
abbrev PublicPort (R r w link : ℕ) := Fin (R+1) × Fin r × Fin (2*w+R*link)

private abbrev RowField (R w link : ℕ) := Fin w ⊕ ((Fin R × Fin link) ⊕ Fin w)

private def rowFieldEquiv (R w link : ℕ) : RowField R w link ≃ Fin (2*w+R*link) :=
  ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans
    finSumFinEquiv).trans (finCongr (by omega))

private def portFields (R r w link : ℕ) :
    FreePort R r w ⊕ (Bool × Exterior R r link) ≃ Fin (R+1) × Fin r × RowField R w link where
  toFun
    | .inl (u,j,.inl a) => (u,j,.inl a)
    | .inl (u,j,.inr a) => (u,j,.inr (.inr a))
    | .inr (s,b,j,z) =>
      let ends := endpointEquiv R (s,b)
      (ends.1,j,.inr (.inl (ends.2,z)))
  invFun
    | (u,j,.inl a) => .inl (u,j,.inl a)
    | (u,j,.inr (.inr a)) => .inl (u,j,.inr a)
    | (u,j,.inr (.inl (k,z))) =>
      let ends := (endpointEquiv R).symm (u,k)
      .inr (ends.1,ends.2,j,z)
  left_inv := by
    rintro (⟨u,j,a | a⟩ | ⟨s,b,j,z⟩)
    · rfl
    · rfl
    · dsimp only
      simp
  right_inv := by
    rintro ⟨u,j,a | (⟨k,z⟩ | a)⟩
    · rfl
    · dsimp only
      simp
    · rfl

/-- Every public port is either a free literal/pin slot or one of the two
ordered ends of a bit of the original global exterior assignment. -/
def publicPortEquiv (R r w link : ℕ) :
    FreePort R r w ⊕ (Bool × Exterior R r link) ≃ PublicPort R r w link :=
  (portFields R r w link).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (rowFieldEquiv R w link)))

variable {R r w link : ℕ}

/-- Literal bits occupy the initial contiguous segment of a processor. -/
theorem publicPortEquiv_literal (u : Fin (R+1)) (j : Fin r) (a : Fin w) :
    publicPortEquiv R r w link (.inl (u,j,.inl a)) = (u,j,⟨a.val,by have := a.isLt; omega⟩) := rfl

/-- The additional pin field starts immediately after the partner fields. -/
theorem publicPortEquiv_pin (u : Fin (R+1)) (j : Fin r) (a : Fin w) :
    publicPortEquiv R r w link (.inl (u,j,.inr a)) =
      (u,j,⟨w+R*link+a.val,by have := a.isLt; omega⟩) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Fin.ext ?_))
  · rfl
  · rfl
  change w + (R*link+a.val) = w+R*link+a.val
  omega

/-- The two physical occurrences of an exterior bit share their processor
index and their offset within the partner field. -/
theorem publicPortEquiv_exterior (s : Bool) (b : Routing.Block (R+1)) (j : Fin r) (z : Fin link) :
    publicPortEquiv R r w link (.inr (s,b,j,z)) = (fieldTeam b s,j,
      ⟨w+((fieldRank b s).val*link+z.val),by
        have h := (finProdFinEquiv (fieldRank b s,z)).isLt
        change z.val + link*(fieldRank b s).val < R*link at h
        rw [Nat.mul_comm link, Nat.add_comm z.val] at h
        omega⟩) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Fin.ext ?_))
  · rfl
  · rfl
  change w + (z.val + link*(fieldRank b s).val) = w + ((fieldRank b s).val*link+z.val)
  rw [Nat.mul_comm link, Nat.add_comm z.val]

/-- Install the public bit partition in any stored presentation of the final
physical port set, preserving both the processor order and the exterior pairing. -/
def storedPortEquiv {P : Type} (physical : PublicPort R r w link ≃ P) :
    FreePort R r w ⊕ (Bool × Exterior R r link) ≃ P :=
  (publicPortEquiv R r w link).trans physical

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Read the literal or the live (possibly clamped) pin input before exterior sewing. -/
def freeBits (pin : Fin d → Bool) : FreePort R r (G.program.length+t) → Bool
  | (u,j,.inl a) => (G.program ++ List.ofFn (G.literal u j))[a.val]'(by simp)
  | (u,j,.inr a) => liveBit u pin (finProdFinEquiv (j,a)).val

/-- At every named end the prewired physical table reads the original
literal, pin or common exterior bit specified by the partition. -/
theorem publicBits_at (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (x : FreePort R r (G.program.length+t) ⊕ (Bool × Exterior R r link)) :
    let p := publicPortEquiv R r (G.program.length+t) link x
    ParseBatch.Prewire.publicBits G p.1 pin ext p.2 =
      Sum.elim (freeBits G pin) (fun e => ext e.2) x := by
  rcases x with ⟨u,j,a | a⟩ | ⟨s,b,j,z⟩
  · dsimp only
    rw [publicPortEquiv_literal]
    exact publicBits_literal G u pin ext j a
  · dsimp only
    rw [publicPortEquiv_pin]
    exact publicBits_pin G u pin ext j a
  · dsimp only
    rw [publicPortEquiv_exterior]
    calc
      _ = ext (Layout.blockOf (fieldTeam b s) ((fieldTeam b s).succAbove (fieldRank b s))
        ((fieldTeam b s).ne_succAbove (fieldRank b s)),j,z) :=
        publicBits_exterior G (fieldTeam b s) pin ext j (fieldRank b s) z
      _ = ext (b,j,z) := by simp only [succAbove_fieldRank, blockOf_fieldTeam]

/-- At every position in the whole physical row the inverse partition reads
the same bit as the processor's actual prewired input. -/
theorem publicBits_equiv (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (p : PublicPort R r (G.program.length+t) link) :
    ParseBatch.Prewire.publicBits G p.1 pin ext p.2 =
      Sum.elim (freeBits G pin) (fun e => ext e.2)
        ((publicPortEquiv R r (G.program.length+t) link).symm p) := by
  simpa only [Equiv.apply_symm_apply] using
    publicBits_at G pin ext ((publicPortEquiv R r (G.program.length+t) link).symm p)

/-- Reading through any saved numbering of the physical input ports preserves
the free fields and both occurrences of every globally shared exterior bit. -/
theorem publicBits_stored {P : Type} (physical : PublicPort R r (G.program.length+t) link ≃ P)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (p : P) :
    ParseBatch.Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2 =
      Sum.elim (freeBits G pin) (fun e => ext e.2) ((storedPortEquiv physical).symm p) :=
  publicBits_equiv G pin ext (physical.symm p)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchSpecialization.lean
section

/-!
# Preserving a rational row relation in small prime characteristic

The coefficient matrix in Lemma 9.1 of *An explicit VNP family requires
superpolynomial border circuit size over every field* has many more columns
than rows. A maximal minor of the original matrix preserves the rank on
reduction. Since adjoining the target row did not increase the rational rank,
it cannot increase the rank modulo the chosen prime either.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open Set VPVNP VPVNP.CertificateReduction VPVNP.Crossing VPVNP.RankQuery

private theorem cast_augment {n m : ℕ} (R : Type*) [CommRing R]
    (M : Matrix (Fin n) (Fin m) ℤ) (v : Fin m → ℤ) :
    castMatrix R (augment M v) = augment (castMatrix R M) (fun j => (v j : R)) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- Any prime preserving a maximal minor of the coefficient matrix preserves
membership of the target in its row span. -/
theorem rowSpan_of_not_dvd_minor {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (v : Fin m → ℤ)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (castMatrix ℚ M).row))
    (I : powersetCard (Fin n) (castMatrix ℚ M).rank)
    (J : powersetCard (Fin m) (castMatrix ℚ M).rank)
    (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ compound _ M I J) :
    (fun j => (v j : ZMod p)) ∈ Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  have hr : (castMatrix ℚ (augment M v)).rank ≤ (castMatrix ℚ M).rank := by
    rw [cast_augment, ← not_lt, rank_lt_augment_iff]
    exact not_not_intro hv
  have hn : compound _ (castMatrix (ZMod p) M) I J ≠ 0 := by
    rw [cast_compound]
    exact fun h => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hle : (castMatrix ℚ M).rank ≤ (castMatrix (ZMod p) M).rank :=
    le_of_not_gt (fun hlt => hn (compound_eq_zero_of_rank_lt _ hlt I J))
  by_contra h
  have hlt := (rank_lt_augment_iff _ _).mpr h
  rw [← cast_augment] at hlt
  exact hlt.not_ge ((rank_mod_le_rat (augment M v) p).trans (hr.trans hle))

private theorem prime_size {a b e q p : ℕ} (hq : q ≤ 2 ^ a)
    (hp : p ≤ 2 * ((a+b)*q + e + 2)^2) :
    p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) := by
  have hbase : (a+b)*q + e + 2 ≤ 2 ^ (a + Nat.clog 2 (a+b+e+2)) := calc
    (a+b)*q + e + 2 ≤ (a+b)*2^a + (e+2)*2^a := by
      have h := Nat.mul_le_mul_left (a+b) hq
      have h' := Nat.le_mul_of_pos_right (e+2) (by positivity : 0 < 2^a)
      omega
    _ = (a+b+e+2)*2^a := by ring
    _ ≤ 2 ^ Nat.clog 2 (a+b+e+2) * 2^a :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_comm]
  refine hp.trans ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase 2)).trans ?_)
  rw [← pow_mul, Nat.mul_comm (a + _), pow_succ, Nat.mul_comm]

private theorem good_prime_fin {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (v : Fin m → ℤ) (exclusion : ℤ) (a b e : ℕ)
    (hn : n ≤ 2 ^ a) (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ b)
    (hex : exclusion ≠ 0) (he : exclusion.natAbs ≤ 2 ^ e)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (castMatrix ℚ M).row)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) ∧
      ¬ (p : ℤ) ∣ exclusion ∧
      (fun j => (v j : ZMod p)) ∈ Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  let N := castMatrix ℚ M
  let q := N.rank
  have hq : q ≤ 2 ^ a := (by simpa [q] using N.rank_le_card_height : q ≤ n).trans hn
  obtain ⟨I, hI, _⟩ := exists_isolatedBasis ℚ N.row N.rank_eq_finrank_span_row
  obtain ⟨J, hJ, _⟩ := exists_isolatedBasis ℚ N.col N.rank_eq_finrank_span_cols
  have hIJ := (compound_ne_zero_iff N rfl I J).mpr ⟨hI, hJ⟩
  let D := compound q M I J
  have hD : D ≠ 0 := by
    intro h
    apply hIJ
    rw [cast_compound]
    change (D : ℚ) = 0
    rw [h, Int.cast_zero]
  have hsize : D.natAbs ≤ 2 ^ ((a+b)*q) := calc
    D.natAbs ≤ q.factorial * (2 ^ b)^q := natAbs_compound_le M _ hM I J
    _ ≤ (2 ^ a)^q * (2 ^ b)^q :=
      Nat.mul_le_mul_right _ (q.factorial_le_pow.trans (Nat.pow_le_pow_left hq q))
    _ = 2 ^ ((a+b)*q) := by rw [← mul_pow, ← pow_add, pow_mul]
  have hprod : (D * exclusion).natAbs ≤ 2 ^ ((a+b)*q + e) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul hsize he
  obtain ⟨p, hp, hbound, havoid⟩ :=
    exists_small_prime_not_dvd_int (mul_ne_zero hD hex) hprod
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hp, prime_size hq hbound, fun h => havoid (dvd_mul_of_dvd_right h _),
    rowSpan_of_not_dvd_minor M v hv I J p (fun h => havoid (dvd_mul_of_dvd_left h _))⟩

private theorem rowSpan_reindex {K I J I' J' : Type*} [Field K]
    (M : Matrix I J K) (v : J → K) (rows : I' ≃ I) (cols : J' ≃ J) :
    v ∘ cols ∈ Submodule.span K (range (M.submatrix rows cols).row) ↔
      v ∈ Submodule.span K (range M.row) := by
  let E := LinearEquiv.funCongrLeft K K cols
  change E v ∈ Submodule.span K (range ((E ∘ M.row) ∘ rows)) ↔ _
  rw [rows.surjective.range_comp, range_comp]
  change E v ∈ Submodule.span K (E.toLinearMap '' range M.row) ↔ _
  rw [← Submodule.map_span]
  constructor
  · rintro ⟨w, hw, he⟩
    exact E.injective he ▸ hw
  · exact fun hv => ⟨v, hv, rfl⟩

/-- Row relations survive scalar extension along any ring homomorphism. -/
theorem rowSpan_map {I J R S : Type*} [Fintype I] [CommRing R] [CommRing S]
    (M : Matrix I J R) (v : J → R) (f : R →+* S)
    (hv : v ∈ Submodule.span R (range M.row)) :
    f ∘ v ∈ Submodule.span S (range (M.map f).row) := by
  rw [← range_vecMulLinear] at hv ⊢
  obtain ⟨w, rfl⟩ := hv
  refine ⟨f ∘ w, ?_⟩
  funext j
  simp [Matrix.vecMul, dotProduct, Matrix.map_apply]

/-- With at most `2^a` rows, `b` bits per entry and a fixed exclusion integer
of absolute value at most `2^e`, one prime of the displayed size preserves
the target row relation over every field of that characteristic. -/
theorem exists_bounded_rowSpan_prime {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℤ) (v : J → ℤ) (exclusion : ℤ) (a b e : ℕ)
    (hn : Fintype.card I ≤ 2 ^ a) (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ b)
    (hex : exclusion ≠ 0) (he : exclusion.natAbs ≤ 2 ^ e)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (M.map (Int.castRingHom ℚ)).row)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) ∧
      ¬ (p : ℤ) ∣ exclusion ∧ ∀ (K : Type*) [Field K] [CharP K p],
      (fun j => (v j : K)) ∈ Submodule.span K (range (M.map (Int.castRingHom K)).row) := by
  classical
  let rows := (Fintype.equivFin I).symm
  let cols := (Fintype.equivFin J).symm
  obtain ⟨p, hp, hsize, hnot, hm⟩ := good_prime_fin (M.submatrix rows cols) (v ∘ cols)
    exclusion a b e hn (fun i j => hM _ _) hex he
    ((rowSpan_reindex (M.map (Int.castRingHom ℚ)) (fun j => (v j : ℚ)) rows cols).mpr hv)
  refine ⟨p, hp, hsize, hnot, ?_⟩
  intro K _ _
  let : Fact p.Prime := ⟨hp⟩
  have h := (rowSpan_reindex (M.map (Int.castRingHom (ZMod p))) (fun j => (v j : ZMod p))
    rows cols).mp hm
  have hh := rowSpan_map _ _ (ZMod.castHom (dvd_refl p) K) h
  simpa only [Function.comp_def, map_intCast, Int.coe_castRingHom,
    Matrix.map, Matrix.of_apply] using hh

end Specialization

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchSpecializationBoundedClosure.lean
section

/-!
# Specializing bounded-degree equations at a prime of controlled size

Lemma 9.1 uses one prime for every relation over the algebraic closure of the
residue field. The bound below depends on the parameter dimension and the degree
and height bounds of the coordinate map. It also avoids any prescribed nonzero
integer whose prime divisors are forbidden by the tensor identities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial
open scoped Matrix

/-- A bound on the binary exponent of the chosen prime. Here `h` is the number of
parameters, `d` bounds the coordinate degrees, `D` is the tested relation degree,
`b` bounds the binary logarithms of coefficient norms, and `e` bounds the
binary logarithm of the exclusion integer. -/
def primeExponent (h d D b e : ℕ) : ℕ :=
  let a := Nat.clog 2 (d * D + 1) * h
  2 * (a + Nat.clog 2 (a + b * D + e + 2)) + 1

/-- A characteristic-zero image-closure inclusion gives, at one prime avoiding the
exclusion, every relation up to the specified degree over every infinite field of that
characteristic. The target coordinate count does not enter the bound for the prime. -/
theorem exists_prime_preserving_bounded_equations {ι σ E : Type*}
    [Finite ι] [Fintype σ] [Field E] [CharZero E] (Y : ι → MvPolynomial σ ℤ) (c : ι → ℤ)
    (d D b e : ℕ) (z : ℤ) (hz : z ≠ 0) (hzbound : z.natAbs ≤ 2 ^ e)
    (hd : ∀ i, (Y i).totalDegree ≤ d) (hb : ∀ i, coefficientNorm (Y i) ≤ 2 ^ b)
    (hc : Int.castRingHom E ∘ c ∈ imageClosure (polynomialImage
      (fun i => map (Int.castRingHom E) (Y i)))) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ primeExponent (Fintype.card σ) d D b e ∧
      ¬ (p : ℤ) ∣ z ∧ ∀ (K : Type*) [Field K] [CharP K p] [Infinite K],
      ∀ q : MvPolynomial ι K, q.totalDegree ≤ D →
        (∀ y ∈ polynomialImage (fun i => map (Int.castRingHom K) (Y i)), eval y q = 0) →
        eval (Int.castRingHom K ∘ c) q = 0 := by
  let f : ℚ →+* E := Rat.castHom E
  have hf : f.comp (Int.castRingHom ℚ) = Int.castRingHom E := Subsingleton.elim _ _
  have hq (i : ι) : (map (Int.castRingHom ℚ) (Y i)).totalDegree ≤ d :=
    (Finset.sup_mono (support_map_subset _ _)).trans (hd i)
  have he : f ∘ (Int.castRingHom ℚ ∘ c) = Int.castRingHom E ∘ c := by
    funext i
    exact DFunLike.congr_fun hf (c i)
  have hrow := rowExpression_of_mem_imageClosure_extension f D
    (fun i => map (Int.castRingHom ℚ) (Y i)) hq (Int.castRingHom ℚ ∘ c)
    (by simpa only [he, map_map, hf] using hc)
  rw [relationMatrix_map, pointRow_map] at hrow
  have hspan : ((Int.castRingHom ℚ) ∘ pointRow c D) ∈ Submodule.span ℚ
      (Set.range ((relationMatrix Y d D).map (Int.castRingHom ℚ)).row) := by
    rw [← range_vecMulLinear]
    exact hrow
  obtain ⟨p, hp, hbound, hnot, hK⟩ :=
    Specialization.exists_bounded_rowSpan_prime (relationMatrix Y d D) (pointRow c D) z
      (Nat.clog 2 (d * D + 1) * Fintype.card σ) (b * D) e
      (relationMatrix_row_bound σ d D) (relationMatrix_entry_bound Y d D b hb) hz hzbound hspan
  refine ⟨p, hp, hbound, hnot, ?_⟩
  intro K _ _ _ q hdegree hvan
  have hr := hK K
  rw [← range_vecMulLinear] at hr
  apply vanishes_of_rowExpression (d := d) _ _ _ q hdegree hvan
  rw [relationMatrix_map, pointRow_map]
  exact hr

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchSpecializationBits.lean
section

/-!
# Polynomial bit length of the specialization prime

The determinant may have exponentially many binary digits. Its avoiding
prime has polynomially many, even for the effective separating-degree bound
obtained from a Perron relation. The size parameter here is the manuscript's
`M` in §9.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open VPVNP PolynomiallyBounded

/-- Polynomial parameter dimension and polynomial logarithms of the degree
and height allowances suffice for the row-specialization prime. -/
theorem polynomiallyBounded_primeExponent {h d D b e : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hd : PolynomiallyBounded fun n => Nat.clog 2 (d n))
    (hD : PolynomiallyBounded fun n => Nat.clog 2 (D n))
    (hb : PolynomiallyBounded fun n => Nat.clog 2 (b n))
    (he : PolynomiallyBounded fun n => Nat.clog 2 (e n)) :
    PolynomiallyBounded fun n => primeExponent (h n) (d n) (D n) (b n) (e n) := by
  have ha := (clog_add (clog_mul hd hD) (.clog (.const 1))).mul hh
  exact ((PolynomiallyBounded.const 2).mul (ha.add
      (clog_add (clog_add (clog_add ha.clog (clog_mul hb hD)) he) (.clog (.const 2))))).add (.const 1)

/-- With the effective separating degree in `h+1` parameters, the resulting
prime exponent is still polynomially bounded. -/
theorem polynomiallyBounded_perron_primeExponent {h d b e : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hd : PolynomiallyBounded fun n => Nat.clog 2 (d n))
    (hb : PolynomiallyBounded fun n => Nat.clog 2 (b n))
    (he : PolynomiallyBounded fun n => Nat.clog 2 (e n)) :
    PolynomiallyBounded fun n => primeExponent (h n) (d n)
      (2 * RadicalCertificate.perronSimplexBound (h n + 1) (d n + 1)) (b n) (e n) := by
  apply polynomiallyBounded_primeExponent hh hd _ hb he
  exact PolynomiallyBounded.clog_mul (.clog (.const 2))
    (RadicalCertificate.polynomiallyBounded_clog_perronSimplexBound (hh.add (.const 1))
      (PolynomiallyBounded.clog_add hd (.clog (.const 1))))

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACallSetup.lean
section

/-! # Exact ordinary executions for the cell-call directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {s : Bank w} {m : Memory w} {f : Frame} {i : ℕ}

private theorem ready_update {d : Reg} (hd : 6 < d.val) (v : Word w) (h : f.Ready i s) :
    f.Ready i (Function.update s d v) := by
  have ne (j : Reg) (hj : j.val ≤ 6) : j ≠ d := by rintro rfl; omega
  simpa only [Frame.Ready, Function.update_of_ne (ne 0 (by decide)),
    Function.update_of_ne (ne 1 (by decide)), Function.update_of_ne (ne 2 (by decide)),
    Function.update_of_ne (ne 3 (by decide)), Function.update_of_ne (ne 4 (by decide)),
    Function.update_of_ne (ne 5 (by decide)), Function.update_of_ne (ne 6 (by decide))] using h

private def frameBank (s : Bank w) (m : Memory w) (pub : Arg → Word w) (d : Reg)
    (field : Word 8) : Bank w :=
  let u := Function.update (Function.update s 62 (pub 0)) 63 (Fin.ofNat _ field.val)
  Function.update (Function.update u 62 (BinaryOp.add.eval (u 62) (u 63))) d
    (m ((pub 0).val + field.val))

private theorem frame_run (d : Reg) (field : Word 8) (fit : (pub 0).val + field.val < 2^w) :
    Runs pub macros (readFrame d 62 63 field) s m
      [tick w, tick w, tick w, loadEvent m ((pub 0).val + field.val)] (frameBank s m pub d field) m := by
  let u := Function.update s 62 (pub 0)
  let v := Function.update u 63 (Fin.ofNat _ field.val : Word w)
  let z := Function.update v 62 (BinaryOp.add.eval (v 62) (v 63))
  have a : Runs pub macros (.publicWord 62 0) s m [tick w] u m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.constant 63 field) u m [tick w] v m := Runs.localStep m rfl rfl
  have c : Runs pub macros (.binary .add 62 62 63) v m [tick w] z m := Runs.localStep m rfl rfl
  have addr : (z 62).val = (pub 0).val + field.val := by
    simp only [z, v, u, Function.update_self, Function.update_of_ne (by decide : (62 : Reg) ≠ 63),
      BinaryOp.eval, Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : field.val < 2^w),
      Nat.mod_eq_of_lt fit]
  have h := Runs.load pub macros d 62 z m
  rw [addr] at h
  exact a.seq (b.seq (c.seq h))

/-- Reading the three physical frame words initializes the entire live register invariant. -/
theorem setup_run (fit : (pub 0).val + 15 < 2^w) :
    ∃ t, Runs pub macros setup s m (setupTrace pub m) t m ∧ (Frame.ofMemory pub m).Ready 0 t := by
  let u₀ := Function.update s 0 (0 : Word w)
  let u₁ := Function.update u₀ 1 (1 : Word w)
  let u₂ := Function.update u₁ 2 (3 : Word w)
  let u₃ := frameBank u₂ m pub 3 0
  let u₄ := frameBank u₃ m pub 4 14
  let u₅ := frameBank u₄ m pub 5 15
  let u₆ := Function.update u₅ 6 (u₅ 0)
  have a : Runs pub macros (.constant 0 0) s m [tick w] u₀ m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.constant 1 1) u₀ m [tick w] u₁ m := Runs.localStep m rfl rfl
  have c : Runs pub macros (.constant 2 3) u₁ m [tick w] u₂ m := Runs.localStep m rfl rfl
  have d := frame_run (s := u₂) (m := m) (macros := macros) 3 0
    (show (pub 0).val + (0 : Word 8).val < 2^w from by change (pub 0).val + 0 < 2^w; omega)
  have e := frame_run (s := u₃) (m := m) (macros := macros) 4 14
    (show (pub 0).val + (14 : Word 8).val < 2^w from by change (pub 0).val + 14 < 2^w; omega)
  have f := frame_run (s := u₄) (m := m) (macros := macros) 5 15 fit
  have g : Runs pub macros (.copy 6 0) u₅ m [tick w] u₆ m := Runs.localStep m rfl rfl
  refine ⟨u₆, a.seq (b.seq (c.seq (d.seq (e.seq (f.seq g))))), ?_⟩
  simp (config := { decide := true }) [Frame.Ready, Frame.ofMemory, u₆, u₅, u₄, u₃, u₂, u₁,
    u₀, frameBank, Nat.mod_eq_of_lt (by omega : 3 < 2^w),
    Nat.mod_eq_of_lt (by omega : 1 < 2^w)]

/-- Multiplication and addition compute the true owner address before the physical load. -/
theorem owner_run (ready : f.Ready i s) (fit : f.address i + 2 < 2 ^ w) :
    ∃ t, Runs pub macros readOwner s m [tick w, tick w, loadEvent m (f.address i)] t m ∧
      f.Ready i t ∧ (t 7).val = f.address i ∧ t 8 = m (f.address i) := by
  let r₁ := Function.update s 7 (BinaryOp.mul.eval (s 6) (s 2))
  let r₂ := Function.update r₁ 7 (BinaryOp.add.eval (r₁ 7) (r₁ 4))
  have a : Runs pub macros (.binary .mul 7 6 2) s m [tick w] r₁ m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.binary .add 7 7 4) r₁ m [tick w] r₂ m := Runs.localStep m rfl rfl
  have hx := ready.2.2.2.2.2.2
  have hy := ready.2.2.1
  have hb := ready.2.2.2.2.1
  have hmul : i * 3 < 2 ^ w := by unfold Frame.address at fit; omega
  have haddr : (r₂ 7).val = f.address i := by
    simp (config := { decide := true }) only [r₂, r₁, BinaryOp.eval, Function.update_self,
      Function.update_of_ne (by decide : (4 : Reg) ≠ 7), Fin.val_add, Fin.val_mul,
      hx, hy, hb, Nat.mod_eq_of_lt hmul]
    exact Nat.mod_eq_of_lt (show f.address i < 2^w by omega)
  have c := Runs.load pub macros 8 7 r₂ m
  rw [haddr] at c
  refine ⟨_, a.seq (b.seq c), ready_update (by decide) _ (ready_update (by decide) _
    (ready_update (by decide) _ ready)), ?_, Function.update_self ..⟩
  simpa (config := { decide := true }) using haddr

/-- The two loads fetch the actual pointer and length in the adjacent columns. -/
theorem args_run (ready : f.Ready i s) (addr : (s 7).val = f.address i)
    (fit : f.address i + 2 < 2 ^ w) :
    ∃ t, Runs pub macros readArgs s m
        [tick w, loadEvent m (f.address i + 1), tick w, loadEvent m (f.address i + 2)] t m ∧
      f.Ready i t ∧ t 9 = m (f.address i + 1) ∧ t 10 = m (f.address i + 2) := by
  let r₁ := Function.update s 7 (BinaryOp.add.eval (s 7) (s 1))
  have h₁ : (r₁ 7).val = f.address i + 1 := by
    simp only [r₁, Function.update_self, BinaryOp.eval, Fin.val_add, addr, ready.2.1,
      Nat.mod_eq_of_lt (by omega : f.address i + 1 < 2^w)]
  let r₂ := Function.update r₁ 9 (m (f.address i + 1))
  let r₃ := Function.update r₂ 7 (BinaryOp.add.eval (r₂ 7) (r₂ 1))
  have hone : (r₁ 1).val = 1 := by simpa (config := { decide := true }) [r₁] using ready.2.1
  have h₃ : (r₃ 7).val = f.address i + 2 := by
    simp (config := { decide := true }) only [r₃, r₂, Function.update_self, BinaryOp.eval, Fin.val_add,
      Function.update_of_ne (by decide : (7 : Reg) ≠ 9), Function.update_of_ne (by decide : (1 : Reg) ≠ 9),
      h₁, hone]
    exact Nat.mod_eq_of_lt fit
  have a : Runs pub macros (.binary .add 7 7 1) s m [tick w] r₁ m := Runs.localStep m rfl rfl
  have b := Runs.load pub macros 9 7 r₁ m
  rw [h₁] at b
  have c : Runs pub macros (.binary .add 7 7 1) r₂ m [tick w] r₃ m := Runs.localStep m rfl rfl
  have d := Runs.load pub macros 10 7 r₃ m
  rw [h₃] at d
  refine ⟨_, a.seq (b.seq (c.seq d)), ready_update (by decide) _
    (ready_update (by decide) _ (ready_update (by decide) _ (ready_update (by decide) _ ready))),
    ?_, Function.update_self ..⟩
  simp (config := { decide := true }) [r₃, r₂]

/-- Incrementing the directory index on a live row does not wrap the machine word. -/
theorem increment_run (ready : f.Ready i s) (lt : i < f.count) :
    ∃ t, Runs pub macros increment s m [tick w] t m ∧ f.Ready (i + 1) t := by
  let t := Function.update s 6 (BinaryOp.add.eval (s 6) (s 1))
  refine ⟨t, Runs.localStep m rfl rfl, ?_⟩
  have fit : i + 1 < 2 ^ w := by
    have h := (s 5).isLt
    rw [ready.2.2.2.2.2.1] at h
    omega
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ready
  simp (config := { decide := true }) [Frame.Ready, t, BinaryOp.eval, h₀, h₁, h₂, h₃, h₄,
    h₅, Fin.val_add, h₆, Nat.mod_eq_of_lt fit]

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACallRow.lean
section

/-!
# Exact private paths at one assigned cell

The owner comparison is made on the actual directory word. Only the selected team
loads the two argument fields. The returned event has exactly the words, choice bits
and sign accepted by private routine zero, and all paths preserve shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem owner_guard {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (ready : f.Ready i s) (owner : s 8 = m (f.address i)) :
    s 3 = s 8 ↔ (m (f.address i)).val = f.team := by
  rw [owner]
  exact ⟨fun e => (congrArg Fin.val e.symm).trans ready.2.2.2.1,
    fun e => Fin.ext (ready.2.2.2.1.trans e.symm)⟩

/-- Each admitted private path at this directory row realizes exactly the indicated
signed burst. A skipped row has a unique ordinary bookkeeping history. -/
theorem row_run {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (ready : f.Ready i s) (fit : f.address i + 2 < 2^w) (more : i < f.count)
    {result : Option Outcome} (valid : f.Valid m macros i result) :
    ∃ es t, Runs pub macros body s m es t m ∧ f.Ready (i+1) t ∧
      tick w :: es = f.rowTrace m i result := by
  obtain ⟨u,ru,hu,ptr,owner⟩ := owner_run (pub := pub) (macros := macros) (m := m) ready fit
  by_cases own : (m (f.address i)).val = f.team
  · rw [Frame.Valid, ite_eq_left own] at valid
    obtain ⟨o,rfl,span,path⟩ := valid
    obtain ⟨v,rv,hv,base,len⟩ := args_run (pub := pub) (macros := macros) (m := m) hu ptr fit
    have call : Runs pub macros (.call 0 9 10) v m [f.callEvent m i o] v m := by
      apply private_iff.mpr
      rw [base, len]
      exact ⟨span,rfl,rfl,o,path,rfl⟩
    have br := Runs.ifEq (s := u) (m := m) (pub := pub) (macros := macros) (x := 3) (y := 8) (a := .seq readArgs (.call 0 9 10)) (b := .nop)
      (by simpa only [(owner_guard hu owner).2 own, ite_true] using rv.seq call)
    obtain ⟨z,rz,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hv more
    exact ⟨_,z,ru.seq (br.seq rz),hz,rfl⟩
  · have hn : u 3 ≠ u 8 := mt (owner_guard hu owner).1 own
    have : result = none := by simpa only [Frame.Valid, own, ite_false] using valid
    subst result
    have nop : Runs pub macros .nop u m [tick w] u m := Runs.localStep m rfl rfl
    have br := Runs.ifEq (s := u) (m := m) (pub := pub) (macros := macros) (x := 3) (y := 8) (a := .seq readArgs (.call 0 9 10)) (b := .nop)
      (by simpa only [hn, ite_false] using nop)
    obtain ⟨z,rz,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hu more
    exact ⟨_,z,ru.seq (br.seq rz),hz,rfl⟩

/-- Conversely, every normal return at this row is the history of an admitted private
outcome on the owner's actual interval, or the skip history of a different team. -/
theorem row_decode {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (ready : f.Ready i s) (fit : f.address i + 2 < 2^w) (more : i < f.count)
    {es t mt} (run : Runs pub macros body s m es t mt) :
    ∃ result, f.Valid m macros i result ∧ f.Ready (i+1) t ∧ mt = m ∧
      tick w :: es = f.rowTrace m i result := by
  obtain ⟨_,_,_,_,rfl,ownerActual,rest⟩ := seq_split run
  obtain ⟨u,ownerRun,hu,ptr,owner⟩ := owner_run (pub := pub) (macros := macros) (m := m) ready fit
  obtain ⟨rfl,rfl,rfl⟩ := ownerRun.unique_of_deterministic (by decide) ownerActual
  obtain ⟨_,after,afterMem,_,rfl,test,inc⟩ := seq_split rest
  obtain ⟨_,rfl,branch⟩ := eq_split test
  by_cases own : (m (f.address i)).val = f.team
  · simp only [(owner_guard hu owner).2 own, ite_true] at branch
    obtain ⟨_,_,_,_,rfl,argsActual,called⟩ := seq_split branch
    obtain ⟨v,argsRun,hv,base,len⟩ := args_run (pub := pub) (macros := macros) (m := m) hu ptr fit
    obtain ⟨rfl,rfl,rfl⟩ := argsRun.unique_of_deterministic (by decide) argsActual
    obtain ⟨span, hAfter, hMem, o,path,rfl⟩ := private_iff.mp called
    subst after afterMem
    obtain ⟨z,incRun,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hv more
    obtain ⟨rfl,rfl,rfl⟩ := incRun.unique_of_deterministic (by decide) inc
    refine ⟨some o,?_,hz,rfl,?_⟩
    · rw [Frame.Valid, ite_eq_left own]
      exact ⟨o,rfl,by simpa only [base,len] using span,by simpa only [Frame.burst,base,len] using path⟩
    · simp only [base,len]; rfl
  · have hn : u 3 ≠ u 8 := fun h => own ((owner_guard hu owner).1 h)
    simp only [hn, ite_false] at branch
    have nop : Runs pub macros .nop u m [tick w] u m := Runs.localStep m rfl rfl
    obtain ⟨rfl,rfl,rfl⟩ := nop.unique_of_deterministic (by decide) branch
    obtain ⟨z,incRun,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hu more
    obtain ⟨rfl,rfl,rfl⟩ := incRun.unique_of_deterministic (by decide) inc
    exact ⟨none,by simp [Frame.Valid,own],hz,rfl,rfl⟩

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACallTrace.lean
section

/-!
# Directory traces, multiplicity and cost

One optional path outcome is stored per row. The rows without an owner match
have the unique skipped outcome. The ordinary prefix and the final loop guard
have fixed cost, and only an owned row adds a burst charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

/-- A complete choice of outcomes accepted by the indicated consecutive directory rows. -/
def Frame.Admitted (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8) :
    ℕ → List (Option Outcome) → Prop
  | _, [] => True
  | i, x :: xs => f.Valid m macros i x ∧ f.Admitted m macros (i+1) xs

/-- The complete loop history consists of row traces followed by a final false guard. -/
def Frame.scanTrace (f : Frame) (m : Memory w) :
    ℕ → List (Option Outcome) → List (TeamRAM.Event w)
  | _, [] => [tick w]
  | i, x :: xs => f.rowTrace m i x ++ f.scanTrace m (i+1) xs

/-- Exact cost of one iteration. The owner pays for two address additions, two
directory reads and the native burst call in place of the other teams' no-op. -/
def Frame.rowCost (f : Frame) (m : Memory w) (i : ℕ) : Option Outcome → ℕ
  | none => 7
  | some _ => 11 + (m (f.address i + 2)).val

/-- Sum of the row charges, including the final failed loop test. -/
def Frame.scanCost (f : Frame) (m : Memory w) : ℕ → List (Option Outcome) → ℕ
  | _, [] => 1
  | i, x :: xs => f.rowCost m i x + f.scanCost m (i+1) xs

private theorem trace_append (xs ys : List (TeamRAM.Event w)) :
    traceCost (xs++ys) = traceCost xs + traceCost ys := VPVNP.RAMBuckets.cost_append ..

/-- The native chronological trace incurs the sum of the actual burst and ordinary costs. -/
theorem Frame.traceCost_scan (f : Frame) (m : Memory w) (i : ℕ) (xs : List (Option Outcome)) :
    traceCost (f.scanTrace m i xs) = f.scanCost m i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [scanTrace, scanCost, trace_append, ih]
    congr 1
    cases x <;> simp [rowTrace,rowCost,callEvent,burst,traceCost,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra,tick,loadEvent]
    omega

/-- Exactly sixteen ordinary instructions initialize the scan. -/
theorem traceCost_setup (pub : Arg → Word w) (m : Memory w) : traceCost (setupTrace pub m) = 16 := by
  simp [traceCost, setupTrace, VPVNP.RAMBuckets.cost, TeamTranscript.Action.extra,tick,loadEvent]

/-- Setup followed by the full directory costs sixteen fixed ticks plus the charged scan. -/
theorem Frame.traceCost_directory (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (xs : List (Option Outcome)) :
    traceCost (setupTrace pub m ++ f.scanTrace m 0 xs) = 16 + f.scanCost m 0 xs := by
  rw [trace_append, traceCost_setup, f.traceCost_scan]

/-- Every admitted array of private choices gives a distinct chronological trace.
The ownership comparison fixes the skip/call status at every row. -/
theorem Frame.scanTrace_inj (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8)
    {i : ℕ} {xs ys : List (Option Outcome)}
    (hx : f.Admitted m macros i xs) (hy : f.Admitted m macros i ys)
    (len : xs.length = ys.length) (eq : f.scanTrace m i xs = f.scanTrace m i ys) : xs = ys := by
  induction xs generalizing i ys with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨hx,tx⟩ := hx
      obtain ⟨hy,ty⟩ := hy
      have tailLen : xs.length = ys.length := by simpa using len
      by_cases own : (m (f.address i)).val = f.team
      · rw [Valid, ite_eq_left own] at hx hy
        obtain ⟨u,rfl,_⟩ := hx
        obtain ⟨v,rfl,_⟩ := hy
        simp only [scanTrace, rowTrace, List.cons_append, List.nil_append, List.cons.injEq,
          true_and] at eq
        have h₁ := congrArg TeamRAM.Event.choices eq.1
        have h₂ := congrArg TeamRAM.Event.sign eq.1
        have uv : u = v := Prod.ext h₁ h₂
        exact congrArg₂ List.cons (congrArg some uv) (ih tx ty tailLen eq.2)
      · rw [Valid, ite_eq_right own] at hx hy
        subst x y
        apply congrArg (List.cons none)
        apply ih tx ty tailLen
        exact List.append_cancel_left eq

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACallProof.lean
section

/-!
# Complete native execution of the owned-cell directory

The fixed assembly loop realizes each accepted private path at each owned cell once.
Its directory and argument words are fetched from live shared memory. Conversely,
a returned loop determines one array of admitted private outcomes and leaves memory
unchanged. Burst interval overflow and private routine rejection are both enforced
by the physical call instruction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem fitRow {f : Frame} (space : f.base + 3*f.count ≤ 2^w) {i : ℕ} (hi : i < f.count) :
    f.address i + 2 < 2^w := by unfold Frame.address; omega

private theorem guard_iff {f : Frame} {i : ℕ} {s : Bank w} (ready : f.Ready i s) :
    s 6 < s 5 ↔ i < f.count := by
  change (s 6).val < (s 5).val ↔ _
  rw [ready.2.2.2.2.2.2, ready.2.2.2.2.2.1]

private theorem loop_run {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (space : f.base + 3*f.count ≤ 2^w) (ready : f.Ready i s) {xs : List (Option Outcome)}
    (len : i + xs.length = f.count) (valid : f.Admitted m macros i xs) :
    ∃ t, Runs pub macros (.whileLt 6 5 body) s m (f.scanTrace m i xs) t m ∧
      f.Ready f.count t := by
  induction xs generalizing i s with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at len
    exact ⟨s,.whileDone (fun h => (guard_iff ready).1 h |>.ne len),len ▸ ready⟩
  | cons x xs ih =>
    simp only [List.length_cons] at len
    have more : i < f.count := by omega
    obtain ⟨rowValid,tailValid⟩ := valid
    obtain ⟨gs,u,r,hu,he⟩ := row_run (pub := pub) ready (fitRow space more) more rowValid
    obtain ⟨t,tail,ht⟩ := ih hu (by omega) tailValid
    refine ⟨t,?_,ht⟩
    rw [Frame.scanTrace, ← he, List.cons_append]
    exact .whileStep ((guard_iff ready).2 more) r tail

private theorem loop_decode {f : Frame} {i n : ℕ} {s : Bank w} {m : Memory w}
    (space : f.base + 3*f.count ≤ 2^w) (ready : f.Ready i s) (len : i+n=f.count)
    {es t mt} (run : Runs pub macros (.whileLt 6 5 body) s m es t mt) :
    ∃ xs : List (Option Outcome), xs.length = n ∧ f.Admitted m macros i xs ∧
      es = f.scanTrace m i xs ∧ f.Ready f.count t ∧ mt = m := by
  induction n generalizing i s es with
  | zero =>
    simp only [Nat.add_zero] at len
    obtain ⟨he,ht,hm⟩ := while_last run (fun h => (guard_iff ready).1 h |>.ne len)
    exact ⟨[],rfl,trivial,he,ht ▸ len ▸ ready,hm⟩
  | succ n ih =>
    have more : i < f.count := by omega
    obtain ⟨gs,u,mu,hs,rfl,r,tail⟩ := while_next run ((guard_iff ready).2 more)
    obtain ⟨x,hx,hu,hmu,he⟩ := row_decode ready (fitRow space more) more r
    subst mu
    obtain ⟨xs,hlen,hvalid,htail,ht,hm⟩ := ih hu (by omega) tail
    refine ⟨x::xs,by simp [hlen],⟨hx,hvalid⟩,?_,ht,hm⟩
    rw [Frame.scanTrace, ← he, ← htail, List.cons_append]

/-- The physical loop executes any admissible choice of cell macro paths, preserving
memory, and stops with its cursor at the true row count. -/
theorem directory_run {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {xs : List (Option Outcome)} (len : xs.length = (Frame.ofMemory pub m).count)
    (valid : (Frame.ofMemory pub m).Admitted m macros 0 xs) :
    ∃ t, Runs pub macros callOwnedCells s m
        (setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs) t m ∧
      (Frame.ofMemory pub m).Ready (Frame.ofMemory pub m).count t := by
  obtain ⟨u,start,hu⟩ := setup_run (s := s) (macros := macros) (m := m) frameFit
  obtain ⟨t,tail,ht⟩ := loop_run (pub := pub) space hu (by simpa only [Nat.zero_add] using len) valid
  exact ⟨t,start.seq tail,ht⟩

/-- Every successful native directory history decodes into one outcome per row.
A different team cannot call an unowned cell or supply guesses on its behalf. -/
theorem directory_decode {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {es t mt} (run : Runs pub macros callOwnedCells s m es t mt) :
    ∃ xs : List (Option Outcome), xs.length = (Frame.ofMemory pub m).count ∧
      (Frame.ofMemory pub m).Admitted m macros 0 xs ∧
      es = setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs ∧
      (Frame.ofMemory pub m).Ready (Frame.ofMemory pub m).count t ∧ mt = m := by
  obtain ⟨_,_,_,_,rfl,first,next⟩ := seq_split run
  obtain ⟨u,start,hu⟩ := setup_run (s := s) (macros := macros) (m := m) frameFit
  obtain ⟨rfl,rfl,rfl⟩ := start.unique_of_deterministic (by decide) first
  obtain ⟨xs,len,valid,rfl,ht,hm⟩ := loop_decode space hu (Nat.zero_add _) next
  exact ⟨xs,len,valid,rfl,ht,hm⟩

/-- Native accepting traces of the compiled table correspond one-to-one to the exact
private path outcomes at its owned cells. The input choice tape, fetched addresses,
old words, signs, and chronological order are all retained by the correspondence. -/
theorem execute_directory_iff {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {bits es} :
    TeamRAM.execute (callOwnedCells.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      es.map TeamRAM.Event.choices = bits ∧ ∃! xs : List (Option Outcome),
        xs.length = (Frame.ofMemory pub m).count ∧
        (Frame.ofMemory pub m).Admitted m macros 0 xs ∧
        es = setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs := by
  rw [Code.execute_iff_runs (by decide : callOwnedCells.withoutAccept = true)]
  constructor
  · rintro ⟨⟨t,mt,run⟩,hb⟩
    obtain ⟨xs,len,valid,he,_,_⟩ := directory_decode frameFit space run
    refine ⟨hb,xs,⟨len,valid,he⟩,?_⟩
    rintro ys ⟨ly,vy,hy⟩
    exact Frame.scanTrace_inj _ _ _ vy valid (ly.trans len.symm)
      (List.append_cancel_left (hy.symm.trans he))
  · rintro ⟨hb,xs,⟨len,valid,rfl⟩,_⟩
    obtain ⟨t,run,_⟩ := directory_run (s := s) frameFit space len valid
    exact ⟨⟨t,m,run⟩,hb⟩

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACallAccounting.lean
section

/-! # Private path identities, weights and aggregate charges in a cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Consecutive directory indices whose recorded owner is the team running the scan. -/
def Frame.ownedRows (f : Frame) (m : Memory w) (i n : ℕ) : List ℕ :=
  (List.range' i n).filter fun j => (m (f.address j)).val = f.team

private theorem scan_charge (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8)
    (i : ℕ) (xs : List (Option Outcome)) (ad : f.Admitted m macros i xs) :
    f.scanCost m i xs = 1 + 7 * xs.length + 4 * (f.ownedRows m i xs.length).length +
      ((f.ownedRows m i xs.length).map (fun j => (m (f.address j + 2)).val)).sum := by
  induction xs generalizing i with
  | nil => simp [Frame.scanCost, Frame.ownedRows]
  | cons x xs ih =>
    obtain ⟨valid, rest⟩ := ad
    rw [Frame.scanCost, ih (i+1) rest]
    by_cases own : (m (f.address i)).val = f.team
    · rw [Frame.Valid, ite_eq_left own] at valid
      obtain ⟨o, rfl, _⟩ := valid
      simp [Frame.rowCost, Frame.ownedRows, List.range'_succ, own]
      omega
    · rw [Frame.Valid, ite_eq_right own] at valid
      subst x
      simp [Frame.rowCost, Frame.ownedRows, List.range'_succ, own]
      omega

/-- All rows cost seven ordinary ticks, with four extra ticks and the argument length
charged at each actual owned row. The setup and the final false guard cost seventeen. -/
theorem Frame.directory_charge (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (macros : TeamOpcode.Macros w 8) (xs : List (Option Outcome)) (ad : f.Admitted m macros 0 xs) :
    traceCost (setupTrace pub m ++ f.scanTrace m 0 xs) =
      17 + 7 * xs.length + 4 * (f.ownedRows m 0 xs.length).length +
        ((f.ownedRows m 0 xs.length).map (fun j => (m (f.address j + 2)).val)).sum := by
  rw [f.traceCost_directory, scan_charge f m macros 0 xs ad]
  omega

/-- The burst instructions recover the complete signed private choice strings,
including zero-bit private paths. -/
def burstOutcome (e : TeamRAM.Event w) : Option Outcome :=
  match e.action with
  | .burst .. => some (e.choices, e.sign)
  | .ordinary .. => none

private theorem scan_bursts (f : Frame) (m : Memory w) (i : ℕ) (xs : List (Option Outcome)) :
    (f.scanTrace m i xs).filterMap burstOutcome = xs.filterMap id := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [Frame.scanTrace, List.filterMap_append, ih]
    cases x <;> rfl

/-- Extracting the native burst records gives exactly the ordered private path outcomes. -/
theorem Frame.directory_bursts (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (xs : List (Option Outcome)) :
    (setupTrace pub m ++ f.scanTrace m 0 xs).filterMap burstOutcome = xs.filterMap id := by
  rw [List.filterMap_append, scan_bursts]
  rfl

private theorem scan_weight (f : Frame) (m : Memory w) (i : ℕ) (xs : List (Option Outcome)) :
    ((f.scanTrace m i xs).map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((xs.filterMap id).map (TeamRAM.Sign.value ∘ Prod.snd)).prod := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [Frame.scanTrace, List.map_append, List.prod_append, ih]
    cases x <;> simp [Frame.rowTrace, tick, loadEvent, Frame.callEvent, TeamRAM.Sign.value]

/-- The entire native history has the product of the private path signs, with multiplicities. -/
theorem Frame.directory_weight (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (xs : List (Option Outcome)) :
    ((setupTrace pub m ++ f.scanTrace m 0 xs).map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((xs.filterMap id).map (TeamRAM.Sign.value ∘ Prod.snd)).prod := by
  rw [List.map_append, List.prod_append, scan_weight]
  change 1 * _ = _
  exact one_mul _

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACallProduct.lean
section

/-! # Summing the actual signed paths at owned cells

The finite choice set of a private routine supplies one factor per owned row.
The full instruction trace is injective in those choices. Thus the sum of the
products of the signs over distinct complete RAM histories is the product of
the individual private path sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

/-- An optional row outcome contributes one for a skipped cell, and its returned sign otherwise. -/
def outcomeValue : Option Outcome → ℤ
  | none => 1
  | some o => o.2.value

/-- Give a list a head element while keeping both factors recoverable. -/
private def prependEmb {α : Type*} : α × List α ↪ List α :=
  ⟨fun (x,xs) => x :: xs, fun ⟨_,_⟩ ⟨_,_⟩ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2⟩

private theorem prepend_apply {α : Type*} (x : α) (xs : List α) : prependEmb (x,xs) = x::xs := rfl

/-- Cartesian products of the independent, row-indexed choices. -/
def rowProducts (rows : ℕ → Finset (Option Outcome)) : ℕ → ℕ → Finset (List (Option Outcome))
  | _, 0 => {[]}
  | i, n+1 => (rows i ×ˢ rowProducts rows (i+1) n).map prependEmb

/-- Choices for this row come from the installed macro on its actual arguments. -/
def Frame.rowOptions (f : Frame) (m : Memory w) (choices : List (Word w) → Finset Outcome)
    (i : ℕ) : Finset (Option Outcome) :=
  if (m (f.address i)).val = f.team then
    if (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w then
      (choices (TeamRAM.previous m (f.burst m i))).map ⟨some, Option.some_injective _⟩
    else ∅
  else {none}

private theorem row_mem {f : Frame} {m : Memory w} {choices : List (Word w) → Finset Outcome}
    {macros : TeamOpcode.Macros w 8} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (i : ℕ) (x : Option Outcome) : x ∈ f.rowOptions m choices i ↔ f.Valid m macros i x := by
  unfold Frame.rowOptions Frame.Valid
  split
  · split
    · rename_i fits
      cases x <;> simp [spec,fits,eq_comm]
    · simp_all
  · simp

/-- The product enumeration gives all and only the native row outcomes for the chosen interval. -/
theorem Frame.mem_rowProducts {f : Frame} {m : Memory w} {choices : List (Word w) → Finset Outcome}
    {macros : TeamOpcode.Macros w 8} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (i n : ℕ) (xs : List (Option Outcome)) :
    xs ∈ rowProducts (f.rowOptions m choices) i n ↔ xs.length = n ∧ f.Admitted m macros i xs := by
  induction n generalizing i xs with
  | zero =>
    cases xs <;> simp [rowProducts,Admitted]
  | succ n ih =>
    cases xs <;> simp [rowProducts, prepend_apply, Finset.mem_product, row_mem spec, ih,
      Admitted, and_left_comm, and_assoc, and_comm]

/-- The sum of the products factors as the product of the row sums. -/
theorem sum_rowProducts (rows : ℕ → Finset (Option Outcome)) (i n : ℕ) :
    ∑ xs ∈ rowProducts rows i n, (xs.map outcomeValue).prod =
      ((List.range' i n).map fun j => ∑ x ∈ rows j, outcomeValue x).prod := by
  induction n generalizing i with
  | zero => simp [rowProducts]
  | succ n ih =>
    simp only [rowProducts, Finset.sum_map, prepend_apply,
      Finset.sum_product, List.map_cons, List.prod_cons, ← Finset.mul_sum, ih,
      ← Finset.sum_mul, List.range'_succ]

/-- Enumerate the actual chronological directory traces as a finite set. -/
noncomputable def Frame.histories (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (choices : List (Word w) → Finset Outcome) : Finset (List (TeamRAM.Event w)) := by
  classical
  exact (rowProducts (f.rowOptions m choices) 0 f.count).image
    (fun xs => setupTrace pub m ++ f.scanTrace m 0 xs)

/-- These finite histories are precisely the accepting executions of the actual directory,
including the exact input choice tape. -/
theorem Frame.mem_histories {pub : Arg → Word w} {m : Memory w} {s : Bank w}
    {choices : List (Word w) → Finset Outcome} {macros : TeamOpcode.Macros w 8}
    (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (es : List (TeamRAM.Event w)) :
    es ∈ (Frame.ofMemory pub m).histories pub m choices ↔
      TeamRAM.execute (callOwnedCells.program.fetch pub macros) ⟨0,s⟩ m
        (es.map TeamRAM.Event.choices) = some es := by
  classical
  rw [histories, Finset.mem_image, execute_directory_iff frameFit room, and_iff_right rfl]
  constructor
  · rintro ⟨xs,hx,rfl⟩
    obtain ⟨len,ad⟩ := (mem_rowProducts spec ..).1 hx
    refine ⟨xs,⟨len,ad,rfl⟩,?_⟩
    rintro ys ⟨ly,ay,eq⟩
    exact scanTrace_inj _ _ _ ay ad (ly.trans len.symm) (List.append_cancel_left eq.symm)
  · rintro ⟨xs,⟨len,ad,he⟩,_⟩
    exact ⟨xs,(mem_rowProducts spec ..).2 ⟨len,ad⟩,he.symm⟩

private theorem opt_prod (xs : List (Option Outcome)) :
    ((xs.filterMap id).map (TeamRAM.Sign.value ∘ Prod.snd)).prod = (xs.map outcomeValue).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [outcomeValue] at ih ⊢ <;> first | exact ih | exact Or.inl ih

/-- The sum of actual native history weights is exactly the product of the per-row
path sums, with the canonical unit value on skipped cells. -/
theorem Frame.sum_histories {pub : Arg → Word w} {f : Frame} {m : Memory w}
    {choices : List (Word w) → Finset Outcome} {macros : TeamOpcode.Macros w 8}
    (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2) :
    ∑ es ∈ f.histories pub m choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((List.range' 0 f.count).map fun i => ∑ x ∈ f.rowOptions m choices i, outcomeValue x).prod := by
  classical
  rw [histories, Finset.sum_image]
  · simp_rw [directory_weight, opt_prod]
    exact sum_rowProducts ..
  · intro x hx y hy e
    have a := (mem_rowProducts spec ..).1 hx
    have b := (mem_rowProducts spec ..).1 hy
    exact scanTrace_inj _ _ _ a.2 b.2 (a.1.trans b.1.symm) (List.append_cancel_left e)

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeCallState.lean
section

/-! # External state after successful private cell calls

A private burst consumes choices and may reject or contribute a negative sign. On any
successful path it has the same effect on the external bank and memory as a no-op. This
lets the native subtotal and residue continuation see one fixed post-dispatch state for
all accepting choices made privately by the cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Erase the external event of a private call for the purpose of comparing post-states. -/
def Code.eraseCalls : Code → Code
  | .call .. => .nop
  | .seq a b => .seq a.eraseCalls b.eraseCalls
  | .ifEq x y a b => .ifEq x y a.eraseCalls b.eraseCalls
  | .ifLt x y a b => .ifLt x y a.eraseCalls b.eraseCalls
  | .choose a b => .choose a.eraseCalls b.eraseCalls
  | .whileLt x y a => .whileLt x y a.eraseCalls
  | c => c

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Erasing successful calls preserves the exact final registers and external words.
The erased program is only used to compare states of already returning native paths. -/
theorem Runs.eraseCalls {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt) :
    ∃ fs, Runs pub mac c.eraseCalls s m fs t mt := by
  induction r with
  | @atom c s m a t z bits hc ha hs =>
    have original := Runs.atom hc ha hs
    cases c <;> try exact ⟨_,original⟩
    case call =>
      obtain ⟨_,rfl,hm,_⟩ := CellDispatch.private_iff.mp original
      rw [hm]
      exact ⟨_,Runs.localStep m rfl rfl⟩
    all_goals simp [Code.isAtom] at hc
  | seq _ _ ih ih' =>
    obtain ⟨fs,a⟩ := ih
    obtain ⟨gs,b⟩ := ih'
    exact ⟨_,a.seq b⟩
  | ifEq _ ih =>
    obtain ⟨fs,h⟩ := ih
    exact ⟨_,.ifEq (by simpa only [apply_ite Code.eraseCalls] using h)⟩
  | ifLt _ ih =>
    obtain ⟨fs,h⟩ := ih
    exact ⟨_,.ifLt (by simpa only [apply_ite Code.eraseCalls] using h)⟩
  | choose bit _ ih =>
    obtain ⟨fs,h⟩ := ih
    exact ⟨_,.choose bit (by simpa only [apply_ite Code.eraseCalls] using h)⟩
  | whileDone h => exact ⟨_,.whileDone h⟩
  | whileStep g _ _ ih ih' =>
    obtain ⟨fs,a⟩ := ih
    obtain ⟨gs,b⟩ := ih'
    exact ⟨_,.whileStep g a b⟩

/-- All private directory outcomes on fixed input yield the same complete continuation
state, even when they have different tapes, runtimes and signs. -/
theorem CellDispatch.same_post {s m es t mt fs z mz} (r : Runs pub mac callOwnedCells s m es t mt)
    (r' : Runs pub mac callOwnedCells s m fs z mz) : t = z ∧ mt = mz := by
  obtain ⟨_,a⟩ := r.eraseCalls
  obtain ⟨_,b⟩ := r'.eraseCalls
  exact (a.unique_of_deterministic (by decide) b).2

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorHistories.lean
section

/-! # Native histories after a deterministic field-valued continuation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM TeamContraction FieldProcessor
open scoped BigOperators Classical

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]
variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m 8) (fuel : ℕ)

private theorem within_join {ct cs len clock : ℕ} {es fs : List (TeamRAM.Event w)}
    (left : Within ct len clock es) (right : Within cs len clock fs) : Within (ct+cs) len clock (es++fs) :=
  ⟨(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add left.cost right.cost),
    fun e he => (List.mem_append.mp he).elim (left.length e) (right.length e),
    fun e he => (List.mem_append.mp he).elim (left.choices e) (right.choices e)⟩

/-- A source-level validator can have many different private paths, including no
successful path at all. Its common real post-state allows one native scalar continuation
for every path. The full charged histories and the entire field-valued sum are preserved. -/
theorem continue_histories (a b : Code) (s : Bank w) (mem : Memory w)
    (old : Finset (List (TeamRAM.Event w))) (ct cs len clock : ℕ) (factor : F)
    (admit : ∀ es, es ∈ old ↔ ∃ t mt, Runs pub (TeamSiteEvents.macros lib fuel) a s mem es t mt)
    (budget : ∀ es ∈ old, Within ct len clock es)
    (same : ∀ {es t mt fs z mz}, Runs pub (TeamSiteEvents.macros lib fuel) a s mem es t mt →
      Runs pub (TeamSiteEvents.macros lib fuel) a s mem fs z mz → t=z ∧ mt=mz)
    (suffix : ∀ {es t mt}, Runs pub (TeamSiteEvents.macros lib fuel) a s mem es t mt →
      ∃ fs z mz, Runs pub (TeamSiteEvents.macros lib fuel) b t mt fs z mz ∧ Within cs len clock fs ∧
        weight pub lib ret fuel b t fs = factor ∧
        ∀ gs v mv, Runs pub (TeamSiteEvents.macros lib fuel) b t mt gs v mv → gs=fs) :
    ∃ paths : Finset (List (TeamRAM.Event w)),
      (∀ es, es ∈ paths ↔ ∃ t mt, Runs pub (TeamSiteEvents.macros lib fuel) (.seq a b) s mem es t mt) ∧
      (∀ es ∈ paths, Within (ct+cs) len clock es) ∧
      (∑ es ∈ paths, weight pub lib ret fuel (.seq a b) s es) = (∑ es ∈ old, weight pub lib ret fuel a s es) * factor := by
  by_cases nonempty : old.Nonempty
  · obtain ⟨es,he⟩ := nonempty
    obtain ⟨t,mt,first⟩ := (admit es).mp he
    obtain ⟨fs,z,mz,last,bound,value,only⟩ := suffix first
    let append : List (TeamRAM.Event w) ↪ List (TeamRAM.Event w) := ⟨(· ++ fs),fun _ _ h => List.append_cancel_right h⟩
    refine ⟨old.map append,?_,?_,?_⟩
    · intro ys
      constructor
      · intro hy
        obtain ⟨xs,hx,rfl⟩ := Finset.mem_map.mp hy
        obtain ⟨u,mu,prior⟩ := (admit xs).mp hx
        obtain ⟨rfl,rfl⟩ := same first prior
        exact ⟨_,_,prior.seq last⟩
      · rintro ⟨v,mv,path⟩
        obtain ⟨u,mu,xs,gs,rfl,prior,tail⟩ := Runs.seq_iff.mp path
        obtain ⟨rfl,rfl⟩ := same first prior
        obtain rfl := only gs v mv tail
        exact Finset.mem_map.mpr ⟨xs,(admit xs).mpr ⟨_,_,prior⟩,rfl⟩
    · intro ys hy
      obtain ⟨xs,hx,rfl⟩ := Finset.mem_map.mp hy
      exact within_join (budget xs hx) bound
    · rw [Finset.sum_map,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro xs hx
      obtain ⟨u,mu,prior⟩ := (admit xs).mp hx
      obtain ⟨rfl,rfl⟩ := same first prior
      exact (weight_seq pub lib ret fuel prior last).trans (congrArg (weight pub lib ret fuel a s xs * ·) value)
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp nonempty
    refine ⟨∅,?_,by simp,by simp⟩
    intro es
    simp only [Finset.notMem_empty, false_iff,not_exists]
    intro t mt run
    obtain ⟨u,mu,xs,_,_,prior,_⟩ := Runs.seq_iff.mp run
    exact Finset.notMem_empty xs ((admit xs).mpr ⟨u,mu,prior⟩)

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end
