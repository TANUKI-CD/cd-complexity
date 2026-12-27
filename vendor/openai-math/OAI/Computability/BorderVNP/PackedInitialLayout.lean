-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CoverLorentzFrames
import OAI.Computability.BorderVNP.ResidueJetChange
import OAI.Computability.BorderVNP.CoverLorentzTile
import OAI.Computability.BorderVNP.RoutingMessages
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic
import OAI.Computability.BorderVNP.CoverHeckeCorrespondenceWords
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Fin.Embedding

-- OAI/Computability/BorderVNP/CoverDeckTower.lean
section

/-!
# Deck residues in the product cover

This specializes the finite-group histogram and deterministic-choice
calculation to the actual quaternion congruence quotients. In the stable
range, one product-tile residue has exactly `7^(3*q)` children.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The deck group is finite by its faithful four-coordinate representation. -/
noncomputable instance deckFintype (l : ℕ) : Fintype (Deck l) := by
  let e := QuaternionAlgebra.equivProd (2 : ZMod (7^l)) 0 3
  let f (x : Deck l) := e (deckAddress l x).val
  have hi : Function.Injective f :=
    e.injective.comp (Units.val_injective.comp (deckAddress_injective l))
  let := Finite.of_injective f hi
  exact Fintype.ofFinite _

/-- Equality of product residue labels is decidable. -/
noncomputable instance deckDecidableEq (l : ℕ) : DecidableEq (Deck l) := Classical.decEq _

/-- Reduction of a tile address to a shallower congruence cover. -/
def deckReduction {d l : ℕ} (h : d ≤ l) : Deck l →* Deck d :=
  QuotientGroup.map _ _ (MonoidHom.id _) (fun _ hx => gamma_antitone h hx)

/-- Every shallower tile has a lift to the deeper cover. -/
theorem deckReduction_surjective {d l : ℕ} (h : d ≤ l) :
    Function.Surjective (deckReduction h) :=
  QuotientGroup.map_surjective_of_surjective _ _ _ QuotientGroup.mk_surjective _

/-- Simultaneous reduction in all surface factors of the product host. -/
def productReduction (q : ℕ) {d l : ℕ} (h : d ≤ l) :
    (Fin q → Deck l) →* (Fin q → Deck d) :=
  MonoidHom.piMap (fun _ => deckReduction h)

/-- All product-tile residues lift independently in every factor. -/
theorem productReduction_surjective (q : ℕ) {d l : ℕ} (h : d ≤ l) :
    Function.Surjective (productReduction q h) :=
  Function.Surjective.piMap (fun _ => deckReduction_surjective h)

/-- The manuscript's conditional deck-translation identity for its actual
product cover, including its kernel-order denominator. -/
theorem deck_residue_correlation (q : ℕ) {d l : ℕ} (h : d ≤ l)
    (a b : (Fin q → Deck l) → ℚ) (c : Fin q → Deck d) :
    let π := productReduction q h
    CoverDeck.residueMean π (fun t => ∑ x, a (t*x)*b x) c =
      (∑ v, CoverDeck.histogram π a (c*v)*CoverDeck.histogram π b v) /
        (CoverDeck.fiber π 1).card :=
  CoverDeck.residueMean_correlation _ (productReduction_surjective q h) a b c

private theorem reduction_comp (q : ℕ) {e d l : ℕ} (he : e ≤ d) (hd : d ≤ l) :
    (productReduction q he) ∘ (productReduction q hd) = productReduction q (he.trans hd) := by
  funext x i
  change deckReduction he (deckReduction hd (x i)) = deckReduction (he.trans hd) (x i)
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) (x i)
  rw [← ha]
  rfl

/-- The deterministic digit decision on p. 21 for the product tower: choosing
the first minimizing child in a supplied address ordering keeps the parent's
conditional expectation bound. -/
theorem choose_product_digit {B : Type*} [Fintype B] (q d l : ℕ) (hd : d+1 ≤ l)
    (prior candidate : B → (Fin q → Deck l) → ℚ) (mean : B → ℚ)
    (c : Fin q → Deck d) (children : List (Fin q → Deck (d+1)))
    (hchildren : ∀ v, v ∈ children ↔ productReduction q (Nat.le_succ d) v = c) :
    let π := productReduction q hd
    ∃ v, CoverDeck.chooseResidue (CoverDeck.conditionalScore π prior candidate mean) children =
        some v ∧ productReduction q (Nat.le_succ d) v = c ∧
      CoverDeck.residueMean π (CoverDeck.increment prior candidate mean) v ≤
        CoverDeck.residueMean (productReduction q ((Nat.le_succ d).trans hd))
          (CoverDeck.increment prior candidate mean) c := by
  have h := CoverDeck.chooseResidue_le_parent (productReduction q hd)
    (productReduction_surjective q hd) (productReduction q (Nat.le_succ d))
    (productReduction_surjective q (Nat.le_succ d)) prior candidate mean c children hchildren
  rwa [reduction_comp] at h

/-- From depth two onwards, every product residue has exactly the fixed
number of children stated in Lemma 5.3. -/
theorem product_children_card (q d : ℕ) (c : Fin q → Deck (d+2)) :
    (CoverDeck.fiber (productReduction q (show d+2 ≤ d+3 by omega)) c).card = 7^(3*q) := by
  let π := productReduction q (show d+2 ≤ d+3 by omega)
  have hs := productReduction_surjective q (show d+2 ≤ d+3 by omega)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := π) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change Finset.univ.card = ∑ v, (CoverDeck.fiber π v).card at hsum
  simp_rw [CoverDeck.fiber_card_eq_kernel π hs] at hsum
  simp only [Finset.card_univ,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Fintype.card_fun,
    Fintype.card_fin,← Nat.card_eq_fintype_card (α := Deck _),deck_card] at hsum
  have hg : tileCount (d+3) = (7^3)*tileCount (d+2) := by
    rw [tileCount_eq (d+1),tileCount_eq d,pow_succ]; ring
  rw [hg,mul_pow,← pow_mul] at hsum
  rw [CoverDeck.fiber_card_eq_kernel π hs c]
  have hp : 0 < tileCount (d+2)^q := by
    rw [tileCount_eq]; exact pow_pos (Nat.mul_pos (by positivity) tileCount_two_bounds.1) _
  exact Nat.mul_right_cancel hp ((mul_comm _ _).trans hsum.symm)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckProductRoute.lean
section

/-!
# Paths in the product tile graph

The single-factor cubic word bound of Lemma 5.1 gives a path in the product
host by using one coordinate at a time, as required by §5.3.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- A generator in one surface factor, acting trivially on all others. -/
def productStep (q l : ℕ) (letter : Fin q × gamma 1) : Fin q → Deck l :=
  fun i => if i = letter.1 then (letter.2 : Deck l) else 1

private theorem block_value (q l : ℕ) (i j : Fin q) (w : List (gamma 1)) :
    ((w.map (fun s => productStep q l (j,s))).prod) i =
      if i = j then (w.prod : Deck l) else 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, Pi.mul_apply, productStep, ih]
    by_cases h : i = j <;> simp [h]

private theorem blocks_value (q l : ℕ) (ws : Fin q → List (gamma 1))
    (factors : List (Fin q)) (hd : factors.Nodup) (i : Fin q) :
    (((factors.flatMap fun j => (ws j).map fun s => (j,s)).map (productStep q l)).prod) i =
      if i ∈ factors then ((ws i).prod : Deck l) else 1 := by
  induction factors with
  | nil => simp
  | cons j js ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, Pi.mul_apply,
      List.map_map,Function.comp_def, block_value, ih hd.of_cons]
    by_cases h : i = j
    · subst i
      simp [(List.nodup_cons.mp hd).1]
    · simp [h]

/-- In the product of `q` covers at level `d+2`, a path of at most
`q*(1+3*d³)` fixed one-coordinate generators joins any two tiles. -/
theorem product_deck_diameter (q d : ℕ) (start target : Fin q → Deck (d+2)) :
    ∃ w : List (Fin q × gamma 1), (∀ s ∈ w, s.2.val ∈ routingGenerators) ∧
      w.length ≤ q*(1+3*d^3) ∧ start * (w.map (productStep q (d+2))).prod = target := by
  classical
  choose ws hgen hlen hprod using (fun i => deck_diameter d (start i) (target i))
  let factors := (Finset.univ : Finset (Fin q)).toList
  refine ⟨factors.flatMap (fun j => (ws j).map fun s => (j,s)), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j,_,hh⟩ := List.mem_flatMap.mp ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hh
    exact hgen _ _ hs
  · rw [List.length_flatMap]
    simp only [List.length_map]
    have hh := List.sum_le_sum (l := factors) (g := Function.const _ (1+3*d^3))
      (fun i _ => hlen i)
    simpa only [List.map_const,List.sum_replicate,factors,Finset.length_toList,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using hh
  · funext i
    rw [Pi.mul_apply, blocks_value q (d+2) ws factors Finset.univ.nodup_toList]
    simpa [factors] using hprod i

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckFrames.lean
section

/-!
# Modular labels for geometric tiles and finite motion tables

The congruence quotient by left cosets and the frame construction's right
cosets represent exactly the same tile. Normality is essential here: the
correspondence takes each representative to its matrix image, without
inverting it. Thus the group operation in the modular label is compatible
with the correction table of §5.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- The faithful matrix parametrization of the base lattice. -/
noncomputable def baseFrame : gamma 1 ≃* lattice 1 :=
  MonoidHom.ofInjective (gammaSL_injective 1)

private theorem mem_frame_iff (d : ℕ) (x : gamma 1) :
    gammaSL 1 x ∈ lattice d ↔ x.val ∈ gamma d := by
  constructor
  · rintro ⟨y,hy⟩
    have he : y.val = x.val := Units.ext (split_injective (congrArg Subtype.val hy))
    exact he ▸ y.property
  · intro hx
    exact ⟨⟨x.val,hx⟩, rfl⟩

/-- The deck group and the geometric frame tile addresses are in bijection
using the image of each integral quaternion representative. -/
noncomputable def deckTileEquiv (d : ℕ) : Deck d ≃ Tile d :=
  Quotient.congr baseFrame.toEquiv (fun x y => by
    rw [QuotientGroup.leftRel_apply,QuotientGroup.rightRel_apply]
    change x.val⁻¹*y.val ∈ gamma d ↔ gammaSL 1 y * (gammaSL 1 x)⁻¹ ∈ lattice d
    rw [← map_inv, ← map_mul, mem_frame_iff]
    exact ⟨(gammaNormal d).mem_comm, (gammaNormal d).mem_comm⟩)

/-- The correspondence on representatives has the same orientation as the
matrix motion in the manuscript. -/
theorem deckTileEquiv_rep (d : ℕ) (x : gamma 1) :
    deckTileEquiv d (x : Deck d) = tile d (baseFrame x) := rfl

/-- Four congruence coordinates test equality of geometric tile labels. -/
theorem tile_eq_iff_address (d : ℕ) (x y : gamma 1) :
    tile d (baseFrame x) = tile d (baseFrame y) ↔
      (addressHom d x).val = (addressHom d y).val := by
  rw [← deckTileEquiv_rep, ← deckTileEquiv_rep, (deckTileEquiv d).injective.eq_iff,
    ← (deckAddress_injective d).eq_iff, ← Units.val_inj]
  rfl

/-- The finite correction table acts directly on deck labels. -/
noncomputable def motionDeck {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) :
    Deck (d+2*a) → Deck d :=
  (deckTileEquiv d).symm ∘ motionAddress hg hd ∘ deckTileEquiv (d+2*a)

/-- On an integral representative the transported correction has exactly the
geometric output address produced by the full frame formula. -/
theorem motionDeck_rep {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : gamma 1) :
    deckTileEquiv d (motionDeck hg hd (x : Deck (d+2*a))) =
      tile d (correction hg (baseFrame x)) := by
  simp only [motionDeck,Function.comp_apply,Equiv.apply_symm_apply,deckTileEquiv_rep,
    motionAddress_tile]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCoverScale.lean
section

/-!
# Choosing the initial product cover in §7.1

The depth used in a placed pack is one below the congruence level. From
congruence level two onwards, the volume of the product host grows by a fixed
integer factor at each step. Choosing the largest level below the target
volume leaves arbitrarily many levels after all epochs, uniformly in team size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CoverScale

open Cover Filter TeamScales
open scoped Classical

variable (I : Type*) [Fintype I]

/-- Ratio of consecutive product-cover volumes in the stable range. -/
def factor : ℕ := (7 ^ 3) ^ Fintype.card I

/-- Product tile count at the depth used by a placed pack. -/
noncomputable def sites (depth : ℕ) : ℕ := Fintype.card (I → Deck (depth + 1))

/-- Exact volume at offset `k` from the first stable depth. -/
theorem sites_stable (k : ℕ) : sites I (k + 1) = factor I ^ k * sites I 1 := by
  simp only [sites, Fintype.card_fun, ← Nat.card_eq_fintype_card (α := Deck _), deck_card]
  rw [tileCount_eq k, mul_pow, factor, ← pow_mul (7 ^ 3) k,
    ← pow_mul (7 ^ 3) (Fintype.card I), Nat.mul_comm k (Fintype.card I)]

/-- Every additional stable level contributes exactly one growth factor. -/
theorem sites_add {h : ℕ} (hh : 1 ≤ h) (loss : ℕ) :
    sites I (h + loss) = factor I ^ loss * sites I h := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hh
  calc
    _ = factor I ^ (k + loss) * sites I 1 := by
      rw [show h + loss = (k + loss) + 1 by omega, sites_stable]
    _ = factor I ^ loss * (factor I ^ k * sites I 1) := by rw [pow_add]; ring
    _ = _ := by rw [← sites_stable, show k + 1 = h by omega]

/-- With a nonempty factor set, product-cover volume strictly increases. -/
theorem one_lt_factor [Nonempty I] : 1 < factor I :=
  one_lt_pow₀ (by decide : 1 < (7 ^ 3 : ℕ)) Fintype.card_pos.ne'

/-- Largest stable depth whose tile count is at most the target, provided
the target reaches the first stable level. -/
noncomputable def initialDepth (r n : ℕ) : ℕ :=
  Nat.log (factor I) ⌊(r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1⌋₊ + 1

private theorem sites_pos (h : ℕ) : 0 < sites I h := Fintype.card_pos

/-- The rounded cover count lies between the target and the target divided
by one tower step. -/
theorem initial_sites [Nonempty I] {r n : ℕ}
    (h : (sites I 1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ)) :
    (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I (initialDepth I r n) ∧
    (sites I (initialDepth I r n) : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
  let x := (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1
  have hb : 0 < (sites I 1 : ℝ) := by exact_mod_cast sites_pos I 1
  have hx : 1 ≤ x := (le_div_iff₀ hb).mpr (by simpa using h)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  let k := Nat.log (factor I) ⌊x⌋₊
  have hlo : (factor I : ℝ) ^ k ≤ x := by
    have hz := Nat.pow_log_le_self (factor I) (by omega : ⌊x⌋₊ ≠ 0)
    exact (show (factor I : ℝ) ^ k ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hz).trans
      (Nat.floor_le (zero_le_one.trans hx))
  have hhi : x < (factor I : ℝ) ^ (k + 1) := by
    have hz := Nat.lt_pow_succ_log_self (one_lt_factor I) ⌊x⌋₊
    simpa using (Nat.floor_lt (zero_le_one.trans hx)).mp hz
  change _ < (sites I (k + 1) : ℝ) ∧ (sites I (k + 1) : ℝ) ≤ _
  rw [sites_stable, Nat.cast_mul, Nat.cast_pow]
  refine ⟨(div_lt_iff₀ (by exact_mod_cast (zero_lt_one.trans (one_lt_factor I)))).mpr ?_,
    (le_div_iff₀ hb).mp hlo⟩
  have hhi' := (div_lt_iff₀ hb).mp hhi
  simpa only [pow_succ, mul_right_comm] using hhi'

/-- For any prescribed terminal depth, all sufficiently large processor
lengths admit the same depth formula for every positive team size. The last
inequality controls the final volume after the full epoch loss. -/
theorem eventually_depths [Nonempty I] (loss m : ℕ) {τ α : ℝ} (hτ : 0 ≤ τ)
    (he : τ * Real.logb 2 ((factor I : ℝ) ^ loss) ≤ α / 10)
    (hα : α / 10 < 9 / 10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := initialDepth I r n
      let terminal := start - loss * epochs τ n
      m + 1 ≤ terminal ∧ terminal + loss * epochs τ n = start ∧
      (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I start ∧
      (sites I start : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) ∧
      (r : ℝ) * (n : ℝ) ^ (9 / 10 - α / 10 : ℝ) / factor I < sites I terminal := by
  have hbase : 1 ≤ (factor I : ℝ) := by exact_mod_cast (one_lt_factor I).le
  have hb : 0 < (sites I 1 : ℝ) := by exact_mod_cast sites_pos I 1
  have hg := eventually_rpow_gap hα ((factor I : ℝ) ^ m * sites I 1)
  filter_upwards [hg, eventually_ge_atTop 1] with n hn hn1
  intro r hr start terminal
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn1)
  let L := loss * epochs τ n
  have hL : (factor I : ℝ) ^ L ≤ (n : ℝ) ^ (α / 10) := by
    rw [show L = loss * epochs τ n by rfl, pow_mul]
    exact epoch_growth_le (one_le_pow₀ hbase) hn1 hτ he
  have htarget : (factor I : ℝ) ^ (m + L) * sites I 1 ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
    calc
      _ = ((factor I : ℝ) ^ m * sites I 1) * (factor I : ℝ) ^ L := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ (n : ℝ) ^ (9 / 10 : ℝ) := hn
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hnpos.le _) hr1
  have hoff : m + L ≤ Nat.log (factor I) ⌊(r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1⌋₊ := by
    apply Nat.le_log_of_pow_le (one_lt_factor I)
    apply Nat.le_floor
    simpa only [Nat.cast_pow] using (le_div_iff₀ hb).mpr htarget
  have hstart : m + L + 1 ≤ start := Nat.succ_le_succ hoff
  have ht : m + 1 ≤ terminal := by dsimp only [terminal]; change m + 1 ≤ start - L; omega
  have hsum : terminal + L = start := by dsimp only [terminal]; change start - L + L = start; omega
  have hbottom := (le_mul_of_one_le_left hb.le (one_le_pow₀ hbase (n := m + L))).trans htarget
  obtain ⟨hlo, hhi⟩ := initial_sites I hbottom
  refine ⟨ht, hsum, hlo, hhi, ?_⟩
  have heq : (sites I start : ℝ) = (factor I : ℝ) ^ L * sites I terminal := by
    rw [← hsum, sites_add I (show 1 ≤ terminal by omega), Nat.cast_mul, Nat.cast_pow]
  have hfactor : 0 < (factor I : ℝ) := zero_lt_one.trans_le hbase
  change (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I start at hlo
  rw [heq] at hlo
  apply (div_lt_iff₀ hfactor).mpr
  apply lt_of_mul_lt_mul_right (a := (n : ℝ) ^ (α / 10)) _ (Real.rpow_nonneg hnpos.le _)
  calc
    _ = (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hnpos, sub_add_cancel]
    _ < ((factor I : ℝ) ^ L * sites I terminal) * factor I := (div_lt_iff₀ hfactor).mp hlo
    _ ≤ ((n : ℝ) ^ (α / 10) * sites I terminal) * factor I := by gcongr
    _ = _ := by ring

end Packing.CoverScale

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckEnumeration.lean
section

/-!
# Listing all tile addresses using congruence digits

Lemma 5.1 can be implemented without a visited-address dictionary. Each
first-layer tile has a fixed representative, and each subsequent digit is a
triple modulo seven. Repeated seventh powers of a fixed depth-two table give
all these digits. All multiplications in the listing algorithm take place
modulo the final level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Raise to the seventh power once per congruence level. -/
def seventhIterate {M : Type*} [Monoid M] : ℕ → M → M
  | 0, x => x
  | n+1, x => (seventhIterate n x)^7

private theorem map_seventh {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
    (n : ℕ) (x : M) : f (seventhIterate n x) = seventhIterate n (f x) := by
  induction n <;> simp [seventhIterate, *]

/-- Enumerate the products of a first-layer table and `d` successive digit
tables. Each stage computes the digit powers once and shares them among all
prefixes. -/
def expandDigits {M : Type*} [Monoid M] (first digits : List M) : ℕ → List M
  | 0 => first
  | d+1 =>
    let layer := digits.map (seventhIterate d)
    (expandDigits first digits d).flatMap (fun x => layer.map (x * ·))

private theorem expand_map {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
    (a b : List M) (d : ℕ) :
    (expandDigits a b d).map f = expandDigits (a.map f) (b.map f) d := by
  induction d with
  | zero => rfl
  | succ d h =>
    simp only [expandDigits, List.map_flatMap, ← h, List.flatMap_map, List.map_map,
      Function.comp_def, map_mul, map_seventh]

/-- The length of the list is the initial count times the radix to the number
of digit levels. -/
theorem expand_length {M : Type*} [Monoid M] (a b : List M) (d : ℕ) :
    (expandDigits a b d).length = a.length * b.length^d := by
  induction d with
  | zero => simp [expandDigits]
  | succ d h =>
    simp only [expandDigits, List.length_flatMap, List.length_map]
    change (List.map (Function.const M b.length) (expandDigits a b d)).sum = _
    rw [List.map_const, List.sum_replicate, h, nsmul_eq_mul, Nat.cast_id, pow_succ, mul_assoc]

/-- The finite table of first-layer representatives, fixed for every instance. -/
noncomputable def firstTable : List Orderˣ := by
  classical
  exact Finset.univ.toList.map (fun r => (liftFirst r).val)

/-- The 343 fixed depth-two lifts used to form higher congruence digits. -/
noncomputable def digitTable : List Orderˣ := by
  classical
  exact Finset.univ.toList.map (fun r => (liftBase 0 r).val)

/-- The initial table has exactly one entry per first-layer tile. -/
theorem first_length : firstTable.length = tileCount 2 := by
  classical
  rw [tileCount,Subgroup.relIndex,← leading_kernel 0,Subgroup.index_ker,Nat.card_eq_fintype_card]
  simp [firstTable]

/-- The branching number of the enumerator is exactly seven cubed. -/
theorem digit_length : digitTable.length = 7^3 := by
  classical
  simp [digitTable,Layer]

private theorem lift_by_power (d : ℕ) (r : Layer) : ∃ x : gamma (d+2),
    x.val = seventhIterate d (liftBase 0 r).val ∧ (leading (d+1) x).toAdd = r := by
  induction d with
  | zero =>
    exact ⟨liftBase 0 r,rfl,congrArg Multiplicative.toAdd (leading_surj 0 (.ofAdd r)).choose_spec⟩
  | succ d ih =>
    obtain ⟨x,hx,hl⟩ := ih
    let a := coefficient (d+2) x
    have ha : x.val.val = atDepth (d+2) a := coefficient_spec _ x
    obtain ⟨b,hb,hr⟩ := depth_seventh (d+1) a
    let y : gamma (d+3) := ⟨x.val^7, by rw [Units.val_pow_eq_pow_val,norm_pow,x.2.1,one_pow],
      b,by rw [Units.val_pow_eq_pow_val,ha,hb]⟩
    have hc : coefficient (d+3) y = b := by
      apply atDepth_inj
      rw [← coefficient_spec]
      change (↑(x.val^7) : Order) = atDepth (d+3) b
      rw [Units.val_pow_eq_pow_val,ha,hb]
    refine ⟨y, by change x.val^7 = _; rw [hx]; rfl, ?_⟩
    change residues (coefficient (d+3) y) = r
    rw [hc,residues_congr hr]
    exact hl

private theorem integral_list_complete (d : ℕ) (g : gamma 1) :
    ∃ x ∈ expandDigits firstTable digitTable d, x⁻¹*g.val ∈ gamma (d+2) := by
  classical
  induction d with
  | zero =>
    let r := (leading 0).rangeRestrict g
    let s := liftFirst r
    have h : leading 0 s = leading 0 g :=
      congrArg Subtype.val ((leading 0).rangeRestrict_surjective r).choose_spec
    have hn := ((leading 0).eq_iff.mp h.symm)
    rw [leading_kernel] at hn
    exact ⟨s.val,List.mem_map.mpr ⟨r,by simp,rfl⟩,hn⟩
  | succ d ih =>
    obtain ⟨x,hx,hr⟩ := ih
    let r : gamma (d+2) := ⟨x⁻¹*g.val,hr⟩
    let v := (leading (d+1) r).toAdd
    obtain ⟨u,hu,hl⟩ := lift_by_power d v
    have he : leading (d+1) r = leading (d+1) u := by
      exact Multiplicative.toAdd.injective hl.symm
    have hn := (leading (d+1)).eq_iff.mp he
    rw [leading_kernel] at hn
    refine ⟨x*u.val, List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨u.val, ?_, rfl⟩⟩, ?_⟩
    · exact List.mem_map.mpr ⟨(liftBase 0 v).val, List.mem_map.mpr ⟨v,by simp,rfl⟩, hu.symm⟩
    · change u.val⁻¹*(x⁻¹*g.val) ∈ gamma (d+3) at hn
      simpa only [mul_inv_rev,mul_assoc] using hn

/-- Reduce an integral quaternion unit to the four coordinates at the given level. -/
def coordinates (l : ℕ) : Orderˣ →* Address l :=
  (reduce l).toMonoidHom.comp (Units.coeHom Order)

/-- The listing algorithm, reducing before any instance-dependent product is
taken. The two finite input tables are absolute constants. -/
noncomputable def listAddresses (d : ℕ) : List (Address (d+2)) :=
  expandDigits (firstTable.map (coordinates (d+2))) (digitTable.map (coordinates (d+2))) d

/-- All actual tile addresses occur in the output list. -/
theorem listAddresses_complete (d : ℕ) (t : Deck (d+2)) :
    ((deckAddress (d+2) t : (Address (d+2))ˣ) : Address (d+2)) ∈ listAddresses d := by
  classical
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective ((gamma (d+2)).subgroupOf (gamma 1)) t
  obtain ⟨x,hx,hr⟩ := integral_list_complete d g
  have hm : x ∈ gamma 1 := by
    have ht := gamma_le_one (d+1) hr
    have hu := (gamma 1).mul_mem g.2 ((gamma 1).inv_mem ht)
    simpa using hu
  let y : gamma 1 := ⟨x,hm⟩
  have he : addressHom (d+2) g = addressHom (d+2) y := by
    apply (addressHom (d+2)).eq_iff.mpr
    rw [addressHom_ker]
    exact hr
  unfold listAddresses
  rw [← expand_map]
  exact List.mem_map.mpr ⟨x,hx,congrArg Units.val he.symm⟩

/-- The output list has exactly one entry per tile. -/
theorem listAddresses_length (d : ℕ) : (listAddresses d).length = tileCount (d+2) := by
  rw [listAddresses,expand_length,List.length_map,List.length_map,first_length,digit_length,
    tileCount_eq d,mul_comm]

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckEnumerationCost.lean
section

/-!
# Operation count for listing quaternion tile addresses

We count the multiplications used by the digit enumeration of Lemma 5.1.
A seventh power takes four products, using the square and cube as shared
values. Quaternion coordinates are residues with at most three bits per level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Compute successive seventh powers, recording the four multiplications in
each iteration. -/
def countedSeventh {M : Type*} [Monoid M] : ℕ → M → ℕ × M
  | 0, x => (0,x)
  | d+1, x =>
    let prior := countedSeventh d x
    let y := prior.2
    let square := y*y
    let cube := square*y
    (prior.1+4, (cube*cube)*y)

private theorem countedSeventh_spec {M : Type*} [Monoid M] (d : ℕ) (x : M) :
    countedSeventh d x = (4*d, seventhIterate d x) := by
  induction d with
  | zero => rfl
  | succ d h =>
    rw [countedSeventh,h,seventhIterate]
    refine Prod.ext (by dsimp; omega) ?_
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- The digit enumeration with an exact multiplication counter. Each prefix
is multiplied by each precomputed digit at the current level. -/
def countedExpansion {M : Type*} [Monoid M] (first digits : List M) : ℕ → ℕ × List M
  | 0 => (0,first)
  | d+1 =>
    let prior := countedExpansion first digits d
    let powers := digits.map (countedSeventh d)
    let layer := powers.map Prod.snd
    let result := prior.2.flatMap (fun x => layer.map (x * ·))
    (prior.1 + (powers.map Prod.fst).sum + result.length, result)

/-- Removing the counters yields precisely the listed products. -/
theorem countedExpansion_values {M : Type*} [Monoid M] (a b : List M) (d : ℕ) :
    (countedExpansion a b d).2 = expandDigits a b d := by
  induction d with
  | zero => rfl
  | succ d h =>
    simp only [countedExpansion, expandDigits, h, List.map_map, Function.comp_def,
      countedSeventh_spec]

private theorem countedExpansion_step {M : Type*} [Monoid M] (a b : List M) (d : ℕ) :
    (countedExpansion a b (d+1)).1 = (countedExpansion a b d).1 +
      b.length*(4*d) + (expandDigits a b (d+1)).length := by
  simp only [countedExpansion, countedExpansion_values, List.map_map, Function.comp_def,
    countedSeventh_spec, expandDigits]
  change _ + (b.map (Function.const M (4*d))).sum + _ = _
  rw [List.map_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id]

/-- An output-sensitive bound on the number of modular products. The digit
table has 343 entries in the quaternion tower. -/
theorem countedExpansion_le {M : Type*} [Monoid M] (a b : List M)
    (ha : 0 < a.length) (hb : 0 < b.length) (d : ℕ) :
    (countedExpansion a b d).1 ≤ (4*b.length+1)*d^2*(expandDigits a b d).length := by
  induction d with
  | zero => simp [countedExpansion]
  | succ d ih =>
    let k := 4*b.length+1
    let n := (expandDigits a b (d+1)).length
    have hn : 0 < n := by dsimp [n]; rw [expand_length]; positivity
    have hlen : (expandDigits a b d).length ≤ n := by
      dsimp [n]
      rw [expand_length,expand_length,pow_succ,← mul_assoc]
      exact Nat.le_mul_of_pos_right _ hb
    have hcost : b.length*(4*d) ≤ k*d*n := calc
      _ = (4*b.length)*d := by ring
      _ ≤ k*d := Nat.mul_le_mul_right _ (by dsimp [k]; omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ hn
    have hk : 0 < k := by dsimp [k]; omega
    rw [countedExpansion_step]
    calc
      _ ≤ k*d^2*n + k*d*n + k*n :=
        Nat.add_le_add (Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ hlen)) hcost)
          (Nat.le_mul_of_pos_left n hk)
      _ = k*(d^2+d+1)*n := by ring
      _ ≤ k*(d+1)^2*n := by gcongr; nlinarith

/-- The concrete listing of all tiles at depth `d+2` with its modular
quaternion multiplication count. -/
noncomputable def countedAddresses (d : ℕ) : ℕ × List (Address (d+2)) :=
  countedExpansion (firstTable.map (coordinates (d+2))) (digitTable.map (coordinates (d+2))) d

/-- The concrete enumerator outputs the complete tile list using at most
`1373 * d²` modular quaternion multiplications per output tile. -/
theorem countedAddresses_spec (d : ℕ) :
    (countedAddresses d).2 = listAddresses d ∧
      (countedAddresses d).1 ≤ 1373*d^2*tileCount (d+2) := by
  refine ⟨countedExpansion_values .., ?_⟩
  have h := countedExpansion_le (firstTable.map (coordinates (d+2)))
    (digitTable.map (coordinates (d+2)))
    (by simpa only [List.length_map,first_length] using tileCount_two_bounds.1)
    (by simp [digit_length]) d
  change _ ≤ _ * d^2 * (listAddresses d).length at h
  simpa only [countedAddresses,List.length_map,digit_length,listAddresses_length,
    show 4*7^3+1 = 1373 by decide] using h

/-- Every modular quaternion coordinate fits into `3*l` bits at level `l`. -/
theorem residue_lt_bit_bound (l : ℕ) (r : ZMod (7^l)) : r.val < 2^(3*l) := by
  have h : (7:ℕ)^l ≤ (2^3)^l := Nat.pow_le_pow_left (by decide) _
  rw [← pow_mul] at h
  exact (ZMod.val_lt r).trans_le h

/-- Every tile occurs once in the list. The proof uses the faithful four-residue
representation, surjectivity onto the actual tiles, and the exact output length. -/
theorem listAddresses_nodup (d : ℕ) : (listAddresses d).Nodup := by
  classical
  have hcard : 0 < Nat.card (Deck (d+2)) := by
    rw [deck_card,tileCount_eq]
    exact Nat.mul_pos (by positivity) tileCount_two_bounds.1
  let := Nat.finite_of_card_ne_zero hcard.ne'
  let := Fintype.ofFinite (Deck (d+2))
  let L := (listAddresses d).toFinset
  let f : Deck (d+2) → L := fun t => ⟨_, List.mem_toFinset.mpr (listAddresses_complete d t)⟩
  have hi : Function.Injective f := fun _ _ h =>
    deckAddress_injective d.succ.succ (Units.ext (congrArg Subtype.val h))
  have he := Fintype.card_le_of_injective f hi
  rw [← Nat.card_eq_fintype_card,deck_card,← listAddresses_length,Fintype.card_coe] at he
  exact List.nodup_iff_le_length_dedup.mpr (by simpa only [L,List.card_toFinset] using he)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochBoundary.lean
section

/-!
# Area of a boundary strip in a hyperbolic polygon

The last motion of Lemma 6.1 rounds each endpoint to its tile site. The
geometric input is that an `r`-neighborhood of finitely many geodesic sides
has area `O(r)`. We bound an actual hyperbolic ball using Mathlib's invariant
area measure `dx dy / y²`, then cover each unit-speed side with balls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Real Metric MeasureTheory Set
open scoped ENNReal NNReal

private theorem sinh_le_cosh_one_mul {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    sinh r ≤ cosh 1 * r := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := Real.sinh) (f' := Real.cosh) (a := 0) (b := 1) (C := cosh 1)
    (fun x _ => (hasDerivAt_sinh x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs, abs_of_pos (cosh_pos _)]; exact
      cosh_le_cosh.mpr (by simpa [abs_of_nonneg hx.1] using hx.2.le)) r hr
  simpa [Real.norm_eq_abs, abs_of_nonneg (sinh_nonneg_iff.mpr hr.1)] using h

/-- A uniform quadratic upper bound on the area of an actual hyperbolic ball,
independent of its height in the upper half-plane. -/
theorem hyperbolic_ball_area_le (z : UpperHalfPlane) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    volume (closedBall z r) ≤ ENNReal.ofReal ((exp 1 * cosh 1)^2 * Real.pi * r^2) := by
  let region := ((↑) : UpperHalfPlane → ℂ) '' closedBall z r
  let A := exp 1 / z.im
  have hA : 0 ≤ A := (div_pos (exp_pos _) z.im_pos).le
  have hrad : 0 ≤ z.im * sinh r := mul_nonneg z.im_pos.le (sinh_nonneg_iff.mpr hr.1)
  have hf (x : ℂ) (hx : x ∈ region) :
      (↑((1 / ‖x.im‖₊)^2 : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (A^2) := by
    obtain ⟨w, hw, rfl⟩ := hx
    have hlog := (UpperHalfPlane.dist_log_im_le w z).trans hw
    rw [Real.dist_eq, abs_le] at hlog
    have hratio : z.im ≤ exp 1 * w.im := by
      rw [← Real.exp_log z.im_pos, ← Real.exp_log w.im_pos, ← exp_add, Real.exp_le_exp]
      linarith [hlog.1, hr.2]
    have hrecip : 1 / w.im ≤ A := (div_le_div_iff₀ w.im_pos z.im_pos).mpr (by simpa using hratio)
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    change (↑((1 / ‖w.im‖₊)^2 : ℝ≥0) : ℝ) ≤ A^2
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos w.im_pos]
    exact pow_le_pow_left₀ (one_div_nonneg.mpr w.im_pos.le) hrecip 2
  rw [UpperHalfPlane.volume_eq_lintegral]
  calc
    _ ≤ ∫⁻ _ : ℂ in region, ENNReal.ofReal (A^2) :=
      setLIntegral_mono measurable_const hf
    _ = ENNReal.ofReal (A^2) * ENNReal.ofReal (z.im * sinh r)^2 * NNReal.pi := by
      simp [region, UpperHalfPlane.image_coe_closedBall, mul_assoc]
    _ = ENNReal.ofReal ((exp 1 * sinh r)^2 * Real.pi) := by
      rw [← ENNReal.ofReal_pow hrad, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_coe_nnreal (p := NNReal.pi), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [A]
      rw [← mul_pow, ← mul_assoc, div_mul_cancel₀ _ z.im_ne_zero]
    _ ≤ ENNReal.ofReal ((exp 1 * cosh 1)^2 * Real.pi * r^2) := by
      apply ENNReal.ofReal_le_ofReal
      have h := pow_le_pow_left₀ (mul_nonneg (exp_pos 1).le (sinh_nonneg_iff.mpr hr.1))
        (mul_le_mul_of_nonneg_left (sinh_le_cosh_one_mul hr) (exp_pos 1).le) 2
      convert mul_le_mul_of_nonneg_right h Real.pi_pos.le using 1
      ring

/-- Points within distance `r` of some point on a parametrized side. -/
def sideStrip (γ : ℝ → UpperHalfPlane) (L r : ℝ) : Set UpperHalfPlane :=
  {z | ∃ t ∈ Icc (0 : ℝ) L, dist z (γ t) ≤ r}

/-- A side of length `L` needs at most `⌊L/r⌋ + 1` radius-`2r` balls to
cover its radius-`r` strip. The total area is linear in `r`. -/
theorem sideStrip_area_le (γ : ℝ → UpperHalfPlane) (hγ : LipschitzWith 1 γ)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hr1 : 2*r ≤ 1) :
    volume (sideStrip γ L r) ≤
      ENNReal.ofReal (4 * (exp 1 * cosh 1)^2 * Real.pi * (L+1) * r) := by
  let K := ⌊L / r⌋₊ + 1
  let ballAt (i : Fin K) := closedBall (γ ((i : ℕ) * r)) (2*r)
  have hc : sideStrip γ L r ⊆ ⋃ i : Fin K, ballAt i := by
    intro z hz
    obtain ⟨t, ht, hd⟩ := hz
    let k := ⌊t / r⌋₊
    have hk : k < K := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hr.le))
    refine mem_iUnion.mpr ⟨⟨k,hk⟩, ?_⟩
    have hlo : (k : ℝ) * r ≤ t :=
      (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg ht.1 hr.le))
    have hup := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (t / r))
    have hdγ := hγ.dist_le_mul t ((k : ℝ) * r)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)] at hdγ
    change dist z (γ ((k : ℝ)*r)) ≤ 2*r
    linarith only [dist_triangle z (γ t) (γ ((k : ℝ)*r)), hd, hdγ, hup]
  let C := (exp 1 * cosh 1)^2 * Real.pi
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb (i : Fin K) : volume (ballAt i) ≤ ENNReal.ofReal (C * (2*r)^2) :=
    hyperbolic_ball_area_le _ ⟨by positivity,hr1⟩
  have hK : (K : ℝ) * r ≤ L + r := by
    have h := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hL hr.le))
    dsimp [K]
    push_cast
    linarith
  calc
    _ ≤ volume (⋃ i : Fin K, ballAt i) := measure_mono hc
    _ ≤ ∑ i, volume (ballAt i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin K, ENNReal.ofReal (C * (2*r)^2) := Finset.sum_le_sum fun i _ => hb i
    _ = ENNReal.ofReal ((K : ℝ) * (C * (2*r)^2)) := by
      simp [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hprod := mul_le_mul_of_nonneg_right (hK.trans (show L+r ≤ L+1 by linarith))
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hC) hr.le)
      dsimp [C] at hprod ⊢
      linarith only [hprod]

/-- The full strip around finitely many geodesic sides of a polygon has
the same linear bound, with the sum of the side constants. -/
theorem polygonStrip_area_le {E : Type*} [Fintype E] (γ : E → ℝ → UpperHalfPlane)
    (L : E → ℝ) (hγ : ∀ e, LipschitzWith 1 (γ e)) (hL : ∀ e, 0 ≤ L e)
    {r : ℝ} (hr : 0 < r) (hr1 : 2*r ≤ 1) :
    volume (⋃ e, sideStrip (γ e) (L e) r) ≤
      ENNReal.ofReal ((∑ e, 4 * (exp 1 * cosh 1)^2 * Real.pi * (L e + 1)) * r) := by
  apply (measure_iUnion_fintype_le _ _).trans
  calc
    _ ≤ ∑ e, ENNReal.ofReal (4 * (exp 1 * cosh 1)^2 * Real.pi * (L e + 1) * r) :=
      Finset.sum_le_sum fun e _ => sideStrip_area_le _ (hγ e) (hL e) hr hr1
    _ = _ := by
      rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
      exact fun e _ => by have := hL e; positivity

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochBisectors.lean
section

/-!
# Turning hyperbolic bisectors into finite geodesic sides

A hyperbolic bisector in the half-plane is vertical or a Euclidean
semicircle centered on the real axis. Both have explicit unit-speed
parametrizations. On a compact lifted tile the inverse parameter is
bounded, so only a finite-length portion of each line is needed in
the boundary strip estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Real Set Metric

private theorem bounded_parameter {K : Set UpperHalfPlane} (hK : IsCompact K)
    (t : UpperHalfPlane → ℝ) (ht : Continuous t) :
    ∃ T ≥ 0, ∀ z ∈ K, |t z| ≤ T := by
  obtain ⟨T,hT⟩ := (isBounded_iff_subset_closedBall (0 : ℝ)).mp (hK.image ht).isBounded
  refine ⟨max T 0, le_max_right _ _, ?_⟩
  intro z hz
  have hh := hT (mem_image_of_mem t hz)
  exact (show |t z| ≤ T by simpa [mem_closedBall, Real.dist_eq] using hh).trans (le_max_left _ _)

private theorem bounded_arc {K : Set UpperHalfPlane} (hK : IsCompact K)
    {Γ : ℝ → UpperHalfPlane} (hΓ : Isometry Γ)
    (t : UpperHalfPlane → ℝ) (ht : Continuous t) (bisector : Set UpperHalfPlane)
    (h : ∀ z ∈ bisector, Γ (t z) = z) :
    ∃ L ≥ 0, ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K ∩ bisector, ∃ s ∈ Icc (0 : ℝ) L, γ s = z := by
  obtain ⟨T,hT,hbound⟩ := bounded_parameter hK t ht
  let γ (s : ℝ) := Γ (s-T)
  refine ⟨2*T, by positivity, γ, Isometry.of_dist_eq (fun x y => ?_), ?_⟩
  · simp only [γ, hΓ.dist_eq, Real.dist_eq]
    congr 1
    ring
  · intro z hz
    obtain ⟨ha,hb⟩ := abs_le.mp (hbound z hz.1)
    exact ⟨t z+T, ⟨by linarith, by linarith⟩, by simp [γ, h z hz.2]⟩

/-- The compact part of any vertical bisector lies on a bounded unit-speed side. -/
theorem vertical_bounded_arc {K : Set UpperHalfPlane} (hK : IsCompact K) (a : ℝ) :
    ∃ L ≥ 0, ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K, z.re = a → ∃ s ∈ Icc (0 : ℝ) L, γ s = z := by
  let Γ (t : ℝ) := UpperHalfPlane.mk ⟨a, Real.exp t⟩ (exp_pos t)
  let t (z : UpperHalfPlane) := log z.im
  have hΓ : Isometry Γ := UpperHalfPlane.isometry_vertical_line _
  have ht : Continuous t := UpperHalfPlane.continuous_im.log (fun z => z.im_ne_zero)
  obtain ⟨L,hL,γ,hi,h⟩ := bounded_arc hK hΓ t ht {z | z.re = a}
    (fun z hz => UpperHalfPlane.ext_re_im hz.symm (Real.exp_log z.im_pos))
  exact ⟨L,hL,γ,hi,fun z hz he => h z ⟨hz,he⟩⟩

/-- The spatial x-axis of the hyperboloid maps to the Euclidean unit
semicircle, at unit hyperbolic speed. -/
private theorem unit_semicircle (t : ℝ) :
    (tangentLine 1 t).re = Real.sinh t / Real.cosh t ∧
    (tangentLine 1 t).im = 1 / Real.cosh t := by
  have hv : Real.sinh t • (1 : ℂ) = ((Real.sinh t : ℝ) : ℂ) := by
    rw [Complex.real_smul, mul_one]
  have h : timeCoord (((Real.sinh t : ℝ) : ℂ)) = cosh t := by
    rw [timeCoord, Complex.ofReal_re, Complex.ofReal_im, zero_pow two_ne_zero, add_zero,
      ← Real.cosh_sq', Real.sqrt_sq (cosh_pos _).le]
  change ((Real.sinh t • (1:ℂ)).re / (timeCoord _ - (Real.sinh t • (1:ℂ)).im) = _) ∧
    (1 / (timeCoord _ - (Real.sinh t • (1:ℂ)).im) = _)
  rw [hv, h, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  exact ⟨rfl,rfl⟩

/-- The compact part of any Euclidean semicircle centered on the real axis
lies on a bounded unit-speed hyperbolic side. -/
theorem semicircle_bounded_arc {K : Set UpperHalfPlane} (hK : IsCompact K)
    (a R : ℝ) (hR : 0 < R) :
    ∃ L ≥ 0, ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K, (z.re-a)^2 + z.im^2 = R^2 →
        ∃ s ∈ Icc (0 : ℝ) L, γ s = z := by
  let Γ (t : ℝ) := a +ᵥ ((⟨R,hR⟩ : {r : ℝ // 0 < r}) • tangentLine 1 t)
  let t (z : UpperHalfPlane) := Real.arsinh ((z.re-a)/z.im)
  have hg : Isometry (tangentLine 1) :=
    Isometry.of_dist_eq fun u v => dist_tangentLine _ (by simp) u v
  have hΓ : Isometry Γ :=
    (UpperHalfPlane.isometry_real_vadd a).comp ((UpperHalfPlane.isometry_pos_mul _).comp hg)
  have ht : Continuous t := Real.continuous_arsinh.comp
    ((UpperHalfPlane.continuous_re.sub continuous_const).div UpperHalfPlane.continuous_im
      (fun z => z.im_ne_zero))
  have he (z : UpperHalfPlane) (hz : (z.re-a)^2 + z.im^2 = R^2) : Γ (t z) = z := by
    have hc : Real.cosh (t z) = R / z.im := by
      dsimp [t]
      rw [cosh_arsinh]
      apply (sq_eq_sq₀ (sqrt_nonneg _) (div_pos hR z.im_pos).le).mp
      rw [sq_sqrt (by positivity)]
      field_simp
      linarith only [hz]
    have hs : Real.sinh (t z) = (z.re-a)/z.im := by simp [t]
    apply UpperHalfPlane.ext_re_im
    · simp only [Γ, UpperHalfPlane.vadd_re, UpperHalfPlane.pos_real_re, (unit_semicircle (t z)).1, hc, hs]
      field_simp
      ring
    · simp only [Γ, UpperHalfPlane.vadd_im, UpperHalfPlane.pos_real_im, (unit_semicircle (t z)).2, hc]
      field_simp
  obtain ⟨L,hL,γ,hi,h⟩ := bounded_arc hK hΓ t ht {z | (z.re-a)^2 + z.im^2 = R^2} he
  exact ⟨L,hL,γ,hi,fun z hz e => h z ⟨hz,e⟩⟩

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutes.lean
section

/-! # Mean congestion of translated routes

In Proposition 7.2 the intermediate site is uniform in the finite tile group. For each displacement,
`path` records the sites on a chosen simple path from the identity. The two legs use the same
intermediate site. Independence between the legs is unnecessary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset

variable {G W : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype W]

/-- Whether the path from `source` to `middle` visits `site`, as a natural number. -/
def legVisit (path : G → Finset G) (source site middle : G) : ℕ :=
  if source⁻¹ * site ∈ path (source⁻¹ * middle) then 1 else 0

/-- The two legs of a wire contribute separately at their common intermediate vertex. -/
def routeVisit (path : G → Finset G) (left right : W → G) (w : W) (site middle : G) : ℕ :=
  legVisit path (left w) site middle + legVisit path (right w) site middle

omit [Fintype G] [Fintype W] in
/-- A wire visits a specified site at most twice. -/
theorem routeVisit_le_two (path : G → Finset G) (left right : W → G) (w : W) (site middle : G) :
    routeVisit path left right w site middle ≤ 2 := by
  unfold routeVisit legVisit
  split <;> split <;> decide

private theorem leg_sum (path : G → Finset G) (site : G) :
    ∑ x : G, ∑ m : G, legVisit path x site m = ∑ u : G, (path u).card := by
  calc
    _ = ∑ x : G, ∑ u : G, if x⁻¹ * site ∈ path u then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      exact Equiv.sum_comp (Equiv.mulLeft x⁻¹) (fun u => if x⁻¹ * site ∈ path u then (1 : ℕ) else 0)
    _ = ∑ u : G, ∑ x : G, if x⁻¹ * site ∈ path u then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      apply Eq.trans (((Equiv.inv G).trans (Equiv.mulRight site)).sum_comp
        (fun y => if y ∈ path u then (1 : ℕ) else 0))
      simp

omit [Group G] in
private theorem endpoint_sum_le (endpoint : W → G) (k : ℕ)
    (h : ∀ x, (univ.filter fun w => endpoint w = x).card ≤ k) (cost : G → ℕ) :
    ∑ w, cost (endpoint w) ≤ k * ∑ x, cost x := by
  classical
  rw [← univ.sum_fiberwise endpoint (fun w => cost (endpoint w)), mul_sum]
  apply sum_le_sum
  intro x _
  calc
    _ = ∑ _w ∈ univ.filter (fun w => endpoint w = x), cost x := by
      apply sum_congr rfl
      intro w hw
      rw [(mem_filter.mp hw).2]
    _ = _ * cost x := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (h x)

/-- Averaging the two translated paths gives a per-site load at most `2*k*h`.
Here `k` bounds the multiplicity of each endpoint and `h` bounds the number of sites on a path. -/
theorem routeVisit_mean_le (path : G → Finset G) (left right : W → G) (k h : ℕ)
    (hleft : ∀ x, (univ.filter fun w => left w = x).card ≤ k)
    (hright : ∀ x, (univ.filter fun w => right w = x).card ≤ k)
    (hpath : ∀ u, (path u).card ≤ h) (site : G) :
    (∑ w : W, (∑ m : G, (routeVisit path left right w site m : ℝ)) / Fintype.card G)
      ≤ (2 * k * h : ℕ) := by
  have hp : ∑ u, (path u).card ≤ Fintype.card G * h := by
    simpa using (sum_le_sum (s := univ) (fun u _ => hpath u))
  have hs (endpt : W → G) (he : ∀ x, (univ.filter fun w => endpt w = x).card ≤ k) :
      ∑ w, ∑ m, legVisit path (endpt w) site m ≤ k * (Fintype.card G * h) := by
    exact (endpoint_sum_le endpt k he (fun x => ∑ m, legVisit path x site m)).trans
      (by rw [leg_sum path site]; exact Nat.mul_le_mul_left k hp)
  have hb : ∑ w, ∑ m, routeVisit path left right w site m ≤ 2 * k * h * Fintype.card G := by
    simp only [routeVisit, sum_add_distrib]
    have hl := hs left hleft
    have hr := hs right hright
    nlinarith
  rw [← sum_div, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast hb

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCongestion.lean
section

/-!
# Simultaneous congestion in the two-leg routing of Proposition 7.2

Each wire chooses its intermediate site uniformly and independently. A wire visits a given
site at most twice. Averaging the sum of exponential loads over all choices gives a single
routing that satisfies the logarithmic bound at every site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset
open scoped Classical

private theorem exp_visit_le (a : ℕ) (ha : a ≤ 2) :
    Real.exp (a : ℝ) ≤ 1 + 4 * a := by
  interval_cases a
  · simp
  · norm_num
    linarith [Real.exp_one_lt_three]
  · norm_num
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1,
      mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le]

private theorem site_moment_bound {W I : Type*} [Fintype W] [Fintype I] [Nonempty I]
    (a : W → I → ℕ) (ha : ∀ w i, a w i ≤ 2) (μ : ℝ)
    (hmean : (∑ w, (∑ i, (a w i : ℝ)) / Fintype.card I) ≤ μ) :
    (∑ c : W → I, Real.exp (∑ w, (a w (c w) : ℝ))) ≤
      (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) := by
  classical
  let m (w : W) := (∑ i, (a w i : ℝ)) / Fintype.card I
  have hcard : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm (w : W) : 0 ≤ m w := by dsimp [m]; positivity
  have hsum (w : W) :
      (∑ i, Real.exp (a w i : ℝ)) ≤ Fintype.card I * (1 + 4 * m w) := by
    calc
      _ ≤ ∑ i, (1 + 4 * (a w i : ℝ)) := sum_le_sum fun i _ ↦ exp_visit_le _ (ha w i)
      _ = _ := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
        dsimp [m]
        field_simp
  calc
    _ = ∏ w, ∑ i, Real.exp (a w i : ℝ) := by
      simp only [Real.exp_sum, Fintype.prod_sum]
    _ ≤ ∏ w, (Fintype.card I * (1 + 4 * m w)) :=
      prod_le_prod₀ (fun w _ ↦ sum_nonneg fun i _ ↦ (Real.exp_pos _).le) (fun w _ ↦ hsum w)
    _ = (Fintype.card (W → I) : ℝ) * ∏ w, (1 + 4 * m w) := by
      simp [prod_mul_distrib]
    _ ≤ (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (Real.prod_one_add_le_exp_sum univ (fun w ↦ mul_nonneg (by norm_num) (hm w))).trans
      rw [← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmean (by norm_num))

/-- Independent intermediate choices can be fixed so all sites simultaneously have load
at most four times the largest expected load plus the natural logarithm of the site count. -/
theorem exists_low_congestion {W S I : Type*} [Fintype W] [Fintype S] [Fintype I]
    [Nonempty S] [Nonempty I] (load : W → S → I → ℕ) (μ : ℝ)
    (htwo : ∀ w s i, load w s i ≤ 2)
    (hmean : ∀ s, (∑ w, (∑ i, (load w s i : ℝ)) / Fintype.card I) ≤ μ) :
    ∃ choice : W → I, ∀ s, (∑ w, (load w s (choice w) : ℝ)) ≤
      4 * μ + Real.log (Fintype.card S) := by
  classical
  let moment (c : W → I) (s : S) := Real.exp (∑ w, (load w s (c w) : ℝ))
  let bound := (Fintype.card S : ℝ) * Real.exp (4 * μ)
  have htot : (∑ c, ∑ s, moment c s) ≤ ∑ _c : W → I, bound := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _s : S, (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) :=
        sum_le_sum fun s _ ↦ site_moment_bound (fun w i ↦ load w s i)
          (fun w i ↦ htwo w s i) μ (hmean s)
      _ = _ := by simp [bound, mul_left_comm]
  obtain ⟨choice, _, hchoice⟩ := exists_le_of_sum_le univ_nonempty htot
  refine ⟨choice, fun s ↦ Real.exp_le_exp.mp ?_⟩
  calc
    _ = moment choice s := rfl
    _ ≤ ∑ j, moment choice j := single_le_sum (f := moment choice) (fun j _ ↦ (Real.exp_pos _).le) (mem_univ s)
    _ ≤ bound := hchoice
    _ = _ := by rw [Real.exp_add, Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]

/-- The two translated simple paths of every wire admit a simultaneous choice of intermediate
sites. The bound uses the per-endpoint multiplicity and the maximum number of sites per leg. -/
theorem exists_low_congestion_routes {G W : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype W] (path : G → Finset G) (left right : W → G) (k h : ℕ)
    (hleft : ∀ x, (univ.filter fun w ↦ left w = x).card ≤ k)
    (hright : ∀ x, (univ.filter fun w ↦ right w = x).card ≤ k)
    (hpath : ∀ u, (path u).card ≤ h) :
    ∃ middle : W → G, ∀ site : G, (∑ w, (routeVisit path left right w site (middle w) : ℝ))
      ≤ 8 * k * h + Real.log (Fintype.card G) := by
  obtain ⟨middle, hm⟩ := exists_low_congestion (routeVisit path left right) (2 * k * h : ℕ)
    (routeVisit_le_two path left right) (routeVisit_mean_le path left right k h hleft hright hpath)
  refine ⟨middle, fun site ↦ (hm site).trans_eq ?_⟩
  push_cast
  ring

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridPaths.lean
section

/-! # Actual simple routes on the directed generator grid

Starting with a diameter bound in a symmetric generator alphabet, delete loops from the
chosen walks. Each endpoint translates the resulting simple path for its displacement to
the common intermediate tile. The ordered two-leg walk has precisely the visit bound used
in the probabilistic congestion argument.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CayleyPaths

open SimpleGraph
open scoped Classical
variable {G J : Type} [Group G] (step : J → G)
variable (invStep : ∀ j, ∃ k, step k = (step j)⁻¹)

/-- Cayley adjacency, dropping loops while keeping all nontrivial directed neighbor steps. -/
def graph : SimpleGraph G where
  Adj x y := x ≠ y ∧ ∃ j, x * step j = y
  symm := by
    constructor
    rintro x y ⟨hne,j,rfl⟩
    obtain ⟨k,hk⟩ := invStep j
    exact ⟨hne.symm,k,by simp [hk]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A generator word determines an actual walk no longer than the word, even when a
generator acts trivially at this quotient level. -/
theorem word_walk (w : List J) (s : G) :
    ∃ p : (graph step invStep).Walk s (s * (w.map step).prod), p.length ≤ w.length := by
  induction w generalizing s with
  | nil => exact ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | cons j w ih =>
    obtain ⟨p,hp⟩ := ih (s * step j)
    have last : s * step j * (w.map step).prod = s * ((j::w).map step).prod := by simp [mul_assoc]
    by_cases he : s = s * step j
    · exact ⟨p.copy he.symm last, by simpa using hp.trans (Nat.le_succ _)⟩
    · have ha : (graph step invStep).Adj s (s * step j) := ⟨he,j,rfl⟩
      exact ⟨(Walk.cons ha p).copy rfl last, by simpa using Nat.succ_le_succ hp⟩

/-- Choose simple paths from the identity for all displacements under a word-diameter bound. -/
theorem simple_paths (h : ℕ) (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    ∃ path : ∀ u : G, (graph step invStep).Path 1 u,
      ∀ u, ((path u).val).length ≤ h := by
  choose w hw hp using short
  choose p hl using fun u => word_walk step invStep (w u) 1
  let target (u : G) : 1 * ((w u).map step).prod = u := by simp [hp]
  refine ⟨fun u => ((p u).copy rfl (target u)).toPath, fun u => ?_⟩
  exact ((p u).copy rfl (target u)).length_bypass_le_length.trans
    ((Walk.length_copy ..).le.trans ((hl u).trans (hw u)))

/-- Left translation carries Cayley adjacency to adjacency with the same generator. -/
def translate (x : G) : graph step invStep →g graph step invStep where
  toFun y := x * y
  map_rel' := by
    rintro y z ⟨hne,j,he⟩
    exact ⟨fun hz => hne (mul_left_cancel hz),j,by simp [mul_assoc,he]⟩

variable (path : ∀ u : G, (graph step invStep).Path 1 u)

/-- Ordered left translate of the chosen simple displacement path. -/
def leg (x m : G) : (graph step invStep).Walk x m :=
  ((path (x⁻¹*m)).val.map (translate step invStep x)).copy (mul_one x) (mul_inv_cancel_left ..)

/-- The support of the chosen displacement path, as used by the mean congestion calculation. -/
noncomputable def sites (u : G) : Finset G := (path u).val.support.toFinset

/-- Simplicity of the translated leg identifies its ordered visit multiplicity with the
Boolean visit in the congestion bound. -/
theorem count_leg (x m g : G) :
    (leg step invStep path x m).support.count g = legVisit (sites step invStep path) x g m := by
  let p := path (x⁻¹*m)
  have hs : (leg step invStep path x m).support = p.val.support.map (fun s => x*s) := by
    simp [leg,p,translate]
  have hd := p.nodup_support.map (Equiv.mulLeft x).injective
  have hm : g ∈ p.val.support.map (fun s => x*s) ↔ x⁻¹*g ∈ p.val.support := by
    rw [List.mem_map]
    constructor
    · rintro ⟨s,hs,hg⟩
      simpa [← hg] using hs
    · exact fun h => ⟨_,h,mul_inv_cancel_left ..⟩
  rw [hs]
  unfold legVisit sites
  by_cases h : x⁻¹*g ∈ p.val.support
  · rw [ite_eq_left (List.mem_toFinset.mpr h)]
    exact List.count_eq_one_of_mem hd (hm.mpr h)
  · rw [ite_eq_right (fun hf => h (List.mem_toFinset.mp hf))]
    exact List.count_eq_zero.mpr (fun hh => h (hm.mp hh))

/-- Concatenate the first translated leg with the reverse of the second one. -/
def route (x y m : G) : (graph step invStep).Walk x y :=
  (leg step invStep path x m).append (leg step invStep path y m).reverse

/-- Counting the middle tile on both legs only enlarges the actual ordered visit count. -/
theorem count_route {W : Type*} (left right : W → G) (w : W) (m g : G) :
    (route step invStep path (left w) (right w) m).support.count g ≤
      routeVisit (sites step invStep path) left right w g m := by
  unfold route routeVisit
  rw [Walk.support_append, List.count_append, ← count_leg, ← count_leg]
  apply Nat.add_le_add_left
  rw [Walk.support_reverse, ← List.count_reverse (l := (leg step invStep path (right w) m).support)]
  exact List.Sublist.count_le g (List.tail_sublist _)

/-- The uniform translated routes with the specified endpoints can be fixed so their
actual ordered visits satisfy the simultaneous bound of Proposition 7.2. -/
theorem exists_walks [Fintype G] {W : Type*} [Fintype W] (left right : W → G) (k h : ℕ)
    (hleft : ∀ g, (Finset.univ.filter fun w => left w = g).card ≤ k)
    (hright : ∀ g, (Finset.univ.filter fun w => right w = g).card ≤ k)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    ∃ walk : ∀ w, (graph step invStep).Walk (left w) (right w),
      ∀ g : G, (∑ w, ((walk w).support.count g : ℝ)) ≤
        8*k*(h+1) + Real.log (Fintype.card G) := by
  obtain ⟨p,hp⟩ := simple_paths step invStep h short
  have hs (u : G) : (sites step invStep p u).card ≤ h+1 := by
    rw [sites,List.toFinset_card_of_nodup (p u).nodup_support,(p u).val.length_support]
    exact Nat.succ_le_succ (hp u)
  obtain ⟨mid,hm⟩ := exists_low_congestion_routes (sites step invStep p) left right k (h+1) hleft hright hs
  refine ⟨fun e => route step invStep p (left e) (right e) (mid e), fun g => ?_⟩
  exact (Finset.sum_le_sum fun e _ => Nat.cast_le.mpr (count_route step invStep p left right e (mid e) g)).trans
    (by simpa using hm g)

end Packing.CayleyPaths

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridDeck.lean
section

/-! # Simple private paths in the actual product of congruence covers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open BorderVNP.Cover

/-- The public channel alphabet is fixed by the number of surface factors and the finite
symmetric list of quaternion routing generators, independently of the cover level. -/
abbrev Direction (q : ℕ) := Fin q × {a : Orderˣ // a ∈ routingGenerators}

/-- Right multiplication by one fixed letter in one coordinate of the product host. -/
noncomputable def step (q l : ℕ) (a : Direction q) : Fin q → Deck l :=
  productStep q l (a.1, ⟨a.2.val,routingGenerators_mem _ a.2.property⟩)

/-- The same public alphabet supplies the reverse of every step. -/
theorem inverse_letter (q l : ℕ) (j : Direction q) :
    ∃ k, step q l k = (step q l j)⁻¹ := by
  refine ⟨(j.1,⟨j.2.val⁻¹,routingGenerators_inv _ j.2.property⟩),?_⟩
  funext i
  by_cases hi : i = j.1 <;> simp [step,productStep,hi]
  exact QuotientGroup.mk_inv ((gamma l).subgroupOf (gamma 1)) (⟨j.2.val,routingGenerators_mem _ j.2.property⟩ : gamma 1)

/-- The actual cubic diameter bound holds over the public finite alphabet. -/
theorem short_words (q d : ℕ) (u : Fin q → Deck (d+2)) :
    ∃ w : List (Direction q), w.length ≤ q*(1+3*d^3) ∧ (w.map (step q (d+2))).prod = u := by
  obtain ⟨w,hg,hl,hp⟩ := product_deck_diameter q d 1 u
  let encode (x : {a // a ∈ w}) : Direction q := (x.val.1,⟨x.val.2.val,hg _ x.property⟩)
  refine ⟨w.attach.map encode,by simpa using hl,?_⟩
  have he : (w.attach.map encode).map (step q (d+2)) = w.map (productStep q (d+2)) := by
    rw [List.map_map]
    change w.attach.map (fun x => productStep q (d+2) x.val) = _
    exact List.attach_map_val
  simpa [he] using hp

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInitialLayout.lean
section

/-! # Public grid of initial boxes in Proposition 7.2

Leaves occupy successive blocks in processor/field/position order. Internal vertices cycle
through the sites. This placement bounds the number of port incidences before a private
intermediate site is chosen for each wire.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset
open scoped Classical

/-- The integral public block length for storing `count` items over `sites` cells. -/
def blockWidth (count sites : ℕ) : ℕ := count ⌈/⌉ sites

private theorem le_total_width {sites : ℕ} (hs : 0 < sites) (count : ℕ) :
    count ≤ sites * blockWidth count sites := (ceilDiv_le_iff_le_mul hs).mp le_rfl

/-- The row-major address of a leaf. In the linear input order, the site changes only after a
whole block of width `⌈leaves / sites⌉` has been consumed. -/
def leafSlot {sites : ℕ} (hs : 0 < sites) (leaves : ℕ) :
    Fin leaves ↪ Fin sites × Fin (blockWidth leaves sites) :=
  (Fin.castLEEmb (le_total_width hs leaves)).trans finProdFinEquiv.symm.toEmbedding

/-- Internal vertices cycle through the sites before taking a second slot in any site. -/
def internalSlot {sites : ℕ} (hs : 0 < sites) (other : ℕ) :
    Fin other ↪ Fin sites × Fin (blockWidth other sites) :=
  ((Fin.castLEEmb ((le_total_width hs other).trans_eq (Nat.mul_comm ..))).trans
    finProdFinEquiv.symm.toEmbedding).trans (Equiv.prodComm _ _).toEmbedding

/-- The full address distinguishes a leaf from an internal vertex even if their local slot
numbers coincide. -/
def initialAddress {sites : ℕ} (hs : 0 < sites) (leaves other : ℕ) :
    (Fin leaves ⊕ Fin other) ↪ Fin sites × (Fin (blockWidth leaves sites) ⊕ Fin (blockWidth other sites)) where
  toFun
    | .inl i => ((leafSlot hs leaves i).1, .inl (leafSlot hs leaves i).2)
    | .inr j => ((internalSlot hs other j).1, .inr (internalSlot hs other j).2)
  inj' := by
    rintro (i | i) (j | j) h <;> simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, and_false] at h
    · exact congrArg Sum.inl ((leafSlot hs leaves).injective (Prod.ext h.1 h.2))
    · exact congrArg Sum.inr ((internalSlot hs other).injective (Prod.ext h.1 h.2))

/-- The number of vertices at any initial site, with both public block widths rounded up. -/
theorem initial_occupancy {sites : ℕ} (hs : 0 < sites) (leaves other : ℕ) (s : Fin sites) :
    (univ.filter fun v => (initialAddress hs leaves other v).1 = s).card ≤
      blockWidth leaves sites + blockWidth other sites := by
  let e := initialAddress hs leaves other
  let slot (v : {v // (e v).1 = s}) := (e v.val).2
  have hinj : Function.Injective slot := by
    intro i j h
    exact Subtype.ext (e.injective (Prod.ext (i.property.trans j.property.symm) h))
  simpa [Fintype.card_subtype] using Fintype.card_le_of_injective slot hinj

private theorem placed_endpoints_le {G V W : Type*} [DecidableEq G] [DecidableEq V] [Fintype V] [Fintype W]
    (place : V → G) (endpt : W → V) {occupancy degree : ℕ} (g : G)
    (ho : (univ.filter fun v => place v = g).card ≤ occupancy)
    (hd : ∀ v, (univ.filter fun e => endpt e = v).card ≤ degree) :
    (univ.filter fun e => place (endpt e) = g).card ≤ degree * occupancy := by
  classical
  let atSite := univ.filter fun v => place v = g
  calc
    _ = ∑ v ∈ atSite, (univ.filter fun e => endpt e = v).card := by
      simpa [atSite] using (sum_card_fiberwise_eq_card_filter univ atSite endpt).symm
    _ ≤ ∑ _ ∈ atSite, degree := sum_le_sum (fun v _ => hd v)
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_left degree ho

/-- The private routes for a degree-three bit network can all be chosen after the public leaf
and internal-vertex layout has been fixed. The bound depends only on the numbers of vertices,
sites and path length, independently of the contents of the local tables. -/
theorem exists_initial_routing {G W : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype W]
    (order : Fin (Fintype.card G) ≃ G) {leaves other h : ℕ} (path : G → Finset G)
    (left right : W → Fin leaves ⊕ Fin other)
    (degree : ∀ v, (univ.filter fun w => left w = v).card +
      (univ.filter fun w => right w = v).card ≤ 3)
    (hpath : ∀ g, (path g).card ≤ h) :
    let place := fun v => order ((initialAddress (Fintype.card_pos (α := G)) leaves other v).1)
    let m := blockWidth leaves (Fintype.card G) + blockWidth other (Fintype.card G)
    ∃ middle : W → G, ∀ s : G,
      (∑ w : W, (routeVisit path (place ∘ left) (place ∘ right) w s (middle w) : ℝ)) ≤
        8 * (3 * m : ℕ) * h + Real.log (Fintype.card G) := by
  classical
  let a := initialAddress (Fintype.card_pos (α := G)) leaves other
  let place := fun v => order (a v).1
  let m := blockWidth leaves (Fintype.card G) + blockWidth other (Fintype.card G)
  have ho (g : G) : (univ.filter fun v => place v = g).card ≤ m := by
    simp only [place, ← Equiv.eq_symm_apply]
    exact initial_occupancy (Fintype.card_pos (α := G)) leaves other _
  have hl (g : G) := placed_endpoints_le (degree := 3) place left g (ho g)
    (fun v => by have := degree v; omega)
  have hr (g : G) := placed_endpoints_le (degree := 3) place right g (ho g)
    (fun v => by have := degree v; omega)
  exact exists_low_congestion_routes path (place ∘ left) (place ∘ right) (3 * m) h hl hr hpath

end Packing

end BorderVNP
end Computability
end OAI

end
