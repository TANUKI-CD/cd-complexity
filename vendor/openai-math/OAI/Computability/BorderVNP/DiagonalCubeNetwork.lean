-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.GeneratorNormalization
import OAI.Computability.VPVNP.MotifBase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Floor.Ring
import OAI.Computability.BorderVNP.DiagonalPostInputMap
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import OAI.Computability.BorderVNP.CubeCableChoice
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.CrossingJunctionCost
import OAI.Computability.VPVNP.LinearNormalizationTower

-- OAI/Computability/BorderVNP/CubeIdentity.lean
section

/-!
# Antipodal equality wires as ordinary sums of edge networks

This is Lemma 8.1 of the border circuit manuscript. Each supply label names a
vertex and a coordinate. Thus both orientations of an edge are available. A
selected supply has nonzero width on only its named edge. The spectral comparison
produces an ordinary sum of local linear maps, over the original coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP VPVNP.MotifBase VPVNP.WireTensor

/-- A directed cube edge. The corresponding equality wire can be used in either orientation. -/
abbrev Edge (a : ℕ) := Vertex a × Fin a

/-- The head of a directed edge at its toggled coordinate. -/
def head {a : ℕ} (e : Edge a) := e.1 + step e.2

/-- The width profile that assigns all its bits to one edge. -/
def onEdge {a : ℕ} (s : ℕ) (e j : Edge a) : ℕ := if j = e then s else 0

private theorem colors_constant {a : ℕ} (c : Vertex a → Fin 2)
    (hedge : ∀ e : Edge a, c e.1 = c (head e)) (i j : Vertex a) : c i = c j := by
  have invariant (w : Vertex a) : ∀ x, c x = c (x+w) := by
    refine Pi.single_induction (fun w : Vertex a ↦ ∀ x, c x = c (x+w)) w ?_ ?_ ?_
    · simp
    · intro w z hw hz x
      exact (hw x).trans (by simpa only [add_assoc] using hz (x+w))
    · intro i v
      rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) v with rfl | rfl
      · simp
      · intro x; exact hedge (x,i)
  simpa only [add_sub_cancel] using invariant (j-i) i

private theorem strict_on_edge (k : Type*) [Field k] (n b s : ℕ)
    (hs : b * ((2 : ℝ)^n * Real.sqrt (n+1)) < s) :
    StrictAtSpectrum k (@start n) (@stop n) Prod.fst head (fun _ ↦ b) (onEdge s) := by
  classical
  intro F
  let d (e : Edge (n+1)) := F.wireDistance e.1 (head e)
  obtain ⟨e, _, he⟩ := Finset.exists_max_image (Finset.univ : Finset (Edge (n+1))) d
    Finset.univ_nonempty
  have hm : 0 < d e := by
    obtain ⟨j, hj⟩ := F.exists_pos_connected_wireDistance Prod.fst head colors_constant
    exact hj.trans_le (he j (Finset.mem_univ _))
  obtain ⟨X, _, hc, f, hdist⟩ := F.catZero_embedding
  have hb := antipodal_distance_le n hc f hm.le (fun x i ↦ by
    rw [hdist]; exact he (x,i) (Finset.mem_univ _))
  simp_rw [hdist] at hb
  refine ⟨e, ?_⟩
  rw [← Finset.mul_sum]
  calc
    _ ≤ (b : ℝ) * (2^n * Real.sqrt (n+1) * d e) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ < (s : ℝ) * d e := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hs hm
    _ = _ := by simp [onEdge, d]

/-- Arbitrarily large block widths admit the cube identity. The term index consists of
one of `K` copies and `h` edges, whose local maps appear in an ordinary sum.
Selector and edge width are bounded separately as in Lemma 8.1. -/
theorem antipodal_wire_identity (k : Type*) [Field k] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h * b ∧ 0 < h * b ∧ 1 ≤ K ∧
      BaseIdentity k (@start n) (@stop n) Prod.fst head (fun _ ↦ b) (onEdge s) K h ∧
      (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η * (h*b : ℕ) ∧
      ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
        2 * 2^n * Real.sqrt (n+1) * (h*b : ℕ) := by
  classical
  let A := (2 : ℝ)^n * Real.sqrt (n+1)
  have hA : 1 ≤ A := by
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) _
    exact (Real.one_le_sqrt).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let s₀ := ⌊A⌋₊ + 1
  have hs₀ : A < (s₀ : ℝ) := by
    simpa only [s₀, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one A
  have hupper : (s₀ : ℝ) ≤ 2 * A := by
    simp only [s₀, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (zero_le_one.trans hA), hA]
  let width (t : ℕ) := t * (B+1)
  have identities (t : ℕ) : ∃ K : ℕ, 1 ≤ K ∧
      (0 < t → ∀ h, BaseIdentity k (@start n) (@stop n) Prod.fst head
        (fun _ ↦ width t) (onEdge (width t * s₀)) K h) := by
    by_cases ht : 0 < t
    · have hw : 0 < width t := Nat.mul_pos ht (by omega)
      have hs : (width t : ℝ) * A < (width t * s₀ : ℕ) := by
        exact_mod_cast (mul_lt_mul_of_pos_left hs₀ (Nat.cast_pos.mpr hw))
      obtain ⟨K, hK, hid⟩ := uniform_base_identity (@start n) (@stop n) Prod.fst head
        (fun _ : Unit ↦ fun _ ↦ width t) (onEdge (width t * s₀))
        (fun _ ↦ strict_on_edge k n _ _ hs)
      exact ⟨K, hK, fun _ ↦ hid ()⟩
    · exact ⟨1, le_rfl, fun h ↦ (ht h).elim⟩
  choose K hK hid using identities
  obtain ⟨t, h, ht, hh, hsel⟩ := MotifWidths.exists_selector_block (B+1)
    (Fintype.card (Edge (n+1))) (by omega) K hη
  have hw : 0 < width t := Nat.mul_pos ht (by omega)
  have hbw : B ≤ width t :=
    (Nat.le_succ B).trans (Nat.le_mul_of_pos_left _ ht)
  refine ⟨width t, h, K t, width t * s₀, hbw.trans (Nat.le_mul_of_pos_left _ hh),
    Nat.mul_pos hh hw, hK t, hid t ht h, ?_, ?_⟩
  · change (MotifWidths.selectorBits _ _ _ : ℝ) ≤ η * (h * (t * (B+1)) : ℕ)
    push_cast
    simpa only [Nat.cast_add, Nat.cast_one] using ((div_lt_iff₀ (by positivity)).mp hsel).le
  · intro σ
    have total : (∑ e, payload (onEdge (width t * s₀)) σ e) = h * (width t * s₀) := by
      unfold payload
      rw [Finset.sum_comm]
      simp [onEdge]
    rw [← Nat.cast_sum, total]
    push_cast
    change (h : ℝ) * ((width t : ℝ) * s₀) ≤ _
    calc
      _ ≤ (h : ℝ) * ((width t : ℝ) * (2 * A)) := by gcongr
      _ = _ := by dsimp [A]; ring

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePackets.lean
section

/-!
# Cube packets and coordinate selection

Section 8.2 assigns every ordered label pair differing in all coordinates to its
unique binary cube. Its first coordinate fixes the orientation, leaving one bit per
remaining coordinate to index the antipodal pairs in the packet. Pairs agreeing in
some coordinate are charged separately. Averaging the new edge widths over the cuts
gives the bound (8.1).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The two distinct symbols in one coordinate of a binary subcube, in increasing order. -/
abbrev Symbols (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

/-- A label in a product of equal alphabets. -/
abbrev Label (a d : ℕ) := Fin a → Fin d

/-- The ordered label pairs that belong to a binary cube packet. -/
abbrev FullPair (a d : ℕ) := {p : Label a d × Label a d // ∀ i, p.1 i ≠ p.2 i}

private def ordered {d : ℕ} (u v : Fin d) (h : u ≠ v) : Symbols d :=
  if hlt : u < v then ⟨(u,v), hlt⟩ else ⟨(v,u), lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

/-- Full pairs correspond to one unique binary subcube and one corner of it. -/
def fullPairEquiv (a d : ℕ) : FullPair a d ≃ (Fin a → Symbols d) × (Fin a → Bool) where
  toFun p := (fun i ↦ ordered (p.val.1 i) (p.val.2 i) (p.property i),
    fun i ↦ decide (p.val.2 i < p.val.1 i))
  invFun q :=
    ⟨(fun i ↦ if q.2 i then (q.1 i).val.2 else (q.1 i).val.1,
      fun i ↦ if q.2 i then (q.1 i).val.1 else (q.1 i).val.2),
      fun i ↦ by
        cases hi : q.2 i
        · simpa [hi] using (q.1 i).property.ne
        · simpa [hi] using (q.1 i).property.ne'⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> rcases lt_or_gt_of_ne (p.property i) with h | h <;>
      simp [ordered, h, h.not_gt]
  right_inv q := by
    rcases q with ⟨box,corner⟩
    apply Prod.ext <;> funext i <;> cases hi : corner i <;>
      simp [ordered, hi, (box i).property, (box i).property.not_gt]

/-- Every block of full-pair wires is enumerated by packet (cube, orientation, block),
antipodal pair within that packet, and bit position. -/
def packetEquiv (n d blocks b : ℕ) :
    FullPair (n+1) d × (Fin blocks × Fin b) ≃
      (((Fin (n+1) → Symbols d) × Bool) × Fin blocks) × ((Fin n → Bool) × Fin b) :=
  calc
    _ ≃ ((Fin (n+1) → Symbols d) × (Fin (n+1) → Bool)) × (Fin blocks × Fin b) :=
      (fullPairEquiv _ _).prodCongr (Equiv.refl _)
    _ ≃ ((Fin (n+1) → Symbols d) × (Bool × (Fin n → Bool))) × (Fin blocks × Fin b) :=
      ((Equiv.refl _).prodCongr (Fin.consEquiv (fun _ ↦ Bool)).symm).prodCongr (Equiv.refl _)
    _ ≃ _ := Equiv.prodAssoc .. |>.trans (by
      exact
        { toFun := fun ⟨box,⟨o,c⟩,k,j⟩ ↦ (((box,o),k),c,j)
          invFun := fun ⟨⟨⟨box,o⟩,k⟩,c,j⟩ ↦ (box,⟨o,c⟩,k,j)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })

/-- The labels sharing a coordinate with a specified source are precisely the
possible singleton destinations. -/
def singletons {a d : ℕ} (u : Label a d) : Finset (Label a d) :=
  Finset.univ.filter fun v ↦ ∃ i, v i = u i

/-- The union bound counts at most `a*d^(a-1)` singleton destinations per label. -/
theorem singleton_count {n d : ℕ} (u : Label (n+1) d) :
    (singletons u).card ≤ (n+1) * d^n := by
  let agree (i : Fin (n+1)) := Finset.univ.filter (fun v : Label (n+1) d ↦ v i = u i)
  have h (i : Fin (n+1)) : (agree i).card = d^n := by
    simpa only [agree, Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] using Fintype.card_filter_piFinset_const_eq_of_mem
        (Finset.univ : Finset (Fin d)) i (Finset.mem_univ (u i))
  have hu : singletons u = Finset.univ.biUnion agree := by ext v; simp [singletons, agree]
  rw [hu]
  exact Finset.card_biUnion_le.trans (by simp [h])

/-- Padded singleton wires occupy at most the fraction `(n+1)/d` of all padded wires. -/
theorem singleton_fraction (n d S : ℕ) (hd : 0 < d) :
    (∑ u : Label (n+1) d, ((S * (singletons u).card : ℕ) : ℝ)) ≤
      (S * (d^(n+1))^2 : ℕ) * ((n+1 : ℕ) / (d : ℝ)) := by
  have hc : Fintype.card (Label (n+1) d) = d^(n+1) := by simp [Label]
  calc
    _ ≤ ∑ _u : Label (n+1) d, ((S * ((n+1) * d^n) : ℕ) : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ by exact_mod_cast Nat.mul_le_mul_left S (singleton_count u)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
      push_cast
      rw [pow_succ (d : ℝ) n]
      field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast hd.ne']

/-- If each packet edge is charged to its unique coordinate and the singleton and
selector budgets are bounded as in Section 8.2, a minimizing coordinate satisfies (8.1). -/
theorem minimizing_coordinate {n : ℕ} (edge single : Fin (n+1) → ℝ) {P d η sel : ℝ}
    (hwidth : ∑ i, edge i ≤ 2 * Real.sqrt (n+1) * P)
    (hsingle : ∀ i, single i ≤ P * ((n+1)/d))
    (hsel : sel ≤ P * η) :
    ∃ i, (∀ j, edge i + single i ≤ edge j + single j) ∧
      edge i + single i + sel ≤ P * (2 / Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin (n+1) ↦ edge i + single i) Finset.univ_nonempty
  refine ⟨i, fun j ↦ hi j (Finset.mem_univ _), ?_⟩
  have lower := Finset.sum_le_sum (s := Finset.univ) hi
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hsingle j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib] at lower upper
  have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hroot : 0 < Real.sqrt ((n : ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have hfirst : edge i + single i ≤ P*(2 / Real.sqrt (n+1) + (n+1)/d) := by
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < n+1 by positivity)).mp
    calc
      _ ≤ _ := lower
      _ ≤ 2 * Real.sqrt (n+1) * P + (n+1)*(P*((n+1)/d)) := add_le_add hwidth upper
      _ = _ := by
        have hr : 2 * Real.sqrt (n+1) = (n+1) * (2 / Real.sqrt (n+1)) := by
          field_simp
          linarith only [hs]
        rw [hr]; ring
  linarith only [hfirst, hsel]

/-- Every antipodal pair meets both selected symbol groups of its binary packet. -/
theorem packet_meets_group {a d : ℕ} (p : FullPair a d) (i : Fin a) (s : Fin d) :
    let box := ((fullPairEquiv a d) p).1 i
    (s = box.val.1 ∨ s = box.val.2) ↔ s = p.val.1 i ∨ s = p.val.2 i := by
  dsimp [fullPairEquiv]
  rcases lt_or_gt_of_ne (p.property i) with h | h
  · simp [ordered,h]
  · simp [ordered,h.not_gt,or_comm]

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupLoad.lean
section

/-!
# Padding and group incidence in the cube schedule

Every ordered pair of labels receives the same width, an integer multiple of the
packet block width. A group selected by one coordinate contains exactly a (1/d)
fraction of the labels. Every raw wire in a packet meeting the group has one end
in that group, giving the factor two in the raw-load estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Finset

/-- Padded width per ordered pair in Section 8.2. -/
noncomputable def pairWidth (W : ℝ) (b Z : ℕ) : ℕ :=
  b * ⌈4*W/(b*Z^2 : ℕ)⌉₊

/-- Padding uses less than one extra block per label pair. -/
theorem pairWidth_bounds {W : ℝ} (hW : 0 ≤ W) {b Z : ℕ} (hb : 0 < b) (hZ : 0 < Z) :
    4*W ≤ (pairWidth W b Z : ℝ)*Z^2 ∧
      (pairWidth W b Z : ℝ)*Z^2 < 4*W + b*Z^2 := by
  let D := (b * Z^2 : ℕ)
  have hD : (0 : ℝ) < D := by dsimp [D]; positivity
  have lo := (div_le_iff₀ hD).mp (Nat.le_ceil (4*W/D))
  have hi := Nat.ceil_lt_add_one (show 0 ≤ 4*W/D by positivity)
  have hi' := (mul_lt_mul_iff_left₀ hD).mpr hi
  rw [add_mul,div_mul_cancel₀ _ hD.ne',one_mul] at hi'
  simp only [pairWidth,Nat.cast_mul]
  dsimp [D] at lo hi'
  push_cast at lo hi' ⊢
  constructor <;> linarith only [lo,hi']

/-- A group with symbol `s` at coordinate `i` counts exactly the padded wires
having at least one endpoint in that group. -/
def groupRaw {n d : ℕ} (S : ℕ) (i : Fin (n+1)) (s : Fin d) :=
  ∑ u : Label (n+1) d, ∑ v : Label (n+1) d, if u i = s ∨ v i = s then S else 0

/-- Fixing one coordinate leaves exactly one free choice at each of the other coordinates. -/
theorem card_fixed_symbol {n d : ℕ} (i : Fin (n+1)) (s : Fin d) :
    (Finset.univ.filter fun u : Label (n+1) d ↦ u i = s).card = d^n := by
  simpa only [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] using Fintype.card_filter_piFinset_const_eq_of_mem
        (Finset.univ : Finset (Fin d)) i (Finset.mem_univ s)

/-- Raw load is at most `2P/d` with `P = S*(d^(n+1))²`. -/
theorem groupRaw_le {n d : ℕ} (S : ℕ) (i : Fin (n+1)) (s : Fin d) :
    groupRaw S i s * d ≤ 2*(S*(d^(n+1))^2) := by
  let wt (u : Label (n+1) d) := if u i = s then S else 0
  have hs : (∑ u, wt u) = d^n*S := by
    unfold wt
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,card_fixed_symbol,Nat.cast_id]
  have hc : Fintype.card (Label (n+1) d) = d^(n+1) := by simp [Label]
  have h (u v : Label (n+1) d) :
      (if u i = s ∨ v i = s then S else 0) ≤ wt u + wt v := by
    unfold wt; split_ifs <;> omega
  have sum := Finset.sum_le_sum (s := univ) (fun u _ ↦ Finset.sum_le_sum (s := univ) (fun v _ ↦ h u v))
  change groupRaw S i s ≤ _ at sum
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,
    ← Finset.mul_sum,hs,Nat.cast_id] at sum
  calc
    _ ≤ _ := Nat.mul_le_mul_right d sum
    _ = _ := by ring

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeBudget.lean
section

/-!
# Communication budget for the selected cube coordinate

Every padding slot in a full label pair appears in exactly one packet. Summing
Lemma 8.1 over the resulting packets and adding the singleton pairs gives (8.1)
for every choice of the local selectors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- A packet's subcube, orientation, and consecutive block number. -/
abbrev Packet (n d blocks : ℕ) :=
  (((Fin (n+1) → Symbols d) × Bool) × Fin blocks)

/-- The number of padded slots over all ordered pairs of product labels. -/
def padded (n d blocks b : ℕ) := (blocks*b) * (d^(n+1))^2

/-- The packet incidences occupy at most all padded slots. -/
theorem packet_count (n d blocks b : ℕ) :
    Fintype.card (Packet n d blocks) * (2^n*b) ≤ padded n d blocks b := by
  classical
  have hi := Fintype.card_congr (packetEquiv n d blocks b)
  have cardTail : Fintype.card ((Fin n → Bool) × Fin b) = 2^n*b := by simp
  change _ = Fintype.card ((Packet n d blocks) × ((Fin n → Bool) × Fin b)) at hi
  rw [Fintype.card_prod (Packet n d blocks) _] at hi
  rw [cardTail] at hi
  rw [← hi]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have h := Fintype.card_subtype_le (fun p : Label (n+1) d × Label (n+1) d ↦
    ∀ i, p.1 i ≠ p.2 i)
  change Fintype.card (FullPair (n+1) d) ≤ _ at h
  simpa only [padded, Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sq, mul_comm]
    using Nat.mul_le_mul_right (blocks*b) h

/-- Total selected cube-edge width across one coordinate cut. -/
noncomputable def edgeLoad {n d blocks : ℕ} (w : Packet n d blocks → Edge (n+1) → ℝ)
    (i : Fin (n+1)) := ∑ p, ∑ x : Vertex (n+1), w p (x,i)

/-- The contribution of the singleton wires to a coordinate's crossing width. -/
def singletonLoad (n d blocks b : ℕ) (i : Fin (n+1)) : ℕ :=
  ∑ u : Label (n+1) d, (blocks*b) * ((singletons u).filter fun v ↦ u i ≠ v i).card

/-- The global cut and selector budget (8.1), for the actual enumerated packets and
singleton pairs. The two per-packet hypotheses are exactly the bounds of Lemma 8.1. -/
theorem coordinate_budget (n d blocks b : ℕ) (hd : 0 < d) {η : ℝ} (hη : 0 ≤ η)
    (w : Packet n d blocks → Edge (n+1) → ℝ) (sel : Packet n d blocks → ℝ)
    (hw : ∀ p, ∑ e, w p e ≤ 2*2^n*Real.sqrt (n+1)*b)
    (hs : ∀ p, sel p ≤ η*b) :
    ∃ i, (∀ j, edgeLoad w i + singletonLoad n d blocks b i ≤
        edgeLoad w j + singletonLoad n d blocks b j) ∧
      edgeLoad w i + singletonLoad n d blocks b i + ∑ p, sel p ≤
        padded n d blocks b * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  have packetBits : (Fintype.card (Packet n d blocks) : ℝ) * (2^n*b) ≤ padded n d blocks b :=
    by exact_mod_cast packet_count n d blocks b
  have edgeSum : (∑ i, edgeLoad w i) ≤ 2 * Real.sqrt (n+1) * padded n d blocks b := by
    unfold edgeLoad
    rw [Finset.sum_comm]
    simp_rw [← Fintype.sum_prod_type_right]
    apply (Finset.sum_le_sum fun p _ ↦ hw p).trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ = 2 * Real.sqrt (n+1) * ((Fintype.card (Packet n d blocks) : ℝ) * (2^n*b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left packetBits (by positivity)
  have single (i : Fin (n+1)) : (singletonLoad n d blocks b i : ℝ) ≤
      padded n d blocks b * ((n+1)/(d : ℝ)) := by
    unfold singletonLoad
    rw [Nat.cast_sum]
    apply (Finset.sum_le_sum (fun u _ ↦ ?_)).trans
      (by simpa only [Nat.cast_add, Nat.cast_one, padded] using singleton_fraction n d (blocks*b) hd)
    exact_mod_cast Nat.mul_le_mul_left (blocks*b) (Finset.card_filter_le _ _)
  have selectors : (∑ p, sel p) ≤ padded n d blocks b * η := by
    apply (Finset.sum_le_sum (fun p _ ↦ hs p)).trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hone : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    have hb : (b:ℝ) ≤ 2^n*b := le_mul_of_one_le_left (Nat.cast_nonneg b) hone
    calc
      _ = (Fintype.card (Packet n d blocks) : ℝ) * b * η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans packetBits) hη
  exact minimizing_coordinate (edgeLoad w) (fun i ↦ singletonLoad n d blocks b i)
    edgeSum single selectors

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalEnds.lean
section

/-! # Physical packet-end slots on the padded ordered label pairs

Each scalar wire bit has a slot in an ordered pair of labels and an offset
in that pair. A pair differing in every coordinate is assigned to its
subcube, orientation, and block. The remaining pairs keep singleton wires.
At a cube end the first Boolean tag refers to its source and the second
to its destination; singleton ends refer to the same independent bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open scoped Classical

/-- An ordinal among the padded wires of a public ordered label pair. -/
abbrev Slot (n d blocks width : ℕ) :=
  (Label (n+1) d × Label (n+1) d) × Fin (blocks * width)

/-- Wires whose ordered labels share a symbol stay as singletons. -/
abbrev SingleSlot (n d blocks width : ℕ) :=
  {p : Label (n+1) d × Label (n+1) d // ¬∀ i, p.1 i ≠ p.2 i} × Fin (blocks * width)

private def cornerEquiv (n : ℕ) : (Fin n → Bool) ≃ Vertex n :=
  Equiv.piCongrRight fun _ => finTwoEquiv.symm

/-- Split a bit slot into its unique full packet incidence or singleton bit,
retaining the public pair order and contiguous within-pair block numbers. -/
def splitSlot (n d blocks width : ℕ) :
    Slot n d blocks width ≃
      (Packet n d blocks × (Vertex n × Fin width)) ⊕ SingleSlot n d blocks width := by
  let differ (p : Label (n+1) d × Label (n+1) d) := ∀ i, p.1 i ≠ p.2 i
  let pieces := ((Equiv.sumCompl differ).symm.prodCongr (Equiv.refl (Fin (blocks * width)))).trans
    (Equiv.sumProdDistrib _ _ _)
  let packet := ((Equiv.refl (FullPair (n+1) d)).prodCongr finProdFinEquiv.symm).trans
    ((packetEquiv n d blocks width).trans ((Equiv.refl _).prodCongr
      ((cornerEquiv n).prodCongr (Equiv.refl _))))
  exact pieces.trans (Equiv.sumCongr packet (Equiv.refl _))

/-- Read one original end from the local bits of a cube or its retained singleton. -/
def readEnd {n d blocks width : ℕ} (single : SingleSlot n d blocks width → Bool)
    (ends : Packet n d blocks → Vertex n × Bool → Fin width → Bool)
    (dst : Bool) (slot : Slot n d blocks width) : Bool :=
  match splitSlot n d blocks width slot with
  | .inl (p, i, j) => ends p (i, dst) j
  | .inr s => single s

/-- Before expanding any packets, their two end words agree. This is a
bijection between all shared bit assignments on padded slots and the
singleton bits together with one word per antipodal pair in every packet. -/
def commonEquiv (n d blocks width : ℕ) :
    (Slot n d blocks width → Bool) ≃
      (SingleSlot n d blocks width → Bool) ×
        (Packet n d blocks → Vertex n → Fin width → Bool) :=
  ((splitSlot n d blocks width).arrowCongr (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.prodComm _ _).trans
      ((Equiv.refl _).prodCongr ((Equiv.curry _ _ _).trans
        (Equiv.piCongrRight fun _ => Equiv.curry _ _ _)))))

/-- With shared antipodal bits, reading either end is inverse to the slot
reindexing, including pairs with no live wires and empty block families. -/
theorem readEnd_common {n d blocks width : ℕ} (single : SingleSlot n d blocks width → Bool)
    (pairs : Packet n d blocks → Vertex n → Fin width → Bool) (dst : Bool)
    (slot : Slot n d blocks width) :
    readEnd single (fun p e => pairs p e.1) dst slot =
      (commonEquiv n d blocks width).symm (single, pairs) slot := by
  change _ = Sum.elim (fun s => pairs s.1 s.2.1 s.2.2) single (splitSlot n d blocks width slot)
  unfold readEnd
  cases splitSlot n d blocks width slot <;> rfl

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalVertices.lean
section

/-! # Placing each packet's vertices at its actual product-alphabet labels

Reversing a packet's public orientation flips the first cube coordinate.
The source and destination of every antipodal pair then agree with the
two labels attached to its original padded slot. A cube-edge bit changes
the chosen symbol exactly in its own coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {n d blocks width : ℕ}

/-- The symbol choices of an abstract packet vertex in its concrete cube. -/
def cornerBits (p : Packet n d blocks) (v : Vertex (n+1)) : Fin (n+1) → Bool :=
  fun j => if j = 0 then xor (finTwoEquiv (v j)) p.1.2 else finTwoEquiv (v j)

/-- The product-alphabet label of an actual packet vertex. -/
def vertexLabel (p : Packet n d blocks) (v : Vertex (n+1)) : Label (n+1) d :=
  fun j => if cornerBits p v j then (p.1.1 j).val.2 else (p.1.1 j).val.1

private theorem bit_flip (x : ZMod 2) : finTwoEquiv ((x + (1 : ZMod 2)) : ZMod 2) = !(finTwoEquiv x) := by
  decide +revert

private theorem corner_start (p : Packet n d blocks) (v : Vertex n) :
    cornerBits p (start v) = Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun j => finTwoEquiv (v j)) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · change xor false p.1.2 = p.1.2
    cases p.1.2 <;> rfl
  · simp [cornerBits, start]

private theorem corner_stop (p : Packet n d blocks) (v : Vertex n) :
    cornerBits p (stop v) = fun j => !(Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k)) j) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · change xor true p.1.2 = !p.1.2
    cases p.1.2 <;> rfl
  · simp [cornerBits, stop, start, bit_flip]

/-- Both labels of an original full-pair slot are the two actual antipodal
vertices used by its selected local tables. -/
theorem inverseSlot_labels (p : Packet n d blocks) (v : Vertex n) (j : Fin width) :
    ((splitSlot n d blocks width).symm (.inl (p, v, j))).1 =
      (vertexLabel p (start v), vertexLabel p (stop v)) := by
  apply Prod.ext <;> funext i
  · unfold vertexLabel
    rw [corner_start]
    rfl
  · unfold vertexLabel
    rw [corner_stop]
    change (if Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k)) i then _ else _) =
      (if !(Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k)) i) then _ else _)
    cases Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k)) i <;> rfl

/-- An actual internal cube edge changes its label only in its own coordinate.
That bit therefore crosses exactly one of the candidate grouping cuts. -/
theorem vertexLabel_head_eq_iff (p : Packet n d blocks) (e : Edge (n+1)) (j : Fin (n+1)) :
    vertexLabel p (head e) j = vertexLabel p e.1 j ↔ j ≠ e.2 := by
  have distinct := (p.1.1 j).property.ne
  by_cases h : j = e.2
  · subst j
    have hflip : cornerBits p (head e) e.2 = !(cornerBits p e.1 e.2) := by
      have he : head e e.2 = e.1 e.2 + (1 : ZMod 2) := by simp [head, step]
      simp only [cornerBits, he, bit_flip]
      split <;> first | rfl | (cases finTwoEquiv (e.1 e.2) <;> cases p.1.2 <;> rfl)
    simp only [vertexLabel, hflip, ne_self_iff_false, iff_false]
    cases cornerBits p e.1 e.2 <;> simp [distinct, Ne.symm distinct]
  · have he : head e j = e.1 j := by simp [head, step, Pi.single_eq_of_ne h]
    have bits : cornerBits p (head e) j = cornerBits p e.1 j := by
      simp only [cornerBits, he]
    simp [vertexLabel, bits, h]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalHost.lean
section

/-! # Reading original local tensors after separating the packet ends

Private cables are still guessed once in their cells. For a cable crossing
cells, the source and destination now read their own packet-end bits.
Every unused slot is pinned at both ends. When all antipodal word pairs
agree this reads exactly the original tagged contraction, on its original
external bits and every private assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {n d blocks width D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- Every individual bit of the original cross-cell cables. -/
abbrev LiveBit := (e : N.CrossingEdge cell) × Fin (N.width e.val)

/-- Read a cable word at one specified site. The two ends of a private
wire refer to the same private assignment. -/
noncomputable def siteWord (v : N.Site) (i : {e : N.Edge // N.src e = v ∨ N.dst e = v})
    (privateBits : ∀ c, N.InsideAssignment cell c)
    (publicBit : Bool → LiveBit N cell → Bool) (j : Fin (N.width i.val)) : Bool :=
  if hc : cell (N.src i.val) = cell (N.dst i.val) then
    privateBits _ ⟨i.val, rfl, hc.symm⟩ j
  else
    publicBit (decide (N.src i.val ≠ v)) ⟨⟨i.val, hc⟩, j⟩

omit [Fintype Cell] in
/-- At common public end bits, each site reads precisely the corresponding
wire in the inverse of the public/private assignment bijection. -/
theorem siteWord_common (v : N.Site) (i : {e : N.Edge // N.src e = v ∨ N.dst e = v})
    (privateBits : ∀ c, N.InsideAssignment cell c) (common : LiveBit N cell → Bool) :
    siteWord N cell v i privateBits (fun _ => common) =
      (N.cellAssignmentEquiv cell).symm ((fun e j => common ⟨e,j⟩), privateBits) i.val := by
  funext j
  by_cases h : cell (N.src i.val) = cell (N.dst i.val)
  · simp [siteWord, Network.cellAssignmentEquiv, h]
  · simp [siteWord, Network.cellAssignmentEquiv, h]

variable {Param Gadget : Type*}

/-- The local entries read in one cell, with independently supplied exterior
ends. This retains every occurrence of a tagged unary or gadget position. -/
noncomputable def cellTag (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c) (pub : Bool → LiveBit N cell → Bool)
    (c : Cell) : Entry Param Gadget :=
  ∏ v : {v : N.Site // cell v = c}, tags v.val (fun i => siteWord N cell v.val i privateBits pub)
    (fun p => x p.val)

/-- The product of local tags becomes the unexpanded tagged path when
public wires have one common bit at their two ends. -/
theorem prod_cellTag_common (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c) (common : LiveBit N cell → Bool) :
    (∏ c, cellTag N cell tags x privateBits (fun _ => common) c) =
      assignmentEntry N tags
        ((N.cellAssignmentEquiv cell).symm ((fun e j => common ⟨e,j⟩), privateBits)) x := by
  change (∏ c, ∏ v : {v : N.Site // cell v = c}, _) = _
  simp_rw [siteWord_common]
  exact Fintype.prod_fiberwise cell (N.read tags ((N.cellAssignmentEquiv cell).symm
    ((fun e j => common ⟨e,j⟩), privateBits)) x)

/-- Tag the original sites and enforce the two physical zero pins on every
padded position missing from the crossing-edge directory. -/
noncomputable def host (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c)
    (single : SingleSlot n d blocks width → Bool)
    (ends : Packet n d blocks → Vertex n × Bool → Fin width → Bool) : Entry Param Gadget :=
  if ∀ i ∉ Set.range slot, readEnd single ends false i = false ∧ readEnd single ends true i = false then
    ∏ c, cellTag N cell tags x privateBits (fun dir i => readEnd single ends dir (slot i)) c
  else 0

/-- Replacing separated cube ends by common words recovers the pinned
host value exactly, even when a selected scalar table entry evaluates to zero. -/
theorem host_common (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c)
    (single : SingleSlot n d blocks width → Bool) (pairs : Packet n d blocks → Vertex n → Fin width → Bool) :
    let a := (commonEquiv n d blocks width).symm (single, pairs)
    host N cell slot tags x privateBits single (fun p e => pairs p e.1) =
      if ∀ i ∉ Set.range slot, a i = false then
        assignmentEntry N tags
          ((N.cellAssignmentEquiv cell).symm ((fun e j => a (slot ⟨e,j⟩)), privateBits)) x
      else 0 := by
  dsimp only
  simp only [host, readEnd_common, and_self, prod_cellTag_common]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalCommon.lean
section

/-! # Removing zero padding from the original cell contraction

The sum with shared antipodal words is the same as the original fine
network's contraction. The correspondence uses the public bit-slot
injection and the private/public partition of the actual network edges.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 512
set_option maxRecDepth 3000

variable {n d blocks width D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {Param Gadget E : Type*} [CommSemiring E]

private theorem split_sum {A U V R : Type*} [Fintype A] [Fintype U] [Fintype V] [AddCommMonoid R]
    (e : A ≃ U × V) (f : U → V → R) (g : A → R) (he : ∀ x y, f x y = g (e.symm (x,y))) :
    ∑ x, ∑ y, f x y = ∑ a, g a :=
  (Fintype.sum_prod_type (fun v : U × V => f v.1 v.2)).symm.trans
    (Fintype.sum_equiv e.symm _ g fun v => he v.1 v.2)

private theorem same_sum {A R : Type*} [AddCommMonoid R] (i j : Fintype A) (f : A → R) :
    ∑ x ∈ @Finset.univ A i, f x = ∑ x ∈ @Finset.univ A j, f x :=
  congrArg (fun t : Fintype A => ∑ x ∈ @Finset.univ A t, f x) (Subsingleton.elim i j)

private theorem pinned_explicit {A B R : Type*} [Fintype A] [Fintype B] [AddCommMonoid R]
    (bi : Fintype (B → Bool)) (ai : Fintype (A → Bool)) (e : A ↪ B) (w : (A → Bool) → R) :
    (∑ x ∈ @Finset.univ (B → Bool) bi, if ∀ j ∉ Set.range e, x j = false then w (x ∘ e) else 0) =
      ∑ y ∈ @Finset.univ (A → Bool) ai, w y := by
  exact (same_sum bi _ _).trans ((sum_pinned e w).trans (same_sum _ ai w))

private theorem split_pinned {A B U V R : Type*} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    [AddCommMonoid R] (ai : Fintype (A → Bool)) (e : (B → Bool) ≃ U × V) (slot : A ↪ B)
    (f : U → V → R) (w : (A → Bool) → R)
    (hp : ∀ u v, (∀ j ∉ Set.range slot, e.symm (u,v) j = false) → f u v = w (e.symm (u,v) ∘ slot))
    (hn : ∀ u v, (¬∀ j ∉ Set.range slot, e.symm (u,v) j = false) → f u v = 0) :
    (∑ u, ∑ v, f u v) = ∑ y ∈ @Finset.univ (A → Bool) ai, w y := by
  let g (x : B → Bool) := if ∀ i ∉ Set.range slot, x i = false then w (x ∘ slot) else 0
  have hg (u v) : f u v = g (e.symm (u,v)) := by
    unfold g
    split
    · exact hp _ _ ‹_›
    · exact hn _ _ ‹_›
  exact (split_sum e f g hg).trans (pinned_explicit inferInstance ai slot w)

/-- Fix the private assignments. The two equal end words of each antipodal
pair and the retained singleton wires are exactly the original exterior bits
after deleting the zero-filled tails. -/
theorem sum_host_common (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (values : Gadget → E) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c) :
    (∑ single, ∑ pairs : Packet n d blocks → Vertex n → Fin width → Bool,
      interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))) =
    ∑ y : LiveBit N cell → Bool, interpret values (assignmentEntry N tags
      ((N.cellAssignmentEquiv cell).symm ((fun e j => y ⟨e,j⟩), privateBits)) x) := by
  let w (y : LiveBit N cell → Bool) := interpret values (assignmentEntry N tags
    ((N.cellAssignmentEquiv cell).symm ((fun e j => y ⟨e,j⟩), privateBits)) x)
  let f (single : SingleSlot n d blocks width → Bool) (pairs : Packet n d blocks → Vertex n → Fin width → Bool) :=
    interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))
  apply split_pinned inferInstance (commonEquiv n d blocks width) slot f w
  · intro single pairs hp
    unfold f
    rw [host_common, ite_eq_left hp]
    rfl
  · intro single pairs hn
    unfold f
    rw [host_common, ite_eq_right hn, map_zero]

/-- Sum all shared crossing bits and all private cell assignments, counting
each full assignment once and reading the original exterior port values. -/
theorem sum_common_eq_value (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (values : Gadget → E) (x : Ports bits) :
    (∑ privateBits, ∑ single, ∑ pairs : Packet n d blocks → Vertex n → Fin width → Bool,
      interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))) =
    N.value (fun v r p => interpret values (tags v r p)) x := by
  simp_rw [sum_host_common N cell slot tags values x]
  rw [value_eq_tag_sum, Finset.sum_comm]
  let outer : (LiveBit N cell → Bool) ≃ N.CrossingAssignment cell :=
    Equiv.piCurry (fun e : N.CrossingEdge cell => fun _ : Fin (N.width e.val) => Bool)
  let e := (outer.prodCongr (Equiv.refl (∀ c, N.InsideAssignment cell c))).trans
    (N.cellAssignmentEquiv cell).symm
  let f (v : (LiveBit N cell → Bool) × (∀ c, N.InsideAssignment cell c)) :=
    interpret values (assignmentEntry N tags (e v) x)
  exact (Fintype.sum_prod_type f).symm.trans (Fintype.sum_equiv e _ _ fun _ => rfl)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalPaddingBalance.lean
section

/-! # Translating balanced bit loads to the public interval capacities

The finite bit indicators in Lemma 8.2 count the exact live integer width
in the corresponding interval, including the bin with equal labels.
Rounding to the paper's next multiple of the fixed cube block width gives
a common capacity for every bin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {E C L : Type*} {m : ℕ}

/-- Public ordered pair of labels of a numbered cable. -/
def cablePair (ord : E ≃ Fin m) (src dst : E → C) (label : C → L) (i : Fin m) : L × L :=
  (label (src (ord.symm i)), label (dst (ord.symm i)))

/-- The balancing scan counts precisely the occupied interval positions. -/
theorem load_eq_balancing [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    (ord : E ≃ Fin m) (src dst : E → C) (width : E → ℕ) (label : C → L)
    (distinct : ∀ e, src e ≠ dst e) (u v : L) :
    (load (cablePair ord src dst label) (width ∘ ord.symm) (u,v) : ℝ) =
      Balancing.load (Balancing.cable (fun b : Balancing.Bits width => src b.1)
        (fun b : Balancing.Bits width => dst b.1) u v) label := by
  let f (e : E) : ℝ := if label (src e) = u ∧ label (dst e) = v then 1 else 0
  have hh (b : Balancing.Bits width) :
      Balancing.hit (Balancing.cable (fun b : Balancing.Bits width => src b.1)
        (fun b : Balancing.Bits width => dst b.1) u v b) label = f b.1 := by
    simp [Balancing.hit, Balancing.cable, f, (distinct b.1).symm]
  rw [Balancing.load]
  simp only [hh]
  rw [Balancing.sum_bits width f]
  unfold load
  rw [Nat.cast_sum]
  apply Fintype.sum_equiv ord.symm
  intro i
  by_cases h : label (src (ord.symm i)) = u ∧ label (dst (ord.symm i)) = v <;>
    simp [binWidth, cablePair, f, h]

/-- Number of consecutive blocks in each ordered pair as in §8.2. -/
noncomputable def blocksFor (W : ℝ) (bc Z : ℕ) : ℕ := ⌈4*W/(bc*Z^2 : ℕ)⌉₊

/-- Rounding the public upper bound on the count provides the exact common
physical capacity needed by the interval embedding. -/
theorem load_le_blocks [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    (ord : E ≃ Fin m) (src dst : E → C) (width : E → ℕ) (label : C → L)
    (distinct : ∀ e, src e ≠ dst e) {W : ℝ} (hW : 0 ≤ W) {bc Z : ℕ}
    (hb : 0 < bc) (hZ : 0 < Z)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : Balancing.Bits width => src b.1) (fun b : Balancing.Bits width => dst b.1) u v)
      label ≤ 4*W/(Z : ℝ)^2) (p : L × L) :
    load (cablePair ord src dst label) (width ∘ ord.symm) p ≤ blocksFor W bc Z * bc := by
  rcases p with ⟨u,v⟩
  have hcap : 4*W/(Z:ℝ)^2 ≤ (pairWidth W bc Z : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (pairWidth_bounds hW hb hZ).1
  have h := (load_eq_balancing ord src dst width label distinct u v).le.trans ((balanced u v).trans hcap)
  rw [pairWidth, Nat.mul_comm bc] at h
  exact_mod_cast h

/-- The load bound survives decoding integer label codes into their product
alphabet. Distinctness is required of the cells, not of their assigned labels. -/
theorem balanced_decode [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    {A : Type*} [DecidableEq A] (decode : A ≃ L) (src dst : E → C) (width : E → ℕ)
    (code : C → A) (distinct : ∀ e, src e ≠ dst e) (bound : ℝ)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : Balancing.Bits width => src b.1) (fun b : Balancing.Bits width => dst b.1) u v)
      code ≤ bound) (u v : L) :
    Balancing.load (Balancing.cable (fun b : Balancing.Bits width => src b.1)
      (fun b : Balancing.Bits width => dst b.1) u v) (decode ∘ code) ≤ bound := by
  have ord := Fintype.equivFin E
  rw [← load_eq_balancing ord _ _ _ _ distinct]
  have h := balanced (decode.symm u) (decode.symm v)
  rw [← load_eq_balancing ord _ _ _ _ distinct] at h
  simpa only [load, binWidth, cablePair, Function.comp_apply, Prod.mk.injEq,
    ← Equiv.eq_symm_apply] using h

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalPadding.lean
section

/-! # Embedding a profile's actual crossing cables into the padded packet layout

For a fixed pack at the end of an epoch path the local grid absorbs all
within-cell edges. The remaining oriented cables are taken in their public
order. The balancing inequality supplies enough slots in every pair of product
labels, and their occupied intervals recover exactly the public bit assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing
open scoped Classical

variable {D m n d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- Source cell of a surviving, oriented crossing cable. -/
abbrev crossSrc (e : N.CrossingEdge cell) : Cell := cell (N.src e.val)

/-- Destination cell of a surviving, oriented crossing cable. -/
abbrev crossDst (e : N.CrossingEdge cell) : Cell := cell (N.dst e.val)

/-- Public bit width of the surviving cable. -/
abbrev crossWidth (e : N.CrossingEdge cell) : ℕ := N.width e.val

/-- Number the crossing cables without changing any within-cable bit ordinal. -/
def numberedBits (ord : N.CrossingEdge cell ≃ Fin m) :
    LiveBit N cell ≃ ((i : Fin m) × Fin (crossWidth N cell (ord.symm i))) :=
  Equiv.sigmaCongr ord fun e => finCongr (by rw [ord.symm_apply_apply])

/-- Embed each actual crossing bit in its interval. The interval's bin is the
ordered pair of the two cells' public product labels. -/
def packedSlotEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) (blocks bc : ℕ)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ blocks*bc) :
    LiveBit N cell ↪ Slot n d blocks bc :=
  (numberedBits N cell ord).toEmbedding.trans (slotEmbedding _ _ blocks bc cap)

/-- The endpoint labels and exact interval offset of every real bit on the
chosen profile path. Distinct bits remain distinct even if their labels agree. -/
theorem packedSlot_address (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) (blocks bc : ℕ) (cap)
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let u := cablePair ord (crossSrc N cell) (crossDst N cell) label
    let s := packedSlotEmbedding N cell ord label blocks bc cap ⟨e,j⟩
    s.1 = (label (crossSrc N cell e),label (crossDst N cell e)) ∧
      s.2.val = intervalStart u (crossWidth N cell ∘ ord.symm) (ord e) + j.val := by
  let u := cablePair ord (crossSrc N cell) (crossDst N cell) label
  let y := numberedBits N cell ord ⟨e,j⟩
  have he := slotEmbedding_address u (crossWidth N cell ∘ ord.symm) blocks bc cap y.1 y.2
  have hf : u y.1 = (label (crossSrc N cell e),label (crossDst N cell e)) := by
    change (label (crossSrc N cell (ord.symm (ord e))),label (crossDst N cell (ord.symm (ord e)))) = _
    rw [ord.symm_apply_apply]
  exact ⟨he.1.trans hf, he.2⟩

/-- The unused physical slots of each label pair are precisely the tail
beginning at its total live width. -/
theorem mem_range_packedSlot_iff (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) (blocks bc : ℕ) (cap)
    (u : Label (n+1) d × Label (n+1) d) (j : Fin (blocks*bc)) :
    (u,j) ∈ Set.range (packedSlotEmbedding N cell ord label blocks bc cap) ↔
      j.val < load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
        (crossWidth N cell ∘ ord.symm) u := by
  let E := numberedBits N cell ord
  let s := slotEmbedding _ _ blocks bc cap
  have h : Set.range (s ∘ E) = Set.range s := E.surjective.range_comp s
  change (u,j) ∈ Set.range (s ∘ E) ↔ _
  rw [h]
  exact mem_range_slotEmbedding_iff ..

variable [Fintype Cell] [DecidableEq Cell]

/-- The capacity follows from the actual bit-load inequalities at the chosen
cells, and uses the same block-rounded width as the paper. -/
noncomputable def balancedPackedEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) {W : ℝ} (hW : 0 ≤ W) {bc Z : ℕ} (hb : 0 < bc) (hZ : 0 < Z)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : LiveBit N cell => crossSrc N cell b.1) (fun b : LiveBit N cell => crossDst N cell b.1)
      u v) label ≤ 4*W/(Z : ℝ)^2) :
    LiveBit N cell ↪ Slot n d (blocksFor W bc Z) bc :=
  packedSlotEmbedding N cell ord label _ _ (load_le_blocks ord (crossSrc N cell) (crossDst N cell)
    (crossWidth N cell) label (fun e => e.property) hW hb hZ balanced)

omit [Fintype Cell] [DecidableEq Cell] in
/-- A physical packet assignment reconstructs a single bit on each crossing
wire. Conversely, each crossing assignment has exactly one padded completion
satisfying the pins. -/
theorem existsUnique_padded {blocks bc : ℕ} (e : LiveBit N cell ↪ Slot n d blocks bc)
    (w : N.CrossingAssignment cell) :
    ∃! a : Slot n d blocks bc → Bool, (∀ s ∉ Set.range e, a s = false) ∧ ∀ b, a (e b) = w b.1 b.2 := by
  let v (b : LiveBit N cell) := w b.1 b.2
  refine ⟨zeroExtend e v, ⟨fun s hs => zeroExtend_unused e v hs, fun b => zeroExtend_image e v b⟩, ?_⟩
  intro a ha
  have h : a ∘ e = v := funext ha.2
  simpa only [← h] using (zeroExtend_of_pinned e a ha.1).symm

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalPaddingPublic.lean
section

/-! # Public label selection for a packed network

The rational balancing scan runs on the actual oriented crossing edges and
incoming data descriptors. Its numeric labels are decoded into base-`d`
coordinates. The two bounds of Lemma 8.2 then hold for these product labels,
so the rounded block capacity embeds every actual crossing bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Finset

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Volume, incidence, and variance bounds on the live crossing and incoming
bits. The bound `M` is on bit incidence at a cell, while the algorithm itself
operates on cable and data descriptors. -/
structure PackedLabelBudget (W : ℝ) (M Z : ℕ) : Prop where
  /-- Total live crossing width is at most twice the volume budget. -/
  cableVolume : (Fintype.card (LiveBit N cell) : ℝ) ≤ 2*W
  /-- Total incoming bit volume is at most the volume budget. -/
  dataVolume : (Fintype.card (Balancing.Bits dataWidth) : ℝ) ≤ W
  /-- Live bits incident at either end of a given cell. -/
  cableIncidence : ∀ c : Cell, (univ.filter (fun b : LiveBit N cell =>
    c ∈ ({crossSrc N cell b.1, crossDst N cell b.1} : Finset Cell))).card ≤ M
  /-- Incoming bits delivered to a given cell. -/
  dataIncidence : ∀ c : Cell, (univ.filter (fun b : Balancing.Bits dataWidth => c = recv b.1)).card ≤ M
  /-- The sum of variance bounds is within the squared slack in Lemma 8.2. -/
  variance : (Z : ℝ)^2 * (4*W*M) + Z*(W*M) ≤ (W/(Z : ℝ)^2)^2

omit [Fintype Cell] in
open Filter in
/-- At the paper's alphabet and cell scales the variance inequality follows
uniformly from the volume lower bound and incidence cap. The threshold is
chosen before the packed network, its partition, and its incoming descriptors. -/
theorem eventually_packedLabelBudget {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (hgap : 24*α*a + 1/4 < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (W : ℝ) (M : ℕ), (k : ℝ)^(1-ξ)/2 ≤ W → (M : ℝ) ≤ (k : ℝ)^(1/4 : ℝ) →
      ∀ (N : Network D P bits) (cell : N.Site → Cell) (recv : A → Cell) (dataWidth : A → ℕ),
        (Fintype.card (LiveBit N cell) : ℝ) ≤ 2*W → (Fintype.card (Balancing.Bits dataWidth) : ℝ) ≤ W →
        (∀ c : Cell, (univ.filter (fun b : LiveBit N cell =>
          c ∈ ({crossSrc N cell b.1, crossDst N cell b.1} : Finset Cell))).card ≤ M) →
        (∀ c : Cell, (univ.filter (fun b : Balancing.Bits dataWidth => c = recv b.1)).card ≤ M) →
        PackedLabelBudget N cell recv dataWidth W M (labelCount α a k) := by
  filter_upwards [eventually_balancing_slack hα a hgap] with k hk
  intro W M hW hM N cell recv dataWidth hvol hdata hc ha
  exact ⟨hvol, hdata, hc, ha, hk W M hW (Nat.cast_nonneg _) hM⟩

/-- Decode a label code into its base-`d` digits. -/
def decodeProduct (n d : ℕ) (hd : 0 < d) : Fin (d^(n+1)-1+1) ≃ Label (n+1) d :=
  (finCongr (by have := pow_pos hd (n+1); omega)).trans finFunctionFinEquiv.symm

variable [DecidableEq A] [DecidableEq N.Edge]

/-- The integer cell codes output by the public rational label scan. -/
def packedCodes (cs : List Cell) (z : ℕ) : Cell → Fin (z+1) :=
  let bins := Balancing.labelBins (z := z) (crossSrc N cell) (crossDst N cell) recv
    (crossWidth N cell) dataWidth
  Balancing.publicLabels bins (fun j => Balancing.index (bins j)) cs ∅ (fun _ => 0)
    (Balancing.initialMoments bins ∅ (fun _ => 0))

/-- The product labels used to allocate packet intervals for this network. -/
def publicPackedLabel (cs : List Cell) (n d : ℕ) (hd : 0 < d) : Cell → Label (n+1) d :=
  decodeProduct n d hd ∘ packedCodes N cell recv dataWidth cs (d^(n+1)-1)

/-- On the real packed network the public product labels simultaneously balance
every ordered cable bin and every incoming data bin. -/
theorem publicPackedLoads (cs : List Cell) (hcs : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d)
    {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    let label := publicPackedLabel N cell recv dataWidth cs n d hd
    (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
      (fun b : LiveBit N cell => crossDst N cell b.1) u v) label ≤ 4*W/(d^(n+1) : ℕ)^2) ∧
    ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u)
      label ≤ 4*W/(d^(n+1) : ℕ) := by
  let Z := d^(n+1)
  let z := Z-1
  have hZ : 0 < Z := pow_pos hd _
  have hz : z+1 = Z := by dsimp only [z]; omega
  have hzR : (z : ℝ)+1 = Z := by exact_mod_cast hz
  have hnum := h.variance
  change (Z : ℝ)^2 * (4*W*M) + Z*(W*M) ≤ (W/(Z : ℝ)^2)^2 at hnum
  rw [← hzR] at hnum
  obtain ⟨hc,ha⟩ := Balancing.public_labels_balanced (z := z) (crossSrc N cell) (crossDst N cell)
    recv (crossWidth N cell) dataWidth cs hcs W M (fun e => e.property)
    h.cableVolume h.dataVolume h.cableIncidence h.dataIncidence hnum
  rw [hzR] at hc ha
  refine ⟨balanced_decode (decodeProduct n d hd) (crossSrc N cell) (crossDst N cell)
    (crossWidth N cell) (packedCodes N cell recv dataWidth cs z) (fun e => e.property) _ hc, ?_⟩
  intro u
  have hx := ha ((decodeProduct n d hd).symm u)
  simpa only [Balancing.load, Balancing.datum, Balancing.hit, mem_singleton, forall_eq,
    publicPackedLabel, Function.comp_apply, ← Equiv.eq_symm_apply, packedCodes, z, Z] using hx

/-- The actual crossing bits embed into the rounded common block capacity using
the deterministically selected labels. -/
noncomputable def publicPackedEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hcs : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d) {bc : ℕ} (hb : 0 < bc)
    {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    LiveBit N cell ↪ Slot n d (blocksFor W bc (d^(n+1))) bc :=
  balancedPackedEmbedding N cell ord (publicPackedLabel N cell recv dataWidth cs n d hd)
    ((Nat.cast_nonneg _).trans h.dataVolume) hb (pow_pos hd _) (publicPackedLoads N cell recv dataWidth
      cs hcs n d hd h).1

/-- A real crossing bit is placed in the bin of its two public labels, at its
within-edge ordinal after the widths of preceding edges in the same bin. -/
theorem publicPackedEmbedding_address (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hcs : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d) {bc : ℕ} (hb : 0 < bc)
    {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let label := publicPackedLabel N cell recv dataWidth cs n d hd
    let s := publicPackedEmbedding N cell recv dataWidth ord cs hcs n d hd hb h ⟨e,j⟩
    s.1 = (label (crossSrc N cell e), label (crossDst N cell e)) ∧
      s.2.val = intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label)
        (crossWidth N cell ∘ ord.symm) (ord e) + j.val := by
  exact packedSlot_address N cell ord _ _ _ _ e j

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTableSpecialization.lean
section

/-!
# Integral equations for a fixed cube identity

The local maps in Lemma 8.1 are a finite array of constants. Each input
coefficient of the identity gives one integral polynomial equation in
these constants. Their specialization preserves the chosen widths,
summand counts, and local table positions simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP.WireTensor VPVNP.MotifBase MvPolynomial
open scoped BigOperators Classical

/-- The copy and ordered sequence of cube edges selecting an ordinary summand. -/
abbrev Selector (n K h : ℕ) := Fin K × (Fin h → Edge (n+1))

/-- Endpoint words incident to one site of a binary wire topology. -/
abbrev PortWords {I V : Type} (a b : I → V) (w : I → ℕ) (v : V) :=
  ((i : I) → v = a i → Fin (2 ^ w i)) × ((i : I) → v = b i → Fin (2 ^ w i))

/-- The local input basis of the antipodal binary-wire tensor. -/
abbrev DemandBasis (n b h : ℕ) := PortWords (@start n) (@stop n) (fun _ => h*b)

/-- The local basis for the supply edges of one ordinary summand. -/
abbrev SupplyBasis {n K h : ℕ} (s : ℕ) (u : Selector n K h) :=
  PortWords (@Prod.fst (Vertex (n+1)) (Fin (n+1))) head (payload (onEdge s) u.2)

/-- An address in one of the actual local matrices chosen for Lemma 8.1. -/
abbrev TableEntry (n b h K s : ℕ) :=
  Σ u : Selector n K h, Σ v : Vertex (n+1), DemandBasis n b h v × SupplyBasis s u v

/-- All local matrix positions form a fixed finite alphabet of gadget labels. -/
noncomputable instance tableEntryFintype (n b h K s : ℕ) : Fintype (TableEntry n b h K s) := by
  let (v : Vertex (n+1)) : Fintype (DemandBasis n b h v) :=
    (binaryWires (k := ℤ) (@start n) (@stop n) (fun _ => h*b)).finiteBasis v
  let (u : Selector n K h) (v : Vertex (n+1)) : Fintype (SupplyBasis s u v) :=
    (binaryWires (k := ℤ) Prod.fst head (payload (onEdge s) u.2)).finiteBasis v
  unfold TableEntry
  infer_instance

variable {n b h K s : ℕ} {R : Type*} [CommRing R]

/-- The product of all old wire equalities is a zero-one integer tensor. -/
private noncomputable def targetCoeff (a : ∀ v, DemandBasis n b h v) : ℤ :=
  ∏ i, if (a (start i)).1 i rfl = (a (stop i)).2 i rfl then 1 else 0

private theorem targetCoeff_cast (a : ∀ v, DemandBasis n b h v) :
    (Int.castRingHom R) (targetCoeff a) =
      (binaryWires (k := R) (@start n) (@stop n) (fun _ => h*b)).coeff a := by
  rw [targetCoeff, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp_all

/-- Evaluation of one ordinary summand uses one shared index per supply edge. -/
private noncomputable def term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) : R := by
  letI : DecidableEq (Edge (n+1)) := Classical.decEq _
  exact ∑ z : ∀ e : Edge (n+1), Fin (2 ^ payload (onEdge s) u.2 e),
    ∏ v, x ⟨u,v,a v,edgeAssignment Prod.fst head z v⟩

private theorem local_eq_term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) :
    @applyLocal R (Vertex (n+1)) _ _ (SupplyBasis s u) (DemandBasis n b h)
      (binaryWires (k := R) Prod.fst head (payload (onEdge s) u.2)).finiteBasis
      (fun v i z => x ⟨u,v,i,z⟩) (binaryWires (k := R) Prod.fst head (payload (onEdge s) u.2)).coeff a = term x u a :=
  applyLocal_wireNetwork Prod.fst head (fun e => Fin (2 ^ payload (onEdge s) u.2 e))
    (C := DemandBasis n b h) (fun v i z => x ⟨u,v,i,z⟩) a

/-- The fixed entry tuple satisfies the base identity coordinate by coordinate. -/
def ValidTables (x : TableEntry n b h K s → R) : Prop :=
  ∀ a : ∀ v, DemandBasis n b h v, (Int.castRingHom R) (targetCoeff a) = ∑ u, term x u a

set_option backward.isDefEq.respectTransparency false in
/-- Naming the tuple loses none of the local-map data in the base identity. -/
theorem exists_validTables_iff :
    (∃ x : TableEntry n b h K s → R, ValidTables x) ↔
      BaseIdentity R (@start n) (@stop n) Prod.fst head (fun _ => b) (onEdge s) K h := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun u v a z => x ⟨u,v,a,z⟩, ?_⟩
    funext a
    rw [Finset.sum_apply, ← targetCoeff_cast (R := R) (b := b) (h := h) a]
    have heq := hx a
    rw [heq]
    apply Finset.sum_congr _ (fun u _ => (local_eq_term x u a).symm)
    exact congrArg (@Fintype.elems (Selector n K h)) (Subsingleton.elim _ _)
  · rintro ⟨L,hL⟩
    let x : TableEntry n b h K s → R := fun i => L i.1 i.2.1 i.2.2.1 i.2.2.2
    refine ⟨x, fun a => ?_⟩
    have he := congrFun hL a
    rw [targetCoeff_cast (R := R), he, Finset.sum_apply]
    apply Finset.sum_congr _ (fun u _ => local_eq_term x u a)
    exact congrArg (@Fintype.elems (Selector n K h)) (Subsingleton.elim _ _)

/-- One integral equation per demand-tensor coordinate. Its variables are the
matrix positions, so even equal-valued entries retain distinct addresses. -/
noncomputable def tableEquation (K s : ℕ) (a : ∀ v, DemandBasis n b h v) :
    MvPolynomial (TableEntry n b h K s) ℤ :=
  C (targetCoeff a) - ∑ u : Selector n K h, term (R := MvPolynomial (TableEntry n b h K s) ℤ) X u a

private theorem eval_term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) :
    eval₂Hom (Int.castRingHom R) x (term (R := MvPolynomial (TableEntry n b h K s) ℤ) X u a) =
      term x u a := by
  simp only [term, map_sum, map_prod, eval₂Hom_X']

/-- The vanishing of the explicit integral equations is equivalent to the exact
ordinary tensor identity over the current coefficient ring. -/
theorem validTables_iff_equations (x : TableEntry n b h K s → R) :
    ValidTables x ↔ ∀ a, eval₂Hom (Int.castRingHom R) x (tableEquation K s a) = 0 := by
  simp only [ValidTables, tableEquation, map_sub, eval₂Hom_C, map_sum, eval_term, sub_eq_zero]

/-- Read the fixed cube matrices using one shared index per supply edge.
The right side tests every original antipodal wire and allows loops to retain
their separate endpoint slots. -/
theorem ValidTables.read {x : TableEntry n b h K s → R} (hx : ValidTables x)
    (a : ∀ v, DemandBasis n b h v) :
    (∑ u : Selector n K h, ∑ z : ∀ e : Edge (n+1), Fin (2 ^ payload (onEdge s) u.2 e),
      ∏ v, x ⟨u,v,a v,edgeAssignment Prod.fst head z v⟩) =
      ∏ i, if (a (start i)).1 i rfl = (a (stop i)).2 i rfl then (1 : R) else 0 := by
  calc
    _ = ∑ u, term x u a := by
      apply Finset.sum_congr rfl
      intro u _
      unfold term
      apply Finset.sum_congr _ fun _ _ => rfl
      exact congrArg (@Fintype.elems ((e : Edge (n+1)) → Fin (2 ^ payload (onEdge s) u.2 e)))
        (Subsingleton.elim _ _)
    _ = (Int.castRingHom R) (targetCoeff a) := (hx a).symm
    _ = _ := by simp only [targetCoeff, map_prod, apply_ite, map_one, map_zero]

/-- Specialize all local matrices without changing the underlying cube, its
ports, any edge width, or its exact ordinary sum. -/
theorem ValidTables.specialize {E : Type*} [CommRing E] {x : TableEntry n b h K s → R}
    (hx : ValidTables x) (y : TableEntry n b h K s → E)
    (hrel : ∀ q : MvPolynomial (TableEntry n b h K s) ℤ, eval₂Hom (Int.castRingHom R) x q = 0 →
      eval₂Hom (Int.castRingHom E) y q = 0) : ValidTables y :=
  (validTables_iff_equations y).mpr fun a => hrel _ ((validTables_iff_equations x).mp hx a)

/-- Joint relations of the paid shortening and cube tuple preserve the latter
as well, using the right-hand block of the same specialization. -/
theorem ValidTables.specializeWith {F E : Type*} [Field F] [Field E] {D m : ℕ}
    (e : Crossing.PaidIdentity F D m) {x : TableEntry n b h K s → F} (hx : ValidTables x)
    (y : e.Entry ⊕ TableEntry n b h K s → E)
    (hrel : ∀ q : MvPolynomial (e.Entry ⊕ TableEntry n b h K s) ℤ,
      eval₂Hom (Int.castRingHom F) (Sum.elim e.entry x) q = 0 →
      eval₂Hom (Int.castRingHom E) y q = 0) : ValidTables (y ∘ Sum.inr) := by
  apply hx.specialize
  intro q hq
  have hs := hrel (rename (Sum.inr : TableEntry n b h K s → e.Entry ⊕ TableEntry n b h K s) q)
  simpa [eval₂Hom_rename, Function.comp_def, hq] using hs

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCubeNetwork.lean
section

/-!
# Realizing the cube identity as tagged physical bit networks

For one packet of §8.2, the two external words of an antipodal pair
are attached to their respective cube vertices. Every supplied edge
has one shared bit word, even when several incident half-edge indices
occur in the local matrix notation. The labels name individual matrix
positions and therefore retain the multiplicities required in §11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Crossing VPVNP.WireTensor VPVNP.MotifBase VPVNP.RAMSerialization
open Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical

variable {n b h K s D : ℕ}

/-- External ends of the antipodal pairs in an individual packet. -/
abbrev Ends (n : ℕ) := Vertex n × Bool

/-- In a selected term the only internal cables are the cube edges. Width zero
still has one possible word and contributes no communication cost. -/
def packetNetwork (D b s : ℕ) (u : Selector n K h) :
    Network D (Ends n) (fun _ => h*b) where
  Site := Vertex (n+1)
  Edge := Edge (n+1)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Prod.fst
  dst := head
  width := payload (onEdge s) u.2
  attach := fun p => if p.2 then stop p.1 else start p.1
  position := fun _ => 0
  in_ball := by simp

private def demandInput (x : Ports (fun _ : Ends n => h*b)) (v : Vertex (n+1)) :
    DemandBasis n b h v :=
  ⟨fun e _ => (wordBits _).symm (x (e,false)), fun e _ => (wordBits _).symm (x (e,true))⟩

/-- Read the matrix entry identified by the external antipodal words and
the local incident cube cables. -/
def packetTables {A : Type*} (label : TableEntry n b h K s → A) (D : ℕ)
    (u : Selector n K h) : (packetNetwork D b s u).Tables A := fun v y x =>
  label ⟨u, v,
    ⟨fun e hv => (wordBits _).symm (x ⟨(e,false), hv.symm⟩),
      fun e hv => (wordBits _).symm (x ⟨(e,true), hv.symm⟩)⟩,
    ⟨fun e hv => (wordBits _).symm (y ⟨e, Or.inl hv.symm⟩),
      fun e hv => (wordBits _).symm (y ⟨e, Or.inr hv.symm⟩)⟩⟩

variable {E : Type*} [CommRing E]

/-- The tensor contraction for a selected term is exactly the indicated
local linear map on the supply tensor. This reindexes the actual bit-word
assignments using the integer basis `Fin (2^width)`. -/
theorem packet_value (table : TableEntry n b h K s → E) (D : ℕ) (u : Selector n K h)
    (x : Ports (fun _ : Ends n => h*b)) :
    (packetNetwork D b s u).value (packetTables table D u) x =
      ∑ z : (e : Edge (n+1)) → Fin (2 ^ payload (onEdge s) u.2 e),
        ∏ v, table ⟨u,v,demandInput x v,edgeAssignment Prod.fst head z v⟩ := by
  let code : (packetNetwork D b s u).Assignment ≃
      (∀ e, Fin (2 ^ payload (onEdge s) u.2 e)) :=
    Equiv.piCongrRight fun _ => (wordBits _).symm
  exact Fintype.sum_equiv code _ _ fun _ => rfl

/-- A single packet, after ordinary summation over its selectors, realizes
exactly its antipodal equality checks. -/
theorem packet_sum (table : TableEntry n b h K s → E) (ht : ValidTables table) (D : ℕ)
    (x : Ports (fun _ : Ends n => h*b)) :
    (∑ u, (packetNetwork D b s u).value (packetTables table D u) x) =
      ∏ e : Vertex n, if x (e,false) = x (e,true) then 1 else 0 := by
  simp_rw [packet_value]
  refine (ht.read (demandInput x)).trans ?_
  simp only [demandInput, Equiv.apply_eq_iff_eq]

/-- Label every selected position with one gadget-count event. Interpreting
the tagged contraction yields the cube identity over the formal parameter
ring, without evaluating the parameter variables. -/
theorem packet_sum_tagged {Param Gadget : Type*} (pos : TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ValidTables (values ∘ pos)) (D : ℕ)
    (x : Ports (fun _ : Ends n => h*b)) :
    (∑ u : Selector n K h, ∑ z : (packetNetwork D b s u).Assignment,
      interpret values (assignmentEntry (packetNetwork D b s u)
        (packetTables (fun i => gadget (Param := Param) (pos i)) D u) z x)) =
      ∏ e : Vertex n, if x (e,false) = x (e,true) then 1 else 0 := by
  have h := congrArg (C : E →+* MvPolynomial Param E) (packet_sum (values ∘ pos) ht D x)
  simpa only [Network.value, Network.read, assignmentEntry, packetTables, map_sum, map_prod,
    interpret_gadget, apply_ite C, map_one, map_zero, Function.comp_apply] using h

end Cube

end BorderVNP
end Computability
end OAI

end
