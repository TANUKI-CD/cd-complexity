-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.PathInSet
import OAI.Geometry.HyperbolicGroups.WalkClasses

-- OAI/Geometry/HyperbolicGroups/SetoidRestrict.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv
attribute [local instance] Classical.propDecidable
variable {D : Type*}

/-- Restricting an equivalence relation to an invariant part and its complement
partitions its actual quotient, not merely its representatives. -/
theorem card_quotient_split [Finite D] (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) :
    Nat.card (Quotient s) =
      Nat.card (Quotient (s.comap (Subtype.val : Subtype P → D))) +
      Nat.card (Quotient (s.comap (Subtype.val : {x : D // ¬ P x} → D))) := by
  classical
  let qP : Quotient s → Prop := Quotient.lift P (fun _ _ h => propext (hP h))
  let e₁ := Equiv.subtypeQuotientEquivQuotientSubtype P (s₁ := s)
    (s₂ := s.comap Subtype.val) qP (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  let e₂ := Equiv.subtypeQuotientEquivQuotientSubtype (fun x => ¬ P x) (s₁ := s)
    (s₂ := s.comap Subtype.val) (fun q => ¬ qP q) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  have hc := Nat.card_congr (Equiv.Set.sumCompl {q : Quotient s | qP q})
  rw [Nat.card_sum] at hc
  rw [← Nat.card_congr e₁,← Nat.card_congr e₂]
  exact hc.symm

/-- For invariant subsets, taking the join of equivalence relations commutes
with restriction. The invariant hypothesis is essential. -/
theorem comap_sup_of_invariant (r s : Setoid D) (P : D → Prop)
    (hr : ∀ {x y}, r x y → (P x ↔ P y))
    (hs : ∀ {x y}, s x y → (P x ↔ P y)) :
    (r ⊔ s).comap (Subtype.val : Subtype P → D) =
      r.comap Subtype.val ⊔ s.comap Subtype.val := by
  classical
  let t : Setoid (Subtype P) := r.comap Subtype.val ⊔ s.comap Subtype.val
  let f : D → Option (Quotient t) := fun x => if h : P x then some (Quotient.mk t ⟨x,h⟩) else none
  have hf : ∀ (u : Setoid D), (∀ {x y}, u x y → (P x ↔ P y)) →
      u.comap (Subtype.val : Subtype P → D) ≤ t → u ≤ Setoid.ker f := by
    intro u hu ht x y hxy
    change f x = f y
    by_cases hx : P x
    · have hy := (hu hxy).mp hx
      simp only [f,dite_eq_left hx,dite_eq_left hy]
      exact congrArg some (Quotient.sound (ht hxy))
    · have hy : ¬ P y := fun hy => hx ((hu hxy).mpr hy)
      simp only [f,dite_eq_right hx,dite_eq_right hy]
  have hjoin : r ⊔ s ≤ Setoid.ker f := sup_le (hf r hr le_sup_left) (hf s hs le_sup_right)
  apply le_antisymm
  · intro x y hxy
    have he := hjoin hxy
    change f x.val = f y.val at he
    simp only [f,dite_eq_left x.property,dite_eq_left y.property,Option.some.injEq] at he
    exact Quotient.exact he
  · apply sup_le
    · intro x y hxy; exact (le_sup_left : r ≤ r ⊔ s) hxy
    · intro x y hxy; exact (le_sup_right : s ≤ r ⊔ s) hxy

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureRestrict.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [DecidableEq D] in
lemma invariant_of_sameCycle {P : D → Prop} (p : Perm D)
    (hp : ∀ x, P (p x) ↔ P x) {a b : D} (hab : p.SameCycle a b) : P a ↔ P b := by
  have hh : SameCycle.setoid p ≤ Setoid.ker P :=
    sameCycle_le_of_apply (fun x => propext (hp x).symm)
  exact Iff.of_eq (hh hab)

lemma cycles_subtype_split {P : D → Prop} (p : Perm D)
    (hp : ∀ x, P (p x) ↔ P x) :
    cycles p = cycles (p.subtypePerm hp) +
      cycles (p.subtypePerm (p := fun x => ¬ P x) (fun x => not_congr (hp x))) := by
  have hc := card_quotient_split (SameCycle.setoid p) P (invariant_of_sameCycle p hp)
  have he (Q : D → Prop) (hQ : ∀ x, Q (p x) ↔ Q x) :
      Nat.card (Quotient ((SameCycle.setoid p).comap (Subtype.val : Subtype Q → D))) =
        Nat.card (Quotient (SameCycle.setoid (p.subtypePerm hQ))) := by
    exact Nat.card_congr (Quotient.congrRight (fun a b => (sameCycle_subtypePerm_iff p hQ a b).symm))
  rw [he P hp,he (fun x => ¬ P x) (fun x => not_congr (hp x))] at hc
  simp only [cycles_eq_card_classes]
  exact_mod_cast hc


end HyperbolicObstruction.PictureSwitch
end
end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PermErase.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]

lemma sameCycle_setoid_merge_left [Fintype D] (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) :
    SameCycle.setoid (swap a b * p) = glue (SameCycle.setoid p) a b := by
  let q := swap a b * p
  have hq : q.SameCycle a b := sameCycle_after_swap p h
  have hle : SameCycle.setoid p ≤ SameCycle.setoid q := by
    apply sameCycle_le_of_apply
    intro x
    have ht : SameCycle.setoid q (q x) (swap a b (q x)) :=
      sameCycle_swap_le hq SameCycle.rfl.apply_right
    have he : swap a b (q x) = p x := by simp [q]
    rw [he] at ht
    exact SameCycle.rfl.apply_right.trans ht
  apply le_antisymm
  · exact sameCycle_mul_le (sameCycle_swap_le (glue_pair _ a b)) (le_glue _ a b)
  · exact glue_le _ a b hle hq

/-- Fix the punctured point and bypass it in its original cycle. Restricting
this permutation to the complement literally erases that indexed corner. -/
def bypass (p : Perm D) (a : D) : Perm D := swap a (p a) * p

@[simp] lemma bypass_fixed (p : Perm D) (a : D) : bypass p a a = a := by
  simp [bypass]

lemma bypass_away (p : Perm D) (a x : D) (hx : x ≠ a) :
    bypass p a x = if p x = a then p a else p x := by
  by_cases he : p x = a
  · simp [bypass,he]
  · simp [bypass,swap_apply_of_ne_of_ne he (p.injective.ne hx),he]

lemma bypass_invariant (p : Perm D) (a x : D) : bypass p a x ≠ a ↔ x ≠ a := by
  have h := (bypass p a).apply_eq_iff_eq (x := x) (y := a)
  rw [bypass_fixed] at h
  exact not_congr h

def erase (p : Perm D) (a : D) : Perm {x : D // x ≠ a} :=
  (bypass p a).subtypePerm (bypass_invariant p a)

variable [Fintype D]

lemma bypass_orbits (p : Perm D) (a x y : D) (hx : x ≠ a) (hy : y ≠ a) :
    (bypass p a).SameCycle x y ↔ p.SameCycle x y := by
  by_cases ha : p a = a
  · simp only [bypass,ha,swap_self,← Equiv.Perm.one_def,one_mul]
  · have hq : ¬ (bypass p a).SameCycle (p a) a := by
      intro h
      exact ha (h.eq_of_right (bypass_fixed p a))
    have hmerge := sameCycle_setoid_merge_left (bypass p a) hq
    have he : swap (p a) a * bypass p a = p := by
      rw [bypass,swap_comm (p a) a,← mul_assoc,swap_mul_self,one_mul]
    rw [he] at hmerge
    have hxa : ¬ (bypass p a).SameCycle x a := fun h => hx (h.eq_of_right (bypass_fixed p a))
    have hya : ¬ (bypass p a).SameCycle y a := fun h => hy (h.eq_of_right (bypass_fixed p a))
    change SameCycle.setoid (bypass p a) x y ↔ SameCycle.setoid p x y
    rw [hmerge,glue_iff]
    have hxq : ¬ (SameCycle.setoid (bypass p a)) x a := hxa
    have hyq : ¬ (SameCycle.setoid (bypass p a)) y a := hya
    simp only [hxq,hyq,ite_false,Quotient.eq]

lemma erase_orbits (p : Perm D) (a : D) (x y : {x : D // x ≠ a}) :
    (erase p a).SameCycle x y ↔ p.SameCycle x.val y.val := by
  rw [erase,sameCycle_subtypePerm]
  exact bypass_orbits p a x.val y.val x.property y.property

lemma bypass_cycles (p : Perm D) (a : D) :
    cycles (bypass p a) = cycles p + if p a = a then 0 else 1 := by
  by_cases h : p a = a
  · simp only [bypass,h,swap_self,← Equiv.Perm.one_def,one_mul,ite_eq_left,add_zero]
  · rw [ite_eq_right h,bypass]
    exact cycles_split p (Ne.symm h) SameCycle.rfl.apply_right

lemma erase_cycles (p : Perm D) (a : D) :
    cycles (erase p a) = cycles p - if p a = a then 1 else 0 := by
  let s := (bypass p a).subtypePerm (p := fun x => ¬ x ≠ a)
    (fun x => not_congr (bypass_invariant p a x))
  have hc : cycles (bypass p a) = cycles (erase p a) + cycles s := by
    simpa only [cycles_eq_card_classes,erase,s] using
      (cycles_subtype_split (P := fun x => x ≠ a) (bypass p a) (bypass_invariant p a))
  have hs : s = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change bypass p a x.val = x.val
    have hx : x.val = a := by simpa using x.property
    rw [hx,bypass_fixed]
  have hsingle : cycles s = 1 := by
    let : Unique {x : D // ¬ x ≠ a} :=
      ⟨⟨a,by simp⟩,fun x => Subtype.ext (by simpa using x.property)⟩
    rw [hs]
    simp [cycles,defect]
  rw [hsingle,bypass_cycles] at hc
  split_ifs at hc ⊢ <;> omega

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PermErasePair.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}

def OffPair (a b x : D) : Prop := x ≠ a ∧ x ≠ b

lemma offPair_invariant {p : Perm D} {a b : D} (ha : p a = a) (hb : p b = b) (x : D) :
    OffPair a b (p x) ↔ OffPair a b x := by
  change (p x ≠ a ∧ p x ≠ b) ↔ (x ≠ a ∧ x ≠ b)
  have h₁ : p x = a ↔ x = a := by simpa only [ha] using (p.apply_eq_iff_eq (x := x) (y := a))
  have h₂ : p x = b ↔ x = b := by simpa only [hb] using (p.apply_eq_iff_eq (x := x) (y := b))
  simp only [ne_eq,h₁,h₂]

variable [DecidableEq D]

lemma bypass_keeps_fixed (p : Perm D) {a b : D} (hab : a ≠ b) (hb : p b = b) :
    bypass p a b = b := by
  rw [bypass_away p a b hab.symm,hb,ite_eq_right hab.symm]

def bypassPair (p : Perm D) (a b : D) : Perm D := bypass (bypass p a) b

lemma bypassPair_a (p : Perm D) {a b : D} (hab : a ≠ b) : bypassPair p a b a = a :=
  bypass_keeps_fixed (bypass p a) hab.symm (bypass_fixed p a)
lemma bypassPair_b (p : Perm D) (a b : D) : bypassPair p a b b = b := bypass_fixed _ _

def erasePair (p : Perm D) {a b : D} (hab : a ≠ b) : Perm {x // OffPair a b x} :=
  (bypassPair p a b).subtypePerm (offPair_invariant (bypassPair_a p hab) (bypassPair_b p a b))

variable [Fintype D]

lemma erasePair_orbits (p : Perm D) {a b : D} (hab : a ≠ b)
    (x y : {x // OffPair a b x}) :
    (erasePair p hab).SameCycle x y ↔ p.SameCycle x.val y.val := by
  rw [erasePair,sameCycle_subtypePerm]
  change (bypass (bypass p a) b).SameCycle x.val y.val ↔ _
  rw [bypass_orbits _ _ _ _ x.property.2 y.property.2,
    bypass_orbits _ _ _ _ x.property.1 y.property.1]

lemma card_offPair {a b : D} (hab : a ≠ b) :
    Fintype.card {x : D // OffPair a b x} + 2 = Fintype.card D := by
  have hc : Fintype.card {x : D // ¬ OffPair a b x} = 2 := by
    rw [Fintype.card_of_subtype ({a,b} : Finset D) (by intro x; simp only [Finset.mem_insert,Finset.mem_singleton,OffPair]; tauto)]
    simp [hab]
  have h := Fintype.card_subtype_compl (OffPair a b)
  omega

lemma erasePair_cycles (p : Perm D) {a b : D} (hab : a ≠ b)
    (ha : p a ≠ a) (hb : bypass p a b ≠ b) : cycles (erasePair p hab) = cycles p := by
  let q := bypassPair p a b
  have hqA : q a = a := bypassPair_a p hab
  have hqB : q b = b := bypassPair_b p a b
  let s := q.subtypePerm (p := fun x => ¬ OffPair a b x)
    (fun x => not_congr (offPair_invariant hqA hqB x))
  have hc : cycles q = cycles (erasePair p hab) + cycles s := by
    simpa only [cycles_eq_card_classes,erasePair,q,s] using
      (cycles_subtype_split (P := OffPair a b) q (offPair_invariant hqA hqB))
  have hs : s = 1 := by
    ext x
    change q x.val = x.val
    have hx : x.val = a ∨ x.val = b := by
      have hh := x.property
      unfold OffPair at hh
      tauto
    rcases hx with hx|hx
    · rw [hx,hqA]
    · rw [hx,hqB]
  have hcard : Fintype.card {x : D // ¬ OffPair a b x} = 2 := by
    rw [Fintype.card_of_subtype ({a,b} : Finset D) (by intro x; simp only [Finset.mem_insert,Finset.mem_singleton,OffPair]; tauto)]
    simp [hab]
  have hsC : cycles s = 2 := by rw [hs]; simp [cycles,defect,hcard]
  have hqC : cycles q = cycles p + 2 := by
    change cycles (bypass (bypass p a) b) = _
    rw [bypass_cycles,bypass_cycles,ite_eq_right hb,ite_eq_right ha]
    omega
  rw [hsC,hqC] at hc
  omega

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/StepChain.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D A : Type*} [DecidableEq D] [Fintype D] [AddCommMonoid A]

/-- Common-side cancellation and backtrack removal retain the EXACT sum of
oriented elementary cone triangles, with arbitrary additive coefficients. -/
lemma sum_offPair {a b : D} (hab : a ≠ b) (q : D → A) (hq : q a + q b = 0) :
    ∑ x : {x // OffPair a b x}, q x.val = ∑ x : D, q x := by
  have hs := Finset.sum_compl_add_sum ({a,b} : Finset D) q
  have hc : ∑ x ∈ ({a,b} : Finset D), q x = 0 := by simp [hab,hq]
  rw [hc,add_zero] at hs
  rw [← hs]
  symm
  exact Finset.sum_subtype _ (by intro x; simp [OffPair]) q

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureMapFurther.lean
section

namespace OAI

section
section
noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [Fintype D]

namespace PictureMap
variable (M : PictureMap D) (P : D → Prop)

/-- A union of whole polygonal components can be kept, discarding the others.
This is a literal restriction of both permutations. -/
def restrict (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    PictureMap (Subtype P) where
  face := M.face.subtypePerm hf
  edge := M.edge.subtypePerm he
  edge_sq := by
    ext x
    exact M.edge_edge x.val
  edge_ne := by
    intro x hx
    exact M.edge_ne x.val (congrArg Subtype.val hx)

omit [Fintype D] in
lemma restrict_vertex (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).vertex = M.vertex.subtypePerm (fun x => (hf (M.edge x)).trans (he x)) := by
  ext x
  rfl

lemma restrict_components (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).components = M.components.comap (Subtype.val : Subtype P → D) := by
  rw [components,restrict_vertex,components]
  have hv : ∀ x, P (M.vertex x) ↔ P x := fun x => (hf (M.edge x)).trans (he x)
  rw [comap_sup_of_invariant _ _ P (invariant_of_sameCycle M.vertex hv)
    (invariant_of_sameCycle M.edge he)]
  congr 1
  · ext x y
    exact sameCycle_subtypePerm_iff M.vertex hv x y
  · ext x y
    exact sameCycle_subtypePerm_iff M.edge he x y

lemma component_invariant (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x)
    {x y : D} (h : M.components x y) : P x ↔ P y := by
  have hh : M.components ≤ Setoid.ker P :=
    M.components_le (fun x => propext (hf x).symm) (fun x => propext (he x).symm)
  exact Iff.of_eq (hh h)

lemma components_split (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    Nat.card (Quotient M.components) =
      Nat.card (Quotient (M.restrict P hf he).components) +
      Nat.card (Quotient (M.restrict (fun x => ¬ P x)
        (fun x => not_congr (hf x)) (fun x => not_congr (he x))).components) := by
  rw [restrict_components,restrict_components]
  exact card_quotient_split M.components P (M.component_invariant P hf he)

variable [DecidableEq D]

lemma card_darts_even (M : PictureMap D) : ∃ n : ℤ, (Fintype.card D : ℤ) = 2*n := by
  obtain ⟨l,_,hc,_⟩ := involution_pairs M.edge M.edge_sq
  have hs : M.edge.support = Finset.univ := by ext x; simp [mem_support,M.edge_ne]
  rw [hs,Finset.card_univ] at hc
  exact ⟨l.length,by exact_mod_cast hc.symm⟩

/-- The Euler characteristic is additive over actual invariant dart subsets. -/
theorem euler_split (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    M.euler = (M.restrict P hf he).euler + (M.restrict (fun x => ¬ P x)
      (fun x => not_congr (hf x)) (fun x => not_congr (he x))).euler := by
  have hc := Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum] at hc
  obtain ⟨n,hn⟩ := (M.restrict P hf he).card_darts_even
  obtain ⟨m,hm⟩ := (M.restrict (fun x => ¬ P x)
    (fun x => not_congr (hf x)) (fun x => not_congr (he x))).card_darts_even
  have hv := cycles_subtype_split M.vertex (fun x => (hf (M.edge x)).trans (he x))
  have hface := cycles_subtype_split M.face hf
  simp only [euler]
  rw [M.restrict_vertex P hf he,M.restrict_vertex (fun x => ¬ P x)
    (fun x => not_congr (hf x)) (fun x => not_congr (he x))]
  dsimp only [restrict]
  have hc' : (Fintype.card D : ℤ) = Fintype.card (Subtype P) + Fintype.card {x : D // ¬ P x} := by
    exact_mod_cast hc.symm
  omega

/-- Discarding components of a genus-zero picture preserves genus zero. This
justifies keeping the disk component and deleting sphere components after
crosswise switches, at the level of the actual finite side-pairing. -/
theorem restrict_genusZero (hM : M.GenusZero)
    (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).GenusZero := by
  have hE := M.euler_split P hf he
  have hC := M.components_split P hf he
  have h₁ := (M.restrict P hf he).euler_le
  have h₂ := (M.restrict (fun x => ¬ P x)
    (fun x => not_congr (hf x)) (fun x => not_congr (he x))).euler_le
  change M.euler = _ at hM
  change (M.restrict P hf he).euler = _
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/EdgeMerge.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*}
namespace PictureMap
variable (M : PictureMap D) {a b : D}

/-- The common side of two distinct, non-monogon faces. These are local
incidence hypotheses, not any normalization or genus conclusion. -/
structure MergeSide (a b : D) : Prop where
  paired : M.edge a = b
  distinct_faces : ¬ M.face.SameCycle a b
  left_nonmonogon : M.face a ≠ a
  right_nonmonogon : M.face b ≠ b

namespace MergeSide
variable {M} (h : M.MergeSide a b)
include h
lemma ne : a ≠ b := fun he => M.edge_ne a (h.paired.trans he.symm)
lemma paired_back : M.edge b = a := by rw [← h.paired,M.edge_edge]
lemma face_left_ne_right : M.face a ≠ b := by
  intro he
  exact h.distinct_faces (he ▸ (SameCycle.rfl (x := a)).apply_right)
lemma face_right_ne_left : M.face b ≠ a := by
  intro he
  exact h.distinct_faces ((he ▸ (SameCycle.rfl (x := b)).apply_right).symm)
lemma edge_invariant (x : D) : OffPair a b (M.edge x) ↔ OffPair a b x := by
  change (M.edge x ≠ a ∧ M.edge x ≠ b) ↔ (x ≠ a ∧ x ≠ b)
  have h₁ : M.edge x = a ↔ x = b := by rw [← h.paired_back]; exact M.edge.apply_eq_iff_eq
  have h₂ : M.edge x = b ↔ x = a := by rw [← h.paired]; exact M.edge.apply_eq_iff_eq
  simp only [ne_eq,h₁,h₂,and_comm]

variable [DecidableEq D]

omit h in
lemma crossed_a : (M.face * swap a b) a = M.face b := by simp
lemma crossed_b : bypass (M.face * swap a b) a b = M.face a := by
  rw [bypass_away _ _ _ h.ne.symm]
  simp only [mul_apply,swap_apply_right,ite_eq_right h.left_nonmonogon]
omit [DecidableEq D] in
lemma vertex_a : M.vertex a = M.face b := by rw [vertex,mul_apply,h.paired]
lemma vertex_b : bypass M.vertex a b = M.face a := by
  rw [bypass_away _ _ _ h.ne.symm]
  have hb : M.vertex b = M.face a := by rw [vertex,mul_apply,h.paired_back]
  rw [hb,ite_eq_right h.left_nonmonogon]

/-- The exact permutation identity underlying deletion of a shared edge:
face cycles merge; the two endpoint vertex cycles only bypass the deleted
corners. Other contacts between the faces are immaterial. -/
lemma erase_identity :
    bypassPair (M.face * swap a b) a b * (swap a b * M.edge) =
      bypassPair M.vertex a b := by
  change swap b (bypass (M.face * swap a b) a b) *
    (swap a ((M.face * swap a b) a) * (M.face * swap a b)) * (swap a b * M.edge) =
    swap b (bypass M.vertex a b) * (swap a (M.vertex a) * M.vertex)
  rw [h.crossed_b,crossed_a,h.vertex_b,h.vertex_a]
  simp only [vertex,mul_assoc]
  rw [← mul_assoc (swap a b),swap_mul_self,one_mul]
end MergeSide

variable [DecidableEq D]

/-- Delete the paired sides and join the remaining oriented boundaries.
Unlike cancellation of an entire equal pair of cells, this works when the
remaining boundaries differ. -/
def mergeEdge (h : M.MergeSide a b) : PictureMap {x // OffPair a b x} where
  face := erasePair (M.face * swap a b) h.ne
  edge := M.edge.subtypePerm h.edge_invariant
  edge_sq := by ext x; exact M.edge_edge x.val
  edge_ne := by intro x he; exact M.edge_ne x.val (congrArg Subtype.val he)

lemma mergeEdge_vertex (h : M.MergeSide a b) :
    (M.mergeEdge h).vertex = erasePair M.vertex h.ne := by
  ext x
  change bypassPair (M.face * swap a b) a b (M.edge x.val) = bypassPair M.vertex a b x.val
  have hx := (h.edge_invariant x.val).mpr x.property
  have he := congrArg (fun p : Perm D => p x.val) h.erase_identity
  simpa only [mul_apply,swap_apply_of_ne_of_ne hx.1 hx.2] using he

variable [Fintype D]

lemma mergeEdge_faces (h : M.MergeSide a b) :
    cycles (M.mergeEdge h).face + 1 = cycles M.face := by
  have ha : (M.face * swap a b) a ≠ a := by rw [MergeSide.crossed_a]; exact h.face_right_ne_left
  have hb : bypass (M.face * swap a b) a b ≠ b := by rw [h.crossed_b]; exact h.face_left_ne_right
  change cycles (erasePair (M.face * swap a b) h.ne) + 1 = _
  rw [erasePair_cycles _ h.ne ha hb]
  exact cycles_merge_right M.face h.distinct_faces

lemma mergeEdge_vertices (h : M.MergeSide a b) :
    cycles (M.mergeEdge h).vertex = cycles M.vertex := by
  rw [mergeEdge_vertex]
  apply erasePair_cycles _ h.ne
  · rw [h.vertex_a]; exact h.face_right_ne_left
  · rw [h.vertex_b]; exact h.face_left_ne_right

lemma mergeEdge_euler (h : M.MergeSide a b) : (M.mergeEdge h).euler = M.euler := by
  have hf := M.mergeEdge_faces h
  have hv := M.mergeEdge_vertices h
  have hd := card_offPair h.ne
  have hde := M.card_darts_even
  have hde' := (M.mergeEdge h).card_darts_even
  rw [euler,euler,hv]
  obtain ⟨k,hk⟩ := hde
  obtain ⟨l,hl⟩ := hde'
  have hn : (Fintype.card {x // OffPair a b x} : ℤ) + 2 = Fintype.card D := by exact_mod_cast hd
  omega

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BoundaryList.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]

lemma bypass_formPerm_head (a : D) (xs : List D) (hn : (a::xs).Nodup) :
    bypass (a::xs).formPerm a = xs.formPerm := by
  cases xs with
  | nil => simp [bypass]; rfl
  | cons b xs =>
    rw [bypass,List.formPerm_apply_head _ _ _ hn,List.formPerm_cons_cons]
    rw [← mul_assoc,swap_mul_self,one_mul]

lemma bypassPair_formPerm_head (a b : D) (xs : List D) (hn : (a::b::xs).Nodup) :
    bypassPair (a::b::xs).formPerm a b = xs.formPerm := by
  rw [bypassPair,bypass_formPerm_head _ _ hn,bypass_formPerm_head _ _ hn.of_cons]

lemma bypassPair_formPerm (l r : List D) (a b : D) (hn : (l++a::b::r).Nodup) :
    bypassPair (l++a::b::r).formPerm a b = (l++r).formPerm := by
  have hr : (l++a::b::r) ~r (a::b::(r++l)) := by
    simpa using (List.isRotated_append : (l++a::b::r) ~r ((a::b::r)++l))
  have hn' : (a::b::(r++l)).Nodup := hr.nodup_iff.mp hn
  rw [List.formPerm_eq_of_isRotated hn hr,bypassPair_formPerm_head _ _ _ hn']
  exact List.formPerm_eq_of_isRotated hn'.of_cons.of_cons List.isRotated_append

/-- An enumerated literal face boundary; the empty outside is allowed. -/
structure IsBoundary (f : Perm D) (xs : List D) : Prop where
  nodup : xs.Nodup
  turn : ∀ x ∈ xs, f x = xs.formPerm x

lemma formPerm_map_apply {E : Type*} [DecidableEq E] (j : D → E)
    (hj : Function.Injective j) (xs : List D) (x : D) :
    (xs.map j).formPerm (j x) = j (xs.formPerm x) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simp only [List.map_cons,List.formPerm_cons_cons,mul_apply] at ih ⊢
      rw [ih,← hj.map_swap]

namespace IsBoundary
variable {f : Perm D} {xs : List D} (h : IsBoundary f xs)
include h

lemma invariant {x : D} (hx : x ∈ xs) : f x ∈ xs := by
  rw [h.turn x hx]
  exact List.formPerm_apply_mem_of_mem hx

lemma iterate {x : D} (hx : x ∈ xs) (k : ℕ) :
    (f^k) x = (xs.formPerm^k) x := by
  have hk : ∀ i : ℕ, (xs.formPerm^i) x ∈ xs := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [pow_succ',mul_apply]
      exact List.formPerm_apply_mem_of_mem ih
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply,ih,h.turn _ (hk k),pow_succ',mul_apply]

lemma sameCycle {x y : D} (hx : x ∈ xs) (hy : y ∈ xs) : f.SameCycle x y := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hy
  have h0 : 0 < xs.length := by omega
  have hs : ∀ j (hj : j < xs.length), f.SameCycle xs[0] xs[j] := by
    intro j hj
    have he : (f^j) xs[0] = xs[j] := by
      rw [h.iterate (List.getElem_mem h0),List.formPerm_pow_apply_getElem _ h.nodup]
      simp only [Nat.zero_add,Nat.mod_eq_of_lt hj]
    exact he ▸ (SameCycle.rfl (f := f) (x := xs[0])).pow_right
  exact (hs i hi).symm.trans (hs j hj)

lemma mem_of_sameCycle {x y : D} (hx : x ∈ xs) (hxy : f.SameCycle x y) : y ∈ xs := by
  have hinv : ∀ z, f z ∈ xs ↔ z ∈ xs := by
    intro z
    constructor
    · intro hz
      have hh : xs.formPerm⁻¹ (f z) ∈ xs := by
        apply List.mem_of_formPerm_apply_mem
        simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hz
      have he := h.turn _ hh
      simp only [Perm.inv_def,Equiv.apply_symm_apply] at he
      have he' : xs.formPerm⁻¹ (f z) = z := f.injective he
      rwa [he'] at hh
    · exact h.invariant
  obtain ⟨k,rfl⟩ := hxy
  have hmap : ∀ z, decide (f z ∈ xs) = decide (z ∈ xs) := fun z => by simp only [hinv z]
  have he := semiconj_perm_zpow (t := (1 : Perm Bool)) (j := fun z => decide (z ∈ xs)) hmap k x
  simpa only [one_zpow,one_apply,show decide (x ∈ xs) = true from decide_eq_true hx,decide_eq_true_eq] using he

lemma disjoint {ys : List D} (hg : IsBoundary f ys) {x y : D}
    (hx : x ∈ xs) (hy : y ∈ ys) (hne : ¬ f.SameCycle x y) :
    ∀ z ∈ xs, z ∉ ys := by
  intro z hz hzy
  exact hne ((h.sameCycle hx hz).trans (hg.sameCycle hzy hy))

lemma map {E : Type*} [DecidableEq E] {g : Perm E} (j : D → E)
    (hj : Function.Injective j) (hc : ∀ x, j (f x) = g (j x)) :
    IsBoundary g (xs.map j) := by
  refine ⟨h.nodup.map hj,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rw [← hc,h.turn x hx,formPerm_map_apply j hj]

end IsBoundary
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureMirror.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma cycles_inverse (p : Perm D) : cycles p⁻¹ = cycles p := by
  simp only [cycles,defect,support_inv,cycleType_inv]

lemma cycles_conjugate (p q : Perm D) : cycles (q*p*q⁻¹) = cycles p := by
  simp only [cycles,defect,card_support_conj,cycleType_conj]

namespace IsBoundary
variable {f : Perm D} {xs : List D} (h : IsBoundary f xs)
include h
omit [Fintype D] in
lemma reverse : IsBoundary f⁻¹ xs.reverse := by
  refine ⟨by simpa using h.nodup,?_⟩
  intro x hx
  rw [List.formPerm_reverse]
  have hx' : x ∈ xs := List.mem_reverse.mp hx
  have hy : xs.formPerm⁻¹ x ∈ xs := by
    apply List.mem_of_formPerm_apply_mem
    simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hx'
  apply f.injective
  rw [Perm.inv_def,Equiv.apply_symm_apply,h.turn _ hy,Perm.inv_def,Equiv.apply_symm_apply]
end IsBoundary

namespace PictureMap
variable (M : PictureMap D)

/-- Reflection reverses every face orientation; side pairs are unchanged. -/
def mirror : PictureMap D where
  face := M.face⁻¹
  edge := M.edge
  edge_sq := M.edge_sq
  edge_ne := M.edge_ne

omit [DecidableEq D] in
lemma mirror_components : M.mirror.components = M.components := by
  apply le_antisymm
  · apply M.mirror.components_le
    · intro x
      exact M.face_le_components ((SameCycle.rfl (f := M.face⁻¹) (x := x)).apply_right.of_inv)
    · intro x
      exact M.edge_le_components (SameCycle.rfl (f := M.edge) (x := x)).apply_right
  · apply M.components_le
    · intro x
      exact M.mirror.face_le_components ((SameCycle.rfl (f := M.face) (x := x)).apply_right.inv)
    · intro x
      exact M.mirror.edge_le_components (SameCycle.rfl (f := M.edge) (x := x)).apply_right

lemma mirror_euler : M.mirror.euler = M.euler := by
  have hi : M.edge⁻¹ = M.edge := by
    apply inv_eq_of_mul_eq_one_left
    exact M.edge_sq
  have hv : M.mirror.vertex = M.edge * M.vertex⁻¹ * M.edge⁻¹ := by
    simp only [vertex,mirror,mul_inv_rev,hi,mul_assoc]
    rw [← mul_assoc M.edge M.edge,M.edge_sq,one_mul]
  rw [euler,euler,hv,cycles_conjugate,cycles_inverse]
  change cycles M.vertex + cycles M.face⁻¹ - _ = _
  rw [cycles_inverse]

lemma mirror_genusZero (h : M.GenusZero) : M.mirror.GenusZero := by
  change M.mirror.euler = _
  rw [M.mirror_euler,M.mirror_components]
  exact h

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BoundarySplice.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]

lemma formPerm_append_join (l : List D) (a b : D) (r : List D) :
    (l++a::b::r).formPerm = (l++[a]).formPerm * swap a b * (b::r).formPerm := by
  induction l with
  | nil => simp only [List.nil_append,List.formPerm_singleton,one_mul,List.formPerm_cons_cons]
  | cons x l ih =>
    cases l with
    | nil => simp only [List.cons_append,List.nil_append,List.formPerm_cons_cons,List.formPerm_singleton,mul_one,mul_assoc]
    | cons y l =>
      simp only [List.cons_append,List.formPerm_cons_cons] at ih ⊢
      rw [ih]; simp only [mul_assoc]

namespace IsBoundary
variable {f : Perm D} {l r : List D} {a b : D}

/-- Concatenation is the literal connected-sum splice at the two incoming
corners. The side order, not merely the freely represented word, is retained. -/
theorem splice_append (hl : IsBoundary f (l++[a])) (hr : IsBoundary f (b::r))
    (hd : ∀ x ∈ l++[a], x ∉ b::r) :
    IsBoundary (f * swap a ((b::r).getLast (by simp))) ((l++[a])++(b::r)) := by
  let xs := l++[a]
  let ys := b::r
  let c := ys.getLast (by simp [ys])
  have ha : a ∈ xs := by simp [xs]
  have hc : c ∈ ys := List.getLast_mem _
  have hdis : ∀ x ∈ xs, x ∉ ys := hd
  have hn : (xs++ys).Nodup := by
    rw [List.nodup_append]
    exact ⟨hl.nodup,hr.nodup,fun x hx y hy he => hdis x hx (he ▸ hy)⟩
  have hform : (xs++ys).formPerm = xs.formPerm * ys.formPerm * swap a c := by
    have hz : ys.formPerm a = a := List.formPerm_apply_of_notMem (hdis a ha)
    have hy : ys.formPerm c = b := List.formPerm_apply_getLast b r
    have hs : ys.formPerm * swap a c = swap a b * ys.formPerm := by
      rw [mul_swap_eq_swap_mul,hz,hy]
    dsimp only [xs,ys]
    rw [List.append_assoc]
    change (l++a::b::r).formPerm = (l++[a]).formPerm * (b::r).formPerm * swap a c
    rw [formPerm_append_join]
    simp only [mul_assoc]
    rw [hs]
  have ht : ∀ x ∈ xs++ys, f x = (xs.formPerm*ys.formPerm) x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [mul_apply,List.formPerm_apply_of_notMem (hdis x hx),hl.turn x hx]
    · have hn : ys.formPerm x ∉ xs := by
        intro hh
        exact hdis _ hh (List.formPerm_apply_mem_of_mem hx)
      rw [mul_apply,List.formPerm_apply_of_notMem hn,hr.turn x hx]
  refine ⟨hn,?_⟩
  intro x hx
  have hs : swap a c x ∈ xs++ys := by
    by_cases he : x = a
    · subst x; rw [swap_apply_left]; exact List.mem_append_right xs hc
    by_cases hf : x = c
    · subst x; rw [swap_apply_right]; exact List.mem_append_left ys ha
    · rwa [swap_apply_of_ne_of_ne he hf]
  change f (swap a c x) = (xs++ys).formPerm x
  rw [ht _ hs,hform]; rfl

end IsBoundary
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureSum.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D E : Type*} [DecidableEq D] [DecidableEq E] [Fintype D] [Fintype E]

lemma cycles_sum (p : Perm D) (q : Perm E) :
    cycles (Equiv.sumCongr p q) = cycles p + cycles q := by
  let j : D ⊕ E → Quotient (SameCycle.setoid p) ⊕ Quotient (SameCycle.setoid q) :=
    Sum.map (Quotient.mk _) (Quotient.mk _)
  have hc : ∀ x y, SameCycle (Equiv.sumCongr p q) x y ↔ j x = j y := by
    intro x y
    constructor
    · intro h
      apply sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Quotient (SameCycle.setoid p) ⊕ Quotient (SameCycle.setoid q)))) (j := j) ?_ h)
      intro z; cases z with
      | inl z =>
        exact congrArg Sum.inl (Quotient.sound (SameCycle.rfl (f := p) (x := z)).apply_left)
      | inr z =>
        exact congrArg Sum.inr (Quotient.sound (SameCycle.rfl (f := q) (x := z)).apply_left)
    · cases x with
      | inl x => cases y with
        | inl y =>
          intro h
          exact semiconj_perm_sameCycle (f := p) (t := Equiv.sumCongr p q)
            (j := Sum.inl) (fun _ => rfl) (Quotient.exact (Sum.inl.inj h))
        | inr y =>
          intro h
          exact False.elim (Sum.inl_ne_inr (by exact h))
      | inr x => cases y with
        | inl y =>
          intro h
          exact False.elim (Sum.inr_ne_inl (by exact h))
        | inr y =>
          intro h
          exact semiconj_perm_sameCycle (f := q) (t := Equiv.sumCongr p q)
            (j := Sum.inr) (fun _ => rfl) (Quotient.exact (Sum.inr.inj h))
  have hj : Function.Surjective j := by
    intro z; cases z with
    | inl z => obtain ⟨x,rfl⟩ := Quotient.exists_rep z; exact ⟨Sum.inl x,rfl⟩
    | inr z => obtain ⟨x,rfl⟩ := Quotient.exists_rep z; exact ⟨Sum.inr x,rfl⟩
  rw [cycles_eq_card_classes,card_quotient_of_classifier _ j hc hj,Nat.card_sum,
    Nat.cast_add,← cycles_eq_card_classes,← cycles_eq_card_classes]

namespace PictureMap
variable (M : PictureMap D) (N : PictureMap E)

/-- Literal disjoint union of polygon side-pairings. -/
def sum : PictureMap (D ⊕ E) where
  face := Equiv.sumCongr M.face N.face
  edge := Equiv.sumCongr M.edge N.edge
  edge_sq := by
    apply Equiv.ext
    intro x; cases x <;> simp [M.edge_edge,N.edge_edge]
  edge_ne := by
    intro x h; cases x with
    | inl x => exact M.edge_ne x (Sum.inl.inj h)
    | inr x => exact N.edge_ne x (Sum.inr.inj h)

omit [DecidableEq D] [DecidableEq E] [Fintype D] [Fintype E] in
lemma sum_vertex : (M.sum N).vertex = Equiv.sumCongr M.vertex N.vertex := by
  apply Equiv.ext
  intro x; cases x <;> rfl

def sumClassifier : D ⊕ E → Quotient M.components ⊕ Quotient N.components :=
  Sum.map (Quotient.mk _) (Quotient.mk _)

omit [DecidableEq D] [DecidableEq E] in
lemma sum_components : ∀ x y, (M.sum N).components x y ↔ M.sumClassifier N x = M.sumClassifier N y := by
  have hleft : M.components ≤ ((M.sum N).components.comap Sum.inl) := by
    apply M.components_le
    · intro x
      exact (M.sum N).face_le_components (SameCycle.rfl (x := Sum.inl x)).apply_right
    · intro x
      exact (M.sum N).edge_le_components (SameCycle.rfl (x := Sum.inl x)).apply_right
  have hright : N.components ≤ ((M.sum N).components.comap Sum.inr) := by
    apply N.components_le
    · intro x
      exact (M.sum N).face_le_components (SameCycle.rfl (x := Sum.inr x)).apply_right
    · intro x
      exact (M.sum N).edge_le_components (SameCycle.rfl (x := Sum.inr x)).apply_right
  have hk : (M.sum N).components ≤ Setoid.ker (M.sumClassifier N) := by
    apply (M.sum N).components_le
    · intro x; cases x with
      | inl x => exact congrArg Sum.inl (Quotient.sound (M.face_le_components SameCycle.rfl.apply_right))
      | inr x => exact congrArg Sum.inr (Quotient.sound (N.face_le_components SameCycle.rfl.apply_right))
    · intro x; cases x with
      | inl x => exact congrArg Sum.inl (Quotient.sound (M.edge_le_components SameCycle.rfl.apply_right))
      | inr x => exact congrArg Sum.inr (Quotient.sound (N.edge_le_components SameCycle.rfl.apply_right))
  intro x y
  refine ⟨fun h => hk h,?_⟩
  cases x with
  | inl x => cases y with
    | inl y => intro h; exact hleft (Quotient.exact (Sum.inl.inj h))
    | inr y => intro h; exact False.elim (Sum.inl_ne_inr (by exact h))
  | inr x => cases y with
    | inl y => intro h; exact False.elim (Sum.inr_ne_inl (by exact h))
    | inr y => intro h; exact hright (Quotient.exact (Sum.inr.inj h))

omit [DecidableEq D] [DecidableEq E] in
lemma sum_components_card : Nat.card (Quotient (M.sum N).components) =
    Nat.card (Quotient M.components) + Nat.card (Quotient N.components) := by
  rw [card_quotient_of_classifier _ (M.sumClassifier N) (M.sum_components N) ?_,Nat.card_sum]
  intro z; cases z with
  | inl z => obtain ⟨x,rfl⟩ := Quotient.exists_rep z; exact ⟨Sum.inl x,rfl⟩
  | inr z => obtain ⟨x,rfl⟩ := Quotient.exists_rep z; exact ⟨Sum.inr x,rfl⟩

omit [DecidableEq D] [DecidableEq E] in
lemma sum_not_components (x : D) (y : E) : ¬ (M.sum N).components (Sum.inl x) (Sum.inr y) := by
  rw [M.sum_components N]
  exact Sum.inl_ne_inr

lemma sum_euler : (M.sum N).euler = M.euler + N.euler := by
  obtain ⟨n,hn⟩ := M.card_darts_even
  obtain ⟨m,hm⟩ := N.card_darts_even
  rw [euler,euler,euler,sum_vertex,cycles_sum]
  change cycles M.vertex + cycles N.vertex + cycles (Equiv.sumCongr M.face N.face) - _ = _
  rw [cycles_sum,Fintype.card_sum,Nat.cast_add]
  omega

theorem sum_genusZero (hM : M.GenusZero) (hN : N.GenusZero) : (M.sum N).GenusZero := by
  change (M.sum N).euler = _
  rw [M.sum_euler N,M.sum_components_card N]
  change M.euler = _ at hM
  change N.euler = _ at hN
  rw [hM,hN,Nat.cast_add,mul_add]

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/DipoleRemove.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D I : Type*}
namespace PictureMap

/-- The darts of the two particular face occurrences being cancelled. -/
def InDipole (a b : I → D) (x : D) : Prop := (∃ i, a i = x) ∨ ∃ i, b i = x

namespace OppositeFaces
variable {f : Perm D} {q : Perm I} {a b : I → D} (h : OppositeFaces f q a b)
include h

lemma range_a_invariant (x : D) : (∃ i, a i = f x) ↔ ∃ i, a i = x := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨q.symm i,f.injective ?_⟩
    rw [h.a_face,q.apply_symm_apply]
    exact hi
  · rintro ⟨i,rfl⟩
    exact ⟨q i,(h.a_face i).symm⟩

lemma range_b_invariant (x : D) : (∃ i, b i = f x) ↔ ∃ i, b i = x := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨q i,f.injective ((h.b_face i).trans hi)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨q.symm i,by simpa only [q.apply_symm_apply] using (h.b_face (q.symm i)).symm⟩

lemma inDipole_face (x : D) : InDipole a b (f x) ↔ InDipole a b x :=
  or_congr (h.range_a_invariant x) (h.range_b_invariant x)

lemma a_sameCycle [Fintype I] (i j : I) : f.SameCycle (a i) (a j) := by
  have hh : SameCycle.setoid q ≤ (SameCycle.setoid f).comap a := by
    apply sameCycle_le_of_apply
    intro k
    change f.SameCycle (a k) (a (q k))
    rw [← h.a_face]
    exact SameCycle.rfl.apply_right
  exact hh (h.cyclic i j)

lemma b_sameCycle [Fintype I] (i j : I) : f.SameCycle (b i) (b j) := by
  have hh : SameCycle.setoid q ≤ (SameCycle.setoid f).comap b := by
    apply sameCycle_le_of_apply
    intro k
    change f.SameCycle (b k) (b (q k))
    rw [← h.b_face]
    exact SameCycle.rfl.apply_left
  exact hh (h.cyclic i j)

lemma not_sameCycle_ab [Fintype D] (i j : I) : ¬ f.SameCycle (a i) (b j) := by
  intro hab
  have hh := invariant_of_sameCycle (P := fun x => ∃ i, a i = x) f h.range_a_invariant hab
  obtain ⟨k,hk⟩ := hh.mp ⟨i,rfl⟩
  exact h.disjoint k j hk

/-- Exactly the two face classes, not an arbitrary assumed two-cell subset. -/
def dipoleClassesEquiv [Fintype D] [Fintype I] (i₀ : I) : Bool ≃
    Quotient ((SameCycle.setoid f).comap (Subtype.val : {x // InDipole a b x} → D)) := by
  let g : Bool → Quotient ((SameCycle.setoid f).comap (Subtype.val : {x // InDipole a b x} → D)) :=
    fun t => if t then Quotient.mk _ ⟨b i₀,Or.inr ⟨i₀,rfl⟩⟩ else Quotient.mk _ ⟨a i₀,Or.inl ⟨i₀,rfl⟩⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y hxy
    cases x <;> cases y
    · rfl
    · exact False.elim (h.not_sameCycle_ab i₀ i₀ (Quotient.exact hxy))
    · exact False.elim (h.not_sameCycle_ab i₀ i₀ (Quotient.exact hxy.symm))
    · rfl
  · intro x
    induction x using Quotient.inductionOn with
    | h x =>
      rcases x.property with ⟨i,hi⟩ | ⟨i,hi⟩
      · refine ⟨false,Quotient.sound ?_⟩
        change f.SameCycle (a i₀) x.val
        rw [← hi]
        exact h.a_sameCycle i₀ i
      · refine ⟨true,Quotient.sound ?_⟩
        change f.SameCycle (b i₀) x.val
        rw [← hi]
        exact h.b_sameCycle i₀ i

lemma cycles_dipole [DecidableEq D] [Fintype D] [Fintype I] (i₀ : I) :
    cycles (f.subtypePerm h.inDipole_face) = 2 := by
  rw [cycles_eq_card_classes]
  have he : Nat.card (Quotient (SameCycle.setoid (f.subtypePerm h.inDipole_face))) =
      Nat.card (Quotient ((SameCycle.setoid f).comap (Subtype.val : {x // InDipole a b x} → D))) :=
    Nat.card_congr (Quotient.congrRight (sameCycle_subtypePerm_iff f h.inDipole_face))
  rw [he,← Nat.card_congr (h.dipoleClassesEquiv i₀)]
  norm_num

end OppositeFaces
variable (M : PictureMap D) {q : Perm I} {a b : I → D}

lemma inDipole_edge (hp : ∀ i, M.edge (a i) = b i) (x : D) :
    InDipole a b (M.edge x) ↔ InDipole a b x := by
  have hfwd : ∀ x, InDipole a b x → InDipole a b (M.edge x) := by
    intro x hx
    rcases hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact Or.inr ⟨i,(hp i).symm⟩
    · exact Or.inl ⟨i,(M.paired_reverse (hp i)).symm⟩
  constructor
  · intro hx
    simpa only [M.edge_edge] using hfwd (M.edge x) hx
  · exact hfwd x

/-- Delete the isolated dipole; every unremoved face and dart retains its
original index, and every surviving side pairing is unchanged. -/
def removeDipole (hF : OppositeFaces M.face q a b) (hp : ∀ i, M.edge (a i) = b i) :
    PictureMap {x : D // ¬ InDipole a b x} :=
  M.restrict _ (fun x => not_congr (hF.inDipole_face x)) (fun x => not_congr (M.inDipole_edge hp x))

lemma removeDipole_genusZero [DecidableEq D] [Fintype D]
    (hF : OppositeFaces M.face q a b) (hp : ∀ i, M.edge (a i) = b i)
    (hG : M.GenusZero) : (M.removeDipole hF hp).GenusZero := by
  classical
  convert M.restrict_genusZero (fun x => ¬ InDipole a b x) hG
    (fun x => not_congr (hF.inDipole_face x))
    (fun x => not_congr (M.inDipole_edge hp x)) using 1
  rfl

lemma removeDipole_faces [DecidableEq D] [Fintype D] [Fintype I]
    (hF : OppositeFaces M.face q a b) (hp : ∀ i, M.edge (a i) = b i) (i₀ : I) :
    cycles (M.removeDipole hF hp).face = cycles M.face - 2 := by
  have hh := cycles_subtype_split M.face hF.inDipole_face
  rw [hF.cycles_dipole i₀] at hh
  change cycles (M.face.subtypePerm (fun x => not_congr (hF.inDipole_face x))) = _
  omega

lemma restrict_respects {L V : Type*} {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) (P : D → Prop)
    (hf : ∀ x, P (M.face x) ↔ P x) (he : ∀ x, P (M.edge x) ↔ P x) :
    (M.restrict P hf he).Respects (label ∘ Subtype.val) start rev := by
  constructor
  · intro x; exact hM.1 x.val
  · intro x; exact hM.2 x.val

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/EdgeMergeComponents.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap
variable {M : PictureMap D} {a b : D} (h : M.MergeSide a b)
namespace MergeSide
include h

lemma old_face_le_crossed : SameCycle.setoid M.face ≤ SameCycle.setoid (M.face * swap a b) := by
  have hab : (M.face * swap a b).SameCycle a b := sameCycle_after_swap_right M.face h.distinct_faces
  apply sameCycle_le_of_apply
  intro x
  have ht := sameCycle_swap_le (s := SameCycle.setoid (M.face * swap a b)) hab (SameCycle.rfl (x := x)).apply_right
  have hf := (SameCycle.rfl (f := M.face * swap a b) (x := swap a b x)).apply_right
  have he : (M.face * swap a b) (swap a b x) = M.face x := by simp
  rw [he] at hf
  exact ht.trans hf

lemma crossed_le_components : SameCycle.setoid (M.face * swap a b) ≤ M.components := by
  apply sameCycle_mul_le M.face_le_components
  apply sameCycle_swap_le
  rw [← h.paired]
  exact M.edge_le_components SameCycle.rfl.apply_right

def representative (x : D) : {x // OffPair a b x} :=
  if hx : OffPair a b x then ⟨x,hx⟩ else
    ⟨M.face a,h.left_nonmonogon,h.face_left_ne_right⟩

omit [DecidableEq D] [Fintype D] in
lemma representative_kept (x : {x // OffPair a b x}) : h.representative x.val = x := by
  simp only [representative,dite_eq_left x.property]
omit [DecidableEq D] [Fintype D] in
lemma representative_a : h.representative a = ⟨M.face a,h.left_nonmonogon,h.face_left_ne_right⟩ := by
  simp [representative,OffPair]
omit [DecidableEq D] [Fintype D] in
lemma representative_b : h.representative b = ⟨M.face a,h.left_nonmonogon,h.face_left_ne_right⟩ := by
  simp [representative,OffPair]

lemma representative_crossed (x : D) :
    (M.face * swap a b).SameCycle x (h.representative x).val := by
  by_cases hx : OffPair a b x
  · simp only [representative,dite_eq_left hx]; exact SameCycle.rfl
  · have hh : x = a ∨ x = b := by unfold OffPair at hx; tauto
    rcases hh with rfl|rfl
    · rw [h.representative_a]
      exact h.old_face_le_crossed SameCycle.rfl.apply_right
    · rw [h.representative_b]
      exact (sameCycle_after_swap_right M.face h.distinct_faces).symm.trans
        (h.old_face_le_crossed SameCycle.rfl.apply_right)

lemma representative_face (x : D) :
    (M.mergeEdge h).face.SameCycle (h.representative x) (h.representative (M.face x)) := by
  change (erasePair (M.face * swap a b) h.ne).SameCycle _ _
  rw [erasePair_orbits]
  exact (h.representative_crossed x).symm.trans
    ((h.old_face_le_crossed SameCycle.rfl.apply_right).trans (h.representative_crossed (M.face x)))

omit [Fintype D] in
lemma representative_edge (x : D) :
    (M.mergeEdge h).components (h.representative x) (h.representative (M.edge x)) := by
  by_cases hx : OffPair a b x
  · have he := (h.edge_invariant x).mpr hx
    have hr : h.representative (M.edge x) = (M.mergeEdge h).edge (h.representative x) := by
      apply Subtype.ext
      simp only [representative,dite_eq_left hx,dite_eq_left he,mergeEdge,subtypePerm_apply]
    rw [hr]
    exact (M.mergeEdge h).edge_le_components SameCycle.rfl.apply_right
  · have hh : x = a ∨ x = b := by unfold OffPair at hx; tauto
    rcases hh with rfl|rfl
    · rw [h.paired,h.representative_a,h.representative_b]
      try exact (M.mergeEdge h).components.refl' _
    · rw [h.paired_back,h.representative_a,h.representative_b]
      try exact (M.mergeEdge h).components.refl' _

lemma retained_components :
    (M.mergeEdge h).components ≤ M.components.comap (Subtype.val : {x // OffPair a b x} → D) := by
  apply (M.mergeEdge h).components_le
  · intro x
    apply h.crossed_le_components
    apply (erasePair_orbits (M.face * swap a b) h.ne x ((M.mergeEdge h).face x)).mp
    exact SameCycle.rfl.apply_right
  · intro x
    exact M.edge_le_components (SameCycle.rfl (x := x.val)).apply_right

/-- No component is created or lost by deleting a common side of distinct
faces, even when their boundaries also touch elsewhere. -/
theorem component_card : Nat.card (Quotient (M.mergeEdge h).components) = Nat.card (Quotient M.components) := by
  let N := M.mergeEdge h
  let j : D → Quotient N.components := fun x => Quotient.mk _ (h.representative x)
  have hforward : M.components ≤ Setoid.ker j := by
    apply M.components_le
    · intro x
      exact Quotient.sound (N.face_le_components (h.representative_face x))
    · intro x
      exact Quotient.sound (h.representative_edge x)
  have hrel (x y : D) : M.components x y ↔ j x = j y := by
    constructor
    · intro hh; exact hforward hh
    · intro he
      have hn : N.components (h.representative x) (h.representative y) := Quotient.exact he
      have hh := h.retained_components hn
      exact M.components.trans' (h.crossed_le_components (h.representative_crossed x))
        (M.components.trans' hh (M.components.symm' (h.crossed_le_components (h.representative_crossed y))))
  have hj : Function.Surjective j := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      refine ⟨x.val,?_⟩
      change Quotient.mk N.components (h.representative x.val) = Quotient.mk N.components x
      rw [h.representative_kept]
  exact (card_quotient_of_classifier M.components j hrel hj).symm
end MergeSide

/-- The connected edge-cancellation surgery preserves literal genus zero
and removes exactly one face and two darts. -/
theorem mergeEdge_genusZero (hG : M.GenusZero) : (M.mergeEdge h).GenusZero := by
  change (M.mergeEdge h).euler = _
  rw [M.mergeEdge_euler h,h.component_card]
  exact hG

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/DipoleStepChain.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D I A : Type*} [Fintype D] [Fintype I]
  [AddCommMonoid A]
namespace PictureMap

/-- Corner-wise version of signed dipole-chain preservation. It allows the
coefficient of a frozen face to be carried at one indexed corner and the
coefficients of top elementary cone triangles at individual macro steps. -/
lemma sum_not_inDipole {f : Perm D} {q : Perm I} {a b : I → D}
    (hF : OppositeFaces f q a b) (w : D → A) (hw : ∀ i, w (a i) + w (b i) = 0) :
    ∑ x : {x : D // ¬ InDipole a b x}, w x.val = ∑ x : D, w x := by
  classical
  let j : I ⊕ I → {x : D // InDipole a b x} :=
    fun x => match x with
      | .inl i => ⟨a i,Or.inl ⟨i,rfl⟩⟩
      | .inr i => ⟨b i,Or.inr ⟨i,rfl⟩⟩
  have hj : Function.Bijective j := by
    constructor
    · intro x y h
      have hh := congrArg Subtype.val h
      cases x with
      | inl i => cases y with
        | inl k => exact congrArg Sum.inl (hF.a_inj hh)
        | inr k => exact False.elim (hF.disjoint i k hh)
      | inr i => cases y with
        | inl k => exact False.elim (hF.disjoint k i hh.symm)
        | inr k => exact congrArg Sum.inr (hF.b_inj hh)
    · intro x
      rcases x.property with ⟨i,hi⟩ | ⟨i,hi⟩
      · exact ⟨.inl i,Subtype.ext hi⟩
      · exact ⟨.inr i,Subtype.ext hi⟩
  have hz : ∑ x : {x : D // InDipole a b x}, w x.val = 0 := by
    rw [← Equiv.sum_comp (Equiv.ofBijective j hj)]
    simp only [Equiv.ofBijective_apply,Fintype.sum_sum_type,j]
    rw [← Finset.sum_add_distrib]
    simp only [hw,Finset.sum_const_zero]
  have hh := Fintype.sum_subtype_add_sum_subtype (InDipole a b) w
  rw [hz,zero_add] at hh
  exact hh

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end
