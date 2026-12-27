-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.PathInSet

-- OAI/Geometry/HyperbolicGroups/PictureEuler.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D] [Fintype D]

namespace PictureMap
variable (M : PictureMap D)

/-- Connected components of the actual polygon identifications on darts. -/
def components : Setoid D := SameCycle.setoid M.vertex ⊔ SameCycle.setoid M.edge

omit [DecidableEq D] [Fintype D] in
lemma vertex_le_components : SameCycle.setoid M.vertex ≤ M.components := le_sup_left
omit [DecidableEq D] [Fintype D] in
lemma edge_le_components : SameCycle.setoid M.edge ≤ M.components := le_sup_right

omit [DecidableEq D] in
lemma face_le_components : SameCycle.setoid M.face ≤ M.components := by
  have h := sameCycle_mul_le M.vertex_le_components M.edge_le_components
  have he : M.vertex * M.edge = M.face := by
    rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rwa [he] at h

omit [DecidableEq D] in
lemma components_le {s : Setoid D}
    (hf : ∀ x, s x (M.face x)) (he : ∀ x, s x (M.edge x)) : M.components ≤ s := by
  apply sup_le
  · exact sameCycle_mul_le (sameCycle_le_of_apply hf) (sameCycle_le_of_apply he)
  · exact sameCycle_le_of_apply he

/-- Euler's upper bound for every finite oriented side-pairing, without
assuming a drawing or the surface classification theorem. -/
theorem euler_le : M.euler ≤ 2 * (Nat.card (Quotient M.components) : ℤ) := by
  classical
  obtain ⟨l,hl,hcard,hpairs⟩ := involution_pairs M.edge M.edge_sq
  have hsupp : M.edge.support = Finset.univ := by
    ext x
    simp [mem_support,M.edge_ne]
  rw [hsupp,Finset.card_univ] at hcard
  have hprod : swaps l = M.edge := hl
  have hc : joins (SameCycle.setoid M.vertex) l = M.components := by
    apply le_antisymm
    · apply joins_le _ _ _ M.vertex_le_components
      intro ab hab
      apply M.edge_le_components
      rw [← (hpairs ab hab).2]
      exact SameCycle.rfl.apply_right
    · apply sup_le
      · exact le_joins _ _
      · have h1 : SameCycle.setoid (1 : Perm D) ≤ SameCycle.setoid M.vertex := by
          intro a b hab
          exact (hab.eq_of_left rfl).sameCycle M.vertex
        have h := sameCycle_joins h1 l
        simpa only [one_mul,hprod] using h
  have h := potential_list (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl l
  rw [hc,hprod] at h
  have he : M.vertex * M.edge = M.face := by rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rw [he,← cycles_eq_card_classes M.vertex] at h
  have hn : (Fintype.card D : ℤ) = 2 * (l.length : ℤ) := by exact_mod_cast hcard.symm
  have heuler : M.euler = cycles M.vertex + cycles M.face - l.length := by
    rw [euler,hn]
    omega
  rw [heuler]
  omega

/-- Combinatorial genus zero, expressed directly on the actual side-pairing.
This definition neither asserts nor replaces a topological realization. -/
def GenusZero : Prop := M.euler = 2 * (Nat.card (Quotient M.components) : ℤ)

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PictureGenus.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma sameCycle_after_swap_right (p : Perm D) {a b : D}
    (h : ¬ p.SameCycle a b) : (p * swap a b).SameCycle a b := by
  by_contra hn
  have h1 := cycles_merge_right p h
  have h2 := cycles_merge_right (p * swap a b) hn
  simp only [mul_assoc,swap_mul_self,mul_one] at h2
  omega

namespace PictureMap
variable (M : PictureMap D)

lemma components_le_glue_switch (a b : D) :
    M.components ≤ glue (M.switch a b).components a b := by
  let s := glue (M.switch a b).components a b
  have hs : (M.switch a b).components ≤ s := le_glue _ _ _
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le (glue_pair _ a b) SameCycle.rfl.apply_right
  apply M.components_le
  · intro x
    exact hs ((M.switch a b).face_le_components SameCycle.rfl.apply_right)
  · intro x
    have hx := hs ((M.switch a b).edge_le_components (SameCycle.rfl (x := swap a b x)).apply_right)
    have hh := s.trans' (ht x) (s.trans' hx (ht ((M.switch a b).edge (swap a b x))))
    simpa only [switch,mul_apply,swap_apply_self] using hh

lemma switch_components_le_glue (a b : D) :
    (M.switch a b).components ≤ glue M.components a b := by
  let s := glue M.components a b
  have hs : M.components ≤ s := le_glue _ _ _
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le (glue_pair _ a b) SameCycle.rfl.apply_right
  apply (M.switch a b).components_le
  · intro x
    exact hs (M.face_le_components SameCycle.rfl.apply_right)
  · intro x
    have hx := hs (M.edge_le_components (SameCycle.rfl (x := swap a b x)).apply_right)
    exact s.trans' (ht x) (s.trans' hx (ht (M.edge (swap a b x))))

/-- Restoring a single connection between the two new apex instances recovers
exactly the previous surface components. In particular a switch can split
only the affected component, into at most two components. -/
theorem switch_components_glue (a b : D) (hv : M.vertex.SameCycle a b) :
    glue (M.switch a b).components a b = M.components := by
  have hab : M.components a b := M.vertex_le_components hv
  have hnew : (M.switch a b).components ≤ M.components := by
    have h := M.switch_components_le_glue a b
    rwa [glue_eq_of_rel _ _ _ hab] at h
  exact le_antisymm (glue_le _ _ _ hnew hab) (M.components_le_glue_switch a b)

theorem switch_components_card (a b : D) (hv : M.vertex.SameCycle a b) :
    (Nat.card (Quotient (M.switch a b).components) : ℤ) =
      Nat.card (Quotient M.components) +
        if (M.switch a b).components a b then 0 else 1 := by
  have h := card_glue (M.switch a b).components a b
  rw [M.switch_components_glue a b hv] at h
  omega

omit [Fintype D] in
lemma switch_edge_a (a b : D)
    (hfar : ¬ M.vertex.SameCycle a (M.edge b)) :
    (M.switch a b).edge a = M.edge b := by
  have ha : M.edge b ≠ a := fun he => hfar (he.symm.sameCycle M.vertex)
  simp only [switch,mul_apply,swap_apply_left,
    swap_apply_of_ne_of_ne ha (M.edge_ne b)]

omit [Fintype D] in
lemma switch_edge_b (a b : D) (hv : M.vertex.SameCycle a b)
    (hfar : ¬ M.vertex.SameCycle a (M.edge a)) :
    (M.switch a b).edge b = M.edge a := by
  have hb : M.edge a ≠ b := fun he => hfar (he.symm ▸ hv)
  simp only [switch,mul_apply,swap_apply_right,
    swap_apply_of_ne_of_ne (M.edge_ne a) hb]

/-- When the far vertices were distinct, their merged link still joins both
switched edges. Thus no component is split in this case. -/
theorem switch_components_eq_of_far_distinct (a b : D)
    (hv : M.vertex.SameCycle a b)
    (hfar₁ : ¬ M.vertex.SameCycle a (M.edge a))
    (hfar₂ : ¬ M.vertex.SameCycle a (M.edge b))
    (hne : ¬ M.vertex.SameCycle (M.edge a) (M.edge b)) :
    (M.switch a b).components = M.components := by
  let q := M.vertex * swap (M.edge a) (M.edge b)
  have hq : q.SameCycle (M.edge a) (M.edge b) := sameCycle_after_swap_right _ hne
  have hqab : q.SameCycle a b := (sameCycle_right_swap_away _ hfar₁ hfar₂).mpr hv
  have hqa : ¬ q.SameCycle (M.edge a) a := fun h =>
    hfar₁ ((sameCycle_right_swap_away _ hfar₁ hfar₂).mp h.symm)
  have hqb : ¬ q.SameCycle (M.edge a) b := fun h => hqa (h.trans hqab.symm)
  have hnew : (M.switch a b).vertex.SameCycle (M.edge a) (M.edge b) := by
    rw [M.vertex_switch]
    exact (sameCycle_right_swap_away q hqa hqb).mpr hq
  have ha : (M.switch a b).components a (M.edge b) := by
    rw [← M.switch_edge_a a b hfar₂]
    exact (M.switch a b).edge_le_components SameCycle.rfl.apply_right
  have hb : (M.switch a b).components b (M.edge a) := by
    rw [← M.switch_edge_b a b hv hfar₁]
    exact (M.switch a b).edge_le_components SameCycle.rfl.apply_right
  have hab : (M.switch a b).components a b :=
    (M.switch a b).components.trans' ha
      ((M.switch a b).components.trans' ((M.switch a b).vertex_le_components hnew.symm)
        ((M.switch a b).components.symm' hb))
  have h := M.switch_components_glue a b hv
  rwa [glue_eq_of_rel _ _ _ hab] at h

/-- Genus-zero preservation under radial-label normalization.
Counts refer to actual permutation cycles and their actual
component quotient; Euler's bound was proved without surface classification. -/
theorem switch_genusZero (hM : M.GenusZero) (a b : D) (hab : a ≠ b)
    (hv : M.vertex.SameCycle a b)
    (hfar₁ : ¬ M.vertex.SameCycle a (M.edge a))
    (hfar₂ : ¬ M.vertex.SameCycle a (M.edge b)) : (M.switch a b).GenusZero := by
  have hE := M.switch_euler a b hab hv hfar₁ hfar₂
  change M.euler = _ at hM
  change (M.switch a b).euler = _
  by_cases hf : M.vertex.SameCycle (M.edge a) (M.edge b)
  · rw [ite_eq_left hf,hM] at hE
    have hC := M.switch_components_card a b hv
    have hbound := (M.switch a b).euler_le
    split_ifs at hC <;> omega
  · rw [ite_eq_right hf,hM] at hE
    rw [M.switch_components_eq_of_far_distinct a b hv hfar₁ hfar₂ hf]
    omega

/-- In the same-far-vertex case there are exactly TWO descendants of the old
component (globally, the component count increases by one). -/
theorem switch_card_of_far_same (hM : M.GenusZero) (a b : D) (hab : a ≠ b)
    (hv : M.vertex.SameCycle a b)
    (hfar₁ : ¬ M.vertex.SameCycle a (M.edge a))
    (hfar₂ : ¬ M.vertex.SameCycle a (M.edge b))
    (hf : M.vertex.SameCycle (M.edge a) (M.edge b)) :
    Nat.card (Quotient (M.switch a b).components) = Nat.card (Quotient M.components) + 1 := by
  have hG := M.switch_genusZero hM a b hab hv hfar₁ hfar₂
  have hE := M.switch_euler a b hab hv hfar₁ hfar₂
  rw [ite_eq_left hf] at hE
  change M.euler = _ at hM
  change (M.switch a b).euler = _ at hG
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

-- OAI/Geometry/HyperbolicGroups/FaceSplice.lean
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
variable (M : PictureMap D)

/-- Splicing oriented boundary polygons at their outgoing corners. This is
connected sum at the outside faces when the two corners are in distinct
components; no edge or side map is changed. -/
def splice (a b : D) : PictureMap D where
  face := M.face * swap a b
  edge := M.edge
  edge_sq := M.edge_sq
  edge_ne := M.edge_ne

omit [Fintype D] in
lemma splice_vertex (a b : D) :
    (M.splice a b).vertex = M.vertex * swap (M.edge a) (M.edge b) := by
  rw [vertex,splice,vertex]
  have h : swap a b * M.edge = M.edge * swap (M.edge a) (M.edge b) := by
    rw [mul_swap_eq_swap_mul,M.edge_edge,M.edge_edge]
  rw [mul_assoc,h,← mul_assoc]

lemma splice_components_le (a b : D) :
    (M.splice a b).components ≤ glue M.components a b := by
  let s := glue M.components a b
  have hs : M.components ≤ s := le_glue _ _ _
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le (glue_pair _ a b) SameCycle.rfl.apply_right
  apply (M.splice a b).components_le
  · intro x
    exact s.trans' (ht x) (hs (M.face_le_components (SameCycle.rfl (x := swap a b x)).apply_right))
  · intro x
    exact hs (M.edge_le_components SameCycle.rfl.apply_right)

lemma components_le_splice (a b : D) (h : (M.splice a b).components a b) :
    M.components ≤ (M.splice a b).components := by
  let s := (M.splice a b).components
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le h SameCycle.rfl.apply_right
  apply M.components_le
  · intro x
    have hf := (M.splice a b).face_le_components (SameCycle.rfl (x := swap a b x)).apply_right
    have he : (M.splice a b).face (swap a b x) = M.face x := by simp [splice]
    rw [he] at hf
    exact s.trans' (ht x) hf
  · intro x
    exact (M.splice a b).edge_le_components SameCycle.rfl.apply_right

/-- Two components are joined, with their actual new component equivalence
exactly the quotient gluing relation. -/
theorem splice_components (a b : D) (h : ¬ M.components a b) :
    (M.splice a b).components = glue M.components a b := by
  have hf : ¬ M.face.SameCycle a b := fun hh => h (M.face_le_components hh)
  have hn : (M.splice a b).components a b :=
    (M.splice a b).face_le_components (sameCycle_after_swap_right M.face hf)
  apply le_antisymm (M.splice_components_le a b)
  exact glue_le _ _ _ (M.components_le_splice a b hn) hn

lemma splice_euler (a b : D) (h : ¬ M.components a b) :
    (M.splice a b).euler + 2 = M.euler := by
  have hf : ¬ M.face.SameCycle a b := fun hh => h (M.face_le_components hh)
  have hv : ¬ M.vertex.SameCycle (M.edge a) (M.edge b) := by
    intro hh
    exact h (M.components.trans' (M.edge_le_components (SameCycle.rfl (x := a)).apply_right)
      (M.components.trans' (M.vertex_le_components hh)
        (M.components.symm' (M.edge_le_components (SameCycle.rfl (x := b)).apply_right))))
  have hF := cycles_merge_right M.face hf
  have hV := cycles_merge_right M.vertex hv
  rw [euler,euler,splice_vertex]
  change cycles (M.vertex * swap (M.edge a) (M.edge b)) + cycles (M.face * swap a b) - _ + 2 = _
  omega

/-- Joining two genus-zero components along the outside face preserves genus
zero. This is the finite combinatorial gluing used to assemble disk pictures. -/
theorem splice_genusZero (hM : M.GenusZero) (a b : D) (h : ¬ M.components a b) :
    (M.splice a b).GenusZero := by
  have hE := M.splice_euler a b h
  have hC := card_glue M.components a b
  rw [ite_eq_right h] at hC
  rw [← M.splice_components a b h] at hC
  change M.euler = _ at hM
  change (M.splice a b).euler = _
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

-- OAI/Geometry/HyperbolicGroups/FaceSplit.lean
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
variable (M : PictureMap D)

lemma components_le_glue_splice (a b : D) :
    M.components ≤ glue (M.splice a b).components a b := by
  let s := glue (M.splice a b).components a b
  have hs : (M.splice a b).components ≤ s := le_glue _ _ _
  have ht : ∀ x, s x (swap a b x) := fun x =>
    sameCycle_swap_le (glue_pair _ a b) SameCycle.rfl.apply_right
  apply M.components_le
  · intro x
    have hf := hs ((M.splice a b).face_le_components (SameCycle.rfl (x := swap a b x)).apply_right)
    have he : (M.splice a b).face (swap a b x) = M.face x := by simp [splice]
    rw [he] at hf
    exact s.trans' (ht x) hf
  · intro x
    exact hs ((M.splice a b).edge_le_components SameCycle.rfl.apply_right)

lemma split_components_glue (a b : D) (hf : M.face.SameCycle a b) :
    glue (M.splice a b).components a b = M.components := by
  have hab : M.components a b := M.face_le_components hf
  have hnew : (M.splice a b).components ≤ M.components := by
    have h := M.splice_components_le a b
    rwa [glue_eq_of_rel _ _ _ hab] at h
  exact le_antisymm (glue_le _ _ _ hnew hab) (M.components_le_glue_splice a b)

lemma split_components_card (a b : D) (hf : M.face.SameCycle a b) :
    (Nat.card (Quotient (M.splice a b).components) : ℤ) =
      Nat.card (Quotient M.components) +
        if (M.splice a b).components a b then 0 else 1 := by
  have h := card_glue (M.splice a b).components a b
  rw [M.split_components_glue a b hf] at h
  omega

/-- Split a face at ANY two of its corners, identifying their endpoint
regions. Neither an embedded boundary nor distinct source endpoints is
required. If the endpoints were already equal the affected sphere can
split into two; otherwise the number of components is unchanged. -/
theorem split_genusZero (hM : M.GenusZero) (a b : D)
    (hne : a ≠ b) (hf : M.face.SameCycle a b) : (M.splice a b).GenusZero := by
  have hF := cycles_split_right M.face hne hf
  have hC := M.split_components_card a b hf
  have hV := M.splice_vertex a b
  change M.euler = _ at hM
  change (M.splice a b).euler = _
  by_cases hv : M.vertex.SameCycle (M.edge a) (M.edge b)
  · have hc := cycles_split_right M.vertex (M.edge.injective.ne hne) hv
    have hE : (M.splice a b).euler = M.euler + 2 := by
      rw [euler,euler,hV]
      change cycles (M.vertex * swap (M.edge a) (M.edge b)) + cycles (M.face * swap a b) - _ = _
      rw [hc,hF]; ring
    have he := (M.splice a b).euler_le
    split_ifs at hC <;> omega
  · have hc := cycles_merge_right M.vertex hv
    have hE : (M.splice a b).euler = M.euler := by
      rw [euler,euler,hV]
      change cycles (M.vertex * swap (M.edge a) (M.edge b)) + cycles (M.face * swap a b) - _ = _
      omega
    have hv' : (M.splice a b).vertex.SameCycle (M.edge a) (M.edge b) := by
      rw [hV]
      exact sameCycle_after_swap_right M.vertex hv
    have hsame : (M.splice a b).components a b := by
      apply (M.splice a b).components.trans' ((M.splice a b).edge_le_components (SameCycle.rfl (x := a)).apply_right)
      exact (M.splice a b).components.trans' ((M.splice a b).vertex_le_components hv')
        ((M.splice a b).components.symm' ((M.splice a b).edge_le_components (SameCycle.rfl (x := b)).apply_right))
    rw [ite_eq_left hsame] at hC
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

-- OAI/Geometry/HyperbolicGroups/MappedPicture.lean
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

omit [DecidableEq D] [Fintype D] in
@[ext] lemma ext {M N : PictureMap D} (hf : M.face = N.face) (he : M.edge = N.edge) : M = N := by
  cases M
  cases N
  cases hf
  cases he
  rfl

instance : Finite (PictureMap D) :=
  Finite.of_injective (fun M : PictureMap D => (M.face,M.edge))
    (fun _ _ h => PictureMap.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

variable {L V : Type*}

/-- Literal oriented-edge and vertex labels into any target one-skeleton.
The vertex label of a dart is the initial vertex of its oriented edge label.
No filling or normal-form conclusion is included in this compatibility. -/
def Respects (M : PictureMap D) (label : D → L) (start : L → V) (rev : L → L) : Prop :=
  (∀ d, start (label (M.vertex d)) = start (label d)) ∧
    ∀ d, label (M.edge d) = rev (label d)

omit [Fintype D] in
lemma switch_respects {M : PictureMap D} {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) {a b : D} (hab : label a = label b) :
    (M.switch a b).Respects label start rev := by
  constructor
  · intro x
    have hfar : start (label (M.edge a)) = start (label (M.edge b)) := by
      rw [hM.2 a,hM.2 b,hab]
    have hnear : start (label a) = start (label b) := congrArg start hab
    rw [M.vertex_switch]
    simp only [mul_apply,hM.1]
    change (start ∘ label) (swap (M.edge a) (M.edge b) (swap a b x)) = (start ∘ label) x
    rw [Equiv.apply_swap_eq_self (v := start ∘ label) hfar,
      Equiv.apply_swap_eq_self (v := start ∘ label) hnear]
  · intro x
    change label (swap a b (M.edge (swap a b x))) = rev (label x)
    rw [Equiv.apply_swap_eq_self hab,hM.2,Equiv.apply_swap_eq_self hab]

/-- A finite normalizing producer for radial labels on actual side-pairings.
The same darts, face cycles and mapped oriented edge labels are retained.
Thus all face maps/lifted face chains remain unchanged. Genus zero is retained
by the checked switch theorem, not assumed of the output.

`radial` is the target incidence fact: every edge starting at an apex ends at
an ordinary vertex. The conclusion says each outgoing radial label occurs
at most once in each actual apex vertex-link cycle. -/
theorem normalize_radial {M : PictureMap D} {label : D → L} {start : L → V} {rev : L → L}
    (isApex : V → Bool) (hM : M.Respects label start rev) (hG : M.GenusZero)
    (radial : ∀ d, isApex (start (label d)) = true →
      isApex (start (rev (label d))) = false) :
    ∃ N : PictureMap D, N.face = M.face ∧ N.Respects label start rev ∧ N.GenusZero ∧
      ∀ a b, isApex (start (label a)) = true → N.vertex.SameCycle a b →
        label a = label b → a = b := by
  classical
  let c : D → Bool := fun d => isApex (start (label d))
  let good : PictureMap D → Prop := fun N => N.face = M.face ∧ N.Respects label start rev ∧ N.GenusZero
  let := Fintype.ofFinite (PictureMap D)
  let s := Finset.univ.filter good
  have hm : M ∈ s := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨rfl,hM,hG⟩
  obtain ⟨N,hN,hmax⟩ := s.exists_max_image (fun N => N.apexCount c) ⟨M,hm⟩
  have hn : good N := (Finset.mem_filter.mp hN).2
  refine ⟨N,hn.1,hn.2.1,hn.2.2,?_⟩
  intro a b ha hv hl
  by_contra hne
  have hc : ∀ x, c (N.vertex x) = c x := fun x => congrArg isApex (hn.2.1.1 x)
  have hb : c b = true := by change isApex (start (label b)) = true; rw [← hl]; exact ha
  have hfa : c (N.edge a) = false := by
    change isApex (start (label (N.edge a))) = false
    rw [hn.2.1.2 a]
    exact radial a ha
  have hfb : c (N.edge b) = false := by
    change isApex (start (label (N.edge b))) = false
    rw [hn.2.1.2 b]
    exact radial b hb
  have hs : good (N.switch a b) := ⟨hn.1,switch_respects hn.2.1 hl,
    N.switch_genusZero hn.2.2 a b hne hv
      (N.radial_far c hc ha hfa) (N.radial_far c hc ha hfb)⟩
  have hmem : N.switch a b ∈ s := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]; exact hs
  have hbound := hmax (N.switch a b) hmem
  have hinc := N.switch_apexCount c hc hne hv ha hb hfa hfb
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

-- OAI/Geometry/HyperbolicGroups/GeneralSwitch.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]
namespace PictureMap
variable (M : PictureMap D)

lemma switch_opposite (a : D) : M.switch a (M.edge a) = M := by
  refine PictureMap.ext (M := M.switch a (M.edge a)) (N := M) rfl ?_
  change swap a (M.edge a) * M.edge * swap a (M.edge a) = M.edge
  rw [mul_assoc,mul_swap_eq_swap_mul M.edge a (M.edge a),M.edge_edge,swap_comm (M.edge a) a]
  rw [← mul_assoc,swap_mul_self,one_mul]

lemma switch_edge_a_of_ne (a b : D) (hn : M.edge b ≠ a) :
    (M.switch a b).edge a = M.edge b := by
  simp only [switch,mul_apply,swap_apply_left,swap_apply_of_ne_of_ne hn (M.edge_ne b)]

lemma switch_edge_b_of_ne (a b : D) (hn : M.edge a ≠ b) :
    (M.switch a b).edge b = M.edge a := by
  simp only [switch,mul_apply,swap_apply_right,swap_apply_of_ne_of_ne (M.edge_ne a) hn]

lemma vertex_switch_order (a b : D) (hne : b ≠ M.edge a) :
    (M.switch a b).vertex = (M.vertex * swap a b) * swap (M.edge a) (M.edge b) := by
  have hab : a ≠ M.edge b := by
    intro he
    apply hne
    rw [he,M.edge_edge]
  have hdis : (swap (M.edge a) (M.edge b)).Disjoint (swap a b) := by
    apply disjoint_iff_eq_or_eq.mpr
    intro x
    by_cases ha : x = a
    · subst x
      exact Or.inl (swap_apply_of_ne_of_ne (M.edge_ne a).symm hab)
    by_cases hb : x = b
    · subst x
      exact Or.inl (swap_apply_of_ne_of_ne hne (M.edge_ne b).symm)
    exact Or.inr (swap_apply_of_ne_of_ne ha hb)
  rw [M.vertex_switch,mul_assoc,hdis.commute.eq,← mul_assoc]

variable [Fintype D]

/-- Genus-zero is preserved by ANY cross-pairing of two outgoing edges at a
single actual source vertex, even when some far vertex is the same source
vertex. This includes the switches used in elementary disk cancellation.
The radial case is the disjoint-far-vertices special case. -/
theorem switch_genusZero_general (hM : M.GenusZero) (a b : D)
    (hv : M.vertex.SameCycle a b) : (M.switch a b).GenusZero := by
  by_cases heq : a = b
  · subst b
    have hs : M.switch a a = M := by
      apply PictureMap.ext (M := M.switch a a) (N := M) rfl
      change swap a a * M.edge * swap a a = M.edge
      rw [swap_self]
      change (1 : Perm D) * M.edge * 1 = M.edge
      simp only [one_mul,mul_one]
    rwa [hs]
  by_cases hop : b = M.edge a
  · subst b
    rwa [M.switch_opposite]
  have hba : M.edge a ≠ b := Ne.symm hop
  have hab : M.edge b ≠ a := by
    intro he
    apply hop
    have hh := congrArg M.edge he
    simpa only [M.edge_edge] using hh
  let q := M.vertex * swap a b
  have hq : cycles q = cycles M.vertex + 1 := cycles_split_right _ heq hv
  have hnew := M.vertex_switch_order a b hop
  have hC := M.switch_components_card a b hv
  change M.euler = _ at hM
  change (M.switch a b).euler = _
  by_cases hf : q.SameCycle (M.edge a) (M.edge b)
  · have hc := cycles_split_right q (M.edge.injective.ne heq) hf
    have hE : (M.switch a b).euler = M.euler + 2 := by
      simp only [euler,switch_face,hnew]
      change cycles (q * swap (M.edge a) (M.edge b)) + _ - _ = _
      rw [hc,hq]; ring
    have he := (M.switch a b).euler_le
    split_ifs at hC <;> omega
  · have hc := cycles_merge_right q hf
    have hE : (M.switch a b).euler = M.euler := by
      simp only [euler,switch_face,hnew]
      change cycles (q * swap (M.edge a) (M.edge b)) + _ - _ = _
      omega
    have hf' : (M.switch a b).vertex.SameCycle (M.edge a) (M.edge b) := by
      rw [hnew]
      exact sameCycle_after_swap_right q hf
    have h1 : (M.switch a b).components a (M.edge b) := by
      rw [← M.switch_edge_a_of_ne a b hab]
      exact (M.switch a b).edge_le_components SameCycle.rfl.apply_right
    have h2 : (M.switch a b).components b (M.edge a) := by
      rw [← M.switch_edge_b_of_ne a b hba]
      exact (M.switch a b).edge_le_components SameCycle.rfl.apply_right
    have hsame : (M.switch a b).components a b :=
      (M.switch a b).components.trans' h1 ((M.switch a b).components.trans'
        ((M.switch a b).vertex_le_components hf'.symm)
        ((M.switch a b).components.symm' h2))
    rw [ite_eq_left hsame] at hC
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

-- OAI/Geometry/HyperbolicGroups/DipoleSwitch.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D I L V : Type*}
namespace PictureMap

/-- Two oppositely oriented face boundaries, including their particular
cyclic parametrizations. The two occurrences are disjoint, even if the target
cell or some target boundary vertices coincide. -/
structure OppositeFaces (f : Perm D) (q : Perm I) (a b : I → D) : Prop where
  a_inj : Function.Injective a
  b_inj : Function.Injective b
  disjoint : ∀ i j, a i ≠ b j
  a_face : ∀ i, f (a i) = a (q i)
  b_face : ∀ i, f (b (q i)) = b i
  cyclic : ∀ i j, q.SameCycle i j

variable (M : PictureMap D) {q : Perm I} {a b : I → D}

lemma paired_reverse {i : I} (h : M.edge (a i) = b i) : M.edge (b i) = a i := by
  rw [← h,M.edge_edge]

lemma dipole_sameVertex (hF : OppositeFaces M.face q a b) {i : I}
    (hp : M.edge (a i) = b i) :
    M.vertex.SameCycle (a (q i)) (M.edge (b (q i))) := by
  have hy : M.vertex (M.edge (b (q i))) = b i := by
    change M.face (M.edge (M.edge (b (q i)))) = b i
    rw [M.edge_edge,hF.b_face]
  have hx : M.vertex (b i) = a (q i) := by
    change M.face (M.edge (b i)) = a (q i)
    rw [M.paired_reverse hp,hF.a_face]
  have hh : M.vertex.SameCycle (M.edge (b (q i)))
      (M.vertex (M.vertex (M.edge (b (q i))))) := SameCycle.rfl.apply_right.apply_right
  rw [hy,hx] at hh
  exact hh.symm

variable [DecidableEq D]

/-- The elementary cancellation switch pairs the next two boundary sides,
while retaining every already paired side of the two cancellation faces. -/
lemma dipole_switch_pairs (hF : OppositeFaces M.face q a b) (k : I) :
    (M.switch (a k) (M.edge (b k))).edge (a k) = b k ∧
      ∀ j, M.edge (a j) = b j → (M.switch (a k) (M.edge (b k))).edge (a j) = b j := by
  have hnew : (M.switch (a k) (M.edge (b k))).edge (a k) = b k := by
    rw [M.switch_edge_a_of_ne]
    · exact M.edge_edge (b k)
    · rw [M.edge_edge]
      exact (hF.disjoint k k).symm
  refine ⟨hnew,?_⟩
  intro j hj
  by_cases he : j = k
  · simpa only [he] using hnew
  have h₁ : a j ≠ a k := hF.a_inj.ne he
  have h₂ : a j ≠ M.edge (b k) := by
    intro h
    have hh := congrArg M.edge h
    rw [M.edge_edge,hj] at hh
    exact he (hF.b_inj hh)
  have h₃ : b j ≠ a k := (hF.disjoint k j).symm
  have h₄ : b j ≠ M.edge (b k) := by
    intro h
    have hh := congrArg M.edge h
    rw [M.edge_edge,M.paired_reverse hj] at hh
    exact hF.disjoint j k hh
  change swap (a k) (M.edge (b k)) (M.edge (swap (a k) (M.edge (b k)) (a j))) = b j
  rw [swap_apply_of_ne_of_ne h₁ h₂,hj,swap_apply_of_ne_of_ne h₃ h₄]

variable [Fintype D] [Fintype I]

/-- A complete dipole can be separated by finitely many genuine crosswise
side-pairing switches. This is the producer behind cancellation in a minimal
mapped sphere/disk picture. It preserves genus zero, the face permutation and
all original oriented side labels; it does NOT presuppose a normal picture. -/
theorem isolate_dipole (hF : OppositeFaces M.face q a b) (i₀ : I)
    (hseed : M.edge (a i₀) = b i₀) {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) (hG : M.GenusZero)
    (hinv : ∀ l, rev (rev l) = l) (hop : ∀ i, label (b i) = rev (label (a i))) :
    ∃ N : PictureMap D, N.face = M.face ∧ N.Respects label start rev ∧ N.GenusZero ∧
      (∀ i, M.edge (a i) = b i → N.edge (a i) = b i) ∧ ∀ i, N.edge (a i) = b i := by
  classical
  let good : PictureMap D → Prop := fun N => N.face = M.face ∧ N.Respects label start rev ∧
    N.GenusZero ∧ ∀ i, M.edge (a i) = b i → N.edge (a i) = b i
  let paired : PictureMap D → Finset I := fun N => Finset.univ.filter (fun i => N.edge (a i) = b i)
  let := Fintype.ofFinite (PictureMap D)
  let s := Finset.univ.filter good
  have hm : M ∈ s := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨rfl,hM,hG,fun _ h => h⟩
  obtain ⟨N,hN,hmax⟩ := s.exists_max_image (fun N => (paired N).card) ⟨M,hm⟩
  have hn : good N := (Finset.mem_filter.mp hN).2
  have fn : OppositeFaces N.face q a b := by rw [hn.1]; exact hF
  have hadvance : ∀ i, N.edge (a i) = b i → N.edge (a (q i)) = b (q i) := by
    intro i hi
    by_contra hbad
    let T := N.switch (a (q i)) (N.edge (b (q i)))
    have hl : label (a (q i)) = label (N.edge (b (q i))) := by
      rw [hn.2.1.2,hop,hinv]
    have ht : good T := ⟨hn.1,switch_respects hn.2.1 hl,
      N.switch_genusZero_general hn.2.2.1 _ _ (N.dipole_sameVertex fn hi),
      fun j hj => (N.dipole_switch_pairs fn (q i)).2 j (hn.2.2.2 j hj)⟩
    have hsub : paired N ⊆ paired T := by
      intro j hj
      have hj' : N.edge (a j) = b j := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(N.dipole_switch_pairs fn (q i)).2 j hj'⟩
    have hnew : q i ∈ paired T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(N.dipole_switch_pairs fn (q i)).1⟩
    have hold : q i ∉ paired N := by simpa only [paired,Finset.mem_filter,Finset.mem_univ,true_and] using hbad
    have hstrict : paired N ⊂ paired T := lt_of_le_of_ne hsub (fun he => hold (he ▸ hnew))
    have hlt := Finset.card_lt_card hstrict
    have hmem : T ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
    have hle := hmax T hmem
    omega
  refine ⟨N,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,?_⟩
  intro i
  obtain ⟨n,rfl⟩ := (hF.cyclic i₀ i).exists_nat_pow_eq
  induction n with
  | zero => simpa only [pow_zero,one_apply] using hn.2.2.2 i₀ hseed
  | succ n ih =>
      rw [pow_succ',mul_apply]
      exact hadvance _ ih

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/IndexedFace.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

variable {D S : Type*}

/-- An indexed cellular face map. Commutation records EACH indexed side (not
just its edge label); injectivity on a face rules out wrapping a cell twice. -/
structure IndexedFaceMap (f : Perm D) (t : Perm S) (j : D → S) : Prop where
  commute : ∀ x, j (f x) = t (j x)
  injective : ∀ {x y}, f.SameCycle x y → j x = j y → x = y

lemma semiconj_perm_pow {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) (k : ℕ) (x : D) :
    j ((f ^ k) x) = (t ^ k) (j x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',mul_apply,h,ih,pow_succ',mul_apply]

lemma semiconj_perm_inv {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) (x : D) :
    j (f⁻¹ x) = t⁻¹ (j x) := by
  apply t.injective
  simpa only [Perm.inv_def,apply_symm_apply] using (h (f⁻¹ x)).symm

lemma semiconj_perm_zpow {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) (k : ℤ) (x : D) :
    j ((f ^ k) x) = (t ^ k) (j x) := by
  cases k with
  | ofNat k => simpa using semiconj_perm_pow h k x
  | negSucc k =>
    simpa only [zpow_negSucc,inv_pow] using
      semiconj_perm_pow (semiconj_perm_inv h) (k+1) x

lemma semiconj_perm_sameCycle {f : Perm D} {t : Perm S} {j : D → S}
    (h : ∀ x, j (f x) = t (j x)) {a b : D} (hab : f.SameCycle a b) :
    t.SameCycle (j a) (j b) := by
  obtain ⟨k,rfl⟩ := hab
  exact ⟨k,(semiconj_perm_zpow h k a).symm⟩

namespace IndexedFaceMap
variable {f : Perm D} {t : Perm S} {j : D → S} (h : IndexedFaceMap f t j)
include h

/-- Every indexed face maps ONTO its full target side cycle as well. -/
lemma orbit_surjective (a : D) {s : S} (hs : t.SameCycle (j a) s) :
    ∃ b, f.SameCycle a b ∧ j b = s := by
  obtain ⟨k,rfl⟩ := hs
  exact ⟨(f^k) a,SameCycle.rfl.zpow_right,semiconj_perm_zpow h.commute k a⟩

def orbitEquiv (a : D) : {x : D // f.SameCycle a x} ≃ {s : S // t.SameCycle (j a) s} :=
  Equiv.ofBijective (fun x => ⟨j x.val,semiconj_perm_sameCycle h.commute x.property⟩) (by
    constructor
    · intro x y he
      exact Subtype.ext (h.injective (x.property.symm.trans y.property) (congrArg Subtype.val he))
    · intro s
      obtain ⟨b,hb,he⟩ := h.orbit_surjective a s.property
      exact ⟨⟨b,hb⟩,Subtype.ext he⟩)

@[simp] lemma orbitEquiv_val (a : D) (x : {x : D // f.SameCycle a x}) :
    (h.orbitEquiv a x).val = j x.val := rfl

/-- Opposite target sides, including their INDEX, determine opposite complete
source face parametrizations. In particular, this derives cancellation data
from a cellular map rather than taking opposite copies as an extra normality
assumption. Target cycles of opposite orientations are disjoint. -/
theorem opposite_faces [DecidableEq D] [Fintype D]
    (r : Perm S) (hr : r * r = 1)
    (hrev : ∀ s, r (t s) = t⁻¹ (r s))
    (hdisj : ∀ s, ¬ t.SameCycle s (r s))
    (a b : D) (hab : j b = r (j a)) :
    ∃ q : Perm {x : D // f.SameCycle a x},
      ∃ v : {x : D // f.SameCycle a x} → D,
        PictureMap.OppositeFaces f q Subtype.val v ∧
        v ⟨a,SameCycle.rfl⟩ = b ∧ ∀ x, j (v x) = r (j x.val) := by
  classical
  let I := {x : D // f.SameCycle a x}
  let q : Perm I := f.subtypePerm (fun x => sameCycle_apply_right)
  have hr' (s : S) : r (r s) = s := congrArg (fun p : Perm S => p s) hr
  have hv (x : I) : ∃ y, f.SameCycle b y ∧ j y = r (j x.val) := by
    apply h.orbit_surjective b
    rw [hab]
    exact (semiconj_perm_sameCycle hrev
      (semiconj_perm_sameCycle h.commute x.property)).of_inv
  let v : I → D := fun x => (hv x).choose
  have v_cycle (x : I) : f.SameCycle b (v x) := (hv x).choose_spec.1
  have v_map (x : I) : j (v x) = r (j x.val) := (hv x).choose_spec.2
  have v_inj : Function.Injective v := by
    intro x y he
    apply Subtype.ext
    apply h.injective (x.property.symm.trans y.property)
    apply r.injective
    rw [← v_map,← v_map,he]
  have v_disj (x y : I) : x.val ≠ v y := by
    intro he
    have hc : f.SameCycle a b := x.property.trans (he ▸ (v_cycle y).symm)
    have ht := semiconj_perm_sameCycle h.commute hc
    rw [hab] at ht
    exact hdisj (j a) ht
  have v_face (x : I) : f (v (q x)) = v x := by
    apply h.injective ((v_cycle (q x)).apply_right.symm.trans (v_cycle x))
    rw [h.commute,v_map,v_map]
    change t (r (j (f x.val))) = r (j x.val)
    rw [h.commute,hrev,Perm.inv_def,apply_symm_apply]
  refine ⟨q,v,⟨Subtype.val_injective,v_inj,v_disj,fun _ => rfl,v_face,?_⟩,?_,v_map⟩
  · intro x y
    exact (sameCycle_subtypePerm).mpr (x.property.symm.trans y.property)
  · apply h.injective (v_cycle ⟨a,SameCycle.rfl⟩).symm
    exact (v_map ⟨a,SameCycle.rfl⟩).trans hab.symm

end IndexedFaceMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/FaceWalk.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D C V : Type*} [DecidableEq D] [Fintype D]
namespace PictureMap

/-- A literal closed target walk on each source face: the next side starts
where this side ends. This imposes no injectivity or normal form. -/
def FaceClosed (M : PictureMap D) (source target : D → V) : Prop :=
  ∀ x, source (M.face x) = target x

/-- The indexed target occurrence stays constant around each source face.
Distinct occurrence indices remain distinct even if their labels agree. -/
def FaceKind (M : PictureMap D) (kind : D → C) : Prop := ∀ x, kind (M.face x) = kind x

omit [DecidableEq D] in
lemma kind_cycle {M : PictureMap D} {kind : D → C} (hk : M.FaceKind kind)
    {a b : D} (h : M.face.SameCycle a b) : kind a = kind b := by
  exact (sameCycle_le_of_apply (s := Setoid.ker kind) (fun x => (hk x).symm)) h

omit [Fintype D] in
lemma splice_closed {M : PictureMap D} {source target : D → V}
    (hclosed : M.FaceClosed source target) {a b : D} (hab : target a = target b) :
    (M.splice a b).FaceClosed source target := by
  intro x
  change source (M.face (swap a b x)) = target x
  rw [hclosed,Equiv.apply_swap_eq_self hab]

omit [Fintype D] in
lemma splice_kind {M : PictureMap D} {kind : D → C} (hk : M.FaceKind kind)
    {a b : D} (hab : kind a = kind b) : (M.splice a b).FaceKind kind := by
  intro x
  change kind (M.face (swap a b x)) = kind x
  rw [hk,Equiv.apply_swap_eq_self hab]

/-- Split repeated vertex visits in selected kinds of closed polygon walks.
Only face permutations change; all oriented steps, occurrence indices, edge
pairings and therefore every additive cone-step chain are retained literally.
Unselected faces retain their entire cyclic parametrization. The normalization
is a finite maximization, not an assumed simple-polygon representative. -/
theorem normalize_simple_faces (M : PictureMap D) (hG : M.GenusZero)
    (source target : D → V) (hc : M.FaceClosed source target)
    (kind : D → C) (hk : M.FaceKind kind) (free : C → Bool) :
    ∃ N : PictureMap D,
      N.edge = M.edge ∧ N.GenusZero ∧ N.FaceClosed source target ∧ N.FaceKind kind ∧
      (∀ x, free (kind x) = false → N.face x = M.face x) ∧
      ∀ a b, free (kind a) = true → N.face.SameCycle a b → target a = target b → a = b := by
  classical
  let good : PictureMap D → Prop := fun N =>
    N.edge = M.edge ∧ N.GenusZero ∧ N.FaceClosed source target ∧ N.FaceKind kind ∧
      ∀ x, free (kind x) = false → N.face x = M.face x
  let := Fintype.ofFinite (PictureMap D)
  let s := Finset.univ.filter good
  have hm : M ∈ s := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨rfl,hG,hc,hk,fun _ _ => rfl⟩
  obtain ⟨N,hN,hmax⟩ := s.exists_max_image (fun N => cycles N.face) ⟨M,hm⟩
  have hn : good N := (Finset.mem_filter.mp hN).2
  refine ⟨N,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2,?_⟩
  intro a b ha hab ht
  by_contra hne
  have hk' : kind a = kind b := kind_cycle hn.2.2.2.1 hab
  have hsplit : good (N.splice a b) := by
    refine ⟨hn.1,N.split_genusZero hn.2.1 a b hne hab,
      splice_closed hn.2.2.1 ht,splice_kind hn.2.2.2.1 hk',?_⟩
    intro x hx
    have hxa : x ≠ a := by intro he; rw [he,ha] at hx; cases hx
    have hxb : x ≠ b := by intro he; rw [he,← hk',ha] at hx; cases hx
    change N.face (swap a b x) = M.face x
    rw [swap_apply_of_ne_of_ne hxa hxb]
    exact hn.2.2.2.2 x hx
  have hmem : N.splice a b ∈ s := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hsplit
  have hbound := hmax (N.splice a b) hmem
  have hinc := cycles_split_right N.face hne hab
  change cycles (N.face * swap a b) ≤ cycles N.face at hbound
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

-- OAI/Geometry/HyperbolicGroups/PolygonSphereFurther.lean
section

namespace OAI

section
section
noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D B : Type*}

namespace PolygonSphere
variable {I : Type*} (q : Perm I)

def turn : Perm (Bool × I) where
  toFun x := (x.1,if x.1 then q x.2 else q⁻¹ x.2)
  invFun x := (x.1,if x.1 then q⁻¹ x.2 else q x.2)
  left_inv := by rintro ⟨b,i⟩; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Perm.inv_def,apply_symm_apply,symm_apply_apply]
  right_inv := by rintro ⟨b,i⟩; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Perm.inv_def,apply_symm_apply,symm_apply_apply]

def flip : Perm (Bool × I) where
  toFun x := (!x.1,x.2)
  invFun x := (!x.1,x.2)
  left_inv := by rintro ⟨b,i⟩; cases b <;> rfl
  right_inv := by rintro ⟨b,i⟩; cases b <;> rfl

/-- The sphere obtained by pairing a polygon with a reversed copy. It is the
literal base case of a cellular disk picture after adjoining its outside. -/
def pairing : PictureMap (Bool × I) where
  face := turn q
  edge := flip
  edge_sq := by apply Equiv.ext; rintro ⟨b,i⟩; cases b <;> rfl
  edge_ne := by rintro ⟨b,i⟩ he; cases b <;> exact Bool.noConfusion (congrArg Prod.fst he)

lemma turn_orientation (x : Bool × I) : (turn q x).1 = x.1 := rfl

lemma face_sameCycle_pos {i j : I} (h : q.SameCycle i j) :
    (turn q).SameCycle (true,i) (true,j) :=
  semiconj_perm_sameCycle (j := fun i => (true,i)) (fun _ => rfl) h

lemma face_sameCycle_neg {i j : I} (h : q.SameCycle i j) :
    (turn q).SameCycle (false,i) (false,j) :=
  semiconj_perm_sameCycle (j := fun i => (false,i)) (fun _ => rfl) h.inv

lemma face_classes (hq : ∀ i j, q.SameCycle i j) (x y : Bool × I) :
    (turn q).SameCycle x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    exact sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm Bool))
      (j := Prod.fst) (turn_orientation q) h)
  · rcases x with ⟨b,i⟩; rcases y with ⟨c,j⟩
    intro h
    cases h
    cases b
    · exact face_sameCycle_neg q (hq i j)
    · exact face_sameCycle_pos q (hq i j)

/-- Vertex classifier for the doubled boundary: vertices are NOT assumed as
incidence fields; they are computed from face-turn times side-pairing. -/
def vertexIndex (x : Bool × I) : I := if x.1 then x.2 else q x.2

lemma vertex_index (x : Bool × I) : vertexIndex q ((pairing q).vertex x) = vertexIndex q x := by
  rcases x with ⟨b,i⟩; cases b <;> simp [vertexIndex,PictureMap.vertex,pairing,turn,flip]

lemma vertex_classes (x y : Bool × I) :
    (pairing q).vertex.SameCycle x y ↔ vertexIndex q x = vertexIndex q y := by
  constructor
  · intro h
    exact sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm I))
      (j := vertexIndex q) (vertex_index q) h)
  · rcases x with ⟨b,i⟩; rcases y with ⟨c,j⟩
    cases b <;> cases c <;> intro h
    · have he : i = j := q.injective h
      subst j
      exact SameCycle.rfl
    · have he : q i = j := h
      subst j
      exact SameCycle.rfl.apply_right
    · have he : i = q j := h
      subst i
      have h' : (pairing q).vertex (true,q j) = (false,j) := by
        simp [PictureMap.vertex,pairing,turn,flip]
      exact h' ▸ (SameCycle.rfl (x := (true,q j))).apply_right
    · have he : i = j := h
      subst j
      exact SameCycle.rfl

variable [Fintype I]

lemma connected (hq : ∀ i j, q.SameCycle i j) (x y : Bool × I) :
    (pairing q).components x y := by
  have h₁ : (pairing q).components x (true,y.2) := by
    rcases x with ⟨b,i⟩
    cases b
    · exact (pairing q).components.trans'
        ((pairing q).edge_le_components (SameCycle.rfl (x := (false,i))).apply_right)
        ((pairing q).face_le_components (face_sameCycle_pos q (hq i y.2)))
    · exact (pairing q).face_le_components (face_sameCycle_pos q (hq i y.2))
  have h₂ : (pairing q).components (true,y.2) y := by
    rcases y with ⟨b,j⟩; cases b
    · exact (pairing q).edge_le_components (SameCycle.rfl (x := (true,j))).apply_right
    · exact (pairing q).components.refl' _
  exact (pairing q).components.trans' h₁ h₂

theorem genusZero [DecidableEq I] (hq : ∀ i j, q.SameCycle i j) (i₀ : I) : (pairing q).GenusZero := by
  have hf : cycles (pairing q).face = 2 := by
    change cycles (turn q) = 2
    have h := cycles_of_classifier (turn q) Prod.fst (face_classes q hq) (fun b => ⟨(b,i₀),rfl⟩)
    simpa using h
  have hv : cycles (pairing q).vertex = Fintype.card I :=
    cycles_of_classifier _ (vertexIndex q) (vertex_classes q) (fun i => ⟨(true,i),rfl⟩)
  have hc : Nat.card (Quotient (pairing q).components) = 1 := by
    have h := card_quotient_of_classifier (pairing q).components (fun _ => ())
      (fun x y => ⟨fun _ => rfl,fun _ => connected q hq x y⟩) (fun _ => ⟨(true,i₀),rfl⟩)
    simpa using h
  change (pairing q).euler = 2 * (Nat.card (Quotient (pairing q).components) : ℤ)
  rw [PictureMap.euler,hf,hv,hc,Fintype.card_prod,Fintype.card_bool]
  push_cast
  omega

end PolygonSphere
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WalkCell.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r

/-- Indexed oriented steps in polygonal cells, with selected cells permitted
to have arbitrary closed template walks. In the cone target these are precisely
top-cone walks; all fan triangles and decoration disks are frozen. Template
vertices retain their occurrence index, while `vertex` is their actual image
in the target one-skeleton. These are incidence definitions, not diagram or
normal-form hypotheses. -/
structure WalkCellTarget (S : Type v) (C : Type w) (W : Type z) (L : Type k)
    (V : Type t) (A : Type r) [AddCommMonoid A] where
  kind : S → C
  free : C → Bool
  front : S → W
  back : S → W
  vertex : W → V
  label : S → L
  start : L → V
  rev : L → L
  rev_rev : ∀ l, rev (rev l) = l
  front_label : ∀ s, start (label s) = vertex (front s)
  back_label : ∀ s, start (rev (label s)) = vertex (back s)
  opposite : S → S
  opposite_kind : ∀ s, kind (opposite s) = kind s
  opposite_front : ∀ s, front (opposite s) = back s
  opposite_back : ∀ s, back (opposite s) = front s
  opposite_label : ∀ s, label (opposite s) = rev (label s)
  loopless : ∀ s, free (kind s) = true → front s ≠ back s
  simple : ∀ s t, free (kind s) = true → kind s = kind t →
    front s = front t → back s = back t → s = t
  weight : S → A
  opposite_weight : ∀ s, free (kind s) = true → weight s + weight (opposite s) = 0

variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]

structure WalkPicture (T : WalkCellTarget S C W L V A) where
  Dart : Type u
  [finite : Fintype Dart]
  [decEq : DecidableEq Dart]
  pairing : PictureMap Dart
  index : Dart → S
  closed : pairing.FaceClosed (T.front ∘ index) (T.back ∘ index)
  kind : pairing.FaceKind (T.kind ∘ index)
  paired : ∀ x, T.label (index (pairing.edge x)) = T.rev (T.label (index x))
  genusZero : pairing.GenusZero
attribute [instance] WalkPicture.finite WalkPicture.decEq

namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

def chain : A := ∑ x : P.Dart, T.weight (P.index x)
def Simple : Prop := ∀ a b, T.free (T.kind (P.index a)) = true →
  P.pairing.face.SameCycle a b → T.back (P.index a) = T.back (P.index b) → a = b
def NoBigon : Prop := ∀ a, T.free (T.kind (P.index a)) = true →
  P.pairing.face (P.pairing.face a) ≠ a
def Reduced : Prop := ∀ a, T.free (T.kind (P.index a)) = true →
  P.index (P.pairing.edge a) ≠ T.opposite (P.index a)

/-- Retain every individual surviving step and EVERY frozen face. Only free
cone steps may disappear; on frozen faces the original cyclic indexing is
retained exactly, not just up to a word or a chain class. -/
structure Retains (Q : WalkPicture.{u} T) where
  map : Q.Dart → P.Dart
  injective : Function.Injective map
  index : ∀ x, Q.index x = P.index (map x)
  face : ∀ x, T.free (T.kind (Q.index x)) = false →
    map (Q.pairing.face x) = P.pairing.face (map x)
  complete : ∀ x, T.free (T.kind (P.index x)) = false → ∃ y, map y = x

def Retains.refl : P.Retains P :=
  ⟨id,Function.injective_id,fun _ => rfl,fun _ _ => rfl,fun x _ => ⟨x,rfl⟩⟩

def Retains.trans {Q R : WalkPicture.{u} T} (hPQ : P.Retains Q) (hQR : Q.Retains R) :
    P.Retains R := by
  refine ⟨hPQ.map ∘ hQR.map,hPQ.injective.comp hQR.injective,?_,?_,?_⟩
  · intro x; exact (hQR.index x).trans (hPQ.index (hQR.map x))
  · intro x hx
    change hPQ.map (hQR.map (R.pairing.face x)) = _
    rw [hQR.face x hx]
    exact hPQ.face (hQR.map x) (by rw [← hQR.index]; exact hx)
  · intro x hx
    obtain ⟨y,hy⟩ := hPQ.complete x hx
    obtain ⟨z,hz⟩ := hQR.complete y (by rw [hPQ.index,hy]; exact hx)
    exact ⟨z,by simp only [Function.comp_apply,hz,hy]⟩

lemma respects : P.pairing.Respects (T.label ∘ P.index) T.start T.rev := by
  constructor
  · intro x
    change T.start (T.label (P.index (P.pairing.face (P.pairing.edge x)))) = _
    have hc := P.closed (P.pairing.edge x)
    dsimp only [Function.comp_apply] at hc
    rw [T.front_label,hc,← T.back_label,P.paired,T.rev_rev]
    rfl
  · exact P.paired

lemma nonmonogon {x : P.Dart} (hx : T.free (T.kind (P.index x)) = true) :
    P.pairing.face x ≠ x := by
  intro he
  have hc := P.closed x
  change T.front (P.index (P.pairing.face x)) = T.back (P.index x) at hc
  rw [he] at hc
  exact T.loopless (P.index x) hx hc

lemma free_face {x : P.Dart} (hx : T.free (T.kind (P.index x)) = true) :
    T.free (T.kind (P.index (P.pairing.face x))) = true := by
  change T.free ((T.kind ∘ P.index) (P.pairing.face x)) = true
  rw [P.kind]; exact hx

lemma bigon_opposite {a : P.Dart} (ha : T.free (T.kind (P.index a)) = true)
    (h₂ : P.pairing.face (P.pairing.face a) = a) :
    P.index (P.pairing.face a) = T.opposite (P.index a) := by
  apply T.simple _ _ (P.free_face ha)
  · exact (P.kind a).trans (T.opposite_kind (P.index a)).symm
  · exact (P.closed a).trans (T.opposite_front (P.index a)).symm
  · have hc := P.closed (P.pairing.face a)
    dsimp only [Function.comp_apply] at hc
    rw [← hc,h₂,T.opposite_back]

/-- The finite splitting producer acts on template vertices, NOT quotient
letter vertices. Consequently a top can never acquire a false repeated
visit merely because several numerical generator labels coincide. -/
theorem makeSimple : ∃ Q : WalkPicture.{u} T,
    Nonempty (P.Retains Q) ∧ Q.Simple ∧ Q.chain = P.chain := by
  obtain ⟨N,hE,hG,hC,hK,hF,hS⟩ := P.pairing.normalize_simple_faces P.genusZero
    (T.front ∘ P.index) (T.back ∘ P.index) P.closed (T.kind ∘ P.index) P.kind T.free
  let Q : WalkPicture.{u} T := {
    Dart := P.Dart
    pairing := N
    index := P.index
    closed := hC
    kind := hK
    paired := by intro x; rw [hE]; exact P.paired x
    genusZero := hG }
  exact ⟨Q,⟨⟨id,Function.injective_id,fun _ => rfl,hF,fun x _ => ⟨x,rfl⟩⟩⟩,hS,rfl⟩

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WalkClasses.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

abbrev Face := Quotient (SameCycle.setoid P.pairing.face)
abbrev Vertex := Quotient (SameCycle.setoid P.pairing.vertex)
noncomputable instance : Fintype P.Face := Fintype.ofFinite _
noncomputable instance : Fintype P.Vertex := Fintype.ofFinite _

def faceClass (x : P.Dart) : P.Face := Quotient.mk _ x
def vertexClass (x : P.Dart) : P.Vertex := Quotient.mk _ x

lemma faceClass_eq {x y : P.Dart} : P.faceClass x = P.faceClass y ↔ P.pairing.face.SameCycle x y :=
  Quotient.eq
lemma vertexClass_eq {x y : P.Dart} : P.vertexClass x = P.vertexClass y ↔ P.pairing.vertex.SameCycle x y :=
  Quotient.eq

lemma faceClass_out (x : P.Face) : P.faceClass x.out = x := Quotient.out_eq _
lemma vertexClass_out (x : P.Vertex) : P.vertexClass x.out = x := Quotient.out_eq _

lemma kind_cycle {x y : P.Dart} (h : P.pairing.face.SameCycle x y) :
    T.kind (P.index x) = T.kind (P.index y) := by
  exact sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm C)) P.kind h)

def faceKind : P.Face → C := Quotient.lift (T.kind ∘ P.index) (fun _ _ h => P.kind_cycle h)
lemma faceKind_mk (x : P.Dart) : P.faceKind (P.faceClass x) = T.kind (P.index x) := rfl

abbrev Link (z : P.Vertex) := {x : P.Dart // P.vertexClass x = z}

def linkNext (z : P.Vertex) : Perm (P.Link z) := P.pairing.vertex⁻¹.subtypePerm (by
  intro x
  have he : P.vertexClass (P.pairing.vertex⁻¹ x) = P.vertexClass x :=
    (P.vertexClass_eq).mpr (sameCycle_inv.mp ((SameCycle.rfl (x := x)).apply_left))
  rw [he])

lemma linkNext_val (z : P.Vertex) (x : P.Link z) : (P.linkNext z x).val = P.pairing.vertex⁻¹ x.val := rfl

lemma link_cyclic (z : P.Vertex) (x y : P.Link z) : ∃ k : ℕ, (P.linkNext z ^ k) x = y := by
  have hh : P.pairing.vertex⁻¹.SameCycle x.val y.val :=
    sameCycle_inv.mpr ((P.vertexClass_eq).mp (x.property.trans y.property.symm))
  have h : (P.linkNext z).SameCycle x y := hh.subtypePerm
  obtain ⟨k,_,_,hk⟩ := h.exists_pow_eq
  exact ⟨k,hk⟩

lemma link_card (z : P.Vertex) :
    Fintype.card (P.Link z) = Fintype.card {x : P.Dart // P.pairing.vertex.SameCycle z.out x} := by
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  rw [← P.vertexClass_eq,P.vertexClass_out]
  exact eq_comm

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end
