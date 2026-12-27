-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.ClosedCoverGluing
import OAI.Geometry.HyperbolicGroups.TriangleSquare
import OAI.Geometry.HyperbolicGroups.FiniteFlatFacets
import OAI.Geometry.HyperbolicGroups.PathHomotopyTopology

-- OAI/Geometry/HyperbolicGroups/FinitePolygonVoltage.lean
section

namespace OAI

/-! Literal source voltages on the mapping-cylinder triangulation. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel.Data
open FinitePolyhedron
variable {V E C G : Type*} [Group G]
variable (P : Data V E C) (v : E → G)

def signed (e : E × Bool) : G := if e.2 then v e.1 else (v e.1)⁻¹

def segment (q : P.Position) : G := if q.2.2.val = 1 then signed v (P.side q.1 q.2.1) else 1

def cornerOffset (q : P.Position) : G :=
  ((List.ofFn (fun i => signed v (P.side q.1 i))).take q.2.1.val).prod *
    (if q.2.2.val = 2 then signed v (P.side q.1 q.2.1) else 1)

lemma cornerOffset_next (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
    (q : P.Position) : P.cornerOffset v (P.next q) = P.cornerOffset v q * P.segment v q := by
  rcases q with ⟨c,i,j⟩
  fin_cases j
  · simp [next,cornerOffset,segment]
  · simp [next,cornerOffset,segment]
  · simpa [next,cornerOffset,segment] using IntegralIncidence.group_prefix_rotate
      (fun i => signed v (P.side c i)) (h c) i

lemma next_next_ne (q : P.Position) : P.next (P.next q) ≠ q := by
  rcases q with ⟨c,i,j⟩
  intro h
  have hh := congrArg (fun a : P.Position => a.2.2.val) h
  fin_cases j <;> simp [next] at hh

lemma base_next (q : P.Position) : P.base (P.next q) =
    if q.2.2.val = 2 then P.old (P.start ((P.side q.1 q.2.1).1, !(P.side q.1 q.2.1).2))
    else if q.2.2.val = 0 then P.mid (P.side q.1 q.2.1).1 (P.side q.1 q.2.1).2
    else P.mid (P.side q.1 q.2.1).1 (!(P.side q.1 q.2.1).2) := by
  rcases q with ⟨c,i,j⟩
  fin_cases j
  · simp [base,next,dartStart]
  · simp [base,next,dartStart]
  · simpa [base,next,dartStart] using congrArg P.old (P.closed c i)

lemma base_ne_next (q : P.Position) : P.base q ≠ P.base (P.next q) := by
  rw [base_next]
  rcases q with ⟨c,i,j⟩
  rcases he : P.side c i with ⟨e,b⟩
  fin_cases j <;> cases b <;> simp [base,dartStart,he]

variable [DecidableEq E]

/-- Only the middle third of each graph edge carries its original voltage. -/
def graphValue : (V ⊕ (E × Bool)) → (V ⊕ (E × Bool)) → G
  | .inr (e,a), .inr (f,b) => if e = f ∧ a ≠ b then signed v (e,a) else 1
  | _,_ => 1

lemma graphValue_self (a : (V ⊕ (E × Bool))) : graphValue (V := V) v a a = 1 := by
  rcases a with a|⟨e,b⟩ <;> simp [graphValue]

lemma graphValue_reverse (a b : (V ⊕ (E × Bool))) : graphValue (V := V) v b a = (graphValue (V := V) v a b)⁻¹ := by
  rcases a with a|⟨e,a⟩ <;> rcases b with b|⟨f,b⟩ <;> try simp [graphValue]
  by_cases h : e = f
  · subst f; cases a <;> cases b <;> simp [signed]
  · simp [h,Ne.symm h]

variable [DecidableEq V] [DecidableEq C]

/-- The collar and cap formulas retain each occurrence's independent cornerOffset. -/
def value : P.Vertex → P.Vertex → G
  | .inl a, .inl b => graphValue (V := V) v a b
  | .inr (.inr q), .inl b => if P.graph b = P.base (P.next q) then P.segment v q else 1
  | .inl a, .inr (.inr q) => (if P.graph a = P.base (P.next q) then P.segment v q else 1)⁻¹
  | .inr (.inr q), .inr (.inr r) =>
      if r = P.next q then P.segment v q else if q = P.next r then (P.segment v r)⁻¹ else 1
  | .inr (.inl c), .inr (.inr q) => if c = q.1 then P.cornerOffset v q else 1
  | .inr (.inr q), .inr (.inl c) => (if c = q.1 then P.cornerOffset v q else 1)⁻¹
  | _,_ => 1

lemma value_self (a : P.Vertex) : P.value v a a = 1 := by
  rcases a with a|(c|q)
  · exact graphValue_self (V := V) v a
  · rfl
  · simp [value,Ne.symm (P.next_ne q)]

lemma value_reverse (a b : P.Vertex) : P.value v b a = (P.value v a b)⁻¹ := by
  rcases a with a|(c|q) <;> rcases b with b|(d|r) <;> first | exact graphValue_reverse v _ _ | simp only [value,inv_inv,inv_one]
  by_cases h : r = P.next q
  · subst r
    simp [Ne.symm (P.next_next_ne q)]
  · by_cases h' : q = P.next r
    · subst q; simp [h]
    · simp [h,h']

omit [DecidableEq V] [DecidableEq E] [DecidableEq C] in
lemma base_graph (q : P.Position) : ∃ b : V ⊕ (E × Bool), P.base q = P.graph b := by
  dsimp [base,dartStart]
  split_ifs <;> exact ⟨_,rfl⟩

lemma value_outer_base (q : P.Position) : P.value v (P.outer q) (P.base q) = 1 := by
  obtain ⟨b,hb⟩ := P.base_graph q
  have hn := P.base_ne_next q
  rw [hb] at hn ⊢
  simp [value,hn]

lemma value_outer_nextbase (q : P.Position) :
    P.value v (P.outer q) (P.base (P.next q)) = P.segment v q := by
  obtain ⟨b,hb⟩ := P.base_graph (P.next q)
  rw [hb]
  simp [value,hb]

lemma value_outer_next (q : P.Position) :
    P.value v (P.outer q) (P.outer (P.next q)) = P.segment v q := by simp [value]

lemma value_apex_outer (q : P.Position) :
    P.value v (P.apex q.1) (P.outer q) = P.cornerOffset v q := by simp [value]

lemma value_base_next (q : P.Position) :
    P.value v (P.base q) (P.base (P.next q)) = P.segment v q := by
  rw [base_next]
  rcases q with ⟨c,i,j⟩
  fin_cases j <;> simp [base,dartStart,value,graphValue,segment]

lemma collar_ordered (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
    (q : P.Position) :
    P.value v (P.outer q) (P.base q) * P.value v (P.base q) (P.base (P.next q)) =
      P.value v (P.outer q) (P.base (P.next q)) ∧
    P.value v (P.outer q) (P.outer (P.next q)) * P.value v (P.outer (P.next q)) (P.base (P.next q)) =
      P.value v (P.outer q) (P.base (P.next q)) ∧
    P.value v (P.outer q) (P.outer (P.next q)) * P.value v (P.outer (P.next q)) (P.apex q.1) =
      P.value v (P.outer q) (P.apex q.1) := by
  refine ⟨by simp [value_outer_base,value_base_next,value_outer_nextbase],
    by simp [value_outer_next,value_outer_base,value_outer_nextbase],?_⟩
  have hc : (P.next q).1 = q.1 := rfl
  rw [value_outer_next,P.value_reverse v (P.apex q.1) (P.outer (P.next q)),
    P.value_reverse v (P.apex q.1) (P.outer q)]
  rw [← hc, value_apex_outer,hc,value_apex_outer,cornerOffset_next P v h]
  simp

lemma facet_flat (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
    (f : P.Facet) {a b c : P.Vertex} (ha : a ∈ P.facet f) (hb : b ∈ P.facet f)
    (hc : c ∈ P.facet f) : P.value v a b * P.value v b c = P.value v a c := by
  cases f with
  | inl e =>
    dsimp [facet,graphFace] at ha hb hc
    split_ifs at ha hb hc <;> exact flat_two (P.value v) (P.value_self v) (P.value_reverse v) ha hb hc
  | inr q =>
    obtain ⟨h0,h1,h2⟩ := P.collar_ordered v h q.1
    dsimp [facet,collarFace] at ha hb hc
    split_ifs at ha hb hc
    · exact flat_three (P.value v) (P.value_self v) (P.value_reverse v) h0 ha hb hc
    · exact flat_three (P.value v) (P.value_self v) (P.value_reverse v) h1 ha hb hc
    · exact flat_three (P.value v) (P.value_self v) (P.value_reverse v) h2 ha hb hc

/-- Every literal source relation gives a genuine topological voltage cover of
its finite simplicial mapping-cylinder realization. -/
def voltage (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1) :
    Voltage P.complex G where
  value := P.value v
  self := P.value_self v
  triangle a b c ht := by
    rcases ht.2 with hsmall|⟨f,hf⟩
    · have hab : a = b := Finset.card_le_one.mp hsmall a (by simp) b (by simp)
      have hbc : b = c := Finset.card_le_one.mp hsmall b (by simp) c (by simp)
      subst b; subst c
      simp [value_self]
    · exact P.facet_flat v h f (hf (by simp)) (hf (by simp)) (hf (by simp))

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PolygonLiftedCochain.lean
section

namespace OAI

/-! Oriented cochains on the literal lifted triangulation, retaining all
independent sheet labels. Negative edges use the reverse initial sheet. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel.Data
variable {V E C G B : Type*} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [DecidableEq E] [DecidableEq C] [Group G] [AddCommGroup B]
  (P : Data V E C) (v : E → G)
  (w : G × E → B) (diag outer apex : G → P.Position → B)

def graphCochain (g : G) : GraphVertex (V := V) (E := E) → GraphVertex (V := V) (E := E) → B
  | .inr (e,a), .inr (f,b) => if e = f ∧ a ≠ b then
      if a then w (g,e) else -w (g*(v e)⁻¹,e) else 0
  | _,_ => 0

def liftedCochain (g : G) : P.Vertex → P.Vertex → B
  | .inl a, .inl b => graphCochain v w g a b
  | .inr (.inr q), .inl b => if P.graph b = P.base (P.next q) then diag g q else 0
  | .inl a, .inr (.inr q) =>
      if P.graph a = P.base (P.next q) then -diag (g*(P.segment v q)⁻¹) q else 0
  | .inr (.inr q), .inr (.inr r) =>
      if r = P.next q then outer g q else if q = P.next r then -outer (g*(P.segment v r)⁻¹) r else 0
  | .inr (.inl c), .inr (.inr q) => if c = q.1 then apex g q else 0
  | .inr (.inr q), .inr (.inl c) => if c = q.1 then -apex (g*(P.cornerOffset v q)⁻¹) q else 0
  | _,_ => 0

omit [Fintype V] [Fintype E] [DecidableEq V] in
lemma graphCochain_reverse (g : G) (a b : GraphVertex (V := V) (E := E)) :
    graphCochain v w (g*graphValue v a b) b a = -graphCochain v w g a b := by
  rcases a with a|⟨e,a⟩ <;> rcases b with b|⟨f,b⟩ <;> try simp [graphCochain,graphValue]
  by_cases he : e = f
  · subst f
    cases a <;> cases b <;> simp [signed,mul_assoc]
  · simp [he,Ne.symm he]

omit [Fintype V] [Fintype E] [Fintype C] in
lemma liftedCochain_self (g : G) (a : P.Vertex) : P.liftedCochain v w diag outer apex g a a = 0 := by
  rcases a with a|(c|q)
  · rcases a with a|⟨e,b⟩ <;> simp [liftedCochain,graphCochain]
  · rfl
  · simp [liftedCochain,Ne.symm (P.next_ne q)]

omit [Fintype V] [Fintype E] [Fintype C] in
lemma liftedCochain_reverse (g : G) (a b : P.Vertex) :
    P.liftedCochain v w diag outer apex (g*P.value v a b) b a =
      -P.liftedCochain v w diag outer apex g a b := by
  rcases a with a|(c|q) <;> rcases b with b|(d|r)
  · exact graphCochain_reverse v w g a b
  · simp [liftedCochain]
  · simp only [liftedCochain,value]
    split_ifs <;> simp
  · simp [liftedCochain]
  · simp [liftedCochain]
  · simp only [liftedCochain,value]
    split_ifs <;> simp [mul_assoc]
  · simp only [liftedCochain,value]
    split_ifs <;> simp
  · simp only [liftedCochain,value]
    split_ifs <;> simp
  · by_cases hr : r = P.next q
    · subst r
      simp [liftedCochain,value,Ne.symm (P.next_next_ne q),mul_assoc]
    · by_cases hq : q = P.next r
      · subst q
        simp [liftedCochain,value,hr]
      · simp [liftedCochain,hr,hq]

omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_outer_base (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.outer q) (P.base q) = 0 := by
  obtain ⟨b,hb⟩ := P.base_graph q
  have hn := P.base_ne_next q
  rw [hb] at hn ⊢
  simp [liftedCochain,hn]
omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_outer_nextbase (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.outer q) (P.base (P.next q)) = diag g q := by
  obtain ⟨b,hb⟩ := P.base_graph (P.next q)
  rw [hb]
  simp [liftedCochain,hb]
omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_outer_next (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.outer q) (P.outer (P.next q)) = outer g q := by
  simp [liftedCochain]
omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_apex_outer (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.apex q.1) (P.outer q) = apex g q := by
  simp [liftedCochain]
omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_outer_apex (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.outer q) (P.apex q.1) = -apex (g*(P.cornerOffset v q)⁻¹) q := by
  simp [liftedCochain]

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/CyclicTriangleBoundary.lean
section

namespace OAI

section


/-! Integral boundary elimination for a collared fan triangulation of a
polygon. Independent lifted polygons may index `C`; there is no finite-cover
or coefficient-identification assumption. This is chain algebra, not a claim
of topological Hurewicz or cellular approximation. -/
noncomputable section
namespace HyperbolicObstruction.CyclicTriangleBoundary
attribute [local instance] Classical.propDecidable
variable {C A : Type*} (size : C → ℕ) (pos : ∀ c, 0 < size c)
abbrev Corner := (c : C) × Fin (size c)
abbrev Triangle := Corner size × Fin 3

def next (q : Corner size) : Corner size := ⟨q.1,finRotate _ q.2⟩
def first (c : C) : Triangle size := (⟨c,⟨0,pos c⟩⟩,0)
lemma first_injective : Function.Injective (first size pos) := by
  intro c d h
  exact congrArg (fun t : Triangle size => t.1.1) h

def collapse (z : Triangle size →₀ ℤ) : C →₀ ℤ :=
  Finsupp.comapDomain (first size pos) z (first_injective size pos).injOn

def expansionColumn (c : C) : Triangle size →₀ ℤ :=
  ∑ i : Fin (size c), ∑ j : Fin 3, Finsupp.single (⟨c,i⟩,j) 1

def expand : (C →₀ ℤ) →ₗ[ℤ] (Triangle size →₀ ℤ) :=
  Finsupp.linearCombination ℤ (expansionColumn size)

lemma expansionColumn_apply (c : C) (q : Corner size) (j : Fin 3) :
    expansionColumn size c (q,j) = if c = q.1 then 1 else 0 := by
  classical
  rcases q with ⟨d,i⟩
  by_cases h : c = d
  · subst d
    simp only [expansionColumn, Finsupp.finsetSum_apply, ite_true]
    change (∑ x : Fin (size c), ∑ k : Fin 3,
      (Finsupp.single ((⟨c,x⟩ : Corner size),k) (1 : ℤ)) (⟨c,i⟩,j)) = 1
    rw [Finset.sum_eq_single i]
    · simp [Finsupp.single_apply]
    · intro k hk hki
      simp [hki]
    · simp
  · simp only [expansionColumn,Finsupp.finsetSum_apply]
    have he (k : Fin (size c)) (l : Fin 3) : ((⟨c,k⟩ : Corner size),l) ≠ (⟨d,i⟩,j) :=
      fun hh => h (congrArg (fun t : Triangle size => t.1.1) hh)
    simp [he,h]

lemma expand_apply (x : C →₀ ℤ) (q : Corner size) (j : Fin 3) :
    expand size x (q,j) = x q.1 := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single c a =>
    simp only [expand,Finsupp.linearCombination_single,Finsupp.smul_apply,
      expansionColumn_apply,smul_eq_mul,Finsupp.single_apply]
    split_ifs <;> simp_all

lemma rotate_invariant_constant {m : ℕ} (hm : 0 < m) {B : Type*}
    (f : Fin m → B) (hf : ∀ i, f (finRotate m i) = f i) (i : Fin m) :
    f i = f ⟨0,hm⟩ := by
  cases m with
  | zero => omega
  | succ m =>
    induction i using Fin.induction with
    | zero => rfl
    | succ i hi =>
      have he : finRotate (m+1) i.castSucc = i.succ := by
        exact finRotate_of_lt i.isLt
      rw [←he,hf,hi]

/-- The three internal edge coordinates force every triangle in a lifted
polygon to have one common coefficient. -/
lemma expand_collapse (z : Triangle size →₀ ℤ)
    (diag : ∀ q, z (q,1) = z (q,0))
    (outer : ∀ q, z (q,2) = z (q,1))
    (radial : ∀ q, z (next size q,2) = z (q,2)) :
    expand size (collapse size pos z) = z := by
  apply Finsupp.ext
  rintro ⟨⟨c,i⟩,j⟩
  rw [expand_apply]
  change z (first size pos c) = z ((⟨c,i⟩ : Corner size),j)
  have hconstant := rotate_invariant_constant (pos c)
    (fun i => z ((⟨c,i⟩ : Corner size),2)) (fun i => radial ⟨c,i⟩) i
  have hj (q : Corner size) (k : Fin 3) : z (q,k) = z (q,2) := by
    fin_cases k
    · exact ((outer q).trans (diag q)).symm
    · exact (outer q).symm
    · rfl
  exact (hj _ 0).trans (hconstant.symm.trans (hj _ j).symm)

variable (edge : Corner size → A →₀ ℤ)

def polygonBoundary (c : C) : A →₀ ℤ := ∑ i, edge ⟨c,i⟩
def polygonD₂ : (C →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) :=
  Finsupp.linearCombination ℤ (polygonBoundary size edge)
def graphPart : (Triangle size →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun t => if t.2 = 0 then edge t.1 else 0)

lemma graphPart_expand (x : C →₀ ℤ) :
    graphPart size edge (expand size x) = polygonD₂ size edge x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single c a =>
    simp [expand,Finsupp.linearCombination_single,expansionColumn,
      graphPart,map_sum,polygonD₂,polygonBoundary]

include pos in
/-- Full independent cycle elimination, not a scalar augmentation test. -/
lemma cycle_zero (hinj : Function.Injective (polygonD₂ size edge))
    (z : Triangle size →₀ ℤ)
    (graph : graphPart size edge z = 0)
    (diag : ∀ q, z (q,1) = z (q,0))
    (outer : ∀ q, z (q,2) = z (q,1))
    (radial : ∀ q, z (next size q,2) = z (q,2)) : z = 0 := by
  have hz := expand_collapse size pos z diag outer radial
  have hx : collapse size pos z = 0 := by
    apply hinj
    rw [map_zero,←graphPart_expand, hz,graph]
  rw [hx,map_zero] at hz
  exact hz.symm

/-- The previous boundary occurrence, within the same independent polygon. -/
def prev (q : Corner size) : Corner size := ⟨q.1,(finRotate _).symm q.2⟩

@[simp] lemma prev_next (q : Corner size) : prev size (next size q) = q := by
  rcases q with ⟨c,i⟩
  exact congrArg (fun j : Fin (size c) => (⟨c,j⟩ : Corner size))
    ((finRotate (size c)).symm_apply_apply i)
@[simp] lemma next_prev (q : Corner size) : next size (prev size q) = q := by
  rcases q with ⟨c,i⟩
  exact congrArg (fun j : Fin (size c) => (⟨c,j⟩ : Corner size))
    ((finRotate (size c)).apply_symm_apply i)

/-- Full oriented boundary in edge coordinates. The internal factors are,
respectively, radial, collar diagonal, outer and apex edges. Their indices
include the entire independent polygon index; no deck augmentation occurs.
The graph factor can itself be an arbitrary lifted-edge module. -/
def fullD₂ : (Triangle size →₀ ℤ) →ₗ[ℤ]
    ((A →₀ ℤ) × (Corner size → ℤ) × (Corner size → ℤ) ×
      (Corner size → ℤ) × (Corner size → ℤ)) where
  toFun z := (graphPart size edge z,
    (fun q => z (q,0) - z (prev size q,1)),
    (fun q => z (q,1) - z (q,0)),
    (fun q => z (q,2) - z (q,1)),
    (fun q => z (q,2) - z (prev size q,2)))
  map_add' z w := by
    ext <;> simp only [map_add,Finsupp.add_apply,Prod.fst_add,Prod.snd_add,Pi.add_apply] <;> ring
  map_smul' a z := by
    simp only [RingHom.id_apply]
    ext <;> simp [mul_sub]

include pos in
/-- Elimination of the actual collared-fan boundary equations. -/
lemma fullD₂_injective (hinj : Function.Injective (polygonD₂ size edge)) :
    Function.Injective (fullD₂ size edge) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have graph : graphPart size edge z = 0 := congrArg Prod.fst hz
  have diag (q) : z (q,1) = z (q,0) := by
    have h := congrArg (fun x => x.2.2.1 q) hz
    exact sub_eq_zero.mp h
  have outer (q) : z (q,2) = z (q,1) := by
    have h := congrArg (fun x => x.2.2.2.1 q) hz
    exact sub_eq_zero.mp h
  have radial (q) : z (next size q,2) = z (q,2) := by
    have h := congrArg (fun x => x.2.2.2.2 (next size q)) hz
    simpa only [fullD₂,LinearMap.coe_mk,AddHom.coe_mk,Prod.snd_zero,Pi.zero_apply,
      prev_next,sub_eq_zero] using h
  exact cycle_zero size pos edge hinj z graph diag outer radial

end HyperbolicObstruction.CyclicTriangleBoundary
end
end

section

end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/CyclicTriangleCochains.lean
section

namespace OAI

section


/-! Explicit obstruction cochains for every individual collared-fan triangle. -/
noncomputable section
namespace HyperbolicObstruction.CyclicTriangleBoundary
attribute [local instance] Classical.propDecidable
variable {B : Type*} [AddCommGroup B]

def cyclePrimitive {m : ℕ} (f : Fin m → B) (i : Fin m) : B :=
  -(∑ j ∈ Finset.Iio i, f j)

lemma cyclePrimitive_difference {m : ℕ} (f : Fin m → B) (hf : ∑ i, f i = 0)
    (i : Fin m) : cyclePrimitive f i - cyclePrimitive f (finRotate m i) = f i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases hi : i.val < m
    · have hn : (finRotate (m+1) i).val = i.val+1 := by
        simpa only using congrArg Fin.val (finRotate_of_lt hi)
      have he : Finset.Iio (finRotate (m+1) i) = insert i (Finset.Iio i) := by
        ext j
        simp only [Finset.mem_Iio,Finset.mem_insert,Fin.lt_def,Fin.ext_iff,hn]
        omega
      have hii : i ∉ Finset.Iio i := by simp
      simp only [cyclePrimitive,he,Finset.sum_insert hii]
      abel
    · have hil : i = Fin.last m := Fin.ext (by simp; omega)
      have he : Finset.univ = insert i (Finset.Iio i) := by
        ext j
        simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_Iio,Fin.lt_def,
          Fin.ext_iff,true_iff]
        have hj := j.isLt
        have hii := i.isLt
        omega
      have hh : f i + ∑ j ∈ Finset.Iio i, f j = 0 := by
        rw [he,Finset.sum_insert (by simp)] at hf
        exact hf
      have hz : finRotate (m+1) i = 0 := by rw [hil,finRotate_last]
      have he0 : Finset.Iio (0 : Fin (m+1)) = ∅ := by
        ext j; simp [Finset.mem_Iio]
      simp only [cyclePrimitive,hz,he0,Finset.sum_empty,neg_zero,sub_zero]
      exact (eq_neg_of_add_eq_zero_left hh).symm

variable {C E : Type*} (size : C → ℕ) (pos : ∀ c, 0 < size c)
  (edge : Corner size → E →₀ ℤ) (weight : Triangle size → B)
  (L : (E →₀ ℤ) →ₗ[ℤ] B)
  (hL : ∀ c, L (polygonBoundary size edge c) = ∑ i : Fin (size c), ∑ j : Fin 3, weight (⟨c,i⟩,j))

def triangleDiagonal (q : Corner size) : B := L (edge q) - weight (q,0)
def triangleOuter (q : Corner size) : B := triangleDiagonal size edge weight L q - weight (q,1)
def triangleIncrement (q : Corner size) : B :=
  weight (q,0) + weight (q,1) + weight (q,2) - L (edge q)
def triangleApex (q : Corner size) : B :=
  cyclePrimitive (fun i => triangleIncrement size edge weight L ⟨q.1,i⟩) q.2

include hL in
lemma triangleIncrement_sum (c : C) :
    ∑ i : Fin (size c), triangleIncrement size edge weight L ⟨c,i⟩ = 0 := by
  have hh := hL c
  simp only [polygonBoundary,map_sum] at hh
  simp only [triangleIncrement,Finset.sum_sub_distrib]
  rw [hh]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i hi
  simp [Fin.sum_univ_succ,add_assoc]

include hL in
lemma triangleApex_difference (q : Corner size) :
    triangleApex size edge weight L q - triangleApex size edge weight L (next size q) =
      triangleIncrement size edge weight L q :=
  cyclePrimitive_difference _ (triangleIncrement_sum size edge weight L hL q.1) q.2

include hL in
/-- The literal oriented edge cochain has the given value on every triangle
boundary. Radial edges have zero value; all other edges are explicit. -/
theorem triangle_cochain_extension (q : Corner size) :
    L (edge q) - triangleDiagonal size edge weight L q = weight (q,0) ∧
    triangleDiagonal size edge weight L q - triangleOuter size edge weight L q = weight (q,1) ∧
    triangleOuter size edge weight L q + triangleApex size edge weight L q -
      triangleApex size edge weight L (next size q) = weight (q,2) := by
  constructor
  · simp only [triangleDiagonal]; abel
  constructor
  · simp only [triangleOuter]; abel
  · rw [add_sub_assoc,triangleApex_difference size edge weight L hL]
    simp only [triangleOuter,triangleDiagonal,triangleIncrement]
    abel

end HyperbolicObstruction.CyclicTriangleBoundary
end
end

section

end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PolygonCornerPrimitive.lean
section

namespace OAI

section


/-! Explicit cyclic antiderivatives for the literal threefold-subdivided
polygon corners. This retains the actual constructor `Position`. -/
noncomputable section
namespace HyperbolicObstruction.FinitePolygonModel.Data
open CyclicTriangleBoundary
variable {V E C B : Type*} [AddCommGroup B]
  (P : Data V E C)

def cornerPrimitive (f : P.Position → B) (q : P.Position) : B :=
  cyclePrimitive (fun i => ∑ j : Fin 3, f ⟨q.1,(i,j)⟩) q.2.1 -
    ∑ j ∈ Finset.Iio q.2.2, f ⟨q.1,(q.2.1,j)⟩

lemma cornerPrimitive_difference (f : P.Position → B)
    (hf : ∀ c, ∑ i : Fin (P.size c), ∑ j : Fin 3, f ⟨c,(i,j)⟩ = 0)
    (q : P.Position) : P.cornerPrimitive f q - P.cornerPrimitive f (P.next q) = f q := by
  have h0 : Finset.Iio (0 : Fin 3) = ∅ := by decide
  have h1 : Finset.Iio (1 : Fin 3) = {0} := by decide
  have h2 : Finset.Iio (2 : Fin 3) = {0,1} := by decide
  rcases q with ⟨c,i,j⟩
  fin_cases j
  · simp [cornerPrimitive,next,Fin.sum_univ_succ,h0,h1]
  · simp [cornerPrimitive,next,Fin.sum_univ_succ,h1,h2]
  · have hh := cyclePrimitive_difference (fun i => ∑ j : Fin 3, f ⟨c,(i,j)⟩) (hf c) i
    simp only [cornerPrimitive]
    change (cyclePrimitive _ i - ∑ j ∈ Finset.Iio (2 : Fin 3), f ⟨c,(i,j)⟩) -
      (cyclePrimitive _ (finRotate (P.size c) i) - ∑ j ∈ Finset.Iio (0 : Fin 3), f ⟨c,(finRotate (P.size c) i,j)⟩) = f ⟨c,(i,2)⟩
    rw [h2,h0,Finset.sum_empty,sub_zero,Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    calc _ = (cyclePrimitive (fun i => ∑ j : Fin 3, f ⟨c,(i,j)⟩) i -
        cyclePrimitive (fun i => ∑ j : Fin 3, f ⟨c,(i,j)⟩) (finRotate (P.size c) i)) -
        (f ⟨c,(i,0)⟩ + f ⟨c,(i,1)⟩) := by abel
      _ = _ := by
        rw [hh]
        simp only [Fin.sum_univ_three]
        abel

end HyperbolicObstruction.FinitePolygonModel.Data
end
end

section

end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PolygonTriangleCochains.lean
section

namespace OAI

/-! Cochain extension with literal initial-sheet coordinates for every collar
triangle. Its only algebraic input is the precise polygon boundary equation. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel.Data
variable {V E C G B : Type*}
  [DecidableEq V] [DecidableEq E] [DecidableEq C] [Group G] [AddCommGroup B]
  (P : Data V E C) (v : E → G) (w : G × E → B)

def signedCochain (g : G) (e : E × Bool) : B :=
  if e.2 then w (g,e.1) else -w (g*(v e.1)⁻¹,e.1)
def segmentCochain (g : G) (q : P.Position) : B :=
  if q.2.2.val = 1 then signedCochain v w g (P.side q.1 q.2.1) else 0

lemma cochain_base_next (diag outer apex : G → P.Position → B) (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.base q) (P.base (P.next q)) = P.segmentCochain v w g q := by
  rw [P.base_next]
  rcases q with ⟨c,i,j⟩
  fin_cases j <;> cases hb : (P.side c i).2 <;>
    simp [base,dartStart,liftedCochain,graphCochain,segmentCochain,signedCochain,hb]

variable (T : G → P.Position → Fin 3 → B)
def triangleWeight (g : G) (q : P.Position) : B := T g q 0 - T g q 1 + T g q 2

def correctionDiagonal (g : G) (q : P.Position) : B := P.segmentCochain v w g q - T g q 0
def correctionOuter (g : G) (q : P.Position) : B := P.correctionDiagonal v w T g q + T g q 1
def correctionIncrement (d : G) (q : P.Position) : B :=
  P.triangleWeight T (d*P.cornerOffset v q) q - P.segmentCochain v w (d*P.cornerOffset v q) q

def correctionApex (d : G) (q : P.Position) : B := P.cornerPrimitive (P.correctionIncrement v w T d) q

def triangleCochain (g : G) (a b : P.Vertex) : B := P.liftedCochain v w
  (P.correctionDiagonal v w T) (P.correctionOuter v w T) (P.correctionApex v w T) g a b

variable (hc : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
variable (hw : ∀ d c, (∑ i : Fin (P.size c),
    signedCochain v w (d*((List.ofFn (fun i => signed v (P.side c i))).take i.val).prod) (P.side c i)) =
    ∑ i : Fin (P.size c), ∑ j : Fin 3,
      P.triangleWeight T (d*P.cornerOffset v ⟨c,(i,j)⟩) ⟨c,(i,j)⟩)

omit [DecidableEq V] [DecidableEq E] [DecidableEq C] in
include hw in
lemma correctionIncrement_sum (d : G) (c : C) :
    ∑ i : Fin (P.size c), ∑ j : Fin 3, P.correctionIncrement v w T d ⟨c,(i,j)⟩ = 0 := by
  simp only [correctionIncrement,Finset.sum_sub_distrib]
  rw [←hw d c]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i hi
  simp [Fin.sum_univ_three,segmentCochain,cornerOffset]

omit [DecidableEq V] [DecidableEq E] [DecidableEq C] in
include hc hw in
lemma correctionApex_difference (g : G) (q : P.Position) :
    P.correctionApex v w T (g*(P.cornerOffset v q)⁻¹) q -
      P.correctionApex v w T ((g*P.segment v q)*(P.cornerOffset v (P.next q))⁻¹) (P.next q) =
      P.triangleWeight T g q - P.segmentCochain v w g q := by
  have he : (g*P.segment v q)*(P.cornerOffset v (P.next q))⁻¹ = g*(P.cornerOffset v q)⁻¹ := by
    rw [P.cornerOffset_next v hc]
    group
  rw [he,correctionApex,correctionApex,P.cornerPrimitive_difference _
    (P.correctionIncrement_sum v w T hw (g*(P.cornerOffset v q)⁻¹))]
  simp [correctionIncrement,mul_assoc]

include hc hw in
/-- Values on the three LITERAL oriented triangle boundaries. The second
collar orientation uses a plus rather than silently sharing the polygon sign. -/
theorem triangleCochain_coboundary (g : G) (q : P.Position) :
    (P.triangleCochain v w T g (P.outer q) (P.base q) +
      P.triangleCochain v w T (g*P.value v (P.outer q) (P.base q)) (P.base q) (P.base (P.next q)) -
      P.triangleCochain v w T g (P.outer q) (P.base (P.next q)) = T g q 0) ∧
    (P.triangleCochain v w T g (P.outer q) (P.outer (P.next q)) +
      P.triangleCochain v w T (g*P.value v (P.outer q) (P.outer (P.next q))) (P.outer (P.next q)) (P.base (P.next q)) -
      P.triangleCochain v w T g (P.outer q) (P.base (P.next q)) = T g q 1) ∧
    (P.triangleCochain v w T g (P.outer q) (P.outer (P.next q)) +
      P.triangleCochain v w T (g*P.value v (P.outer q) (P.outer (P.next q))) (P.outer (P.next q)) (P.apex q.1) -
      P.triangleCochain v w T g (P.outer q) (P.apex q.1) = T g q 2) := by
  simp only [triangleCochain,P.cochain_outer_base,P.cochain_base_next,P.cochain_outer_nextbase,
    P.cochain_outer_next,P.value_outer_base,P.value_outer_next,mul_one,zero_add,add_zero]
  constructor
  · unfold correctionDiagonal; abel
  constructor
  · unfold correctionOuter; abel
  · have hn : (P.next q).1 = q.1 := rfl
    rw [←hn,P.cochain_outer_apex,hn,P.cochain_outer_apex]
    have hh := P.correctionApex_difference v w T hc hw g q
    rw [←sub_eq_add_neg,sub_neg_eq_add]
    calc _ = P.correctionOuter v w T g q +
        (P.correctionApex v w T (g*(P.cornerOffset v q)⁻¹) q -
          P.correctionApex v w T ((g*P.segment v q)*(P.cornerOffset v (P.next q))⁻¹) (P.next q)) := by abel
      _ = T g q 2 := by rw [hh]; unfold correctionOuter correctionDiagonal triangleWeight; abel

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/SquarePathFilling.lean
section

namespace OAI

section


/-! A literal square with prescribed boundary paths, constructed from a relative
path homotopy by an explicit compact quotient. -/
noncomputable section
open scoped Topology unitInterval
open Topology
namespace HyperbolicObstruction.SquarePathFilling

def low (s : I) : ℝ := max (2 * (s : ℝ) - 1) 0
def high (s : I) : ℝ := min (2 * (s : ℝ)) 1
lemma bounds (s : I) : 0 ≤ low s ∧ low s ≤ high s ∧ high s ≤ 1 := by
  have h0 := s.property.1
  have h1 := s.property.2
  unfold low high
  constructor
  · exact le_max_right _ _
  constructor
  · apply max_le <;> apply le_min <;> linarith
  · exact min_le_right _ _
lemma sum (s : I) : high s + low s = 2 * (s : ℝ) := by
  unfold high low
  by_cases h : (s : ℝ) ≤ 1/2
  · rw [min_eq_left (by linarith),max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith),max_eq_left (by linarith)]; ring
lemma gap_pos {s : I} (h0 : (0 : ℝ) < s) (h1 : (s : ℝ) < 1) : low s < high s := by
  unfold high low
  apply max_lt <;> apply lt_min <;> linarith
lemma low_continuous : Continuous low := by unfold low; fun_prop
lemma high_continuous : Continuous high := by unfold high; fun_prop

/-- Horizontal parameter selects a broken boundary path; vertical parameter
runs from its common source to its common target. -/
def quotient : C(I × I,I × I) where
  toFun ts :=
    (⟨(1 - (ts.1 : ℝ)) * high ts.2 + (ts.1 : ℝ) * low ts.2, by
      have ht0 := ts.1.property.1
      have ht1 := ts.1.property.2
      have hb := bounds ts.2
      constructor <;> nlinarith⟩,
     ⟨(1 - (ts.1 : ℝ)) * low ts.2 + (ts.1 : ℝ) * high ts.2, by
      have ht0 := ts.1.property.1
      have ht1 := ts.1.property.2
      have hb := bounds ts.2
      constructor <;> nlinarith⟩)
  continuous_toFun := by
    apply Continuous.prodMk <;> apply Continuous.subtype_mk
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (high_continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul (low_continuous.comp continuous_snd))
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (low_continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul (high_continuous.comp continuous_snd))

lemma quotient_sum (t s : I) :
    ((quotient (t,s)).1 : ℝ) + ((quotient (t,s)).2 : ℝ) = 2 * (s : ℝ) := by
  change (1-(t:ℝ))*high s+(t:ℝ)*low s+((1-(t:ℝ))*low s+(t:ℝ)*high s) = _
  nlinarith [sum s]

lemma quotient_fiber {t s t' s' : I} (h : quotient (t,s) = quotient (t',s')) :
    s = s' ∧ (t = t' ∨ s = 0 ∨ s = 1) := by
  have hsum : 2 * (s : ℝ) = 2 * (s' : ℝ) := by
    rw [←quotient_sum t s,←quotient_sum t' s',h]
  have hs : s = s' := Subtype.ext (by linarith)
  refine ⟨hs,?_⟩
  subst s'
  by_cases h0 : s = 0
  · exact Or.inr (Or.inl h0)
  by_cases h1 : s = 1
  · exact Or.inr (Or.inr h1)
  left
  have h0' : (0 : ℝ) < s := lt_of_le_of_ne s.property.1 (by
    intro he; exact h0 (Subtype.ext he.symm))
  have h1' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (by
    intro he; exact h1 (Subtype.ext he))
  have ht := congrArg (fun z : I × I => (z.2 : ℝ)) h
  change (1-(t:ℝ))*low s+(t:ℝ)*high s =
    (1-(t':ℝ))*low s+(t':ℝ)*high s at ht
  have hg := gap_pos h0' h1'
  apply Subtype.ext
  nlinarith

lemma quotient_surjective : Function.Surjective quotient := by
  rintro ⟨x,y⟩
  let s : I := ⟨((x : ℝ)+(y : ℝ))/2,by constructor <;>
    linarith [x.property.1,x.property.2,y.property.1,y.property.2]⟩
  have slo : low s ≤ (y : ℝ) := by
    dsimp [low,s]
    apply max_le <;> linarith [x.property.2,y.property.1]
  have shi : (y : ℝ) ≤ high s := by
    dsimp [high,s]
    apply le_min <;> linarith [x.property.1,y.property.2]
  by_cases hz : high s = low s
  · refine ⟨(0,s),?_⟩
    have hy : (y : ℝ) = low s := by linarith
    have hx : (x : ℝ) = low s := by
      have hh := sum s
      dsimp [s] at hh
      linarith
    apply Prod.ext <;> apply Subtype.ext <;> dsimp [quotient]
    · norm_num; linarith
    · norm_num; exact hy.symm
  · have hp : 0 < high s - low s := by
      have := (bounds s).2.1
      exact sub_pos.mpr (lt_of_le_of_ne this (Ne.symm hz))
    let t : I := ⟨((y : ℝ) - low s)/(high s - low s),by
      constructor
      · exact div_nonneg (sub_nonneg.mpr slo) hp.le
      · exact (div_le_one hp).mpr (by linarith)⟩
    have he : (t : ℝ) * (high s - low s) = (y : ℝ) - low s := by
      dsimp [t]
      exact div_mul_cancel₀ _ hp.ne'
    refine ⟨(t,s),?_⟩
    apply Prod.ext <;> apply Subtype.ext <;> dsimp [quotient]
    · have hh := sum s
      dsimp [s] at hh
      nlinarith
    · nlinarith

lemma quotient_isQuotientMap : IsQuotientMap quotient :=
  quotient.continuous.isClosedMap.isQuotientMap quotient.continuous quotient_surjective

variable {X : Type*} [TopologicalSpace X] {a b c d : X}
  {p : Path a b} {q : Path a c} {r : Path b d} {s : Path c d}

lemma homotopy_fiber (H : (p.trans r).Homotopy (q.trans s))
    {z z' : I × I} (h : quotient z = quotient z') : H z = H z' := by
  rcases z with ⟨t,v⟩
  rcases z' with ⟨t',v'⟩
  obtain ⟨rfl,hh⟩ := quotient_fiber h
  rcases hh with rfl|rfl|rfl <;> simp

/-- The actual square filling, with no extension assumption. -/
def fill (H : (p.trans r).Homotopy (q.trans s)) : C(I × I,X) where
  toFun z := H (quotient_surjective z).choose
  continuous_toFun := by
    apply quotient_isQuotientMap.continuous_iff.mpr
    have he : (fun z => H (quotient_surjective z).choose) ∘ quotient = H := by
      funext z
      exact homotopy_fiber H (quotient_surjective (quotient z)).choose_spec
    rw [he]
    exact H.continuous

lemma fill_quotient (H : (p.trans r).Homotopy (q.trans s)) (z : I × I) :
    fill H (quotient z) = H z :=
  homotopy_fiber H (quotient_surjective (quotient z)).choose_spec

def half (x : I) : I := ⟨(x:ℝ)/2,by constructor <;>
  linarith [x.property.1,x.property.2]⟩
def upper (x : I) : I := ⟨((x:ℝ)+1)/2,by constructor <;>
  linarith [x.property.1,x.property.2]⟩
lemma low_half (x : I) : low (half x) = 0 := by
  dsimp [low,half]; rw [max_eq_right (by linarith [x.property.2])]
lemma high_half (x : I) : high (half x) = (x:ℝ) := by
  dsimp [high,half]; rw [min_eq_left (by linarith [x.property.2])]; ring
lemma low_upper (x : I) : low (upper x) = (x:ℝ) := by
  dsimp [low,upper]; rw [max_eq_left (by linarith [x.property.1])]; ring
lemma high_upper (x : I) : high (upper x) = 1 := by
  dsimp [high,upper]; rw [min_eq_right (by linarith [x.property.1])]

lemma quotient_bottom (x : I) : quotient (0,half x) = (x,0) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [quotient,low_half,high_half]
lemma quotient_left (x : I) : quotient (1,half x) = (0,x) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [quotient,low_half,high_half]
lemma quotient_right (x : I) : quotient (0,upper x) = (1,x) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [quotient,low_upper,high_upper]
lemma quotient_top (x : I) : quotient (1,upper x) = (x,1) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [quotient,low_upper,high_upper]

lemma trans_half (p : Path a b) (r : Path b d) (x : I) :
    p.trans r (half x) = p x := by
  rw [←Path.extend_apply,Path.extend_trans_of_le_half p r (by
    change (x:ℝ)/2 ≤ 1/2; linarith [x.property.2])]
  have he : 2 * (half x : ℝ) = (x:ℝ) := by dsimp [half]; ring
  rw [he,Path.extend_apply]
lemma trans_upper (p : Path a b) (r : Path b d) (x : I) :
    p.trans r (upper x) = r x := by
  rw [←Path.extend_apply,Path.extend_trans_of_half_le p r (by
    change 1/2 ≤ ((x:ℝ)+1)/2; linarith [x.property.1])]
  have he : 2 * (upper x : ℝ) - 1 = (x:ℝ) := by dsimp [upper]; ring
  rw [he,Path.extend_apply]

@[simp] lemma fill_bottom (H : (p.trans r).Homotopy (q.trans s)) (x : I) :
    fill H (x,0) = p x := by
  rw [←quotient_bottom x,fill_quotient]
  simpa using trans_half p r x
@[simp] lemma fill_left (H : (p.trans r).Homotopy (q.trans s)) (x : I) :
    fill H (0,x) = q x := by
  rw [←quotient_left x,fill_quotient]
  simpa using trans_half q s x
@[simp] lemma fill_right (H : (p.trans r).Homotopy (q.trans s)) (x : I) :
    fill H (1,x) = r x := by
  rw [←quotient_right x,fill_quotient]
  simpa using trans_upper p r x
@[simp] lemma fill_top (H : (p.trans r).Homotopy (q.trans s)) (x : I) :
    fill H (x,1) = s x := by
  rw [←quotient_top x,fill_quotient]
  simpa using trans_upper q s x

end HyperbolicObstruction.SquarePathFilling
end
end

section

end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/EdgeContraction.lean
section

namespace OAI

section


/-! In a genuinely simply connected space, individual graph edges contract
with arbitrary prescribed vertex tracks. -/
noncomputable section
open scoped Topology unitInterval
namespace HyperbolicObstruction.EdgeContraction
variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
  {a b z : X} (p : Path a b) (pa : Path a z) (pb : Path b z)

def square : C(I × I,X) := SquarePathFilling.fill
  (SimplyConnectedSpace.paths_homotopic (p.trans pb) (pa.trans (Path.refl z))).some

def contraction : C(I × I,X) := (square p pa pb).comp ⟨Prod.swap,continuous_swap⟩
@[simp] lemma contraction_initial (s : I) : contraction p pa pb (0,s) = p s :=
  SquarePathFilling.fill_bottom _ s
@[simp] lemma contraction_final (s : I) : contraction p pa pb (1,s) = z :=
  SquarePathFilling.fill_top _ s
@[simp] lemma contraction_left (t : I) : contraction p pa pb (t,0) = pa t :=
  SquarePathFilling.fill_left _ t
@[simp] lemma contraction_right (t : I) : contraction p pa pb (t,1) = pb t :=
  SquarePathFilling.fill_right _ t

end HyperbolicObstruction.EdgeContraction
end
end

section

end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ParameterizedSquareFilling.lean
section

namespace OAI

/-! Boundary-prescribed fillings depend continuously on parameters. This gives
literal square-prism extensions, rather than formal cellular coefficients. -/
noncomputable section

open scoped Topology unitInterval
open Topology
namespace HyperbolicObstruction.SquarePathFilling
variable {X : Type*} [TopologicalSpace X] {a b c d : X}
  {p : Path a b} {q : Path a c} {r : Path b d} {s : Path c d}

lemma quotient_zero (t : I) : quotient (t,0) = (0,0) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [quotient,low,high]
lemma quotient_one (t : I) : quotient (t,1) = (1,1) := by
  apply Prod.ext <;> apply Subtype.ext <;> norm_num [quotient,low,high]

/-- Recover the relative path homotopy from a genuine square having the
specified four boundary sides. -/
def unfill (f : C(I × I,X))
    (hb : ∀ x, f (x,0) = p x) (hl : ∀ x, f (0,x) = q x)
    (hr : ∀ x, f (1,x) = r x) (ht : ∀ x, f (x,1) = s x) :
    (p.trans r).Homotopy (q.trans s) where
  toContinuousMap := f.comp quotient
  map_zero_left x := by
    by_cases hx : (x:ℝ) ≤ 1/2
    · have hlow : low x = 0 := by unfold low; rw [max_eq_right (by linarith)]
      have hhigh : high x = 2*(x:ℝ) := by unfold high; rw [min_eq_left (by linarith)]
      have he : quotient (0,x) = (⟨2*(x:ℝ),by constructor <;> linarith [x.property.1]⟩,0) := by
        apply Prod.ext <;> apply Subtype.ext <;> simp [quotient,hlow,hhigh]
      change f (quotient (0,x)) = _
      rw [he,hb]
      change _ = p.trans r x
      rw [Path.trans_apply,dite_eq_left hx]
    · have hlow : low x = 2*(x:ℝ)-1 := by unfold low; rw [max_eq_left (by linarith)]
      have hhigh : high x = 1 := by unfold high; rw [min_eq_right (by linarith)]
      have he : quotient (0,x) = (1,⟨2*(x:ℝ)-1,by constructor <;> linarith [x.property.2]⟩) := by
        apply Prod.ext <;> apply Subtype.ext <;> simp [quotient,hlow,hhigh]
      change f (quotient (0,x)) = _
      rw [he,hr]
      change _ = p.trans r x
      rw [Path.trans_apply,dite_eq_right hx]
  map_one_left x := by
    by_cases hx : (x:ℝ) ≤ 1/2
    · have hlow : low x = 0 := by unfold low; rw [max_eq_right (by linarith)]
      have hhigh : high x = 2*(x:ℝ) := by unfold high; rw [min_eq_left (by linarith)]
      have he : quotient (1,x) = (0,⟨2*(x:ℝ),by constructor <;> linarith [x.property.1]⟩) := by
        apply Prod.ext <;> apply Subtype.ext <;> simp [quotient,hlow,hhigh]
      change f (quotient (1,x)) = _
      rw [he,hl]
      change _ = q.trans s x
      rw [Path.trans_apply,dite_eq_left hx]
    · have hlow : low x = 2*(x:ℝ)-1 := by unfold low; rw [max_eq_left (by linarith)]
      have hhigh : high x = 1 := by unfold high; rw [min_eq_right (by linarith)]
      have he : quotient (1,x) = (⟨2*(x:ℝ)-1,by constructor <;> linarith [x.property.2]⟩,1) := by
        apply Prod.ext <;> apply Subtype.ext <;> simp [quotient,hlow,hhigh]
      change f (quotient (1,x)) = _
      rw [he,ht]
      change _ = q.trans s x
      rw [Path.trans_apply,dite_eq_right hx]
  prop' t x hx := by
    rcases hx with rfl|hx
    · change f (quotient (t,0)) = _
      rw [quotient_zero,hb]; simp
    · simp only [Set.mem_singleton_iff] at hx
      subst x
      change f (quotient (t,1)) = _
      rw [quotient_one,hr]; simp

@[simp] lemma fill_unfill (f : C(I × I,X))
    (hb : ∀ x, f (x,0) = p x) (hl : ∀ x, f (0,x) = q x)
    (hr : ∀ x, f (1,x) = r x) (ht : ∀ x, f (x,1) = s x) :
    fill (unfill f hb hl hr ht) = f := by
  ext z
  obtain ⟨z,rfl⟩ := quotient_surjective z
  rw [fill_quotient]; rfl

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]

/-- The product quotient is an actual compact closed quotient, ensuring
continuous families of fillings without a choice-continuity assumption. -/
def paramQuotient : C(T × (I × I),T × (I × I)) :=
  (ContinuousMap.id T).prodMap quotient
omit [CompactSpace T] [T2Space T] in
lemma paramQuotient_surjective : Function.Surjective (paramQuotient (T := T)) := by
  rintro ⟨t,z⟩
  obtain ⟨w,rfl⟩ := quotient_surjective z
  exact ⟨(t,w),rfl⟩
lemma paramQuotient_isQuotientMap : IsQuotientMap (paramQuotient (T := T)) :=
  paramQuotient.continuous.isClosedMap.isQuotientMap paramQuotient.continuous
    paramQuotient_surjective

variable (b : X)
omit [CompactSpace T] [T2Space T] in
lemma loopFamily_fiber (F : C(T × I,Path b b)) (t : T)
    {z z' : I × I} (h : quotient z = quotient z') : F (t,z.1) z.2 = F (t,z'.1) z'.2 := by
  rcases z with ⟨v,s⟩
  rcases z' with ⟨v',s'⟩
  obtain ⟨rfl,hh⟩ := quotient_fiber h
  rcases hh with rfl|rfl|rfl <;> simp

/-- A family of loop-space paths determines a family of actual square maps. -/
def paramFill (F : C(T × I,Path b b)) : C(T × (I × I),X) where
  toFun tz := F (tz.1,(quotient_surjective tz.2).choose.1)
    (quotient_surjective tz.2).choose.2
  continuous_toFun := by
    apply paramQuotient_isQuotientMap.continuous_iff.mpr
    have he : (fun tz : T × (I × I) => F (tz.1,(quotient_surjective tz.2).choose.1)
        (quotient_surjective tz.2).choose.2) ∘ paramQuotient =
        fun tz : T × (I × I) => F (tz.1,tz.2.1) tz.2.2 := by
      funext tz
      exact loopFamily_fiber b F tz.1 (quotient_surjective (quotient tz.2)).choose_spec
    rw [he]
    exact Path.continuous_uncurry_iff.mpr (F.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      |>.comp (continuous_id.prodMk (continuous_snd.comp continuous_snd))

lemma paramFill_quotient (F : C(T × I,Path b b)) (t : T) (z : I × I) :
    paramFill b F (t,quotient z) = F (t,z.1) z.2 := by
  exact loopFamily_fiber b F t (quotient_surjective (quotient z)).choose_spec

end HyperbolicObstruction.SquarePathFilling
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BasedSquareContraction.lean
section

namespace OAI

/-! A vanishing actual pi-2 obstruction constructs a continuous square
contraction with four independently prescribed edge contractions. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.BasedSquareContraction
open HSpacePathObstruction
variable {X : Type*} [TopologicalSpace X] (b : X)
variable {p q r s : Path b b}
variable (f : C(I × I,X))
  (hb : ∀ x, f (x,0) = p x) (hl : ∀ x, f (0,x) = q x)
  (hr : ∀ x, f (1,x) = r x) (ht : ∀ x, f (x,1) = s x)

def facePath : Path (p.trans r) (q.trans s) :=
  PathHomotopyTopology.fromHomotopy (SquarePathFilling.unfill f hb hl hr ht)

variable (hp : Path p (Path.refl b)) (hq : Path q (Path.refl b)) (hr' : Path r (Path.refl b)) (hs : Path s (Path.refl b))

def faceObstruction : FundamentalGroup (Path b b) (Path.refl b) :=
  obstruction (facePath b f hb hl hr ht) hp hr' hq hs

variable (hz : faceObstruction b f hb hl hr ht hp hq hr' hs = 1)

def loopSquare : C(I × I,Path b b) :=
  SquarePathFilling.fill
    ((obstruction_vanishes_iff (facePath b f hb hl hr ht) hp hr' hq hs).mp hz).some

@[simp] lemma loopSquare_bottom (t : I) :
    loopSquare b f hb hl hr ht hp hq hr' hs hz (t,0) = (hp t).trans (hr' t) :=
  SquarePathFilling.fill_bottom _ t
@[simp] lemma loopSquare_top (t : I) :
    loopSquare b f hb hl hr ht hp hq hr' hs hz (t,1) = (hq t).trans (hs t) :=
  SquarePathFilling.fill_top _ t
@[simp] lemma loopSquare_left (t : I) :
    loopSquare b f hb hl hr ht hp hq hr' hs hz (0,t) = facePath b f hb hl hr ht t :=
  SquarePathFilling.fill_left _ t
@[simp] lemma loopSquare_right (t : I) :
    loopSquare b f hb hl hr ht hp hq hr' hs hz (1,t) = Path.refl b :=
  SquarePathFilling.fill_right _ t

/-- Literal face homotopy. Its domain is the actual closed square prism. -/
def contraction : C(I × (I × I),X) :=
  SquarePathFilling.paramFill b (loopSquare b f hb hl hr ht hp hq hr' hs hz)

@[simp] lemma contraction_initial (z : I × I) :
    contraction b f hb hl hr ht hp hq hr' hs hz (0,z) = f z := by
  obtain ⟨z,rfl⟩ := SquarePathFilling.quotient_surjective z
  unfold contraction
  rw [SquarePathFilling.paramFill_quotient,loopSquare_left]
  rfl
@[simp] lemma contraction_final (z : I × I) :
    contraction b f hb hl hr ht hp hq hr' hs hz (1,z) = b := by
  obtain ⟨z,rfl⟩ := SquarePathFilling.quotient_surjective z
  unfold contraction
  rw [SquarePathFilling.paramFill_quotient,loopSquare_right]
  rfl
@[simp] lemma contraction_bottom (t x : I) :
    contraction b f hb hl hr ht hp hq hr' hs hz (t,(x,0)) = hp t x := by
  unfold contraction
  rw [←SquarePathFilling.quotient_bottom x,SquarePathFilling.paramFill_quotient,loopSquare_bottom]
  exact SquarePathFilling.trans_half _ _ x
@[simp] lemma contraction_right (t x : I) :
    contraction b f hb hl hr ht hp hq hr' hs hz (t,(1,x)) = hr' t x := by
  unfold contraction
  rw [←SquarePathFilling.quotient_right x,SquarePathFilling.paramFill_quotient,loopSquare_bottom]
  exact SquarePathFilling.trans_upper _ _ x
@[simp] lemma contraction_left (t x : I) :
    contraction b f hb hl hr ht hp hq hr' hs hz (t,(0,x)) = hq t x := by
  unfold contraction
  rw [←SquarePathFilling.quotient_left x,SquarePathFilling.paramFill_quotient,loopSquare_top]
  exact SquarePathFilling.trans_half _ _ x
@[simp] lemma contraction_top (t x : I) :
    contraction b f hb hl hr ht hp hq hr' hs hz (t,(x,1)) = hs t x := by
  unfold contraction
  rw [←SquarePathFilling.quotient_top x,SquarePathFilling.paramFill_quotient,loopSquare_top]
  exact SquarePathFilling.trans_upper _ _ x

end HyperbolicObstruction.BasedSquareContraction
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BasedTriangleContraction.lean
section

namespace OAI

/-! The actual triangular pi2 obstruction has a literal contracting prism
when the three oriented edge corrections have the prescribed coboundary. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.BasedTriangleContraction
open TriangleSquare HSpacePathObstruction
variable {X : Type*} [TopologicalSpace X] (b : X)
local notation "e" => Path.refl b
variable (f : C(Triangle,X))
  (hb : ∀ s, f (quotient (s,0)) = b)
  (hl : ∀ s, f (quotient (0,s)) = b)
  (hr : ∀ s, f (quotient (1,s)) = b)

include hr in
lemma top_const (s : I) : f (quotient (s,1)) = b := by
  rw [quotient_one,←quotient_one (1 : I)]
  exact hr 1

def theta : FundamentalGroup (Path b b) e :=
  BasedSquareContraction.faceObstruction b (p:=e) (q:=e) (r:=e) (s:=e) (f.comp quotient) hb hl hr (top_const b f hr)
    (Path.refl e) (Path.refl e) (Path.refl e) (Path.refl e)

variable (u01 u02 u12 : Path (Path.refl b) (Path.refl b))
  (hu : loopClass u02 * theta b f hb hl hr = loopClass u01 * loopClass u12)

lemma corrected_zero (hu : loopClass u02 * theta b f hb hl hr = loopClass u01 * loopClass u12) :
    BasedSquareContraction.faceObstruction b (p:=e) (q:=e) (r:=e) (s:=e) (f.comp quotient) hb hl hr (top_const b f hr)
      ((Path.refl e).trans u01) ((Path.refl e).trans u02)
      ((Path.refl e).trans u12) ((Path.refl e).trans (Path.refl e)) = 1 := by
  unfold BasedSquareContraction.faceObstruction
  rw [correction]
  have he : loopClass (Path.refl e) = 1 := rfl
  rw [he,mul_one]
  change (loopClass u02 * theta b f hb hl hr) * (loopClass u01 * loopClass u12)⁻¹ = 1
  rw [hu,mul_inv_cancel]

def square : C(I × (I × I),X) :=
  BasedSquareContraction.contraction b (p:=e) (q:=e) (r:=e) (s:=e) (f.comp quotient) hb hl hr (top_const b f hr)
    ((Path.refl e).trans u01) ((Path.refl e).trans u02)
    ((Path.refl e).trans u12) ((Path.refl e).trans (Path.refl e))
    (corrected_zero b f hb hl hr u01 u02 u12 hu)

lemma square_top (t s : I) : square b f hb hl hr u01 u02 u12 hu (t,(s,1)) = b := by
  calc
    _ = ((Path.refl e).trans (Path.refl e)) t s :=
      BasedSquareContraction.contraction_top b (p := e) (q := e) (r := e) (s := e)
        (f.comp quotient) hb hl hr (top_const b f hr)
        ((Path.refl e).trans u01) ((Path.refl e).trans u02)
        ((Path.refl e).trans u12) ((Path.refl e).trans (Path.refl e))
        (corrected_zero b f hb hl hr u01 u02 u12 hu) t s
    _ = b := congrArg (fun p : Path e e => p t s) Path.refl_trans_refl

def contraction : C(I × Triangle,X) := TriangleSquare.descend
  (square b f hb hl hr u01 u02 u12 hu)
  (fun t s => (square_top b f hb hl hr u01 u02 u12 hu t s).trans
    (square_top b f hb hl hr u01 u02 u12 hu t 0).symm)

lemma contraction_initial (z : Triangle) : contraction b f hb hl hr u01 u02 u12 hu (0,z) = f z := by
  obtain ⟨z,rfl⟩ := quotient_surjective z
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_initial _ _ _ _ _ _ _ _ _ _ _ z
lemma contraction_final (z : Triangle) : contraction b f hb hl hr u01 u02 u12 hu (1,z) = b := by
  obtain ⟨z,rfl⟩ := quotient_surjective z
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_final _ _ _ _ _ _ _ _ _ _ _ z
lemma contraction_bottom (t s : I) :
    contraction b f hb hl hr u01 u02 u12 hu (t,quotient (s,0)) = ((Path.refl e).trans u01) t s := by
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_bottom _ _ _ _ _ _ _ _ _ _ _ t s
lemma contraction_left (t s : I) :
    contraction b f hb hl hr u01 u02 u12 hu (t,quotient (0,s)) = ((Path.refl e).trans u02) t s := by
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_left _ _ _ _ _ _ _ _ _ _ _ t s
lemma contraction_right (t s : I) :
    contraction b f hb hl hr u01 u02 u12 hu (t,quotient (1,s)) = ((Path.refl e).trans u12) t s := by
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_right _ _ _ _ _ _ _ _ _ _ _ t s

end HyperbolicObstruction.BasedTriangleContraction
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/VoltageGraphHomotopy.lean
section

namespace OAI

/-! A coherent contraction of the actual lifted one-skeleton. The negative
orientation uses spatial reversal of the SAME square, not another choice. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

omit [Fintype V] [LinearOrder V] [TopologicalSpace G] [DiscreteTopology G] in
lemma value_reverse_mul {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    (g * v.value a b) * v.value b a = g := by
  rw [mul_assoc,v.reverse h,mul_inv_cancel,mul_one]

variable [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
def vertexTrack (a : V) (g : G) : Path (v.vertexLift a g) z := by
  classical
  exact if h : v.vertexLift a g = z then (Path.refl z).cast h rfl
  else (PathConnectedSpace.joined (v.vertexLift a g) z).some

omit [LinearOrder V] in
lemma vertexTrack_fixed (a : V) (g : G) (h : v.vertexLift a g = z) (t : I) :
    v.vertexTrack z a g t = z := by
  simp [vertexTrack,h]

def rawEdgeHomotopy {a b : V} (h : {a,b} ∈ K.faces) (g : G) : C(I × I,v.TotalSpace) :=
  EdgeContraction.contraction (v.edgeLift h g) (v.vertexTrack z a g)
    (v.vertexTrack z b (g * v.value a b))

def edgeHomotopy {a b : V} (h : {a,b} ∈ K.faces) (g : G) : C(I × I,v.TotalSpace) :=
  if a = b then (v.vertexTrack z a g).toContinuousMap.comp (⟨Prod.fst,continuous_fst⟩ : C(I × I,I))
  else if a < b then v.rawEdgeHomotopy z h g
  else (v.rawEdgeHomotopy z (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
    (g*v.value a b)).comp ⟨fun ts => (ts.1,unitInterval.symm ts.2),by fun_prop⟩

lemma edgeHomotopy_initial {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.edgeHomotopy z h g (0,s) = v.edgeLift h g s := by
  unfold edgeHomotopy
  split_ifs with hab hlt
  · subst b
    change v.vertexTrack z a g 0 = _
    rw [Path.source]
    exact (v.edgeLift_self a g s).symm
  · exact EdgeContraction.contraction_initial _ _ _ s
  · change v.rawEdgeHomotopy z _ _ (0,unitInterval.symm s) = _
    rw [rawEdgeHomotopy,EdgeContraction.contraction_initial,v.edgeLift_reverse,unitInterval.symm_symm]

lemma edgeHomotopy_final {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.edgeHomotopy z h g (1,s) = z := by
  unfold edgeHomotopy
  split_ifs
  · exact Path.target _
  · exact EdgeContraction.contraction_final _ _ _ s
  · exact EdgeContraction.contraction_final _ _ _ (unitInterval.symm s)

lemma edgeHomotopy_left {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeHomotopy z h g (t,0) = v.vertexTrack z a g t := by
  unfold edgeHomotopy
  split_ifs
  · rfl
  · exact EdgeContraction.contraction_left _ _ _ t
  · change v.rawEdgeHomotopy z _ _ (t,unitInterval.symm 0) = _
    rw [unitInterval.symm_zero,rawEdgeHomotopy,EdgeContraction.contraction_right,v.value_reverse_mul h]

lemma edgeHomotopy_right {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeHomotopy z h g (t,1) = v.vertexTrack z b (g*v.value a b) t := by
  unfold edgeHomotopy
  split_ifs with hab hlt
  · subst b
    change v.vertexTrack z a g t = v.vertexTrack z a (g*v.value a a) t
    rw [v.self a,mul_one]
  · exact EdgeContraction.contraction_right _ _ _ t
  · change v.rawEdgeHomotopy z _ _ (t,unitInterval.symm 1) = _
    rw [unitInterval.symm_one,rawEdgeHomotopy,EdgeContraction.contraction_left]

lemma edgeHomotopy_reverse {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t s : I) :
    v.edgeHomotopy z (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
      (g*v.value a b) (t,s) = v.edgeHomotopy z h g (t,unitInterval.symm s) := by
  by_cases hab : a = b
  · subst b
    simp only [edgeHomotopy,ite_true,eq_self]
    change v.vertexTrack z a (g*v.value a a) t = v.vertexTrack z a g t
    rw [v.self a,mul_one]
  by_cases hlt : a < b
  · have hnl : ¬ b < a := not_lt_of_gt hlt
    simp only [edgeHomotopy,hab,Ne.symm hab,ite_false,hlt,hnl,ite_true,ContinuousMap.comp_apply]
    rw [v.value_reverse_mul h]
    rfl
  · have hgt : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab)
    simp only [edgeHomotopy,hab,Ne.symm hab,ite_false,hlt,hgt,ite_true,ContinuousMap.comp_apply]
    change _ = v.rawEdgeHomotopy z _ _ (t,unitInterval.symm (unitInterval.symm s))
    rw [unitInterval.symm_symm]

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/TriangleSquareFurther.lean
section

namespace OAI

noncomputable section

open scoped Topology unitInterval

namespace HyperbolicObstruction.TriangleSquare

lemma eq_bottom_of_zero (z : Triangle) (hz : z.val 2 = 0) :
    z = quotient (⟨z.val 1,z.property.1 1,coord_le_one z 1⟩,0) := by
  have hh := sum_coords z
  apply Subtype.ext
  rw [quotient_zero]
  apply funext; intro i; fin_cases i <;> dsimp
  all_goals first | exact hz | rfl | linarith
lemma eq_left_of_zero (z : Triangle) (hz : z.val 1 = 0) :
    z = quotient (0,⟨z.val 2,z.property.1 2,coord_le_one z 2⟩) := by
  have hh := sum_coords z
  apply Subtype.ext
  rw [quotient_left]
  apply funext; intro i; fin_cases i <;> dsimp
  all_goals first | exact hz | rfl | linarith
lemma eq_right_of_zero (z : Triangle) (hz : z.val 0 = 0) :
    z = quotient (1,⟨z.val 2,z.property.1 2,coord_le_one z 2⟩) := by
  have hh := sum_coords z
  apply Subtype.ext
  rw [quotient_right]
  apply funext; intro i; fin_cases i <;> dsimp
  all_goals first | exact hz | rfl | linarith

end HyperbolicObstruction.TriangleSquare
end

end OAI

end
