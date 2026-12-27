-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.MetricHexagon
import OAI.Geometry.HyperbolicGroups.BoundaryRotation

-- OAI/Geometry/HyperbolicGroups/MacroCertificate.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.MacroGraph
open IncidenceTemplate

/-- The literal 15-vertex macro graph: point and line vertices, and the single
subdivision vertex of the exceptional incidence D--CD. -/
abbrev Vertex := (Fin 7 ⊕ Fin 7) ⊕ Unit

def point (i : Fin 7) : Vertex := .inl (.inl i)
def line (l : Fin 7) : Vertex := .inl (.inr l)
def exceptional : Vertex := .inr ()

def Adjacent : Vertex → Vertex → Prop
  | .inl (.inl i), .inl (.inr l) => Incident i l ∧ (i,l) ≠ (3,4)
  | .inl (.inr l), .inl (.inl i) => Incident i l ∧ (i,l) ≠ (3,4)
  | .inl (.inl i), .inr _ => i = 3
  | .inr _, .inl (.inl i) => i = 3
  | .inl (.inr l), .inr _ => l = 4
  | .inr _, .inl (.inr l) => l = 4
  | _, _ => False
instance (a b : Vertex) : Decidable (Adjacent a b) := by
  rcases a with ((i|l)|⟨⟩) <;> rcases b with ((j|m)|⟨⟩) <;> unfold Adjacent <;> infer_instance

lemma adjacent_symm {a b : Vertex} (h : Adjacent a b) : Adjacent b a := by
  rcases a with ((i|l)|⟨⟩) <;> rcases b with ((j|m)|⟨⟩) <;> exact h

lemma adjacent_ne {a b : Vertex} (h : Adjacent a b) : a ≠ b := by
  rintro rfl
  rcases a with ((i|l)|⟨⟩) <;> exact h

/-- Keep at most the specified two points, but retain every line and the
subdivision vertex. Such an induced graph is a forest. -/
def Allowed (p q : Fin 7) : Vertex → Prop
  | .inl (.inl i) => i = p ∨ i = q
  | _ => True
instance (p q : Fin 7) (a : Vertex) : Decidable (Allowed p q a) := by
  rcases a with ((i|l)|⟨⟩) <;> unfold Allowed <;> infer_instance

/-- A leaf-elimination certificate, rooted at p. Ranks strictly rise towards
the unique common line and the root; the exceptional rank subdivides its edge.
This is a formula on the actual seven Fano vectors, not a graph hypothesis. -/
def rank (p q : Fin 7) : Vertex → ℕ
  | .inl (.inl i) => if i = p then 8 else if i = q then 4 else 0
  | .inl (.inr l) => if p ≠ q ∧ Incident p l ∧ Incident q l then 6 else 2
  | .inr _ => if (3:Fin 7) = p ∨ (3:Fin 7) = q then
      if p ≠ q ∧ Incident p 4 ∧ Incident q 4 then if p = 3 then 7 else 5 else 3
    else 1

def Certificate (p q : Fin 7) : Prop :=
  ∀ v a b : Vertex, (Allowed p q v ∧ Allowed p q a ∧ Allowed p q b ∧
    Adjacent v a ∧ Adjacent v b ∧ rank p q v ≤ rank p q a ∧ rank p q v ≤ rank p q b) → a = b
instance (p q : Fin 7) : Decidable (Certificate p q) := by
  unfold Certificate
  infer_instance

private lemma certificate_0_0 : Certificate 0 0 := by decide
private lemma certificate_0_1 : Certificate 0 1 := by decide
private lemma certificate_0_2 : Certificate 0 2 := by decide
private lemma certificate_0_3 : Certificate 0 3 := by decide
private lemma certificate_0_4 : Certificate 0 4 := by decide
private lemma certificate_0_5 : Certificate 0 5 := by decide
private lemma certificate_0_6 : Certificate 0 6 := by decide
private lemma certificate_1_0 : Certificate 1 0 := by decide
private lemma certificate_1_1 : Certificate 1 1 := by decide
private lemma certificate_1_2 : Certificate 1 2 := by decide
private lemma certificate_1_3 : Certificate 1 3 := by decide
private lemma certificate_1_4 : Certificate 1 4 := by decide
private lemma certificate_1_5 : Certificate 1 5 := by decide
private lemma certificate_1_6 : Certificate 1 6 := by decide
private lemma certificate_2_0 : Certificate 2 0 := by decide
private lemma certificate_2_1 : Certificate 2 1 := by decide
private lemma certificate_2_2 : Certificate 2 2 := by decide
private lemma certificate_2_3 : Certificate 2 3 := by decide
private lemma certificate_2_4 : Certificate 2 4 := by decide
private lemma certificate_2_5 : Certificate 2 5 := by decide
private lemma certificate_2_6 : Certificate 2 6 := by decide
private lemma certificate_3_0 : Certificate 3 0 := by decide
private lemma certificate_3_1 : Certificate 3 1 := by decide
private lemma certificate_3_2 : Certificate 3 2 := by decide
private lemma certificate_3_3 : Certificate 3 3 := by decide
private lemma certificate_3_4 : Certificate 3 4 := by decide
private lemma certificate_3_5 : Certificate 3 5 := by decide
private lemma certificate_3_6 : Certificate 3 6 := by decide
private lemma certificate_4_0 : Certificate 4 0 := by decide
private lemma certificate_4_1 : Certificate 4 1 := by decide
private lemma certificate_4_2 : Certificate 4 2 := by decide
private lemma certificate_4_3 : Certificate 4 3 := by decide
private lemma certificate_4_4 : Certificate 4 4 := by decide
private lemma certificate_4_5 : Certificate 4 5 := by decide
private lemma certificate_4_6 : Certificate 4 6 := by decide
private lemma certificate_5_0 : Certificate 5 0 := by decide
private lemma certificate_5_1 : Certificate 5 1 := by decide
private lemma certificate_5_2 : Certificate 5 2 := by decide
private lemma certificate_5_3 : Certificate 5 3 := by decide
private lemma certificate_5_4 : Certificate 5 4 := by decide
private lemma certificate_5_5 : Certificate 5 5 := by decide
private lemma certificate_5_6 : Certificate 5 6 := by decide
private lemma certificate_6_0 : Certificate 6 0 := by decide
private lemma certificate_6_1 : Certificate 6 1 := by decide
private lemma certificate_6_2 : Certificate 6 2 := by decide
private lemma certificate_6_3 : Certificate 6 3 := by decide
private lemma certificate_6_4 : Certificate 6 4 := by decide
private lemma certificate_6_5 : Certificate 6 5 := by decide
private lemma certificate_6_6 : Certificate 6 6 := by decide

lemma certificate (p q : Fin 7) : Certificate p q := by
  fin_cases p <;> fin_cases q
  · exact certificate_0_0
  · exact certificate_0_1
  · exact certificate_0_2
  · exact certificate_0_3
  · exact certificate_0_4
  · exact certificate_0_5
  · exact certificate_0_6
  · exact certificate_1_0
  · exact certificate_1_1
  · exact certificate_1_2
  · exact certificate_1_3
  · exact certificate_1_4
  · exact certificate_1_5
  · exact certificate_1_6
  · exact certificate_2_0
  · exact certificate_2_1
  · exact certificate_2_2
  · exact certificate_2_3
  · exact certificate_2_4
  · exact certificate_2_5
  · exact certificate_2_6
  · exact certificate_3_0
  · exact certificate_3_1
  · exact certificate_3_2
  · exact certificate_3_3
  · exact certificate_3_4
  · exact certificate_3_5
  · exact certificate_3_6
  · exact certificate_4_0
  · exact certificate_4_1
  · exact certificate_4_2
  · exact certificate_4_3
  · exact certificate_4_4
  · exact certificate_4_5
  · exact certificate_4_6
  · exact certificate_5_0
  · exact certificate_5_1
  · exact certificate_5_2
  · exact certificate_5_3
  · exact certificate_5_4
  · exact certificate_5_5
  · exact certificate_5_6
  · exact certificate_6_0
  · exact certificate_6_1
  · exact certificate_6_2
  · exact certificate_6_3
  · exact certificate_6_4
  · exact certificate_6_5
  · exact certificate_6_6


end HyperbolicObstruction.MacroGraph
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/MacroCycle.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.MacroGraph
open IncidenceTemplate

/-- Every nonempty vertex subset all of whose vertices have two distinct
neighbors in the subset contains at least three point vertices. -/
theorem three_points (S : Finset Vertex) (hne : S.Nonempty)
    (hn : ∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Adjacent v a ∧ Adjacent v b) :
    3 ≤ (Finset.univ.filter (fun i => point i ∈ S)).card := by
  classical
  by_contra! hc
  let P := Finset.univ.filter (fun i => point i ∈ S)
  have hP : P.card ≤ 2 := by dsimp [P]; omega
  obtain ⟨p,q,hpq⟩ : ∃ p q : Fin 7, ∀ i ∈ P, i = p ∨ i = q := by
    rcases Nat.lt_or_eq_of_le hP with h | h
    · have h' : P.card ≤ 1 := by omega
      by_cases hp : P.Nonempty
      · obtain ⟨p,hp⟩ := hp
        exact ⟨p,p,fun i hi => Or.inl ((Finset.card_le_one.mp h') i hi p hp)⟩
      · exact ⟨0,0,fun i hi => False.elim (hp ⟨i,hi⟩)⟩
    · obtain ⟨p,q,_,hpq⟩ := Finset.card_eq_two.mp h
      refine ⟨p,q,?_⟩
      intro i hi
      simpa only [hpq,Finset.mem_insert,Finset.mem_singleton] using hi
  have ha : ∀ v ∈ S, Allowed p q v := by
    intro v hv
    rcases v with ((i|l)|⟨⟩)
    · apply hpq i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    · trivial
    · trivial
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image S (rank p q) hne
  obtain ⟨a,haS,b,hbS,hab,hva,hvb⟩ := hn v hv
  exact hab (certificate p q v a b ⟨ha v hv, ha a haS, ha b hbS, hva, hvb,
    hmin a haS, hmin b hbS⟩)

/-- A cyclic simple macro polygon with at least three sides, expressed by its
actual vertices and successor. The normal-form splitting must produce this
data; all template bounds below are derived. -/
structure Polygon where
  n : ℕ
  vertex : Fin n → Vertex
  next : Equiv.Perm (Fin n)
  injective : Function.Injective vertex
  adjacent : ∀ i, Adjacent (vertex i) (vertex (next i))
  no_backtrack : ∀ i, next (next i) ≠ i

namespace Polygon
variable (P : Polygon)

def vertices : Finset Vertex := Finset.univ.image P.vertex

def points : Finset (Fin 7) := Finset.univ.filter (fun i => point i ∈ P.vertices)

lemma perimeter_le : P.n ≤ 15 := by
  have h := Fintype.card_le_of_injective P.vertex P.injective
  simpa [Vertex] using h

lemma two_neighbors : ∀ v ∈ P.vertices, ∃ a ∈ P.vertices, ∃ b ∈ P.vertices,
    a ≠ b ∧ Adjacent v a ∧ Adjacent v b := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  refine ⟨P.vertex (P.next i),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,
    P.vertex (P.next.symm i),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,?_,P.adjacent i,?_⟩
  · intro h
    have hi := P.injective h
    have he := congrArg P.next hi
    simp only [Equiv.apply_symm_apply] at he
    exact P.no_backtrack i he
  · have h := adjacent_symm (P.adjacent (P.next.symm i))
    simpa only [Equiv.apply_symm_apply] using h

lemma points_ge (h : 0 < P.n) : 3 ≤ P.points.card := by
  apply three_points P.vertices _ P.two_neighbors
  exact ⟨P.vertex ⟨0,h⟩,Finset.mem_image.mpr ⟨⟨0,h⟩,Finset.mem_univ _,rfl⟩⟩

end Polygon
end HyperbolicObstruction.MacroGraph
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/MacroWalk.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.MacroGraph

def graph : SimpleGraph Vertex where
  Adj := Adjacent
  symm := ⟨fun _ _ => adjacent_symm⟩
  loopless := ⟨fun _ adjacent => adjacent_ne adjacent rfl⟩

/-- The actual vertex-simple macro polygon obtained from a library cycle. -/
def ofCycle {u : Vertex} (p : graph.Walk u u) (hp : p.IsCycle) : Polygon where
  n := p.length
  vertex i := p.getVert i.val
  next := finRotate p.length
  injective := by
    intro i j h
    apply Fin.ext
    exact hp.getVert_injOn' (by simpa using Nat.le_sub_one_of_lt i.isLt)
      (by simpa using Nat.le_sub_one_of_lt j.isLt) h
  adjacent := by
    intro i
    have : NeZero p.length := ⟨by have := hp.three_le_length; omega⟩
    have hone : ((1 : Fin p.length) : ℕ) = 1 := by
      change 1 % p.length = 1
      exact Nat.mod_eq_of_lt (by have := hp.three_le_length; omega)
    have h := p.adj_getVert_succ i.isLt
    change Adjacent (p.getVert i.val) (p.getVert (i.val + 1)) at h
    change Adjacent (p.getVert i.val) (p.getVert (finRotate p.length i).val)
    rw [finRotate_apply,Fin.val_add]
    by_cases hi : i.val + 1 < p.length
    · simpa only [hone,
        Nat.mod_eq_of_lt hi] using h
    · have he : i.val + 1 = p.length := by omega
      simpa only [hone,
        he,Nat.mod_self,SimpleGraph.Walk.getVert_length,SimpleGraph.Walk.getVert_zero] using h
  no_backtrack := by
    intro i he
    have : NeZero p.length := ⟨by have := hp.three_le_length; omega⟩
    simp only [finRotate_apply] at he
    have hval := congrArg Fin.val he
    have h3 := hp.three_le_length
    have hone : ((1 : Fin p.length) : ℕ) = 1 := by
      change 1 % p.length = 1
      exact Nat.mod_eq_of_lt (by omega)
    simp only [Fin.val_add,hone] at hval
    by_cases h1 : i.val + 1 < p.length
    · rw [Nat.mod_eq_of_lt h1] at hval
      by_cases h2 : i.val + 2 < p.length
      · rw [show i.val + 1 + 1 = i.val + 2 by omega, Nat.mod_eq_of_lt h2] at hval
        omega
      · rw [show i.val + 1 + 1 = p.length by omega, Nat.mod_self] at hval
        omega
    · rw [show i.val + 1 = p.length by omega, Nat.mod_self] at hval
      simp only [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < p.length by omega)] at hval
      omega

theorem cycle_perimeter {u : Vertex} (p : graph.Walk u u) (hp : p.IsCycle) :
    p.length ≤ 15 := (ofCycle p hp).perimeter_le

theorem cycle_points {u : Vertex} (p : graph.Walk u u) (hp : p.IsCycle) :
    3 ≤ (ofCycle p hp).points.card :=
  (ofCycle p hp).points_ge (by have := hp.three_le_length; exact lt_of_lt_of_le (by decide) this)

/-- Literal top-cone walks, including all repeats, have a finite simple-cycle
normalization preserving any specified antisymmetric lifted triangle chain.
No minimum diagram or abstract polygon hypothesis is used here. -/
theorem normalize_walk {A : Type*} [AddCommGroup A]
    (c : graph.Dart → A) (hc : ∀ d, c d.symm = -c d)
    {u : Vertex} (p : graph.Walk u u) :
    ∃ cs : List (ConeWalks.Circuit graph),
      ConeWalks.chain c p = ConeWalks.total c cs ∧
      ConeWalks.perimeter cs ≤ p.length ∧
      ∀ q ∈ cs, q.2.val.length ≤ 15 ∧ 3 ≤ (ofCycle q.2.val q.2.property).points.card := by
  obtain ⟨cs,he,hl⟩ := ConeWalks.decompose_closed c hc p
  exact ⟨cs,he,hl,fun q _ => ⟨cycle_perimeter q.2.val q.2.property,cycle_points q.2.val q.2.property⟩⟩

end HyperbolicObstruction.MacroGraph
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Template.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace IncidenceTemplate
open scoped BigOperators
/-- All incidences except Y_D--CD. Both sides have fixed named positions. -/
abbrev Edge := {p : Fin 11 × Fin 7 // Incident (pointOfRepresentative p.1) p.2 ∧ p ≠ (10,4)}

def isLoose (e : Edge) : Prop := e.val = (3,4)

instance (e : Edge) : Decidable (isLoose e) := inferInstanceAs (Decidable (_ = _))

def fan (i : Fin 7) : Finset Edge :=
  Finset.univ.filter (fun e => pointOfRepresentative e.val.1 = i ∧ ¬isLoose e)

lemma card_edges : Fintype.card Edge = 32 := by decide

lemma card_fan : ∀ i : Fin 7, (fan i).card = ![6,6,6,4,3,3,3] i := by decide

def code (e : Edge) : ℕ := 7 * e.val.1.val + e.val.2.val

/-- One canonical orientation of each unoriented nonbacktracking two-edge path. -/
abbrev TwoPath := {p : Edge × Edge // code p.1 < code p.2 ∧
  (p.1.val.1 = p.2.val.1 ∨ p.1.val.2 = p.2.val.2)}

lemma card_twoPaths : Fintype.card TwoPath = 90 := by decide

abbrev Field := Edge ⊕ (TwoPath × Fin 2)

instance instFieldDecidableEq : DecidableEq Field := instDecidableEqSum

lemma card_fields : Fintype.card Field = 212 := by
  simp [Fintype.card_sum, Fintype.card_prod, card_twoPaths, card_edges]


/-- The fan membership partition includes the unique loose edge separately. -/
lemma partition_per_edge : ∀ e : Edge,
    (if isLoose e then 1 else 0) + (∑ i, if e ∈ fan i then 1 else 0) = (1 : ℕ) := by
  decide

def fanCount (W : Finset Edge) (i : Fin 7) : ℕ := (W ∩ fan i).card

def looseCount (W : Finset Edge) : ℕ := (W.filter isLoose).card

lemma count_partition (W : Finset Edge) :
    W.card = looseCount W + ∑ i, fanCount W i := by
  classical
  calc
    W.card = ∑ e ∈ W, (1 : ℕ) := by simp
    _ = ∑ e ∈ W, ((if isLoose e then 1 else 0) +
        ∑ i, if e ∈ fan i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro e _
      exact (partition_per_edge e).symm
    _ = looseCount W + ∑ i, fanCount W i := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      congr 1
      · simp [looseCount]
      · apply Finset.sum_congr rfl
        intro i _
        simp [fanCount]

lemma fanCount_le (W : Finset Edge) (i : Fin 7) : fanCount W i ≤ (fan i).card :=
  Finset.card_le_card Finset.inter_subset_right

lemma fanCount_eq_iff (W : Finset Edge) (i : Fin 7) :
    fanCount W i = (fan i).card ↔ fan i ⊆ W := by
  unfold fanCount
  constructor
  · intro hc
    have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hc.ge
    exact Finset.inter_eq_right.mp he
  · intro hs
    rw [Finset.inter_eq_right.mpr hs]

lemma fan_card_lower (i : Fin 7) : 3 ≤ (fan i).card := by
  rw [card_fan]
  fin_cases i <;> decide

/-- Each fan retains two units of critical exponent even when fully charged. -/
def fanScore (W : Finset Edge) (i : Fin 7) : ℤ :=
  fanCount W i - if fan i ⊆ W then ((fan i).card : ℤ) - 2 else 0

lemma fanScore_lower (W : Finset Edge) (i : Fin 7) :
    (min (fanCount W i) 2 : ℕ) ≤ fanScore W i := by
  have ha := fanCount_le W i
  have hk := fan_card_lower i
  unfold fanScore
  by_cases h : fan i ⊆ W
  · have he := (fanCount_eq_iff W i).mpr h
    simp only [h, ite_true]
    omega
  · simp only [h, ite_false, sub_zero]
    exact_mod_cast min_le_left (fanCount W i) 2

lemma fanScore_nonneg (W : Finset Edge) (i : Fin 7) : 0 ≤ fanScore W i :=
  (Nat.cast_nonneg _).trans (fanScore_lower W i)

def coreExponent (W : Finset Edge) : ℤ :=
  W.card - (∑ i, if fan i ⊆ W then ((fan i).card : ℤ) - 2 else 0) -
    if W = Finset.univ then 12 else 0

lemma coreExponent_decompose (W : Finset Edge) :
    coreExponent W = looseCount W + ∑ i, fanScore W i -
      if W = Finset.univ then 12 else 0 := by
  unfold coreExponent fanScore
  rw [count_partition W, Nat.cast_add, Nat.cast_sum, Finset.sum_sub_distrib]
  ring

lemma coreExponent_univ : coreExponent Finset.univ = 3 := by
  decide

lemma min_sum_le_sum_min {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    min (∑ i ∈ s, a i) 2 ≤ ∑ i ∈ s, min (a i) 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi hs =>
    simp only [Finset.sum_insert hi]
    omega

lemma coreExponent_lower (W : Finset Edge) :
    (min W.card 2 : ℕ) ≤ coreExponent W := by
  by_cases h : W = Finset.univ
  · subst W
    rw [coreExponent_univ]
    have hmin := min_le_right (Finset.univ : Finset Edge).card 2
    omega
  · rw [coreExponent_decompose, ite_eq_right h, sub_zero]
    have hs : (∑ i, (min (fanCount W i) 2 : ℕ) : ℤ) ≤ ∑ i, fanScore W i :=
      Finset.sum_le_sum (fun i _ => fanScore_lower W i)
    have hs' := min_sum_le_sum_min Finset.univ (fanCount W)
    have hw := count_partition W
    have hm : min W.card 2 ≤ looseCount W + ∑ i, min (fanCount W i) 2 := by omega
    have hc : ((min W.card 2 : ℕ) : ℤ) ≤ (looseCount W : ℤ) +
        ((∑ i, min (fanCount W i) 2 : ℕ) : ℤ) := by exact_mod_cast hm
    rw [Nat.cast_sum] at hc
    linarith

/-- Admissibility of core-field sets, retaining the exact three/two quotas. -/
def CoreAdmissible (S : Finset Edge) : Prop :=
  S.card ≤ 3 ∧ ∀ i, fanCount S i ≤ 2

lemma coreExponent_admissible (S W : Finset Edge) (hS : CoreAdmissible S)
    (hSW : S ⊆ W) : (S.card : ℤ) ≤ coreExponent W := by
  by_cases h : W = Finset.univ
  · subst W
    rw [coreExponent_univ]
    exact_mod_cast hS.1
  · rw [coreExponent_decompose, ite_eq_right h, sub_zero, count_partition S,
      Nat.cast_add, Nat.cast_sum]
    apply add_le_add
    · exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hSW)
    · apply Finset.sum_le_sum
      intro i _
      have hm : fanCount S i ≤ fanCount W i :=
        Finset.card_le_card (Finset.inter_subset_inter_right hSW)
      have ha := hS.2 i
      have hmin : fanCount S i ≤ min (fanCount W i) 2 := le_min hm ha
      exact (by exact_mod_cast hmin : (fanCount S i : ℤ) ≤
        (min (fanCount W i) 2 : ℕ)).trans (fanScore_lower W i)


/-- The four coordinates of a square row: two core fields and two private ones. -/
def squareSupport (τ : TwoPath) : Finset Field :=
  {Sum.inl τ.val.1, Sum.inl τ.val.2, Sum.inr (τ, 0), Sum.inr (τ, 1)}

def freshFields (W : Finset Field) (τ : TwoPath) : Finset (Fin 2) :=
  Finset.univ.filter (fun j : Fin 2 => (Sum.inr (τ, j) : Field) ∈ W)

def freshCount (W : Finset Field) (τ : TwoPath) : ℕ := (freshFields W τ).card

lemma freshCount_le (W : Finset Field) (τ : TwoPath) : freshCount W τ ≤ 2 := by
  unfold freshCount
  have h : freshFields W τ ⊆ Finset.univ := Finset.subset_univ _
  exact (Finset.card_le_card h).trans (by simp)

lemma freshCount_eq_two_iff (W : Finset Field) (τ : TwoPath) :
    freshCount W τ = 2 ↔ ∀ j : Fin 2, Sum.inr (τ, j) ∈ W := by
  classical
  simpa only [freshCount, freshFields, Finset.card_univ, Fintype.card_fin,
    Finset.mem_univ, forall_const] using
    (Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin 2)))
      (p := fun j => (Sum.inr (τ, j) : Field) ∈ W))

private lemma card_sum_prod {E T J : Type*} [Fintype E] [Fintype T] [Fintype J]
    [DecidableEq E] [DecidableEq T] [DecidableEq J] (W : Finset (E ⊕ (T × J))) :
    W.card = W.toLeft.card + ∑ t, (Finset.univ.filter
      (fun j => (Sum.inr (t, j) : E ⊕ (T × J)) ∈ W)).card := by
  classical
  calc
    W.card = ∑ x : E ⊕ (T × J), if x ∈ W then (1 : ℕ) else 0 := by simp
    _ = _ := by
      rw [Fintype.sum_sum_type]
      congr 1
      · have he : (Finset.univ.filter (fun a : E =>
              (Sum.inl a : E ⊕ (T × J)) ∈ W)) = W.toLeft := by ext; simp
        simp only [Finset.sum_boole]
        exact congrArg Finset.card he
      · rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro t _
        simp

lemma count_split (W : Finset Field) :
    W.card = W.toLeft.card + ∑ τ, freshCount W τ := by
  have hc := card_sum_prod (E := Edge) (T := TwoPath) (J := Fin 2) W
  exact hc

def freshScore (W : Finset Field) (τ : TwoPath) : ℤ :=
  freshCount W τ - if squareSupport τ ⊆ W then 2 else 0

lemma freshScore_nonneg (W : Finset Field) (τ : TwoPath) : 0 ≤ freshScore W τ := by
  unfold freshScore
  by_cases h : squareSupport τ ⊆ W
  · have hc : freshCount W τ = 2 := by
      rw [freshCount_eq_two_iff]
      intro j
      apply h
      fin_cases j <;> simp [squareSupport]
    simp [h, hc]
  · simp [h]

lemma twoPath_ne (τ : TwoPath) : τ.val.1 ≠ τ.val.2 := by
  intro he
  have hlt := τ.property.1
  rw [he] at hlt
  exact (lt_irrefl _ hlt)

lemma no_square_of_small_core (W : Finset Field) (hW : W.toLeft.card < 2)
    (τ : TwoPath) : ¬squareSupport τ ⊆ W := by
  intro h
  have hs : {τ.val.1, τ.val.2} ⊆ W.toLeft := by
    intro e he
    rw [Finset.mem_toLeft]
    apply h
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [squareSupport]
  have hc := Finset.card_le_card hs
  rw [Finset.card_pair (twoPath_ne τ)] at hc
  omega

lemma coreExponent_small (W : Finset Edge) (hW : W.card < 2) :
    coreExponent W = W.card := by
  have hn (i : Fin 7) : ¬fan i ⊆ W := by
    intro hs
    have hcard := Finset.card_le_card hs
    have hl := fan_card_lower i
    omega
  have hu : W ≠ Finset.univ := by
    intro he
    subst W
    have hc := card_edges
    simp only [Finset.card_univ] at hW
    omega
  simp [coreExponent, hn, hu]

def criticalExponent (W : Finset Field) : ℤ :=
  coreExponent W.toLeft + ∑ τ, freshScore W τ

/-- Source Lemma `sample:lem-budget`, first inequality, for the actual template. -/
theorem criticalExponent_lower (W : Finset Field) :
    ((min 2 W.card : ℕ) : ℤ) ≤ criticalExponent W := by
  have hnonneg : 0 ≤ ∑ τ, freshScore W τ :=
    Finset.sum_nonneg (fun τ _ => freshScore_nonneg W τ)
  by_cases hW : W.toLeft.card < 2
  · have he : criticalExponent W = W.card := by
      simp only [criticalExponent, coreExponent_small _ hW, freshScore,
        no_square_of_small_core W hW, ite_false, sub_zero]
      rw [count_split W, Nat.cast_add, Nat.cast_sum]
    rw [he]
    exact_mod_cast min_le_right 2 W.card
  · have hc := coreExponent_lower W.toLeft
    have hm : min W.toLeft.card 2 = 2 := by omega
    rw [hm] at hc
    have hmin : ((min 2 W.card : ℕ) : ℤ) ≤ 2 := by exact_mod_cast min_le_left 2 W.card
    unfold criticalExponent
    omega

/-- Exact admissibility from Definition 2.3 of the manuscript. -/
def Admissible (S : Finset Field) : Prop :=
  (S.toRight = ∅ ∧ CoreAdmissible S.toLeft) ∨
    ∃ τ : TwoPath, S ⊆ squareSupport τ ∧ S.card ≤ 2

/-- Source Lemma `sample:lem-budget`, the strengthened admissible-set budget. -/
theorem criticalExponent_admissible (S W : Finset Field) (hS : Admissible S)
    (hSW : S ⊆ W) : (S.card : ℤ) ≤ criticalExponent W := by
  rcases hS with ⟨hS0, hcore⟩ | ⟨τ, _, hc⟩
  · have he : S.card = S.toLeft.card := by
      have hh := Finset.card_toLeft_add_card_toRight (u := S)
      rw [hS0, Finset.card_empty, add_zero] at hh
      exact hh.symm
    rw [he]
    have hbase := coreExponent_admissible S.toLeft W.toLeft hcore
      (Finset.toLeft_subset_toLeft hSW)
    have hz : 0 ≤ ∑ τ, freshScore W τ :=
      Finset.sum_nonneg (fun τ _ => freshScore_nonneg W τ)
    unfold criticalExponent
    omega
  · have hcard := Finset.card_le_card hSW
    have hi : S.card ≤ min 2 W.card := le_min hc hcard
    exact (by exact_mod_cast hi : (S.card : ℤ) ≤
      ((min 2 W.card : ℕ) : ℤ)).trans (criticalExponent_lower W)

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/CoreFan.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace CoreGeometry
open IncidenceTemplate

/-- The actual vertices of the seven fan templates. The punctured D fan has
only its two non-CD ports. All representatives of its point are retained. -/
def IsFanVertex (i : Fin 7) : Vertex → Prop
  | .inl r => pointOfRepresentative r = i
  | .inr l => Incident i l ∧ (i,l) ≠ (3,4)

instance (i : Fin 7) (v : Vertex) : Decidable (IsFanVertex i v) := by
  cases v <;> unfold IsFanVertex <;> infer_instance

abbrev FanVertex (i : Fin 7) := {v : Vertex // IsFanVertex i v}

lemma card_fanVertex : ∀ i : Fin 7, Fintype.card (FanVertex i) = ![5,5,5,4,4,4,4] i := by
  decide

lemma card_fanVertex_le (i : Fin 7) : Fintype.card (FanVertex i) ≤ 5 := by
  rw [card_fanVertex]; fin_cases i <;> decide

lemma edge_fan_vertices (e : Edge) (i : Fin 7) (h : e ∈ fan i) :
    IsFanVertex i (.inl e.val.1) ∧ IsFanVertex i (.inr e.val.2) := by
  have certificate : ∀ (e : Edge) (i : Fin 7), e ∈ fan i →
      IsFanVertex i (.inl e.val.1) ∧ IsFanVertex i (.inr e.val.2) := by decide
  exact certificate e i h

/-- The undirected fan graph is a literal simple bipartite subgraph, not its
quotient by letter labels (which need not be injective). -/
def FanAdjacent (i : Fin 7) (a b : FanVertex i) : Prop := Adjacent a.val b.val
instance (i : Fin 7) (a b : FanVertex i) : Decidable (FanAdjacent i a b) :=
  inferInstanceAs (Decidable (Adjacent _ _))

def linePart : Vertex → Bool
  | .inl _ => false
  | .inr _ => true

lemma fanAdjacent_bipartite {i : Fin 7} {a b : FanVertex i} (h : FanAdjacent i a b) :
    linePart a.val ≠ linePart b.val := by
  rcases a with ⟨a,ha⟩; rcases b with ⟨b,hb⟩
  cases a <;> cases b <;> simp_all [FanAdjacent, Adjacent, linePart]

lemma fanAdjacent_ne {i : Fin 7} {a b : FanVertex i} (h : FanAdjacent i a b) : a ≠ b := by
  intro he; subst b; exact fanAdjacent_bipartite h rfl

/-- The edge index of a fan triangle is determined by its two radial labels.
This is independent of coincident generator values in the random row. -/
lemma index_unique {e f : Edge} (h :
    ({Sum.inl e.val.1, .inr e.val.2} : Finset Vertex) =
      {Sum.inl f.val.1, .inr f.val.2}) : e = f := by
  have h₁ : (Sum.inl e.val.1 : Vertex) ∈ ({Sum.inl f.val.1,Sum.inr f.val.2} : Finset Vertex) := by
    rw [← h]; simp
  have h₂ : (Sum.inr e.val.2 : Vertex) ∈ ({Sum.inl f.val.1,Sum.inr f.val.2} : Finset Vertex) := by
    rw [← h]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton,Sum.inl.injEq,Sum.inl_ne_inr,
    or_false] at h₁
  simp only [Finset.mem_insert,Finset.mem_singleton,Sum.inr.injEq,Sum.inr_ne_inl,
    false_or] at h₂
  exact Subtype.ext (Prod.ext h₁ h₂)

end CoreGeometry
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Graph.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate
abbrev Vertex := CoreGeometry.Vertex ⊕ TwoPath

def left (τ : TwoPath) : CoreGeometry.Vertex :=
  if τ.val.1.val.1 = τ.val.2.val.1 then .inr τ.val.1.val.2 else .inl τ.val.1.val.1
def middle (τ : TwoPath) : CoreGeometry.Vertex :=
  if τ.val.1.val.1 = τ.val.2.val.1 then .inl τ.val.1.val.1 else .inr τ.val.1.val.2
def right (τ : TwoPath) : CoreGeometry.Vertex :=
  if τ.val.1.val.1 = τ.val.2.val.1 then .inr τ.val.2.val.2 else .inl τ.val.2.val.1

def source : Field → Vertex
  | .inl e => .inl (.inl e.val.1)
  | .inr (τ, j) => if j = 0 then .inl (right τ) else .inr τ

def target : Field → Vertex
  | .inl e => .inl (.inr e.val.2)
  | .inr (τ, j) => if j = 0 then .inr τ else .inl (left τ)

/-- An oriented traversal of one of the fixed master fields. -/
structure Step (a b : Vertex) where
  field : Field
  forward : Bool
  endpoints : if forward then source field = a ∧ target field = b
    else target field = a ∧ source field = b

namespace Step

def pos (f : Field) : Step (source f) (target f) := ⟨f, true, by simp⟩
def neg (f : Field) : Step (target f) (source f) := ⟨f, false, by simp⟩
def symm {a b : Vertex} (s : Step a b) : Step b a :=
  ⟨s.field, !s.forward, by
    have hs := s.endpoints
    cases h : s.forward <;> simp only [h, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at hs ⊢ <;> exact hs.symm⟩

variable {a b : Vertex}
lemma endpoints_pos (s : Step a b) (h : s.forward = true) : source s.field = a ∧ target s.field = b := by
  simpa only [h, Bool.true_eq, ↓reduceIte] using s.endpoints
lemma endpoints_neg (s : Step a b) (h : s.forward = false) : target s.field = a ∧ source s.field = b := by
  simpa only [h, Bool.false_eq_true, ↓reduceIte] using s.endpoints
end Step

/-- Finite paths, with edges carrying their actual named fields. -/
inductive Path : Vertex → Vertex → Type
  | nil (a : Vertex) : Path a a
  | cons {a b c : Vertex} (s : Step a b) (p : Path b c) : Path a c

namespace Path
variable {a b c : Vertex}
def length : {a b : Vertex} → Path a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.length + 1

def fields : {a b : Vertex} → Path a b → List Field
  | _, _, .nil _ => []
  | _, _, .cons s p => s.field :: p.fields

lemma fields_length (p : Path a b) : p.fields.length = p.length := by
  induction p with
  | nil => rfl
  | cons s p ih => simp only [fields, List.length_cons, length, ih]

def append : {a b c : Vertex} → Path a b → Path b c → Path a c
  | _, _, _, .nil _, q => q
  | _, _, _, .cons s p, q => .cons s (append p q)

def symm : {a b : Vertex} → Path a b → Path b a
  | _, _, .nil a => .nil a
  | _, _, .cons s p => p.symm.append (.cons s.symm (.nil _))
end Path

/-- Core adjacency corresponds to the unique actual core field. -/
def coreStep {a b : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b) : Step (.inl a) (.inl b) := by
  cases a with
  | inl r =>
    cases b with
    | inl r' => exact h.elim
    | inr l => exact Step.pos (.inl ⟨(r,l), h⟩)
  | inr l =>
    cases b with
    | inl r => exact Step.neg (.inl ⟨(r,l), h⟩)
    | inr l' => exact h.elim

/-- The unoriented field of a core adjacency. -/
def coreEdge {a b : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b) : Edge := by
  cases a with
  | inl r =>
    cases b with
    | inl _ => exact h.elim
    | inr l => exact ⟨(r,l), h⟩
  | inr l =>
    cases b with
    | inl r => exact ⟨(r,l), h⟩
    | inr _ => exact h.elim

lemma coreStep_field {a b : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b) :
    (coreStep h).field = .inl (coreEdge h) := by
  cases a <;> cases b <;> first | exact h.elim | rfl

lemma core_adj_ne {a b : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b) : a ≠ b := by
  cases a <;> cases b <;> first | exact h.elim | exact Sum.inl_ne_inr | exact Sum.inr_ne_inl

lemma coreEdge_eq {a b c d : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b)
    (h' : CoreGeometry.Adjacent c d) (he : coreEdge h = coreEdge h') :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact h.elim | exact h'.elim |
      (have hv := congrArg Subtype.val he;
        simp only [coreEdge, Prod.mk.injEq] at hv; aesop)

lemma coreEdge_fan {a b : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b) (i : Fin 7) :
    coreEdge h ∈ fan i ↔ CoreGeometry.InFan i a b := by
  cases a <;> cases b <;> first | exact h.elim |
    (unfold fan; rw [Finset.mem_filter]; simp [coreEdge, isLoose, CoreGeometry.InFan])

lemma coreEdge_ne_consecutive {a b c : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b)
    (h' : CoreGeometry.Adjacent b c) (hne : a ≠ c) : coreEdge h ≠ coreEdge h' := by
  intro he
  rcases coreEdge_eq h h' he with hh | hh
  · exact core_adj_ne h hh.1
  · exact hne hh.1

lemma coreEdge_ne_third {a b c d : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b)
    (h' : CoreGeometry.Adjacent b c) (h'' : CoreGeometry.Adjacent c d) (hne : a ≠ c) :
    coreEdge h ≠ coreEdge h'' := by
  intro he
  rcases coreEdge_eq h h'' he with hh | hh
  · exact hne hh.1
  · exact core_adj_ne h' hh.2

lemma corePath_three_nodup {a b c d : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b)
    (h' : CoreGeometry.Adjacent b c) (h'' : CoreGeometry.Adjacent c d)
    (hac : a ≠ c) (hbd : b ≠ d) :
    [(.inl (coreEdge h) : Field), .inl (coreEdge h'), .inl (coreEdge h'')].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
    not_or, List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨coreEdge_ne_consecutive h h' hac, coreEdge_ne_third h h' h'' hac⟩,
    coreEdge_ne_consecutive h' h'' hbd⟩

/-- The actual two core sides of a decoration. -/
def first (τ : TwoPath) : Step (.inl (left τ)) (.inl (middle τ)) :=
  ⟨.inl τ.val.1, if τ.val.1.val.1 = τ.val.2.val.1 then false else true, by
    by_cases h : τ.val.1.val.1 = τ.val.2.val.1 <;>
      simp [h, source, target, left, middle]⟩

def second (τ : TwoPath) : Step (.inl (middle τ)) (.inl (right τ)) :=
  ⟨.inl τ.val.2, if τ.val.1.val.1 = τ.val.2.val.1 then true else false, by
    by_cases h : τ.val.1.val.1 = τ.val.2.val.1
    · simp [h, source, target, middle, right]
    · have he := τ.property.2.resolve_left h
      simp [h, he, source, target, middle, right]⟩

lemma first_field (τ : TwoPath) : (first τ).field = .inl τ.val.1 := rfl
lemma second_field (τ : TwoPath) : (second τ).field = .inl τ.val.2 := rfl

/-- A fixed anchor and genuine paths in the finite literal core graph. -/
def root : Vertex := .inl (.inl 0)

theorem corePath_nonempty (v : CoreGeometry.Vertex) : Nonempty (Path root (.inl v)) := by
  rcases v with r | l
  · fin_cases r
    · exact ⟨(.nil _)⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.cons (coreStep (a := (.inr 2)) (b := (.inl 1)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 2)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.cons (coreStep (a := (.inr 6)) (b := (.inl 3)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.cons (coreStep (a := (.inr 2)) (b := (.inl 4)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 5)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.cons (coreStep (a := (.inr 6)) (b := (.inl 6)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 7)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.cons (coreStep (a := (.inr 2)) (b := (.inl 8)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 9)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.cons (coreStep (a := (.inr 6)) (b := (.inl 10)) (by decide)) (.nil _)))⟩
  · fin_cases l
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 2)) (by decide)) (.cons (coreStep (a := (.inl 2)) (b := (.inr 0)) (by decide)) (.nil _))))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.nil _))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.nil _))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 5)) (by decide)) (.cons (coreStep (a := (.inl 5)) (b := (.inr 3)) (by decide)) (.nil _))))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 2)) (by decide)) (.cons (coreStep (a := (.inl 2)) (b := (.inr 4)) (by decide)) (.nil _))))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 5)) (by decide)) (.cons (coreStep (a := (.inl 5)) (b := (.inr 5)) (by decide)) (.nil _))))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.nil _))⟩


def corePath (v : CoreGeometry.Vertex) : Path root (.inl v) := Classical.choice (corePath_nonempty v)

def route (v : Vertex) : Path root v :=
  match v with
  | .inl v => corePath v
  | .inr τ => (corePath (right τ)).append (.cons (Step.pos (.inr (τ,0))) (.nil _))

lemma admissible_down (I J : Finset Field) (hIJ : I ⊆ J) (hJ : Admissible J) : Admissible I := by
  rcases hJ with ⟨hzero, hcard, hfan⟩ | ⟨τ, hτ, hc⟩
  · left
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => ?_), ?_, ?_⟩
    · have hh := Finset.toRight_subset_toRight hIJ hx
      rw [hzero] at hh
      exact Finset.notMem_empty _ hh
    · exact (Finset.card_le_card (Finset.toLeft_subset_toLeft hIJ)).trans hcard
    · intro i
      exact (Finset.card_le_card (Finset.inter_subset_inter (Finset.toLeft_subset_toLeft hIJ)
        (Finset.Subset.refl _))).trans (hfan i)
  · exact Or.inr ⟨τ, hIJ.trans hτ, (Finset.card_le_card hIJ).trans hc⟩

lemma admissible_core_triple (e f g : Edge)
    (hq : ∀ i, ¬(e ∈ fan i ∧ f ∈ fan i ∧ g ∈ fan i)) :
    Admissible {(.inl e : Field), .inl f, .inl g} := by
  left
  refine ⟨by ext x; simp, ?_⟩
  have hleft : ({(.inl e : Field), .inl f, .inl g} : Finset Field).toLeft = {e,f,g} := by
    ext x
    simp
  rw [hleft]
  refine ⟨Finset.card_le_three, fun i => ?_⟩
  unfold fanCount
  have hpair (a b : Edge) : ({a,b} : Finset Edge).card ≤ 2 := Finset.card_le_two
  by_cases he : e ∈ fan i
  · by_cases hf : f ∈ fan i
    · have hg : g ∉ fan i := fun hg => hq i ⟨he, hf, hg⟩
      apply (Finset.card_le_card (show {e,f,g} ∩ fan i ⊆ {e,f} from ?_)).trans (hpair e f)
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hg (h ▸ hx.2)).elim
    · apply (Finset.card_le_card (show {e,f,g} ∩ fan i ⊆ {e,g} from ?_)).trans (hpair e g)
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.1 with h | h | h
      · exact Or.inl h
      · exact (hf (h ▸ hx.2)).elim
      · exact Or.inr h
  · apply (Finset.card_le_card (show {e,f,g} ∩ fan i ⊆ {f,g} from ?_)).trans (hpair f g)
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx.1 with h | h | h
    · exact (he (h ▸ hx.2)).elim
    · exact Or.inl h
    · exact Or.inr h

lemma corePath_three_admissible {a b c d : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b)
    (h' : CoreGeometry.Adjacent b c) (h'' : CoreGeometry.Adjacent c d)
    (hq : CoreGeometry.ThreeQuota a b c d) :
    Admissible [(.inl (coreEdge h) : Field), .inl (coreEdge h'), .inl (coreEdge h'')].toFinset := by
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
  apply admissible_core_triple
  intro i hi
  exact hq i ⟨(coreEdge_fan h i).mp hi.1, (coreEdge_fan h' i).mp hi.2.1,
    (coreEdge_fan h'' i).mp hi.2.2⟩

end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/GraphSquares.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate

lemma code_injective : Function.Injective code := by
  intro e f hh
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  all_goals
    have he := e.val.2.isLt
    have hf := f.val.2.isLt
    unfold code at hh
    omega

/-- Every literal nonbacktracking core two-path is one of the ninety
square slots, up to reversal. -/
lemma twoPath_complete {a b c : CoreGeometry.Vertex}
    (hab : CoreGeometry.Adjacent a b) (hbc : CoreGeometry.Adjacent b c) (hac : a ≠ c) :
    ∃ τ : TwoPath, (left τ = a ∧ middle τ = b ∧ right τ = c) ∨
      (left τ = c ∧ middle τ = b ∧ right τ = a) := by
  rcases a with r | l <;> rcases b with r' | l' <;> rcases c with r'' | l''
  all_goals first | exact hab.elim | exact hbc.elim | skip
  · have hne : r ≠ r'' := fun he => hac (congrArg Sum.inl he)
    let e : Edge := ⟨(r,l'), hab⟩
    let f : Edge := ⟨(r'',l'), hbc⟩
    have hcode : code e ≠ code f := fun he => hne (congrArg (fun e : Edge => e.val.1) (code_injective he))
    by_cases hlt : code e < code f
    · refine ⟨⟨(e,f), hlt, Or.inr rfl⟩, Or.inl ?_⟩
      simp [left, middle, right, e, f, hne]
    · refine ⟨⟨(f,e), lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hcode), Or.inr rfl⟩, Or.inr ?_⟩
      simp [left, middle, right, e, f, Ne.symm hne]
  · have hne : l ≠ l'' := fun he => hac (congrArg Sum.inr he)
    let e : Edge := ⟨(r',l), hab⟩
    let f : Edge := ⟨(r',l''), hbc⟩
    have hcode : code e ≠ code f := fun he => hne (congrArg (fun e : Edge => e.val.2) (code_injective he))
    by_cases hlt : code e < code f
    · refine ⟨⟨(e,f), hlt, Or.inl rfl⟩, Or.inl ?_⟩
      simp [left, middle, right, e, f]
    · refine ⟨⟨(f,e), lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hcode), Or.inl rfl⟩, Or.inr ?_⟩
      simp [left, middle, right, e, f]

lemma square_core_ne (τ : TwoPath) : τ.val.1 ≠ τ.val.2 := by
  intro he
  have hh := τ.property.1
  rw [he] at hh
  exact (lt_irrefl _ hh)

lemma admissible_square_pair (τ : TwoPath) (e f : Field)
    (he : e ∈ squareSupport τ) (hf : f ∈ squareSupport τ) : Admissible {e,f} := by
  exact Or.inr ⟨τ, by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro he hf,
    Finset.card_le_two⟩

lemma first_mem_square (τ : TwoPath) : (first τ).field ∈ squareSupport τ := by
  simp [first_field, squareSupport]
lemma second_mem_square (τ : TwoPath) : (second τ).field ∈ squareSupport τ := by
  simp [second_field, squareSupport]
lemma fresh_mem_square (τ : TwoPath) (j : Fin 2) : (.inr (τ,j) : Field) ∈ squareSupport τ := by
  fin_cases j <;> simp [squareSupport]

end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Candidate.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace BernoulliCandidates
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq A]

/-- A convenient subset of the actual fieldwise-injective candidates consists
of globally injective free values avoiding every pinned letter. This is only a
lower bound; the actual candidate set does not prohibit cross-field coincidences. -/
lemma card_lower_of_embeddings (C : Finset (V → A)) (B : Finset A)
    (hC : ∀ f : V ↪ {a : A // a ∉ B}, (fun v => (f v).val) ∈ C) :
    ((Fintype.card A - B.card).descFactorial (Fintype.card V)) ≤ C.card := by
  classical
  have hi : Function.Injective (fun f : V ↪ {a : A // a ∉ B} =>
      (⟨fun v => (f v).val, hC f⟩ : C)) := by
    intro f g h
    apply DFunLike.ext
    intro v
    exact Subtype.ext (congrFun (congrArg Subtype.val h) v)
  have hh := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_embedding_eq] at hh
  have hb : Fintype.card {a : A // a ∉ B} = Fintype.card A - B.card := by
    simp
  simpa only [hb, Fintype.card_coe] using hh

lemma real_descFactorial_lower (N b v : ℕ) (h : 2 * (b + v) ≤ N) :
    ((N : ℝ) / 2) ^ v ≤ ((N - b).descFactorial v : ℝ) := by
  have hb : b ≤ N := by omega
  have hnv : v ≤ N - b + 1 := by omega
  have hs : (N : ℝ) / 2 ≤ (N - b + 1 - v : ℕ) := by
    rw [Nat.cast_sub hnv, Nat.cast_add, Nat.cast_sub hb]
    push_cast
    have h' : (2 : ℝ) * (b + v) ≤ N := by exact_mod_cast h
    linarith
  exact (pow_le_pow_left₀ (by positivity) hs v).trans
    (by exact_mod_cast (N - b).pow_sub_le_descFactorial v)

lemma card_lower_half (C : Finset (V → A)) (B : Finset A)
    (hC : ∀ f : V ↪ {a : A // a ∉ B}, (fun v => (f v).val) ∈ C)
    (h : 2 * (B.card + Fintype.card V) ≤ Fintype.card A) :
    ((Fintype.card A : ℝ) / 2) ^ Fintype.card V ≤ C.card := by
  exact (real_descFactorial_lower _ _ _ h).trans
    (by exact_mod_cast card_lower_of_embeddings C B hC)

end BernoulliCandidates
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Pinned.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace PinnedAssignments
variable {W F A : Type*} [Fintype W] [Fintype A]
  [DecidableEq W] [DecidableEq F] [DecidableEq A]

abbrev Free (P : Finset W) := {v : W // v ∉ P}

def extend (P : Finset W) (ξ : W → A) (σ : Free P → A) (v : W) : A :=
  if h : v ∈ P then ξ v else σ ⟨v,h⟩

omit [Fintype W] [Fintype A] [DecidableEq A] in
@[simp] lemma extend_free (P : Finset W) (ξ : W → A) (σ : Free P → A) (v : Free P) :
    extend P ξ σ v.val = σ v := by simp [extend,v.property]

omit [Fintype W] [Fintype A] [DecidableEq A] in
@[simp] lemma extend_pin (P : Finset W) (ξ : W → A) (σ : Free P → A) (v : W) (h : v ∈ P) :
    extend P ξ σ v = ξ v := by simp [extend,h]

def support (P E : Finset W) : Finset (Free P) := Finset.univ.filter (fun v => v.val ∈ E)

@[simp] lemma mem_support (P E : Finset W) (v : Free P) : v ∈ support P E ↔ v.val ∈ E := by
  simp [support]

lemma card_support (P E : Finset W) : (support P E).card = (E \ P).card := by
  classical
  let e : (support P E) ≃ ↥(E \ P) :=
    { toFun := fun v => ⟨v.val.val,Finset.mem_sdiff.mpr ⟨(mem_support _ _ _).mp v.property,v.val.property⟩⟩
      invFun := fun v => ⟨⟨v.val,(Finset.mem_sdiff.mp v.property).2⟩,
        (mem_support _ _ _).mpr (Finset.mem_sdiff.mp v.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

lemma support_biUnion {S : Type*} [DecidableEq S] (P : Finset W)
    (J : Finset S) (E : S → Finset W) :
    J.biUnion (fun s => support P (E s)) = support P (J.biUnion E) := by
  ext v
  simp

/-- Injectivity is imposed separately on each coordinate field, not globally. -/
def Fieldwise (tag : W → F) (σ : W → A) : Prop :=
  ∀ v w, tag v = tag w → σ v = σ w → v = w

instance (tag : W → F) (σ : W → A) : Decidable (Fieldwise tag σ) :=
  inferInstanceAs (Decidable (∀ v w, tag v = tag w → σ v = σ w → v = w))

def PinFieldwise (tag : W → F) (P : Finset W) (ξ : W → A) : Prop :=
  ∀ v ∈ P, ∀ w ∈ P, tag v = tag w → ξ v = ξ w → v = w

def candidates (tag : W → F) (P : Finset W) (ξ : W → A) : Finset (Free P → A) :=
  Finset.univ.filter (fun σ => Fieldwise tag (extend P ξ σ))

lemma embedding_mem (tag : W → F) (P : Finset W) (ξ : W → A)
    (hξ : PinFieldwise tag P ξ)
    (f : Free P ↪ {a : A // a ∉ P.image ξ}) :
    (fun v => (f v).val) ∈ candidates tag P ξ := by
  classical
  simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
  intro v w ht he
  by_cases hv : v ∈ P <;> by_cases hw : w ∈ P
  · exact hξ v hv w hw ht (by simpa [extend,hv,hw] using he)
  · have hh : ξ v = (f ⟨w,hw⟩).val := by simpa [extend,hv,hw] using he
    exact False.elim ((f ⟨w,hw⟩).property (hh ▸ Finset.mem_image_of_mem ξ hv))
  · have hh : (f ⟨v,hv⟩).val = ξ w := by simpa [extend,hv,hw] using he
    exact False.elim ((f ⟨v,hv⟩).property (hh.symm ▸ Finset.mem_image_of_mem ξ hw))
  · have hh : f ⟨v,hv⟩ = f ⟨w,hw⟩ := Subtype.ext (by simpa [extend,hv,hw] using he)
    exact congrArg Subtype.val (f.injective hh)

lemma candidates_lower (tag : W → F) (P : Finset W) (ξ : W → A)
    (hξ : PinFieldwise tag P ξ) (hN : 4 * Fintype.card W ≤ Fintype.card A) :
    ((Fintype.card A : ℝ) / 2) ^ Fintype.card (Free P) ≤ (candidates tag P ξ).card := by
  apply BernoulliCandidates.card_lower_half _ (P.image ξ) (embedding_mem tag P ξ hξ)
  have h₁ := Finset.card_image_le (s := P) (f := ξ)
  have h₂ := Finset.card_le_univ P
  have h₃ := Fintype.card_subtype_le (fun v : W => v ∉ P)
  change Fintype.card (Free P) ≤ Fintype.card W at h₃
  omega

omit [Fintype A] [DecidableEq W] [DecidableEq F] [DecidableEq A] in
lemma permutations (tag : W → F) (P : Finset W) (ξ ζ : W → A)
    (hξ : PinFieldwise tag P ξ) (hζ : PinFieldwise tag P ζ) :
    ∃ π : F → Equiv.Perm A, ∀ v ∈ P, π (tag v) (ξ v) = ζ v := by
  classical
  have h (f : F) : ∃ π : Equiv.Perm A, ∀ v : {v : P // tag v.val = f},
      π (ξ v.val.val) = ζ v.val.val := by
    apply Equiv.Perm.exists_extending_pair
    · intro v w he
      apply Subtype.ext
      apply Subtype.ext
      exact hξ _ v.val.property _ w.val.property (v.property.trans w.property.symm) he
    · intro v w he
      apply Subtype.ext
      apply Subtype.ext
      exact hζ _ v.val.property _ w.val.property (v.property.trans w.property.symm) he
  choose π hπ using h
  exact ⟨π,fun v hv => hπ (tag v) ⟨⟨v,hv⟩,rfl⟩⟩

lemma card_candidates_eq (tag : W → F) (P : Finset W) (ξ ζ : W → A)
    (hξ : PinFieldwise tag P ξ) (hζ : PinFieldwise tag P ζ) :
    (candidates tag P ξ).card = (candidates tag P ζ).card := by
  classical
  obtain ⟨π,hπ⟩ := permutations tag P ξ ζ hξ hζ
  let e : (Free P → A) ≃ (Free P → A) := Equiv.piCongrRight (fun v => π (tag v.val))
  have hext (σ : Free P → A) (v : W) : extend P ζ (e σ) v = π (tag v) (extend P ξ σ v) := by
    by_cases hv : v ∈ P
    · simp [extend,hv,hπ v hv]
    · simp [extend,hv,e]
  have hm (σ : Free P → A) : e σ ∈ candidates tag P ζ ↔ σ ∈ candidates tag P ξ := by
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h v w ht hvw
      apply h v w ht
      simp only [hext, ht, hvw]
    · intro h v w ht hvw
      rw [hext,hext,ht] at hvw
      exact h v w ht ((π (tag w)).injective hvw)
  let ec : (candidates tag P ξ) ≃ (candidates tag P ζ) :=
    { toFun := fun σ => ⟨e σ.val,(hm σ.val).mpr σ.property⟩
      invFun := fun τ => ⟨e.symm τ.val,(hm (e.symm τ.val)).mp (by simp [τ.property])⟩
      left_inv := fun σ => Subtype.ext (e.symm_apply_apply σ.val)
      right_inv := fun τ => Subtype.ext (e.apply_symm_apply τ.val) }
  simpa only [Fintype.card_coe] using Fintype.card_congr ec

end PinnedAssignments


end HyperbolicObstruction
end
end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Budget.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace SparsePattern
open scoped BigOperators

/-- Independent table entry types, with their coordinate supports and critical costs.
The table model of Sections 2 and 4 is a concrete instance. -/
structure Pattern (F R : Type*) [Fintype F] [Fintype R] where
  support : R → Finset F
  cost : R → ℤ
  nonneg : ∀ r, 0 ≤ cost r

variable {F R : Type*} [Fintype F] [Fintype R] [DecidableEq F]

namespace Pattern

def exponent (P : Pattern F R) (W : Finset F) : ℤ :=
  W.card - ∑ r, if P.support r ⊆ W then P.cost r else 0

lemma exponent_submodular (P : Pattern F R) (S T : Finset F) :
    P.exponent (S ∪ T) + P.exponent (S ∩ T) ≤ P.exponent S + P.exponent T := by
  classical
  have hcost : (∑ r, if P.support r ⊆ S then P.cost r else 0) +
      (∑ r, if P.support r ⊆ T then P.cost r else 0) ≤
      (∑ r, if P.support r ⊆ S ∪ T then P.cost r else 0) +
      (∑ r, if P.support r ⊆ S ∩ T then P.cost r else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    by_cases hS : P.support r ⊆ S <;> by_cases hT : P.support r ⊆ T
    · simp [hS, hT, Finset.subset_union_left.trans' hS, Finset.subset_inter hS hT]
    · have hu : P.support r ⊆ S ∪ T := hS.trans Finset.subset_union_left
      have hi : ¬P.support r ⊆ S ∩ T := fun h => hT (h.trans Finset.inter_subset_right)
      simp [hS, hT, hu, hi]
    · have hu : P.support r ⊆ S ∪ T := hT.trans Finset.subset_union_right
      have hi : ¬P.support r ⊆ S ∩ T := fun h => hS (h.trans Finset.inter_subset_left)
      simp [hS, hT, hu, hi]
    · have hi : ¬P.support r ⊆ S ∩ T := fun h => hS (h.trans Finset.inter_subset_left)
      simp only [hS, hT, hi, ite_false, add_zero]
      split_ifs <;> simp [P.nonneg]
  have hc : ((S ∪ T).card : ℤ) + (S ∩ T).card = S.card + T.card := by
    exact_mod_cast Finset.card_union_add_card_inter S T
  unfold exponent
  linarith

lemma exponent_eq_card (P : Pattern F R) (I : Finset F)
    (hI : ∀ r, ¬P.support r ⊆ I) : P.exponent I = I.card := by
  simp [exponent, hI]

/-- The maximal critical closure in Section 4. The conclusions retain a full
unit integer margin, not merely strictness. -/
theorem critical_closure (P : Pattern F R) (I : Finset F) (e : F)
    (he : e ∉ I) (hI : P.exponent I = I.card)
    (hbudget : ∀ W, I ⊆ W → (I.card : ℤ) ≤ P.exponent W)
    (htest : ∀ W, insert e I ⊆ W → ((insert e I).card : ℤ) ≤ P.exponent W) :
    ∃ U : Finset F, I ⊆ U ∧ P.exponent U = I.card ∧ e ∉ U ∧
      ∀ V : Finset F, V.Nonempty → Disjoint V U →
        1 ≤ P.exponent (U ∪ V) - P.exponent U := by
  classical
  let B : Finset (Finset F) := Finset.univ.filter (fun U => I ⊆ U ∧ P.exponent U = I.card)
  have hmem : I ∈ B := by simp [B, hI]
  obtain ⟨U, hU, hmax⟩ := B.exists_max_image Finset.card ⟨I, hmem⟩
  have hU' : I ⊆ U ∧ P.exponent U = I.card := (Finset.mem_filter.mp hU).2
  refine ⟨U, hU'.1, hU'.2, ?_, ?_⟩
  · intro heU
    have hh := htest U (Finset.insert_subset heU hU'.1)
    rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, hU'.2] at hh
    omega
  · intro V hV hd
    have hsub : I ⊆ U ∪ V := hU'.1.trans Finset.subset_union_left
    have hb := hbudget (U ∪ V) hsub
    have hne : P.exponent (U ∪ V) ≠ (I.card : ℤ) := by
      intro heq
      have hm : U ∪ V ∈ B := by simp [B, hsub, heq]
      have hm' := hmax (U ∪ V) hm
      have hc : (U ∪ V).card = U.card + V.card :=
        Finset.card_union_of_disjoint hd.symm
      have hv := Finset.card_pos.mpr hV
      omega
    rw [hU'.2]
    omega

end Pattern
end SparsePattern


end HyperbolicObstruction
end
end
end

end OAI

end
