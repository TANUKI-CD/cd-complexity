-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower
import OAI.LinearAlgebra.SpectralBooks.PlanarSlotIntervals
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTriangleTable
import Mathlib.Order.Interval.Finset.Nat
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTreeTables
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CompleteMapLabelsPatchTransport
import Mathlib.Data.List.Range
import OAI.LinearAlgebra.SpectralBooks.PortWiring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- OAI/LinearAlgebra/SpectralBooks/BookSpineBall.lean
section

/-!
# The spine-ball inequality for the three-page book

The union of a page and a second page is a full Euclidean flat. Applying
the finite flat diagonal law on each such flat supplies the two support
integrals used in the bound for the tips.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Equation `eq:spine-ball` for actual book points, under the flat
diagonal law and the monotone, intersecting-submodular diagonal price. -/
theorem book_tips_le_spineBall (δ : Finset (Book E) → ℝ) (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ)
    (hflat : ∀ (e : Book.Lift E → Book E), Isometry e →
      ∀ (S : Finset (Book.Lift E)) (hS : S.Nonempty), δ (S.image e) = meanWidth S hS)
    (a : Fin 3 → ℝ≥0) :
    δ (Finset.univ.image (fun i ↦ bookPoint i (a i) (0 : E))) ≤
      Real.sqrt (2 * Real.pi) * spineBallExpectation E (fun i ↦ (a i : ℝ)) := by
  let spine (x : E) := bookPoint 0 0 x
  have hbaseImage (i j : Fin 3) (B : Finset E) :
      (B.image Book.horizontal).image (bookPlane i j) = B.image spine := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro p _
    exact (bookPlane_nonneg i j p 0).trans (bookPoint_zero i 0 p)
  apply diagonal_le_spineBall_of_meanWidth δ hmono hsub spine
  · intro B h0 _
    rw [← hbaseImage 0 1]
    exact hflat _ (bookPlane_isometry (by decide : (0 : Fin 3) ≠ 1)) _ _
  · intro i B h0 _
    obtain ⟨j, hji⟩ := exists_ne i
    have hp := hflat _ (bookPlane_isometry hji.symm)
      (insert (WithLp.toLp 2 (0, (a i : ℝ))) (B.image Book.horizontal)) (Finset.insert_nonempty _ _)
    simpa only [Finset.image_insert, bookPlane_nonneg, hbaseImage] using hp

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchGluing.lean
section

/-! # Contracting tables across the dual tree of a triangulated patch

Each internal separator transmits the states at its two endpoints. The
trivalent triangle table enforces equality of the shared states. Contracting
the whole tree amounts to summing once over the state at each polygon vertex.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical
namespace PlanarPatch

variable {K : Type*} [CommSemiring K]

namespace Triangulation

variable {l h : ℕ}

/-- The message on a side is a table in its two endpoint states. Vertex factors
are assigned to outgoing polygon sides and each edge factor to its root side. -/
def eval {l h : ℕ} (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, S i → K) (E : ∀ i j, S i → S j → K) : S l → S h → K :=
  match T with
  | .side i => fun x y ↦ E i (i+1) x y * U i x
  | .split (lo := i) (mid := m) (hi := j) _ _ L R =>
    fun x y ↦ E i j x y * ∑ z : S m, L.eval S U E x z * R.eval S U E z y

abbrev Interior (S : ℕ → Type*) (l h : ℕ) := (i : Set.Ioo l h) → S i.val

private def splitInterior (S : ℕ → Type*) {l m h : ℕ} (hl : l < m) (hr : m < h) :
    Interior S l h ≃ S m × Interior S l m × Interior S m h where
  toFun a := (a ⟨m,hl,hr⟩,fun i ↦ a ⟨i.val,i.property.1,i.property.2.trans hr⟩,
    fun i ↦ a ⟨i.val,hl.trans i.property.1,i.property.2⟩)
  invFun v i := if h₁ : i.val < m then v.2.1 ⟨i.val,i.property.1,h₁⟩
    else if h₂ : m < i.val then v.2.2 ⟨i.val,h₂,i.property.2⟩
    else (show m = i.val by omega) ▸ v.1
  left_inv a := by
    funext ⟨i,hi⟩
    dsimp only
    split_ifs with h₁ h₂
    · rfl
    · rfl
    · have he : m = i := by omega
      subst i
      rfl
  right_inv v := by
    obtain ⟨x,y,z⟩ := v
    apply Prod.ext
    · simp
    · apply Prod.ext
      · funext i
        simp [i.property.2]
      · funext i
        simp [i.property.1, i.property.1.not_gt]

private def summand {l h : ℕ} (T : Triangulation l h) (S : ℕ → Type*) (U : ∀i, S i → K)
    (E : ∀i j, S i → S j → K) : S l → S h → Interior S l h → K :=
  match T with
  | .side i => fun x y _ ↦ E i (i+1) x y * U i x
  | .split (lo := i) (hi := j) h₁ h₂ L R => fun x y a ↦
    let z := splitInterior S h₁ h₂ a
    E i j x y * (L.summand S U E x z.1 z.2.1 * R.summand S U E z.1 y z.2.2)

private theorem eval_sum (T : Triangulation l h) (S : ℕ → Type*) [∀i, Fintype (S i)]
    (U : ∀i,S i → K) (E : ∀i j,S i → S j → K) (x : S l) (y : S h) :
    T.eval S U E x y = ∑ a : Interior S l h, T.summand S U E x y a := by
  induction T with
  | side i =>
    have : IsEmpty (Set.Ioo i (i+1)) := ⟨fun p ↦ by have := p.property; rcases this with ⟨_,_⟩; omega⟩
    simp [eval, summand, Interior]
  | @split i m j h₁ h₂ L R il ir =>
    rw [eval]
    simp_rw [il, ir, Finset.sum_mul, Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    symm
    exact Fintype.sum_equiv ((splitInterior S h₁ h₂).trans (Equiv.prodAssoc _ _ _).symm) _ _
      (fun _ ↦ rfl)

/-- With all corner states fixed, the triangle product contains each non-root
vertex table and each triangulation edge test exactly once. -/
private theorem summand_global (T : Triangulation l h) (S : ℕ → Type*) (U : ∀i,S i → K)
    (E : ∀i j,S i → S j → K) (s : ∀i,S i) :
    T.summand S U E (s l) (s h) (fun i ↦ s i.val) =
      (∏ i ∈ Finset.Ico l h, U i (s i)) * ∏ e ∈ T.edges, E e.1 e.2 (s e.1) (s e.2) := by
  induction T with
  | side i => simp [summand, edges, mul_comm]
  | @split i m j h₁ h₂ L R il ir =>
    change E i j (s i) (s j) * (L.summand S U E (s i) (s m) (fun v ↦ s v.val) *
      R.summand S U E (s m) (s j) (fun v ↦ s v.val)) = _
    rw [il, ir, edges]
    have hn : (i,j) ∉ L.edges ∪ R.edges := by
      intro he
      rcases Finset.mem_union.mp he with he | he
      · have := L.bounds_of_mem_edges he
        omega
      · have := R.bounds_of_mem_edges he
        omega
    rw [Finset.prod_insert hn, Finset.prod_union (L.disjoint_branches R),
      ← Finset.Ico_union_Ico_eq_Ico h₁.le h₂.le,
      Finset.prod_union (by apply Finset.disjoint_left.mpr; simp [Finset.mem_Ico]; omega)]
    ring


private def polygonSplit (S : ℕ → Type*) (h : ℕ) (hh : 0 < h) :
    ((i : Fin (h+1)) → S i.val) ≃ (S 0 × S h) × Interior S 0 h where
  toFun a := ((a 0, a (Fin.last h)), fun i ↦ a ⟨i.val, by have := i.property.2; omega⟩)
  invFun z i := if hl : i.val = 0 then cast (congrArg S hl.symm) z.1.1
    else if hr : i.val = h then cast (congrArg S hr.symm) z.1.2
    else z.2 ⟨i.val, by omega, by have := i.isLt; omega⟩
  left_inv a := by
    funext ⟨i,hi⟩
    dsimp only
    split_ifs with hl hr
    · subst i; rfl
    · subst i; rfl
    · rfl
  right_inv := by
    rintro ⟨⟨x,y⟩,z⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · simp [Fin.last, Nat.ne_of_gt hh]
    · funext i
      simp [Nat.ne_of_gt i.property.1, Nat.ne_of_lt i.property.2]

/-- Extend the finite independent state assignment for evaluating factors on
natural-number-labelled vertices. Only vertices in the polygon enter the product. -/
def polygonState {S : ℕ → Type*} [∀i,Nonempty (S i)] {h : ℕ}
    (a : (i : Fin (h+1)) → S i.val) (v : ℕ) : S v :=
  if hv : v < h+1 then a ⟨v,hv⟩ else Classical.choice inferInstance

theorem polygonState_fin {S : ℕ → Type*} [∀i,Nonempty (S i)] {h : ℕ}
    (a : (i : Fin (h+1)) → S i.val) (i : Fin (h+1)) : polygonState a i.val = a i := by
  simp [polygonState, i.isLt]

/-- Closing the root edge and summing over the separator indices gives the
sum over independent corner states with one vertex table and one edge check
per polygon vertex and triangulation edge, respectively. -/
theorem eval_closed {n : ℕ} (T : Triangulation 0 n) (hn : 0 < n)
    (S : ℕ → Type*) [∀i,Fintype (S i)] [∀i,Nonempty (S i)]
    (U : ∀i,S i → K) (E : ∀i j,S i → S j → K) :
    (∑ x : S 0, ∑ y : S n, U n y * T.eval S U E x y) =
      ∑ a : (i : Fin (n+1)) → S i.val, (∏ i : Fin (n+1), U i.val (a i)) *
        ∏ e ∈ T.edges, E e.1 e.2 (polygonState a e.1) (polygonState a e.2) := by
  simp_rw [eval_sum, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (polygonSplit S n hn)
  intro a
  let s := polygonState a
  have hv (i : Fin (n+1)) : s i.val = a i := polygonState_fin a i
  change _ = U n (a (Fin.last n)) *
    T.summand S U E (a 0) (a (Fin.last n)) (fun i ↦ a ⟨i.val, _⟩)
  rw [← hv (Fin.last n), ← hv 0]
  have hs : (fun i : Set.Ioo 0 n ↦ a ⟨i.val, by have := i.property.2; omega⟩) =
      (fun i : Set.Ioo 0 n ↦ s i.val) := funext fun _ ↦ (hv _).symm
  rw [hs]
  simp only [Fin.val_zero, Fin.val_last]
  rw [T.summand_global S U E s, Nat.Ico_zero_eq_range]
  simp_rw [← hv]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ U i (s i)) (n+1), Finset.prod_range_succ]
  change _ = U n (s n) * ((∏ i ∈ Finset.range n, U i (s i)) * _)
  ring

end Triangulation
end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchTree.lean
section

/-!
# Ordered tensor trees from a patch triangulation

Each vertex table is assigned to its outgoing side. The leaf on that side
exposes a physical port when the table has a free index. A triangle joins
its two child messages by matching the three pairs of corner states.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarPatch

variable {K V : Type*} [CommSemiring K] {d : V → ℕ}

/-- A corner table with its incident state and at most one physical boundary leg. -/
inductive CornerTable (K : Type*) {V : Type*} (d : V → ℕ) (A : Type*)
  | scalar (table : A → K)
  | stub (v : V) (table : A → Fin (d v) → K)

namespace CornerTable

def label {A : Type*} (U : CornerTable K d A) : Option V :=
  match U with
  | .scalar _ => none
  | .stub v _ => some v

def value {A : Type*} (U : CornerTable K d A) (x : ∀ v, Fin (d v)) : A → K :=
  match U with
  | .scalar f => f
  | .stub v f => fun a ↦ f a (x v)

/-- A boundary side contributes its polygon edge check and the table of its
left endpoint. -/
def sideTree {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) :
    OrderedTensorTree K d (Fintype.card (A × B)) :=
  match U with
  | .scalar f => .scalar (fun k ↦ let p := statePair A B k; e p.1 p.2 * f p.1)
  | .stub v f => .stub v (fun k c ↦ let p := statePair A B k; e p.1 p.2 * f p.1 c)

@[simp] theorem sideTree_labels {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) :
    (U.sideTree e).labels = U.label.toList := by cases U <;> rfl

@[simp] theorem sideTree_eval {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) (x : ∀ v, Fin (d v)) (k) :
    (U.sideTree e).eval x k = e (statePair A B k).1 (statePair A B k).2 *
      U.value x (statePair A B k).1 := by
  cases U with
  | scalar => rfl
  | stub v f => simp [sideTree, OrderedTensorTree.eval, value, linEval, boundaryValue, mul_ite]

theorem sideTree_bounded {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) {m : ℕ} (hq : Fintype.card (A × B) ≤ m)
    (hd : ∀ v, U.label = some v → d v ≤ m) : (U.sideTree e).Bounded m := by
  cases U with
  | scalar => exact hq
  | stub v f => exact ⟨hq, hd v rfl⟩

end CornerTable

namespace Triangulation

variable {l h : ℕ}

/-- The ordered tensor tree computes the triangulation's two-endpoint message. -/
def orderedTree {l h : ℕ} (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K) :
    OrderedTensorTree K d (Fintype.card (S l × S h)) :=
  match T with
  | .side i => (U i).sideTree (E i (i+1))
  | .split (lo := i) (mid := m) (hi := j) _ _ L R =>
    .branch (pairingTable (S m) (E i j)) (L.orderedTree S U E) (R.orderedTree S U E)

theorem orderedTree_eval (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (x : ∀ v, Fin (d v)) (k : Fin (Fintype.card (S l × S h))) :
    (T.orderedTree S U E).eval x k = T.eval S (fun i ↦ (U i).value x) E
      (statePair (S l) (S h) k).1 (statePair (S l) (S h) k).2 := by
  induction T with
  | side i => exact (U i).sideTree_eval _ _ _
  | split hl hr L R il ir =>
    simp only [orderedTree, OrderedTensorTree.eval]
    rw [funext il, funext ir]
    exact triEval_pairingTable _ _ _ k

/-- The leaves retain the cyclic order, starting after the distinguished root stub. -/
theorem orderedTree_labels (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K) :
    (T.orderedTree S U E).labels =
      (List.range' l (h-l)).filterMap (fun i ↦ (U i).label) := by
  induction T with
  | side i =>
    simp only [orderedTree, CornerTable.sideTree_labels, Nat.add_sub_cancel_left, List.range'_succ,
      List.range'_zero, List.filterMap_cons, List.filterMap_nil]
    cases (U i).label <;> rfl
  | @split i m j hl hr L R il ir =>
    rw [orderedTree, OrderedTensorTree.labels, il, ir, ← List.filterMap_append]
    have hlist := @List.range'_append i (m-i) (j-m) 1
    rw [one_mul, show i+(m-i)=m by omega, show m-i+(j-m)=j-i by omega] at hlist
    rw [hlist]

/-- Only polygon-side pairs and the existing stub dimensions occur as channel dimensions. -/
theorem orderedTree_bounded (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K) {m : ℕ}
    (hp : ∀ a b, (a,b) ∈ T.edges → Fintype.card (S a × S b) ≤ m)
    (hd : ∀ i v, l ≤ i → i < h → (U i).label = some v → d v ≤ m) :
    (T.orderedTree S U E).Bounded m := by
  induction T with
  | side i => exact (U i).sideTree_bounded _ (hp _ _ (root_mem _)) (fun v ↦ hd i v le_rfl (by omega))
  | split hl hr L R il ir =>
    refine ⟨hp _ _ (root_mem _), il ?_ ?_, ir ?_ ?_⟩
    · exact fun a b he ↦ hp a b (split_hasEdge.mpr (Or.inr (Or.inl he)))
    · exact fun i v h₁ h₂ ↦ hd i v h₁ (h₂.trans hr)
    · exact fun a b he ↦ hp a b (split_hasEdge.mpr (Or.inr (Or.inr he)))
    · exact fun i v h₁ h₂ ↦ hd i v (hl.le.trans h₁) h₂

end Triangulation
end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchTreeRoot.lean
section

/-! # Closing and pruning a planar patch at its distinguished boundary stub

The root sums both endpoint states of the triangulation. Its boundary tensor
acts on the final state and exposes the distinguished stub as the free output.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarPatch.Triangulation

open scoped BigOperators

variable {K V : Type*} [CommSemiring K] {d : V → ℕ} {lo hi q : ℕ}
    (T : Triangulation lo hi) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (A : Fin q → S hi → K)

/-- Contract the endpoints of the root edge with the distinguished output. -/
def rootedTree : OrderedTensorTree K d q :=
  .unary (fun c k ↦ A c (statePair (S lo) (S hi) k).2) (T.orderedTree S U E)

/-- The root edge sums each pair of endpoint states once. -/
theorem rootedTree_eval (x : ∀ v, Fin (d v)) (c : Fin q) :
    (T.rootedTree S U E A).eval x c =
      ∑ p : S lo × S hi, A c p.2 * T.eval S (fun i ↦ (U i).value x) E p.1 p.2 := by
  unfold rootedTree OrderedTensorTree.eval linEval
  apply Fintype.sum_equiv (statePair (S lo) (S hi))
  intro k
  rw [orderedTree_eval]

/-- With at least two other boundary stubs, closing and pruning the root
preserves the partition sum and the boundary order. All surviving vertices
are trivalent, and their number is two fewer than the total stub count. -/
theorem pruned_rootedTree {B : ℕ} (hq : q ≤ B)
    (hp : ∀ i j, (i,j) ∈ T.edges → Fintype.card (S i × S j) ≤ B)
    (hd : ∀ i v, lo ≤ i → i < hi → (U i).label = some v → d v ≤ B)
    (hl : 2 ≤ ((List.range' lo (hi-lo)).filterMap (fun i ↦ (U i).label)).length) :
    ∃ t : TrivalentTree K d q, t.labels = (List.range' lo (hi-lo)).filterMap (fun i ↦ (U i).label) ∧
      t.Bounded B ∧ t.vertices + 2 = t.labels.length + 1 ∧
      ∀ x c, t.eval x c =
        ∑ p : S lo × S hi, A c p.2 * T.eval S (fun i ↦ (U i).value x) E p.1 p.2 := by
  have hb := T.orderedTree_bounded S U E hp hd
  have heq : (T.rootedTree S U E A).labels =
      (List.range' lo (hi-lo)).filterMap (fun i ↦ (U i).label) := T.orderedTree_labels S U E
  obtain ⟨t, ht, htb, htv, he⟩ := (T.rootedTree S U E A).trivalent_pruning ⟨hq, hb⟩ (by simpa only [heq] using hl)
  refine ⟨t, ht.trans heq, htb, ht.symm ▸ htv, fun x c ↦ ?_⟩
  exact (congrFun (he x) c).trans (T.rootedTree_eval S U E A x c)

/-- A triangulation message uses the corner tables on its half-open interval. -/
private theorem eval_congr_corners (T : Triangulation lo hi) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    {U W : ∀ i, S i → K} (E : ∀ i j, S i → S j → K)
    (h : ∀ i, lo ≤ i → i < hi → U i = W i) : T.eval S U E = T.eval S W E := by
  induction T with
  | side i => simp [eval, h i le_rfl (by omega)]
  | @split a b c hab hbc L R il ir =>
    rw [eval, eval, il (fun i ha hb ↦ h i ha (hb.trans hbc)),
      ir (fun i hb hc ↦ h i (hab.le.trans hb) hc)]

/-- If the corner weights include the distinguished end table, the root
value is the state sum with each corner weight and each edge test once. -/
theorem rootedTree_eval_partition {n : ℕ} (T : Triangulation 0 n) (hn : 0 < n)
    (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (A : Fin q → S n → K) (x : ∀ v, Fin (d v)) (c : Fin q)
    (W : ∀ i, S i → K) (hW : ∀ i, i < n → (U i).value x = W i)
    (hA : A c = W n) :
    (T.rootedTree S U E A).eval x c =
      ∑ a : (i : Fin (n+1)) → S i.val, (∏ i : Fin (n+1), W i.val (a i)) *
        ∏ e ∈ T.edges, E e.1 e.2 (polygonState a e.1) (polygonState a e.2) := by
  rw [T.rootedTree_eval, T.eval_congr_corners S E (fun i _ hi ↦ hW i hi),
    hA, Fintype.sum_prod_type]
  exact T.eval_closed hn S W E

/-- A single bounded trivalent tree realizes the patch partition tensor
simultaneously for all assignments to the physical boundary indices. -/
theorem pruned_rootedTree_partition {n B : ℕ} (T : Triangulation 0 n) (hn : 0 < n)
    (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (A : Fin q → S n → K) (W : (∀ v, Fin (d v)) → Fin q → ∀ i, S i → K)
    (hW : ∀ x c i, i < n → (U i).value x = W x c i)
    (hA : ∀ x c, A c = W x c n)
    (hq : q ≤ B) (hp : ∀ i j, (i,j) ∈ T.edges → Fintype.card (S i × S j) ≤ B)
    (hd : ∀ i v, i < n → (U i).label = some v → d v ≤ B)
    (hl : 2 ≤ ((List.range' 0 n).filterMap (fun i ↦ (U i).label)).length) :
    ∃ t : TrivalentTree K d q, t.labels = (List.range' 0 n).filterMap (fun i ↦ (U i).label) ∧
      t.Bounded B ∧ t.vertices + 2 = t.labels.length + 1 ∧
      ∀ x c, t.eval x c =
        ∑ a : (i : Fin (n+1)) → S i.val, (∏ i : Fin (n+1), W x c i.val (a i)) *
          ∏ e ∈ T.edges, E e.1 e.2 (polygonState a e.1) (polygonState a e.2) := by
  obtain ⟨t, ht, hb, hv, he⟩ := T.pruned_rootedTree S U E A hq hp (fun i v _ ↦ hd i v)
    (by simpa only [Nat.sub_zero] using hl)
  refine ⟨t, by simpa only [Nat.sub_zero] using ht, hb, hv, fun x c ↦ ?_⟩
  rw [he, ← T.rootedTree_eval S U E A x c]
  exact T.rootedTree_eval_partition hn S U E A x c (W x c) (hW x c) (hA x c)

end PlanarPatch.Triangulation

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchAveraging.lean
section

/-! # Boundary averaging after planar separator deletions

In the proof of the map-labels lemma, the components left after deleting
vertices have total edge boundary at most four times the number of deletions.
Each boundary edge joins a unique surviving component to a deleted vertex.
Parallel edges are counted separately through their identifiers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset
open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- The edge identifiers incident to a vertex, ignoring their orientation. -/
def incidentEdges (tail head : E → V) (v : V) : Finset E :=
  univ.filter fun e => tail e = v ∨ head e = v

/-- The edge count is bounded by the port degree used in the manuscript:
a loop contributes two ports but only one edge identifier. -/
theorem card_incidentEdges_le_ports (G : PortGraph V E) (v : V) :
    (incidentEdges G.tail G.head v).card ≤ Fintype.card (G.Port v) := by
  let port (e : incidentEdges G.tail G.head v) : G.Port v :=
    if h : G.tail e = v then ⟨(e, false), h⟩
    else ⟨(e, true), ((mem_filter.mp e.property).2).resolve_left h⟩
  have hport (e : incidentEdges G.tail G.head v) : (port e).val.1 = e.val := by
    dsimp [port]
    split <;> rfl
  simpa using Fintype.card_le_of_injective port (fun e f hef =>
    Subtype.ext ((hport e).symm.trans ((congrArg (fun p : G.Port v => p.val.1) hef).trans (hport f))))

/-- Membership of a surviving block is constant across every surviving edge. -/
def EdgeClosed (tail head : E → V) (S P : Finset V) : Prop :=
  ∀ e, tail e ∈ S → head e ∈ S → (tail e ∈ P ↔ head e ∈ P)

omit [Fintype E] in
/-- A union of components of the induced simple graph is closed across the
original edges, including loops. -/
theorem edgeClosed_of_adj (tail head : E → V) (S P : Finset V)
    (hclosed : ∀ x ∈ P, ∀ y ∈ S, (underlying tail head).Adj x y → y ∈ P) :
    EdgeClosed tail head S P := by
  intro e ht hh
  by_cases he : tail e = head e
  · rw [he]
  have hadj : (underlying tail head).Adj (tail e) (head e) :=
    ⟨he, e, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨fun h => hclosed _ h _ hh hadj, fun h => hclosed _ h _ ht hadj.symm⟩

/-- The total boundary of separated blocks is charged to edges incident to
deleted vertices. The parameter `Δ` bounds their number at each such vertex. -/
theorem sum_boundary_le_deleted (tail head : E → V) (R D : Finset V)
    (blocks : Finset (Finset V)) (Δ : ℕ)
    (hcover : blocks.biUnion id = R \ D)
    (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hclosed : ∀ P ∈ blocks, EdgeClosed tail head (R \ D) P)
    (hdeg : ∀ v ∈ D, (incidentEdges tail head v).card ≤ Δ) :
    ∑ P ∈ blocks, (boundary tail head R P).card ≤ Δ * D.card := by
  classical
  have hsurv {P : Finset V} (hP : P ∈ blocks) : P ⊆ R \ D := by
    rw [← hcover]
    exact fun _ hv => mem_biUnion.mpr ⟨P, hP, hv⟩
  have hcross {P : Finset V} (hP : P ∈ blocks) {e : E} (he : e ∈ boundary tail head R P) :
      (tail e ∈ P ∧ head e ∈ D) ∨ (head e ∈ P ∧ tail e ∈ D) := by
    simp only [boundary, mem_filter, mem_univ, true_and, mem_sdiff] at he
    obtain ⟨ht, hr, hn⟩ | ⟨hh, hr, hn⟩ := he
    · refine Or.inl ⟨ht, by_contra fun hd => hn ?_⟩
      exact (hclosed P hP e (hsurv hP ht) (mem_sdiff.mpr ⟨hr, hd⟩)).mp ht
    · refine Or.inr ⟨hh, by_contra fun hd => hn ?_⟩
      exact (hclosed P hP e (mem_sdiff.mpr ⟨hr, hd⟩) (hsurv hP hh)).mpr hh
  have hdist : (blocks : Set (Finset V)).PairwiseDisjoint (boundary tail head R) := by
    intro P hP Q hQ hne
    have hpq := disjoint_left.mp (hdisj hP hQ hne)
    apply disjoint_left.mpr
    intro e he he'
    rcases hcross hP he with ⟨ht, hd⟩ | ⟨hh, hd⟩ <;>
      rcases hcross hQ he' with ⟨ht', hd'⟩ | ⟨hh', hd'⟩
    · exact hpq ht ht'
    · exact (mem_sdiff.mp (hsurv hQ hh')).2 hd
    · exact (mem_sdiff.mp (hsurv hQ ht')).2 hd
    · exact hpq hh hh'
  have hsub : blocks.biUnion (boundary tail head R) ⊆ D.biUnion (incidentEdges tail head) := by
    intro e he
    obtain ⟨P, hP, he'⟩ := mem_biUnion.mp he
    rcases hcross hP he' with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact mem_biUnion.mpr ⟨head e, hd, by simp [incidentEdges]⟩
    · exact mem_biUnion.mpr ⟨tail e, hd, by simp [incidentEdges]⟩
  rw [← card_biUnion hdist, Nat.mul_comm]
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hdeg)

/-- If the deletion charge fits the boundary budget of the surviving vertices,
one of the nonempty connected blocks is a candidate. -/
theorem exists_candidate_of_deletions (tail head : E → V) (R D : Finset V)
    (blocks : Finset (Finset V)) (K : ℕ) (ε : ℝ) (hsurv : (R \ D).Nonempty)
    (hcover : blocks.biUnion id = R \ D)
    (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hclosed : ∀ P ∈ blocks, EdgeClosed tail head (R \ D) P)
    (hblock : ∀ P ∈ blocks, P.Nonempty ∧ Connected tail head P ∧ P.card ≤ K)
    (hdeg : ∀ v ∈ D, (incidentEdges tail head v).card ≤ 4)
    (hbudget : 4 * (D.card : ℝ) ≤ ε * (R \ D).card) :
    ∃ P ∈ blocks, Candidate tail head K ε R P := by
  classical
  have hbound := sum_boundary_le_deleted tail head R D blocks 4 hcover hdisj hclosed hdeg
  have hsum : ∑ P ∈ blocks, P.card = (R \ D).card := by
    simpa only [id_eq, ← hcover] using (card_biUnion hdisj).symm
  have hb : blocks.Nonempty := by
    obtain ⟨v, hv⟩ := hsurv
    rw [← hcover] at hv
    obtain ⟨P, hP, _⟩ := mem_biUnion.mp hv
    exact ⟨P, hP⟩
  by_contra! hbad
  have hlarge (P : Finset V) (hP : P ∈ blocks) : ε * P.card < (boundary tail head R P).card := by
    have hsub : P ⊆ R \ D := by
      rw [← hcover]
      exact fun _ hv => mem_biUnion.mpr ⟨P, hP, hv⟩
    obtain ⟨hne, hconn, hsize⟩ := hblock P hP
    exact lt_of_not_ge fun h => hbad P hP ⟨hne, hsub.trans sdiff_subset, hconn, hsize, h⟩
  have ht := sum_lt_sum_of_nonempty hb hlarge
  rw [← mul_sum, ← Nat.cast_sum, hsum, ← Nat.cast_sum] at ht
  have hn : ((∑ P ∈ blocks, (boundary tail head R P).card : ℕ) : ℝ) ≤ 4 * D.card := by
    exact_mod_cast hbound
  exact (not_lt_of_ge (hn.trans hbudget)) ht

/-- The deletion fraction `ε / (4 + ε)` leaves at least one vertex and pays
for every component boundary at degree four. -/
theorem budget_of_deletion_fraction {R D : Finset V} {ε : ℝ}
    (hR : R.Nonempty) (hD : D ⊆ R) (hε : 0 ≤ ε)
    (hsmall : (D.card : ℝ) ≤ ε / (4 + ε) * R.card) :
    (R \ D).Nonempty ∧ 4 * (D.card : ℝ) ≤ ε * (R \ D).card := by
  have hden : 0 < 4 + ε := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden] at hsmall
  have hcard : ((R \ D).card : ℝ) + D.card = R.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hD
  have hbudget : 4 * (D.card : ℝ) ≤ ε * (R \ D).card := by
    rw [← hcard, mul_add] at hsmall
    linarith only [hsmall]
  refine ⟨?_, hbudget⟩
  by_contra he
  have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
  rw [hz, Nat.cast_zero, mul_zero] at hbudget
  have hpos : 0 < (R.card : ℝ) := by exact_mod_cast card_pos.mpr hR
  rw [hz, Nat.cast_zero, zero_add] at hcard
  linarith

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/TrivalentPortTree.lean
section

/-! # Internal port graph of a pruned trivalent tensor tree

A role is the address of a trivalent table in the ordered tree. Left and
right children are encoded by appending `false` and `true`, respectively.
Each nonroot role supplies one wire directed to its parent. Boundary stubs
have no role, including the free output at the root.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q i j : ℕ}

/-- The addresses of all branch constructors of the pruned tree. -/
def branchAddresses : {q : ℕ} → TrivalentTree K d q → Finset (List Bool)
  | _, .port _ => ∅
  | _, .branch _ l r =>
    insert [] ((l.branchAddresses.image (List.cons false)) ∪
      (r.branchAddresses.image (List.cons true)))

@[simp] theorem nil_mem_branchAddresses (B : TriTable K q i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) :
    [] ∈ (branch B l r).branchAddresses := Finset.mem_insert_self ..

@[simp] theorem left_mem_branchAddresses (B : TriTable K q i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) (p : List Bool) :
    false :: p ∈ (branch B l r).branchAddresses ↔ p ∈ l.branchAddresses := by
  simp [branchAddresses]

@[simp] theorem right_mem_branchAddresses (B : TriTable K q i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) (p : List Bool) :
    true :: p ∈ (branch B l r).branchAddresses ↔ p ∈ r.branchAddresses := by
  simp [branchAddresses]

theorem card_branchAddresses (t : TrivalentTree K d q) : t.branchAddresses.card = t.vertices := by
  induction t with
  | port => rfl
  | branch B l r hl hr =>
    have hd : Disjoint (l.branchAddresses.image (List.cons false))
        (r.branchAddresses.image (List.cons true)) := by
      refine Finset.disjoint_left.mpr ?_
      rintro _ h h'
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
      simp at h'
    simp [branchAddresses, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ List.cons_injective, hl, hr, vertices]

/-- Deleting the last step of an internal address stays in the internal tree. -/
theorem dropLast_mem_branchAddresses (t : TrivalentTree K d q) {p : List Bool}
    (hp : p ∈ t.branchAddresses) : p.dropLast ∈ t.branchAddresses := by
  induction t generalizing p with
  | port => simp [branchAddresses] at hp
  | branch B l r hl hr =>
    cases p with
    | nil => simp
    | cons b p =>
      by_cases h : p = []
      · subst p
        simp
      · rw [List.dropLast_cons_of_ne_nil h]
        cases b
        · exact (left_mem_branchAddresses ..).mpr (hl ((left_mem_branchAddresses ..).mp hp))
        · exact (right_mem_branchAddresses ..).mpr (hr ((right_mem_branchAddresses ..).mp hp))

/-- Each role carries one ternary table of the given tree. -/
abbrev Role (t : TrivalentTree K d q) := {p // p ∈ t.branchAddresses}

/-- Each internal wire is indexed by its child role, which differs from the root. -/
abbrev InternalWire (t : TrivalentTree K d q) := {v : t.Role // v.val ≠ []}

theorem card_role (t : TrivalentTree K d q) : Fintype.card t.Role = t.vertices :=
  (Fintype.card_coe _).trans t.card_branchAddresses

/-- The output and the labeled input stubs are external. The remaining wires
join each table to the table reached by dropping its last left/right step. -/
def internalGraph (t : TrivalentTree K d q) : PortGraph t.Role t.InternalWire where
  tail e := e.val
  head e := ⟨e.val.val.dropLast, t.dropLast_mem_branchAddresses e.val.property⟩

/-- The role at the root exists whenever pruning retains two or more input stubs. -/
theorem root_mem_of_two_labels (t : TrivalentTree K d q) (h : 2 ≤ t.labels.length) :
    [] ∈ t.branchAddresses := by
  cases t with
  | port => simp [labels] at h
  | branch => exact nil_mem_branchAddresses ..

/-- Parent wires and address lengths give the internal graph its rooted tree structure. -/
def rootedTreeData (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) :
    PortGraph.RootedTreeData t.internalGraph (⟨[], h⟩ : t.Role) where
  edge :=
    { toFun := fun v => ⟨v.val, fun e => v.property (Subtype.ext e)⟩
      invFun := fun e => ⟨e.val, fun v => e.property (congrArg Subtype.val v)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  side _ := false
  at_child _ := rfl
  depth v := v.val.length
  toward_root v := by
    change v.val.val.dropLast.length < v.val.val.length
    have hn : v.val.val ≠ [] := fun e => v.property (Subtype.ext e)
    have hp := List.length_pos_iff.mpr hn
    rw [List.length_dropLast]
    omega

end PlanarPatch.TrivalentTree

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/TrivalentRoleCoefficients.lean
section

/-! # Local tables at the internal addresses of a trivalent tree -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q i j : ℕ}

/-- The local tensor with its output, ordered input dimensions, and subtrees. -/
structure BranchData (K : Type*) {V : Type*} (d : V → ℕ) where
  q : ℕ
  i : ℕ
  j : ℕ
  coeff : TriTable K q i j
  left : TrivalentTree K d i
  right : TrivalentTree K d j

section
variable (B : TriTable K q i j) (l : TrivalentTree K d i) (r : TrivalentTree K d j)

def rootRole : (branch B l r).Role :=
  ⟨[], nil_mem_branchAddresses ..⟩

def leftRole (v : l.Role) : (branch B l r).Role :=
  ⟨false :: v.val, (left_mem_branchAddresses ..).mpr v.property⟩

def rightRole (v : r.Role) : (branch B l r).Role :=
  ⟨true :: v.val, (right_mem_branchAddresses ..).mpr v.property⟩

@[simp] theorem rootRole_val : (rootRole B l r).val = [] := rfl

@[simp] theorem leftRole_val (v : l.Role) : (leftRole B l r v).val = false :: v.val := rfl

@[simp] theorem rightRole_val (v : r.Role) : (rightRole B l r v).val = true :: v.val := rfl

/-- An internal address is the root or an internal address in exactly one child. -/
def branchRoleEquiv : (branch B l r).Role ≃ Unit ⊕ (l.Role ⊕ r.Role) where
  toFun
    | ⟨[], _⟩ => .inl ()
    | ⟨false :: p, h⟩ => .inr (.inl ⟨p, (left_mem_branchAddresses ..).mp h⟩)
    | ⟨true :: p, h⟩ => .inr (.inr ⟨p, (right_mem_branchAddresses ..).mp h⟩)
  invFun
    | .inl _ => rootRole B l r
    | .inr (.inl v) => leftRole B l r v
    | .inr (.inr v) => rightRole B l r v
  left_inv := by
    rintro ⟨_ | ⟨b,p⟩, _⟩
    · rfl
    · cases b <;> rfl
  right_inv := by
    rintro (⟨⟩ | (v | v)) <;> rfl

@[simp] theorem branchRoleEquiv_rootRole :
    branchRoleEquiv B l r (rootRole B l r) = .inl () := rfl

@[simp] theorem branchRoleEquiv_leftRole (v : l.Role) :
    branchRoleEquiv B l r (leftRole B l r v) = .inr (.inl v) := rfl

@[simp] theorem branchRoleEquiv_rightRole (v : r.Role) :
    branchRoleEquiv B l r (rightRole B l r v) = .inr (.inr v) := rfl

@[simp] theorem branchRoleEquiv_symm_root :
    (branchRoleEquiv B l r).symm (.inl ()) = rootRole B l r := rfl

@[simp] theorem branchRoleEquiv_symm_left (v : l.Role) :
    (branchRoleEquiv B l r).symm (.inr (.inl v)) = leftRole B l r v := rfl

@[simp] theorem branchRoleEquiv_symm_right (v : r.Role) :
    (branchRoleEquiv B l r).symm (.inr (.inr v)) = rightRole B l r v := rfl

end

/-- Recover the actual ordered coefficient tensor at an internal address. -/
def branchAt : {q : ℕ} → (t : TrivalentTree K d q) → t.Role → BranchData K d
  | _, .port _, ⟨_, h⟩ => False.elim (Finset.notMem_empty _ h)
  | _, .branch B l r, ⟨[], _⟩ => ⟨_, _, _, B, l, r⟩
  | _, .branch _ l _, ⟨false :: p, h⟩ =>
    l.branchAt ⟨p, (left_mem_branchAddresses ..).mp h⟩
  | _, .branch _ _ r, ⟨true :: p, h⟩ =>
    r.branchAt ⟨p, (right_mem_branchAddresses ..).mp h⟩

section
variable (B : TriTable K q i j) (l : TrivalentTree K d i) (r : TrivalentTree K d j)

@[simp] theorem branchAt_rootRole :
    (branch B l r).branchAt (rootRole B l r) = ⟨q, i, j, B, l, r⟩ := rfl

@[simp] theorem branchAt_leftRole (v : l.Role) :
    (branch B l r).branchAt (leftRole B l r v) = l.branchAt v := rfl

@[simp] theorem branchAt_rightRole (v : r.Role) :
    (branch B l r).branchAt (rightRole B l r v) = r.branchAt v := rfl

end

/-- A uniform bound on the tree dimensions applies to the output at every role. -/
theorem branchAt_q_le (t : TrivalentTree K d q) {m : ℕ} (h : t.Bounded m)
    (v : t.Role) : (t.branchAt v).q ≤ m := by
  induction t with
  | port => exact False.elim (Finset.notMem_empty _ v.property)
  | branch B l r hl hr =>
    obtain ⟨v | (v | v), rfl⟩ := (branchRoleEquiv B l r).symm.surjective v
    · cases v
      exact h.1
    · exact hl h.2.1 v
    · exact hr h.2.2 v

end PlanarPatch.TrivalentTree

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/TrivalentOpenContraction.lean
section

/-! # Coefficient contraction on the internal wires of a trivalent tree

All internal wires may use the same upper bound on their index dimensions.
A local ternary table vanishes outside its three original index ranges. Summing
over shared indices then gives the recursive evaluation at every boundary tuple.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q i j D : ℕ}

/-- The input index at a leaf address. Values at addresses that are not leaves
are immaterial to contraction. -/
def leafRead (x : ∀ v, Fin (d v)) : {q : ℕ} → TrivalentTree K d q → List Bool → ℕ
  | _, .port v, [] => (x v).val
  | _, .branch _ l _, false :: p => leafRead x l p
  | _, .branch _ _ r, true :: p => leafRead x r p
  | _, _, _ => 0

/-- The index on the output of the subtree at an address. -/
def wireRead (t : TrivalentTree K d q) (x : ∀ v, Fin (d v)) (y : t.Role → Fin D)
    (p : List Bool) : ℕ :=
  if h : p ∈ t.branchAddresses then (y ⟨p, h⟩).val else t.leafRead x p

/-- Boundary and internal indices on the output of a subtree when the root is fixed. -/
def fixedRead (t : TrivalentTree K d q) (x : ∀ v, Fin (d v)) (c : Fin q)
    (y : t.InternalWire → Fin D) (p : List Bool) : ℕ :=
  if h0 : p = [] then c.val else
    if h : p ∈ t.branchAddresses then (y ⟨⟨p, h⟩, h0⟩).val else t.leafRead x p

variable [CommSemiring K]

/-- Zero-extension of a coefficient to ambient integer coordinates. -/
def BranchData.paddedCoeff (A : BranchData K d) (a b c : ℕ) : K :=
  if ha : a < A.q then if hb : b < A.i then if hc : c < A.j then
    A.coeff ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ else 0 else 0 else 0

/-- Product of the ternary coefficients for a complete assignment to the
outputs of all branches, including the root. -/
def roleProduct (t : TrivalentTree K d q) (x : ∀ v, Fin (d v))
    (y : t.Role → Fin D) : K :=
  ∏ v : t.Role, (t.branchAt v).paddedCoeff (t.wireRead x y v.val)
    (t.wireRead x y (v.val ++ [false])) (t.wireRead x y (v.val ++ [true]))

section
variable (B : TriTable K q i j) (l : TrivalentTree K d i) (r : TrivalentTree K d j)

/-- The output at the branch root and the assignments in the two subtrees
are independent. -/
def branchAssignments :
    ((branch B l r).Role → Fin D) ≃ Fin D × ((l.Role → Fin D) × (r.Role → Fin D)) where
  toFun y := (y (rootRole B l r), y ∘ leftRole B l r, y ∘ rightRole B l r)
  invFun z v := match branchRoleEquiv B l r v with
    | .inl _ => z.1
    | .inr (.inl a) => z.2.1 a
    | .inr (.inr b) => z.2.2 b
  left_inv y := by
    funext v
    obtain ⟨⟨⟩ | (a | a), rfl⟩ := (branchRoleEquiv B l r).symm.surjective v <;> rfl
  right_inv z := rfl

omit [CommSemiring K] in
private theorem wireRead_root (x : ∀ v, Fin (d v)) (y : (branch B l r).Role → Fin D) :
    (branch B l r).wireRead x y [] = (y (rootRole B l r)).val := by
  simp [wireRead, rootRole]

omit [CommSemiring K] in
private theorem wireRead_left (x : ∀ v, Fin (d v)) (y : (branch B l r).Role → Fin D)
    (p : List Bool) :
    (branch B l r).wireRead x y (false :: p) = l.wireRead x (y ∘ leftRole B l r) p := by
  by_cases h : p ∈ l.branchAddresses <;> simp [wireRead, h, leafRead, leftRole]

omit [CommSemiring K] in
private theorem wireRead_right (x : ∀ v, Fin (d v)) (y : (branch B l r).Role → Fin D)
    (p : List Bool) :
    (branch B l r).wireRead x y (true :: p) = r.wireRead x (y ∘ rightRole B l r) p := by
  by_cases h : p ∈ r.branchAddresses <;> simp [wireRead, h, leafRead, rightRole]

private theorem roleProduct_branch (x : ∀ v, Fin (d v)) (y : (branch B l r).Role → Fin D) :
    (branch B l r).roleProduct x y =
    (BranchData.mk q i j B l r).paddedCoeff (y (rootRole B l r)).val
        (l.wireRead x (y ∘ leftRole B l r) []) (r.wireRead x (y ∘ rightRole B l r) []) *
      (l.roleProduct x (y ∘ leftRole B l r) * r.roleProduct x (y ∘ rightRole B l r)) := by
  unfold roleProduct
  rw [← (branchRoleEquiv B l r).symm.prod_comp]
  simp [Fintype.prod_sum_type, rootRole, leftRole, rightRole, wireRead_root, wireRead_left,
    wireRead_right, branchAt]

end

/-- Integrating two independent subtrees against a table is a double sum against
their output tensors. -/
private theorem sum_two_outputs
    {A B : Type*} [Fintype A] [Fintype B]
    (readL : A → ℕ) (readR : B → ℕ) (P : A → K) (Q : B → K)
    (L : Fin i → K) (R : Fin j → K)
    (hL : ∀ f : ℕ → K, (∑ a, f (readL a) * P a) = ∑ u, f u.val * L u)
    (hR : ∀ f : ℕ → K, (∑ b, f (readR b) * Q b) = ∑ v, f v.val * R v)
    (T : ℕ → ℕ → K) :
    (∑ a, ∑ b, T (readL a) (readR b) * (P a * Q b)) =
      ∑ u, ∑ v, T u.val v.val * L u * R v := by
  calc
    _ = ∑ a, (∑ v, T (readL a) v.val * R v) * P a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← hR (T (readL a)), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ u, (∑ v, T u.val v.val * R v) * L u := hL (fun z => ∑ v, T z v.val * R v)
    _ = _ := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring

/-- Summing over all role outputs, weighted at the root by an arbitrary test
function, recovers the recursive tree functional. -/
theorem sum_roleProduct (t : TrivalentTree K d q) (hb : t.Bounded D)
    (x : ∀ v, Fin (d v)) (f : ℕ → K) :
    (∑ y : t.Role → Fin D, f (t.wireRead x y []) * t.roleProduct x y) =
      ∑ c : Fin q, f c.val * t.eval x c := by
  induction t generalizing f with
  | port v =>
    let _ : IsEmpty ((port (K := K) (d := d) v).Role) :=
      ⟨fun a => Finset.notMem_empty a.val a.property⟩
    simp [roleProduct, wireRead, branchAddresses, leafRead, eval, boundaryValue,
      mul_ite]
  | @branch q i j B l r hl hr =>
    let A := BranchData.mk q i j B l r
    rw [← (branchAssignments B l r).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, wireRead_root, roleProduct_branch]
    change (∑ z : Fin D, ∑ yl : l.Role → Fin D, ∑ yr : r.Role → Fin D,
      f z.val * (A.paddedCoeff z.val (l.wireRead x yl []) (r.wireRead x yr []) *
        (l.roleProduct x yl * r.roleProduct x yr))) = _
    simp_rw [← Finset.mul_sum]
    have hc (z : Fin D) :
        (∑ yl : l.Role → Fin D, ∑ yr : r.Role → Fin D,
          A.paddedCoeff z.val (l.wireRead x yl []) (r.wireRead x yr []) *
            (l.roleProduct x yl * r.roleProduct x yr)) =
        ∑ a : Fin i, ∑ b : Fin j, A.paddedCoeff z.val a.val b.val * l.eval x a * r.eval x b :=
      sum_two_outputs _ _ _ _ _ _ (hl hb.2.1) (hr hb.2.2) _
    simp_rw [hc]
    symm
    apply Fintype.sum_of_injective (Fin.castLE hb.1) (Fin.castLE_injective _)
    · intro z hz
      have h : ¬ z.val < q := fun h => hz ⟨⟨z.val, h⟩, Fin.ext rfl⟩
      simp [A, BranchData.paddedCoeff, h]
    · intro z
      simp [A, BranchData.paddedCoeff, eval, triEval]

/-- Split the root coordinate from the assignment on the nonroot wires. -/
def rootAssignments (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) :
    (t.Role → Fin D) ≃ Fin D × (t.InternalWire → Fin D) where
  toFun y := (y ⟨[], h⟩, fun e => y e.val)
  invFun z v := if hp : v.val = [] then z.1 else z.2 ⟨v, hp⟩
  left_inv y := by
    funext v
    dsimp only
    split_ifs with hv
    · exact congrArg y (Subtype.ext hv.symm)
    · rfl
  right_inv z := by
    refine Prod.ext (by simp) ?_
    funext e
    simp [e.property]

omit [CommSemiring K] in
private theorem wireRead_fixed (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (x : ∀ v, Fin (d v)) (c : Fin q) (y : t.InternalWire → Fin D)
    (hd : q ≤ D) (p : List Bool) :
    t.wireRead x ((t.rootAssignments h).symm (c.castLE hd, y)) p = t.fixedRead x c y p := by
  by_cases hp : p = []
  · subst p
    simp [wireRead, h, rootAssignments, fixedRead]
  · by_cases hp' : p ∈ t.branchAddresses <;>
      simp [wireRead, rootAssignments, fixedRead, hp, hp']

/-- Finite open contraction of the actual ternary coefficients. The sum runs
over the graph's internal edges. The top output and the labeled leaf inputs
are fixed, and every internal role appears once in the product. -/
theorem eval_eq_sum_internal (t : TrivalentTree K d q) (hb : t.Bounded D)
    (hroot : [] ∈ t.branchAddresses) (x : ∀ v, Fin (d v)) (c : Fin q) :
    t.eval x c = ∑ y : t.InternalWire → Fin D, ∏ v : t.Role,
      (t.branchAt v).paddedCoeff (t.fixedRead x c y v.val)
        (t.fixedRead x c y (v.val ++ [false])) (t.fixedRead x c y (v.val ++ [true])) := by
  let hd := t.output_bounded hb
  have step := t.sum_roleProduct hb x (fun n => if n = c.val then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at step
  rw [← step, ← (t.rootAssignments hroot).symm.sum_comp, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (c.castLE hd)]
  · apply Finset.sum_congr rfl
    intro y _
    have hc : t.fixedRead x c y [] = c.val := by simp [fixedRead]
    simp only [roleProduct, wireRead_fixed, hc, ite_true]
  · intro z hz
    have hzc : z.val ≠ c.val := fun h => hz (Fin.ext h)
    simp [wireRead, rootAssignments, hroot, hzc]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarCertSize/PlanarLabelFields.lean
section

/-! # Numbered darts in vertex face certificates

The local face entry for a dart gives the vertex name and one-based port number
of the reported minimum, followed by its forward distance. Vacant port slots
carry three zeros.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarCertSize

variable {V E : Type*} (G : PortGraph V E) (num : G.FourPortNumbering) (name : V → ℕ)

/-- A vertex name and one-based port number identify a dart. -/
def dartCode (p : E × Bool) : ℕ × ℕ :=
  (name (G.vertex p.1 p.2), (num _ ⟨p, rfl⟩).val + 1)

theorem dartCode_injective (hn : Function.Injective name) :
    Function.Injective (dartCode G num name) := by
  have eq_ports {v w : V} (p : G.Port v) (q : G.Port w) (hv : v = w)
      (hp : (num v p).val + 1 = (num w q).val + 1) : p.val = q.val := by
    subst w
    exact congrArg Subtype.val ((num v).injective (Fin.ext (Nat.succ.inj hp)))
  intro p q h
  exact eq_ports ⟨p, rfl⟩ ⟨q, rfl⟩ (hn (congrArg Prod.fst h)) (congrArg Prod.snd h)

variable (report : E × Bool → (E × Bool) × ℕ)

/-- Read the report for the dart at a numbered slot; pad unused slots by zeros. -/
noncomputable def slotFace (v : V) (i : Fin 4) : ℕ × ℕ × ℕ :=
  match Function.partialInv (num v) i with
  | none => (0, 0, 0)
  | some p =>
    let (m, d) := report p.val
    let c := dartCode G num name m
    (c.1, c.2, d)

@[simp] theorem slotFace_port {v : V} (p : G.Port v) :
    slotFace G num name report v (num v p) =
      ((dartCode G num name (report p.val).1).1,
       (dartCode G num name (report p.val).1).2, (report p.val).2) := by
  simp only [slotFace, Function.partialInv_left (num v).injective p]

@[simp] theorem slotFace_none (v : V) (i : Fin 4) (h : ¬∃ p, num v p = i) :
    slotFace G num name report v i = (0, 0, 0) := by
  simp [slotFace, Function.partialInv, h]

/-- The collection of local slot fields determines the entire dart report. -/
theorem slotFace_injective (hn : Function.Injective name) :
    Function.Injective (slotFace G num name) := by
  intro f g he
  funext p
  let q : G.Port (G.vertex p.1 p.2) := ⟨p, rfl⟩
  have h := congrFun (congrFun he (G.vertex p.1 p.2)) (num _ q)
  simp only [slotFace_port] at h
  have hc := congrArg (fun a : ℕ × ℕ × ℕ => (a.1, a.2.1)) h
  exact Prod.ext (dartCode_injective G num name hn hc) (congrArg (fun a => a.2.2) h)

end PlanarCertSize

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RecordReplacementSmallShape.lean
section

/-! # Numbered replacement ports and the single-role template

The tag in a catalogue port determines one replacement. Within that
replacement the port is exactly one of the internal incidences or one of
the attached old stubs. For a one-vertex replacement only the stubs occur.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementTemplate

/-- Internal ports and attached stubs, with the catalogue tag omitted. -/
abbrev LocalPort (t : ReplacementTemplate) (v : t.Role) :=
  t.graph.Port v ⊕ {s : t.Stub // t.attach s = v}

variable {J : Type*} (T : J → ReplacementTemplate)

/-- Reinserting the catalogue tag in a port of one replacement. -/
def tagPort (j : J) (v : (T j).Role) : LocalPort (T j) v → RolePort T ⟨j,v⟩
  | .inl p => ⟨.inl (⟨j,p.val.1⟩,p.val.2), congrArg (Sigma.mk j) p.property⟩
  | .inr s => ⟨.inr ⟨j,s.val⟩, congrArg (Sigma.mk j) s.property⟩

private theorem tagPort_bijective (j : J) (v : (T j).Role) : Function.Bijective (tagPort T j v) := by
  constructor
  · rintro (p|s) (q|t) h
    · have e := Sum.inl.inj (congrArg Subtype.val h)
      have hw := (Sigma.mk.inj_iff.mp (congrArg Prod.fst e)).2.eq
      have hb := congrArg (fun z : (Σ j, (T j).Wire) × Bool => z.2) e
      exact congrArg Sum.inl (Subtype.ext (Prod.ext hw hb))
    · have hh := congrArg Subtype.val h
      contradiction
    · have hh := congrArg Subtype.val h
      contradiction
    · exact congrArg Sum.inr (Subtype.ext (Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Subtype.val h))).2.eq)
  · rintro ⟨(⟨⟨k,e⟩,b⟩ | ⟨k,s⟩), h⟩
    · obtain rfl : k = j := congrArg Sigma.fst h
      exact ⟨.inl ⟨(e,b),(Sigma.mk.inj_iff.mp h).2.eq⟩,rfl⟩
    · obtain rfl : k = j := congrArg Sigma.fst h
      exact ⟨.inr ⟨s,(Sigma.mk.inj_iff.mp h).2.eq⟩,rfl⟩

/-- The interface between a catalogue coefficient and a table on one template. -/
def localPortEquiv (a : Σ j, (T j).Role) : RolePort T a ≃ LocalPort (T a.1) a.2 :=
  (Equiv.ofBijective (tagPort T a.1 a.2) (tagPort_bijective T a.1 a.2)).symm

@[simp] theorem localPortEquiv_symm_apply (j : J) (v : (T j).Role) (p : LocalPort (T j) v) :
    (localPortEquiv T ⟨j,v⟩).symm p = tagPort T j v p := rfl

/-- Direction of a local incidence, including the saved old polarity on stubs. -/
def localSide (t : ReplacementTemplate) {v : t.Role} : LocalPort t v → Bool :=
  Sum.elim (fun p => p.val.2) (fun s => t.direction s.val)

@[simp] theorem localPortEquiv_side (a : Σ j, (T j).Role) (p : RolePort T a) :
    localSide (T a.1) (localPortEquiv T a p) = side T p.val := by
  obtain ⟨p,rfl⟩ := (localPortEquiv T a).symm.surjective p
  rw [Equiv.apply_symm_apply]
  cases p <;> rfl

/-- Combine the fixed local numberings of a mixed catalogue into the
port-number lookup used by the replacement decoder. -/
def catalogueNumbering (slot : (a : Σ j, (T j).Role) → LocalPort (T a.1) a.2 ↪ Fin 4) :
    Numbering T := fun a => (localPortEquiv T a).toEmbedding.trans (slot a)

variable {B : Type} (direction : B → Bool)

private def singleGraph : PortGraph Unit Empty := ⟨Empty.elim, Empty.elim⟩

private def singleTree : RootedTreeData singleGraph () where
  edge := {
    toFun v := (v.property (Subsingleton.elim _ _)).elim
    invFun := Empty.elim
    left_inv v := (v.property (Subsingleton.elim _ _)).elim
    right_inv e := nomatch e }
  side _ := false
  at_child v := (v.property (Subsingleton.elim _ _)).elim
  depth _ := 0
  toward_root v := (v.property (Subsingleton.elim _ _)).elim

/-- The direct term of a patch with at most three stubs. Its only role
holds the entire open tensor and every stub retains its old polarity. -/
def singleRole : ReplacementTemplate.{0,0,0} where
  Role := Unit
  Wire := Empty
  Stub := B
  graph := singleGraph
  root := ()
  tree := singleTree
  attach _ := ()
  direction := direction

instance : Fintype (singleRole direction).Role := inferInstanceAs (Fintype Unit)
instance : Fintype (singleRole direction).Wire := inferInstanceAs (Fintype Empty)
instance [Fintype B] : Fintype (singleRole direction).Stub := inferInstanceAs (Fintype B)

@[simp] theorem single_direction (s : B) : (singleRole direction).direction s = direction s := rfl

theorem single_role_count {b : ℕ} (hb : b ≤ 3) :
    Fintype.card (singleRole direction).Role = max 1 (b-2) := by
  change Fintype.card Unit = _
  rw [Fintype.card_unit]
  omega

/-- Every incident port of the single role is one specified exterior stub. -/
def singlePortEquiv (v : Unit) : LocalPort (singleRole direction) v ≃ B where
  toFun
    | .inl p => nomatch p.val.1
    | .inr s => s.val
  invFun s := .inr ⟨s,show () = v from Subsingleton.elim _ _⟩
  left_inv
    | .inl p => nomatch p.val.1
    | .inr _ => rfl
  right_inv _ := rfl

/-- Number the stub ports in their prescribed linear order. -/
def singleNumbering {b : ℕ} (order : B ≃ Fin b) (v : Unit) :
    LocalPort (singleRole direction) v ≃ Fin b := (singlePortEquiv direction v).trans order

@[simp] theorem singleNumbering_stub {b : ℕ} (order : B ≃ Fin b) (v : Unit)
    (s : {s : B // (singleRole direction).attach s = v}) :
    singleNumbering direction order v (.inr s) = order s.val := rfl

/-- This vertex owns the mark exactly when the old patch contained the root. -/
def singleRoleType {b : ℕ} (order : B ≃ Fin b) (hb : b ≤ 3) (marked : Bool) : MapType where
  degree := ⟨b, by omega⟩
  root := marked
  direction i := direction (order.symm i)

@[simp] theorem singleRoleType_root {b : ℕ} (order : B ≃ Fin b) (hb : b ≤ 3) (marked : Bool) :
    (singleRoleType direction order hb marked).root = marked := rfl

@[simp] theorem singleRoleType_direction {b : ℕ} (order : B ≃ Fin b) (hb : b ≤ 3) (marked : Bool)
    (s : B) : (singleRoleType direction order hb marked).direction (order s) = direction s := by
  exact congrArg direction (order.symm_apply_apply s)

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarCertificateCounts.lean
section

/-! # Bounds for the subtree counts in a planar map certificate

Every child contributes its entire count to its parent. At the root, summing
the local counts groups each wire by its tail and each marked dart by its
incident vertex. This keeps parallel wires and the two ports of a loop distinct.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
  {r : V} {parent : V → V} {depth weight total : V → ℕ}

/-- Nonnegative subtree totals increase along every parent edge. -/
theorem subtreeTotal_le_parent (ht : SubtreeTotals r parent weight total) {v : V} (hv : v ≠ r) :
    total v ≤ total (parent v) := by
  have hmem : v ∈ treeChildren r parent (parent v) := by simp [treeChildren, hv]
  calc
    total v ≤ ∑ w ∈ treeChildren r parent (parent v), total w :=
      single_le_sum (fun _ _ => Nat.zero_le _) hmem
    _ ≤ total (parent v) := by rw [ht (parent v)]; omega

/-- Following decreasing depths to the root bounds every accepted count. -/
theorem subtreeTotal_le_root (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent weight total) (v : V) : total v ≤ total r := by
  induction v using (measure depth).wf.induction with
  | h v ih =>
    by_cases hv : v = r
    · exact hv ▸ le_rfl
    · exact (subtreeTotal_le_parent ht hv).trans (ih _ (hd v hv))

theorem subtreeSize_le_card (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (fun _ => 1) total) (v : V) : total v ≤ Fintype.card V :=
  (subtreeTotal_le_root hd ht v).trans_eq (root_subtreeSize_eq_card ht)

variable {A E : Type*} {s : Finset A} {owner : A → V}

/-- Assigning each object to one owner counts exactly the selected objects at the root. -/
theorem rootTotal_eq_card_fibers
    (ht : SubtreeTotals r parent (fun v => (s.filter (fun a => owner a = v)).card) total) :
    total r = s.card :=
  (root_total_eq_sum ht).trans (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm

/-- Each certified subtree counts at most all the selected objects. -/
theorem subtreeTotal_le_card_fibers (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (fun v => (s.filter (fun a => owner a = v)).card) total)
    (v : V) : total v ≤ s.card :=
  (subtreeTotal_le_root hd ht v).trans_eq (rootTotal_eq_card_fibers ht)

variable [Fintype E] (G : PortGraph V E)

omit [Fintype V] in
/-- The local number of outgoing ports is exactly the number of wires with
this tail, even when the other endpoint is the same vertex. -/
theorem count_tail_ports (v : V) :
    (univ.filter (fun p : G.Port v => p.val.2 = false)).card =
      (univ.filter (fun e => G.tail e = v)).card := by
  apply card_bij (fun p _ => p.val.1)
  · intro p hp
    obtain ⟨⟨e, b⟩, hb⟩ := p
    have h : b = false := (mem_filter.mp hp).2
    subst b
    exact mem_filter.mpr ⟨mem_univ _, hb⟩
  · intro p hp q hq he
    exact Subtype.ext (Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
  · intro e he
    exact ⟨⟨(e, false), (mem_filter.mp he).2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

omit [Fintype V] in
/-- Restricting a dart marking to one vertex can be read on just its incident ports. -/
theorem count_marked_ports [DecidableEq E] (marked : Finset (E × Bool)) (v : V) :
    (univ.filter (fun p : G.Port v => p.val ∈ marked)).card =
      (marked.filter (fun p => G.vertex p.1 p.2 = v)).card := by
  apply card_bij (fun p _ => p.val)
  · exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).2, p.property⟩
  · exact fun _ _ _ _ => Subtype.ext
  · intro p hp
    obtain ⟨hm, hv⟩ := mem_filter.mp hp
    exact ⟨⟨p, hv⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩

/-- Each directed wire contributes once at its tail, including a loop. -/
theorem subtreeTailTotal_le_card (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (fun v => (univ.filter (fun e => G.tail e = v)).card) total)
    (v : V) : total v ≤ Fintype.card E :=
  subtreeTotal_le_card_fibers hd ht v

/-- Each marked face minimum is one dart. The bound holds for any set of
marked darts, including the empty marking of a dartless map. -/
theorem subtreeFaceTotal_le_card (marked : Finset (E × Bool))
    (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent
      (fun v => (marked.filter (fun p => G.vertex p.1 p.2 = v)).card) total)
    (v : V) : total v ≤ Fintype.card (E × Bool) :=
  (subtreeTotal_le_card_fibers hd ht v).trans (card_le_univ marked)

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end
