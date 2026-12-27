-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabelsPatch
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementAcceptedRep
import OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPatchRecordChecks
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTriangleTable
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedCellCircuit

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/MapLabelTestsIso.lean
section

/-! # Invariance of local label tests under map isomorphisms -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PortGraph.MapLabelTests

variable {A V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {M : RootedMap V E} {H : RootedMap W D}

/-- Transporting the vertex labels through a rooted map isomorphism preserves
the vertex tests and both ordered ports of every edge test. -/
theorem pass_iso (T : MapLabelTests A) (f : M.Iso H) (z : V → A) (z' : W → A)
    (same : ∀ v, z v = z' (f.vertex v)) : T.Pass M z ↔ T.Pass H z' := by
  have slot (e : E) (b : Bool) :
      M.slots _ ⟨(e,b),rfl⟩ = H.slots _ ⟨(f.edge e,b),rfl⟩ :=
    Fin.ext (f.number e b)
  have tail (e : E) : f.vertex (M.graph.tail e) = H.graph.tail (f.edge e) :=
    f.incidence e false
  have head (e : E) : f.vertex (M.graph.head e) = H.graph.head (f.edge e) :=
    f.incidence e true
  unfold Pass
  rw [← f.vertex.forall_congr_right, ← f.edge.forall_congr_right]
  simp only [UniformDecorations.typeAt_iso f, same, slot, tail, head]

end PortGraph.MapLabelTests

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PlanarPatchRecordIso.lean
section

/-! # Equality of canonically sorted patch records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {A : Type*} {K : ℕ}

/-- Sorted slots remove the freedom to rename vertices. The recorded type,
label and actual mate at each numbered port therefore determine the entire
record. The argument also applies when a compared pair of records has
a priori different dependent dart types. -/
theorem eq_of_congr (R S : PatchRecord K A) (v : R.shape.Vertex ≃ S.shape.Vertex)
    (hv : StrictMono v) (t : ∀ i, R.shape.typeAt i = S.shape.typeAt (v i))
    (l : ∀ i, R.label i = S.label (v i)) (d : R.shape.Dart → S.shape.Dart)
    (owner : ∀ p, (d p).1 = v p.1) (number : ∀ p, (d p).2.val = p.2.val)
    (opposite : ∀ p, d (R.shape.opposite p) = S.shape.opposite (d p)) : R = S := by
  rcases R with ⟨⟨n,hn,θ,o,_,_⟩,z⟩
  rcases S with ⟨⟨m,hm,θ',o',_,_⟩,z'⟩
  have hnm : n = m := Fin.ext (by simpa only [PatchShape.Vertex, Fintype.card_fin] using Fintype.card_congr v)
  subst m
  have hi : ∀ i, v i = i := congrFun hv.eq_id
  have ht : θ = θ' := funext fun i => (t i).trans (congrArg θ' (hi i))
  subst θ'
  have hd (p : PatchDart θ) : d p = p := by
    obtain ⟨i,j⟩ := p
    have h₁ := (owner ⟨i,j⟩).trans (hi i)
    have h₂ := number ⟨i,j⟩
    generalize hh : d ⟨i,j⟩ = q at h₁ h₂ ⊢
    obtain ⟨i',j'⟩ := q
    change i' = i at h₁
    subst i'
    exact congrArg (Sigma.mk i) (Fin.ext h₂)
  have hO : o = o' := Equiv.ext fun p => (hd (o p)).symm.trans ((opposite p).trans (congrArg o' (hd p)))
  have hZ : z = z' := funext fun i => (l i).trans (congrArg z' (hi i))
  subst o'
  subst z'
  rfl

variable {V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {M : RootedMap V E} {H : RootedMap W D}

/-- The incident vertex and its local number determine an oriented dart,
including in the presence of loops. -/
theorem dart_ext (M : RootedMap V E) (p q : E × Bool)
    (hv : M.graph.vertex p.1 p.2 = M.graph.vertex q.1 q.2)
    (hs : M.portNumber p.1 p.2 = M.portNumber q.1 q.2) : p = q :=
  port_ext ⟨p,rfl⟩ ⟨q,rfl⟩ hv hs
where
  port_ext {v w : V} (p : M.graph.Port v) (q : M.graph.Port w) (hv : v = w)
      (hs : (M.num _ p).val = (M.num _ q).val) : p.val = q.val := by
    subst w
    exact congrArg Subtype.val ((M.num _).injective (Fin.ext hs))

/-- Transport a record to another named presentation of the same labelled
patch. The two canonically sorted records agree literally. -/
theorem extract_iso (f : M.Iso H) {P : Finset V} {Q : Finset W}
    (hPQ : ∀ x, x ∈ P ↔ f.vertex x ∈ Q) (name : V ↪ ℕ) (name' : W ↪ ℕ)
    (hnm : ∀ x, name x = name' (f.vertex x)) (z : V → A) (z' : W → A)
    (hl : ∀ x, z x = z' (f.vertex x))
    (hp : P.Nonempty) (hpK : P.card ≤ K) (hq : Q.Nonempty) (hqK : Q.card ≤ K) :
    extract M z P name hp hpK = extract H z' Q name' hq hqK := by
  let s := slots P name
  let t := slots Q name'
  let v := (slotOrder P name).trans ((f.vertex.subtypeEquiv hPQ).trans (slotOrder Q name').symm)
  have ho (i) : t (v i) = f.vertex (s i) :=
    congrArg Subtype.val ((slotOrder Q name').apply_symm_apply _)
  have hm : StrictMono v := by
    intro i j hij
    apply (slotOrder_strict Q name').lt_iff_lt.mp
    change name' (t (v i)) < name' (t (v j))
    rw [ho,ho,← hnm,← hnm]
    exact slotOrder_strict P name hij
  have ht (i) : M.typeAt (s i) = H.typeAt (t (v i)) := (UniformDecorations.typeAt_iso f _).trans (congrArg H.typeAt (ho i).symm)
  let d : PatchDart (fun i => M.typeAt (s i)) ≃ PatchDart (fun i => H.typeAt (t i)) :=
    Equiv.sigmaCongr v (fun i => finCongr (congrArg (fun a : MapType => a.degree.val) (ht i)))
  let a := f.edge.prodCongr (Equiv.refl Bool)
  have ha (p) : actual H t (d p) = a (actual M s p) := by
    apply dart_ext H
    · exact (actual_owner H t (d p)).trans ((ho p.1).trans
        ((congrArg f.vertex (actual_owner M s p).symm).trans (f.incidence _ _)))
    · have h₁ := actual_slot H t (d p)
      have h₂ := actual_slot M s p
      exact h₁.trans (h₂.symm.trans (f.number _ _))
  have hcross (p) : a (cross p) = cross (a p) := rfl
  apply eq_of_congr _ _ v hm ht (fun i => (hl _).trans (congrArg z' (ho i).symm)) d (fun _ => rfl) (fun _ => rfl)
  intro p
  change PatchDart (fun i => M.typeAt (s i)) at p
  change d (partner M s p) = partner H t (d p)
  by_cases hp : partner M s p = p
  · rw [hp]
    apply Eq.symm
    apply (partner_fixed_iff H t _).mpr
    rintro ⟨q,hq⟩
    apply (partner_fixed_iff M s _).mp hp
    refine ⟨d.symm q, a.injective ?_⟩
    rw [← ha, d.apply_symm_apply, hcross, ← ha, hq]
  · apply Eq.symm
    apply partner_of_internal
    rw [ha, actual_partner M s hp, hcross, ← ha]

/-- Reading a labelled presentation of the internal pairs and stubs gives
the original record. The hypotheses refer to actual darts in the ambient map.
-/
theorem extract_presented (M : RootedMap V E) (z : V → A) (R : PatchRecord K A)
    (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty) (hk : P.card ≤ K)
    (x : R.shape.Vertex ≃ ↥P) (sorted : StrictMono (fun i => name (x i).val))
    (types : ∀ i, M.typeAt (x i).val = R.shape.typeAt i)
    (labels : ∀ i, z (x i).val = R.label i) (port : R.shape.Dart → E × Bool)
    (owner : ∀ p, M.graph.vertex (port p).1 (port p).2 = (x p.1).val)
    (number : ∀ p, M.portNumber (port p).1 (port p).2 = p.2.val)
    (stub : ∀ p, R.shape.opposite p = p →
      M.graph.vertex (cross (port p)).1 (cross (port p)).2 ∉ P)
    (inside : ∀ p, R.shape.opposite p ≠ p → port (R.shape.opposite p) = cross (port p)) :
    extract M z P name hn hk = R := by
  let s := slots P name
  let v := x.trans (slotOrder P name).symm
  have ho (i) : s (v i) = (x i).val := congrArg Subtype.val ((slotOrder P name).apply_symm_apply _)
  have hm : StrictMono v := by
    intro i j hij
    apply (slotOrder_strict P name).lt_iff_lt.mp
    change name (s (v i)) < name (s (v j))
    rw [ho,ho]
    exact sorted hij
  have ht (i) : R.shape.typeAt i = M.typeAt (s (v i)) := (types i).symm.trans (congrArg M.typeAt (ho i).symm)
  let d : R.shape.Dart ≃ PatchDart (fun i => M.typeAt (s i)) :=
    Equiv.sigmaCongr v (fun i => finCongr (congrArg (fun a : MapType => a.degree.val) (ht i)))
  have ha (p) : actual M s (d p) = port p := dart_ext M _ _
    ((actual_owner M s (d p)).trans ((ho p.1).trans (owner p).symm))
    ((actual_slot M s (d p)).trans (number p).symm)
  symm
  apply eq_of_congr _ _ v hm ht (fun i => (labels i).symm.trans (congrArg z (ho i).symm))
    d (fun _ => rfl) (fun _ => rfl)
  intro p
  change d (R.shape.opposite p) = partner M s (d p)
  by_cases hp : R.shape.opposite p = p
  · rw [hp]
    apply Eq.symm
    apply (partner_fixed_iff M s _).mpr
    intro h
    apply stub p hp
    rw [← ha p]
    exact (mem_slots_iff P name _).mp ((actual_range M s _).mp h)
  · apply Eq.symm
    exact partner_of_internal M s ((ha _).trans ((inside _ hp).trans (congrArg cross (ha p).symm)))

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementChoices.lean
section

/-! # Canonical old records and choices of replacement terms

The full passing label at each vertex is unique. Its reported patch identifier
indexes the occurrences, and its preorder name orders the slots of each old
record. Transport of a choice preserves both the record and the list position.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices

open MapLabels

/-- The uniform tests on old maps at one cutoff and vertex cap. -/
structure System (N K : ℕ) (ε : ℝ) : Prop where
  encoding : Nonempty (Label N K ↪ (Fin ((80*5^(2*K+2))*Nat.clog 2 (2*N)) → Bool))
  member : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (z : V → Label N K), (tests N K ε).Pass M z →
      Fintype.card V ≤ N ∧ M.Spherical
  unique : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E), Fintype.card V ≤ N → M.Spherical → ∃! z, (tests N K ε).Pass M z
  partition_checks : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (z : V → Label N K), (tests N K ε).Pass M z →
      Function.Injective (fun v => vertexName (z v)) ∧
      (∀ v, PlanarPatch.Connected M.graph.tail M.graph.head (RootedMap.patchFiber (fun x => patchName (z x)) v) ∧
        (RootedMap.patchFiber (fun x => patchName (z x)) v).card ≤ K) ∧
      ((Finset.univ.filter (fun e : E => patchName (z (M.graph.tail e)) ≠
        patchName (z (M.graph.head e)))).card : ℝ) ≤ ε * Fintype.card V

/-- The cutoff is common to every vertex cap and every summand. -/
theorem exists_systems (ε : ℝ) (hε : 0 < ε) :
    ∃ K, ∀ N, 1 ≤ N → System N K ε := by
  obtain ⟨K,hK⟩ := map_labels.{0,0} ε hε
  refine ⟨K, fun N hN => ?_⟩
  obtain ⟨enc,check⟩ := hK N hN
  exact ⟨enc, fun M z hz => (check _ _ M).1.mp ⟨z,hz⟩,
    fun M => (check _ _ M).2.1, fun M => (check _ _ M).2.2⟩

/-- A record indexing the replacement catalogue has passed every internal test. -/
abbrev Checked (N K : ℕ) (ε : ℝ) :=
  {R : PatchRecord K (Label N K) //
    R.Valid vertexName patchName (tests N K ε).vertex (tests N K ε).edge}

namespace System

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (M : MapRep N)

private theorem cap : Fintype.card (Fin M.vertexCount.val) ≤ N := by
  simpa using Nat.le_of_lt_succ M.vertexCount.isLt

/-- Canonical full labelling of a member of the old map family. -/
def label : Fin M.vertexCount.val → Label N K := (C.unique M.map (cap M) M.spherical).choose

theorem pass : (tests N K ε).Pass M.map (C.label M) :=
  (C.unique M.map (cap M) M.spherical).choose_spec.1

theorem eq_label {z} (hz : (tests N K ε).Pass M.map z) : z = C.label M :=
  (C.unique M.map (cap M) M.spherical).choose_spec.2 z hz

def name : Fin M.vertexCount.val ↪ ℕ :=
  ⟨fun v => vertexName (C.label M v), (C.partition_checks M.map _ (C.pass M)).1⟩

/-- Only patch identifiers actually reported by the old vertices occur. -/
abbrev Occ := ↥(Finset.univ.image (fun v => patchName (C.label M v)))

def part (v : Fin M.vertexCount.val) : C.Occ M :=
  ⟨patchName (C.label M v), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def block (j : C.Occ M) : Finset (Fin M.vertexCount.val) :=
  Finset.univ.filter (fun v => patchName (C.label M v) = j.val)

theorem mem_block (j : C.Occ M) (v) : v ∈ C.block M j ↔ C.part M v = j := by
  simp [block, part, Subtype.ext_iff]

theorem part_surjective : Function.Surjective (C.part M) := by
  intro j
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp j.property
  exact ⟨v,Subtype.ext hv⟩

theorem nonempty (j : C.Occ M) : (C.block M j).Nonempty := by
  obtain ⟨v,hv⟩ := C.part_surjective M j
  exact ⟨v,(C.mem_block M j v).mpr hv⟩

theorem block_part (v) : C.block M (C.part M v) =
    RootedMap.patchFiber (fun x => patchName (C.label M x)) v := rfl

theorem connected (j : C.Occ M) :
    PlanarPatch.Connected M.map.graph.tail M.map.graph.head (C.block M j) := by
  obtain ⟨v,rfl⟩ := C.part_surjective M j
  exact ((C.partition_checks M.map _ (C.pass M)).2.1 v).1

theorem bounded (j : C.Occ M) : (C.block M j).card ≤ K := by
  obtain ⟨v,rfl⟩ := C.part_surjective M j
  exact ((C.partition_checks M.map _ (C.pass M)).2.1 v).2

/-- Each crossing edge is counted once, regardless of the multiplicity of
edges between its two patches. -/
theorem cut_budget :
    (Fintype.card (M.map.graph.CrossEdge (C.part M)) : ℝ) ≤ ε * Fintype.card (Fin M.vertexCount.val) := by
  have h := (C.partition_checks M.map _ (C.pass M)).2.2
  simpa [CrossEdge, Fintype.card_subtype, part, Subtype.ext_iff] using h

/-- The old record with certified labels on its sorted original vertex slots. -/
def record (j : C.Occ M) : PatchRecord K (Label N K) :=
  PatchRecord.extract M.map (C.label M) (C.block M j) (C.name M) (C.nonempty M j) (C.bounded M j)

theorem record_valid (j : C.Occ M) :
    (C.record M j).Valid vertexName patchName (tests N K ε).vertex (tests N K ε).edge := by
  apply PatchRecord.extract_valid M.map (C.label M) _ (C.pass M) _ (C.connected M j)
    _ _ _ _ (fun _ => rfl)
  intro v hv w hw
  exact ((Finset.mem_filter.mp hv).2).trans (Finset.mem_filter.mp hw).2.symm

def checked (j : C.Occ M) : Checked N K ε := ⟨C.record M j,C.record_valid M j⟩

/-- The patch name stored at any slot is the occurrence identifier. -/
theorem record_patch (j : C.Occ M) (i : (C.record M j).shape.Vertex) :
    patchName ((C.record M j).label i) = j.val :=
  (Finset.mem_filter.mp (PatchRecord.slotOrder (C.block M j) (C.name M) i).property).2

/-- A passing labelling on any presentation of this map is its canonical
labelling read through the isomorphism. -/
theorem label_iso_of_pass {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {H : RootedMap V E} (f : H.Iso M.map) (z : V → Label N K) (hz : (tests N K ε).Pass H z)
    (v : V) : z v = C.label M (f.vertex v) := by
  let z' := z ∘ f.vertex.symm
  have pull (v) : z v = z' (f.vertex v) := by simp [z']
  have pass' := ((tests N K ε).pass_iso f z z' pull).mp hz
  exact (pull v).trans (congrFun (C.eq_label M pass') (f.vertex v))

variable {M} {H : MapRep N}

theorem label_iso (f : M.map.Iso H.map) (v) : C.label M v = C.label H (f.vertex v) :=
  C.label_iso_of_pass H f _ (C.pass M) v

/-- A relabelling preserves the actual natural-number patch identifiers. -/
def occEquiv (f : M.map.Iso H.map) : C.Occ M ≃ C.Occ H where
  toFun j := ⟨j.val, by
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp j.property
    exact Finset.mem_image.mpr ⟨f.vertex v, Finset.mem_univ _, (congrArg patchName (C.label_iso f v).symm).trans hv⟩⟩
  invFun j := ⟨j.val, by
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp j.property
    exact Finset.mem_image.mpr ⟨f.vertex.symm w, Finset.mem_univ _, (congrArg patchName (C.label_iso f.symm w).symm).trans hw⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem part_iso (f : M.map.Iso H.map) (v) :
    C.occEquiv f (C.part M v) = C.part H (f.vertex v) :=
  Subtype.ext (congrArg patchName (C.label_iso f v))

theorem block_iso (f : M.map.Iso H.map) (j : C.Occ M) (v) :
    v ∈ C.block M j ↔ f.vertex v ∈ C.block H (C.occEquiv f j) := by
  rw [C.mem_block, C.mem_block, ← C.part_iso f v]
  exact (C.occEquiv f).injective.eq_iff.symm

theorem record_iso (f : M.map.Iso H.map) (j : C.Occ M) :
    C.record M j = C.record H (C.occEquiv f j) :=
  PatchRecord.extract_iso f (C.block_iso f j) (C.name M) (C.name H)
    (fun v => congrArg vertexName (C.label_iso f v)) _ _ (C.label_iso f) _ _ _ _

theorem checked_iso (f : M.map.Iso H.map) (j : C.Occ M) :
    C.checked M j = C.checked H (C.occEquiv f j) := Subtype.ext (C.record_iso f j)

end System
end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementChoiceFamily.lean
section

/-! # Term choices on isomorphism classes of certified maps -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices.System

universe u

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (Term : Checked N K ε → Type u)
  {A B : MapRep N}

private def moveChoices (f : A.map.Iso B.map)
    (a : ∀ j, Term (C.checked A j)) (j : C.Occ B) : Term (C.checked B j) :=
  cast (congrArg Term (C.checked_iso f ((C.occEquiv f).symm j)))
    (a ((C.occEquiv f).symm j))

/-- Each occurrence chooses one term from the catalogue for its checked record. -/
def family : DecoratedMaps.Family N where
  Label M := ∀ j, Term (C.checked M j)
  move f :=
    { toFun := C.moveChoices Term f
      invFun := C.moveChoices Term f.symm
      left_inv a := by funext j; simp only [moveChoices, cast_cast]; rfl
      right_inv a := by funext j; simp only [moveChoices, cast_cast]; rfl }
  move_refl A a := by funext j; rfl
  move_trans f g a := by
    funext j
    change C.moveChoices Term (f.trans g) a j = C.moveChoices Term g (C.moveChoices Term f a) j
    simp only [moveChoices, cast_cast]
    rfl

instance (M : MapRep N) [∀ R, Fintype (Term R)] : Fintype ((C.family Term).Label M) :=
  inferInstanceAs (Fintype (∀ j, Term (C.checked M j)))

/-- The transported choice is the same term at the corresponding occurrence. -/
theorem family_move_apply (f : A.map.Iso B.map) (a : (C.family Term).Label A) (j : C.Occ A) :
    HEq ((C.family Term).move f a (C.occEquiv f j)) (a j) :=
  cast_heq _ _

/-- The checked record and its chosen term are preserved as a dependent pair. -/
theorem family_move_sigma (f : A.map.Iso B.map) (a : (C.family Term).Label A) (j : C.Occ A) :
    (⟨C.checked B (C.occEquiv f j), (C.family Term).move f a (C.occEquiv f j)⟩ : Σ R, Term R) =
      ⟨C.checked A j, a j⟩ :=
  Sigma.ext (C.checked_iso f j).symm (C.family_move_apply Term f a j)

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CheckedRoleHeader.lean
section

/-! # Encoding roles from the checked record catalogue -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices

open UniformDecorations ReplacementTemplate
open scoped Classical

/-- A fixed exponent bounds all old record shapes and the full certificates
on their vertices. It depends only on the maximum patch size. -/
def recordExponent (K : ℕ) := Nat.clog 2 (Fintype.card (PatchShape K)) +
    80 * 5^(2*K+2) * K

theorem card_checked_le {n : ℕ} (hn : 0 < n) (K : ℕ) (ε : ℝ) :
    Fintype.card (Checked n K ε) ≤ (2*n)^recordExponent K :=
  (Fintype.card_subtype_le _).trans (PatchRecord.full_card_le hn K)

/-- The same header alphabet accommodates every checked record, list entry,
and numbered tree vertex in a round, with one copy of the width `w`. -/
theorem checked_role_card {n K w c b : ℕ} {ε : ℝ} (hn : 0 < n) (L : Checked n K ε → ℕ)
    (hL : ∀ r, L r ≤ 2^(w+c)) (T : ((r : Checked n K ε) × Fin (L r)) → ReplacementTemplate.{0,0,0})
    [∀ j, Fintype (T j).Role] (hroles : ∀ j, Fintype.card (T j).Role ≤ b) :
    Fintype.card (RoleLabel T) ≤ 2^(w + (recordExponent K+c+b)*Nat.clog 2 (2*n)) :=
  card_replacement_roles hn (card_checked_le hn K ε) L hL _ hroles

end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementOldMap.lean
section

/-! # Expanding local patch records to a certified old map

The saved slots on the records give a consecutive numbering on the expanded
graph. A passing exterior edge reads the named stubs at both endpoints.
Together with the internal checks in each record these are exactly the old
map verifier on the glued graph, including both ends of internal loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
  (C : StubPairing (fun j => (R j).shape.Stub))

abbrev pieces (j : J) := (R j).toPiece
abbrev vertices := StubPairing.Vertex (pieces R)
abbrev graph := C.assemble (pieces R)

private def reassoc :
    (Σ j, (R j).shape.Dart) ≃ Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val where
  toFun q := ⟨⟨q.1,q.2.1⟩, q.2.2⟩
  invFun q := ⟨q.1.1, q.1.2, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- At an assembled dart, read its old occurrence, old vertex and numbered
port. Every original numbered port occurs once. -/
def namedDarts : C.Edge (pieces R) × Bool ≃
    Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val :=
  ((C.dartEquiv (pieces R)).trans (Equiv.sigmaCongrRight (fun j => (R j).shape.endEquiv))).trans (reassoc R)

theorem namedDarts_owner (q : C.Edge (pieces R) × Bool) :
    (namedDarts R C q).1 = (graph R C).vertex q.1 q.2 := by
  rcases q with ⟨(e | ⟨j,d⟩),(_|_)⟩ <;> rfl

variable (orient : ∀ (e : C.Wire) (b : Bool), (C.ends (e,b)).2.val.side = b)

include orient in
theorem namedDarts_side (q : C.Edge (pieces R) × Bool) :
    ((R (namedDarts R C q).1.1).shape.typeAt (namedDarts R C q).1.2).direction
      (namedDarts R C q).2 = q.2 := by
  rcases q with ⟨e | ⟨j,d⟩,b⟩
  · exact orient e b
  · exact (R j).shape.read_internal_side d b

private def fiberSlot {V : Type} {F : V → Type} (v : V) :
    {q : Σ v, F v // q.1 = v} ≃ F v where
  toFun := fun ⟨⟨_,i⟩,h⟩ => h ▸ i
  invFun i := ⟨⟨v,i⟩, rfl⟩
  left_inv := by rintro ⟨⟨_,i⟩,rfl⟩; rfl
  right_inv _ := rfl

private theorem fiberSlot_val {V : Type} {F : V → ℕ} (v : V)
    (q : {q : Σ v, Fin (F v) // q.1 = v}) : (fiberSlot v q).val = q.val.2.val := by
  rcases q with ⟨⟨_,i⟩,rfl⟩
  rfl

/-- The actual ports at an old vertex are exactly the slots listed for it in
its record. -/
def slotEquiv (v : vertices R) :
    (graph R C).Port v ≃ Fin ((R v.1).shape.typeAt v.2).degree.val :=
  ((namedDarts R C).subtypeEquiv (fun q => by rw [namedDarts_owner])).trans (fiberSlot v)

theorem slotEquiv_val {v : vertices R} (d : (graph R C).Port v) :
    (slotEquiv R C v d).val = (namedDarts R C d.val).2.val := by
  let a := namedDarts R C d.val
  have h : a.1 = v := (namedDarts_owner R C d.val).trans d.property
  change (fiberSlot v ⟨a,h⟩).val = a.2.val
  exact fiberSlot_val v _

private theorem card_ports [Fintype J] (v : vertices R) :
    Fintype.card ((graph R C).Port v) = ((R v.1).shape.typeAt v.2).degree.val := by
  rw [Fintype.card_congr (slotEquiv R C v), Fintype.card_fin]

variable [Fintype J] (r : vertices R) (hc : (graph R C).ConnectedFrom r)

/-- The reconstructed rooted numbered graph carries exactly the port orders
advertised in its records. -/
def asMap : RootedMap (vertices R) (C.Edge (pieces R)) where
  graph := graph R C
  root := r
  connected := hc
  num v := (slotEquiv R C v).trans (finCongr (card_ports R C v).symm)
  degree v := (card_ports R C v).le.trans (Nat.le_of_lt_succ ((R v.1).shape.typeAt v.2).degree.isLt)

theorem asMap_portNumber (e : C.Edge (pieces R)) (b : Bool) :
    (asMap R C r hc).portNumber e b = (namedDarts R C (e,b)).2.val :=
  slotEquiv_val R C _

variable (hr : ∀ v : vertices R, ((R v.1).shape.typeAt v.2).root = decide (v = r))

include orient hr in
/-- Directions, root flag, and degree all coincide with the listed old type. -/
theorem asMap_typeAt (v : vertices R) : (asMap R C r hc).typeAt v = (R v.1).shape.typeAt v.2 := by
  have map_ext {t s : MapType} (hd : t.degree.val = s.degree.val) (hf : t.root = s.root)
      (ha : ∀ a b, a.val = b.val → t.direction a = s.direction b) : t = s := by
    obtain ⟨d,f,i⟩ := t
    obtain ⟨d',f',i'⟩ := s
    obtain rfl : d = d' := Fin.ext hd
    obtain rfl : f = f' := hf
    exact congrArg (MapType.mk d f) (funext fun a => ha a a rfl)
  apply map_ext (card_ports R C v) (hr v).symm
  intro a b hab
  let p := ((asMap R C r hc).num v).symm a
  have hp : (slotEquiv R C v p).val = b.val := by
    exact (congrArg Fin.val (((asMap R C r hc).num v).apply_symm_apply a)).trans hab
  have hd := namedDarts_side R C orient p.val
  have ho : (namedDarts R C p.val).1 = v := (namedDarts_owner R C p.val).trans p.property
  have hn : (namedDarts R C p.val).2.val = b.val := (slotEquiv_val R C p).symm.trans hp
  change p.val.2 = _
  generalize namedDarts R C p.val = x at ho hn hd
  obtain ⟨y,i⟩ := x
  dsimp only at ho hn hd
  subst y
  rw [Fin.ext hn] at hd
  exact hd.symm

/-- Old certificate fields on expanded vertices are read unchanged. -/
def labels (v : vertices R) := (R v.1).label v.2

/-- Test the numbered old ports and their full certificates at a pair of stubs. -/
def stubTest (T : MapLabelTests A) (d t : Σ j, (R j).shape.Stub) : Prop :=
  let p := d.2.val
  let q := t.2.val
  T.edge (p.2.castLE (Nat.le_of_lt_succ ((R d.1).shape.typeAt p.1).degree.isLt))
    (q.2.castLE (Nat.le_of_lt_succ ((R t.1).shape.typeAt q.1).degree.isLt))
    ((R d.1).label p.1) ((R t.1).label q.1)

include orient hr in
/-- Each old vertex test and each old edge test passes on the single expanded
map, verifying the hypotheses of the old map-label theorem. -/
theorem asMap_pass {I : Type*} (T : MapLabelTests A) (name : A → ℕ) (id : A → I)
    (valid : ∀ j, (R j).Valid name id T.vertex T.edge)
    (external : ∀ e, stubTest R T (C.ends (e,false)) (C.ends (e,true))) :
    T.Pass (asMap R C r hc) (labels R) := by
  constructor
  · intro v
    rw [asMap_typeAt R C orient r hc hr]
    exact (valid v.1).vertexTests v.2
  · have hs (e : C.Edge (pieces R)) (b : Bool) :
        (asMap R C r hc).slots _ ⟨(e,b),rfl⟩ =
        (namedDarts R C (e,b)).2.castLE (Nat.le_of_lt_succ
          ((R (namedDarts R C (e,b)).1.1).shape.typeAt (namedDarts R C (e,b)).1.2).degree.isLt) :=
      Fin.ext (asMap_portNumber R C r hc e b)
    rintro (e | ⟨j,e⟩)
    · rw [hs, hs]
      exact external e
    · rw [hs, hs]
      exact (valid j).edgeTests e

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementRecordRecovery.lean
section

/-! # Re-extraction recovers the literal patch record

After expanding any collection of patch records, sorting by the certified
names in each occurrence returns exactly the saved list. Every numbered
internal pair and every distinguished stub is recovered.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchRecord

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
  (C : StubPairing (fun j => (R j).shape.Stub))

/-- The actual ambient dart of a recorded slot in an expanded occurrence. -/
def ambient (j : J) (p : (R j).shape.Dart) : C.Edge (pieces R) × Bool :=
  (namedDarts R C).symm ⟨⟨j,p.1⟩,p.2⟩

theorem ambient_owner (j : J) (p : (R j).shape.Dart) :
    (graph R C).vertex (ambient R C j p).1 (ambient R C j p).2 = ⟨j,p.1⟩ :=
  (namedDarts_owner R C _).symm.trans (congrArg Sigma.fst ((namedDarts R C).apply_symm_apply _))

theorem ambient_internal (j : J) (e : (R j).shape.Wire) (b : Bool) :
    ambient R C j ((R j).shape.read (.inl (e,b))) = (Sum.inr ⟨j,e⟩,b) := by
  apply (namedDarts R C).symm_apply_eq.mpr
  cases b <;> rfl

theorem ambient_stub (j : J) (s : (R j).shape.Stub) :
    ambient R C j s.val = (Sum.inl (C.ends.symm ⟨j,s⟩).1,(C.ends.symm ⟨j,s⟩).2) := by
  apply (namedDarts R C).symm_apply_eq.mpr
  let f (q : Σ i, (R i).shape.Stub) :
      Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val :=
    ⟨⟨q.1,q.2.val.1⟩,q.2.val.2⟩
  exact congrArg f (C.ends.apply_symm_apply ⟨j,s⟩).symm

theorem ambient_pair (j : J) (p : (R j).shape.Dart) (h : (R j).shape.opposite p ≠ p) :
    ambient R C j ((R j).shape.opposite p) = cross (ambient R C j p) := by
  obtain ⟨(⟨e,(_|_)⟩|s),rfl⟩ := (R j).shape.read_bijective.surjective p
  · exact (ambient_internal R C j e true).trans (congrArg cross (ambient_internal R C j e false)).symm
  · change ambient R C j ((R j).shape.opposite ((R j).shape.opposite e.val)) = _
    rw [(R j).shape.involutive]
    exact (ambient_internal R C j e false).trans (congrArg cross (ambient_internal R C j e true)).symm
  · exact False.elim (h s.property)

theorem ambient_stub_exits (j : J) (p : (R j).shape.Dart) (h : (R j).shape.opposite p = p) :
    ((graph R C).vertex (ambient R C j p).1 (!(ambient R C j p).2)).1 ≠ j := by
  let s : (R j).shape.Stub := ⟨p,h⟩
  have he := congrArg Sigma.fst (C.ends.apply_symm_apply ⟨j,s⟩)
  have hx (e : C.Wire) (b : Bool) : (C.ends (e,!b)).1 ≠ (C.ends (e,b)).1 := by
    cases b with
    | false => exact (C.cross e).symm
    | true => exact C.cross e
  have ha := ambient_stub R C j s
  change ambient R C j p = _ at ha
  rw [ha]
  let q := C.ends.symm ⟨j,s⟩
  change ((C.assemble (pieces R)).vertex (.inl q.1) (!q.2)).1 ≠ j
  rw [StubPairing.vertex_exterior]
  exact fun h' => hx q.1 q.2 (h'.trans he.symm)

variable [Fintype J]

/-- The vertices in one expanded occurrence, as an actual finite subset. -/
def occurrence (j : J) : Finset (vertices R) := Finset.univ.filter (fun v => v.1 = j)

@[simp] theorem mem_occurrence (j : J) (v : vertices R) : v ∈ occurrence R j ↔ v.1 = j := by
  simp [occurrence]

def occurrenceEquiv (j : J) : (R j).shape.Vertex ≃ ↥(occurrence R j) where
  toFun i := ⟨⟨j,i⟩,(mem_occurrence R j _).mpr rfl⟩
  invFun v := (mem_occurrence R j _).mp v.property ▸ v.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i,v⟩,h⟩
    obtain rfl : i = j := (mem_occurrence R j _).mp h
    rfl

theorem occurrence_card (j : J) : (occurrence R j).card = (R j).shape.size.val := by
  simpa only [Fintype.card_coe, PatchShape.Vertex, Fintype.card_fin] using
    (Fintype.card_congr (occurrenceEquiv R j)).symm

theorem occurrence_nonempty (j : J) : (occurrence R j).Nonempty := Finset.card_pos.mp
  ((R j).shape.positive.trans_eq (occurrence_card R j).symm)

theorem occurrence_small (j : J) : (occurrence R j).card ≤ K :=
  (occurrence_card R j).trans_le (Nat.le_of_lt_succ (R j).shape.size.isLt)

variable (orient : ∀ (e : C.Wire) (b : Bool), (C.ends (e,b)).2.val.side = b)
  (r : vertices R) (hc : (graph R C).ConnectedFrom r)
  (hr : ∀ v : vertices R, ((R v.1).shape.typeAt v.2).root = decide (v = r))

include orient hr in
/-- The reverse construction followed by canonical extraction recovers each
record, including its full certificate fields, internal edge pairs, and stubs. -/
theorem extract_asMap (name : vertices R ↪ ℕ) (j : J)
    (sorted : StrictMono (fun i : (R j).shape.Vertex => name ⟨j,i⟩)) :
    extract (asMap R C r hc) (labels R) (occurrence R j) name
      (occurrence_nonempty R j) (occurrence_small R j) = R j := by
  apply extract_presented _ _ _ _ _ _ _ (occurrenceEquiv R j) sorted
    (fun i => asMap_typeAt R C orient r hc hr ⟨j,i⟩) (fun _ => rfl)
    (ambient R C j) (ambient_owner R C j)
  · intro p
    refine (asMap_portNumber R C r hc _ _).trans ?_
    exact congrArg (fun q => q.2.val) ((namedDarts R C).apply_symm_apply ⟨⟨j,p.1⟩,p.2⟩)
  · intro p h
    exact fun hin => ambient_stub_exits R C j p h ((mem_occurrence R j _).mp hin)
  · exact ambient_pair R C j

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementRecoverChoices.lean
section

/-! # Recovering the choices of a certified representative

After the saved records have been expanded, the old verifier gives each
vertex its canonical label. Each copy of a record then indexes exactly one
canonical patch, and the sorted checked record at that patch recovers every
saved field. The chosen replacement term can thus be read on the ordinary
finite representative of the expanded map.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices

open MapLabels

namespace Checked

variable {N K : ℕ} {ε : ℝ} (R : Checked N K ε)

/-- The common identifier in the record, read at its first vertex. -/
def patchId : ℕ := patchName (R.val.label ⟨0, R.val.shape.positive⟩)

theorem patchName_eq (i : R.val.shape.Vertex) : patchName (R.val.label i) = R.patchId :=
  R.property.commonPatch _ _

end Checked

namespace System

universe u
variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {J : Type}
  (R : J → Checked N K ε)

private abbrev records (j : J) := (R j).val

/-- Precise occurrence, label and record equalities for the recovered
representative, expressed on the original vertices before relabelling. -/
structure Recovered (H : MapRep N) (fV : PatchRecord.vertices (records R) → Fin H.vertexCount.val) where
  occ : J ≃ C.Occ H
  part : ∀ v, C.part H (fV v) = occ v.1
  checked : ∀ j, C.checked H (occ j) = R j
  label : ∀ v, PatchRecord.labels (records R) v = C.label H (fV v)

namespace Recovered

variable {C R} {H : MapRep N} {fV} (d : C.Recovered R H fV)

include d in
theorem name (v) : vertexName (PatchRecord.labels (records R) v) = C.name H (fV v) :=
  congrArg vertexName (d.label v)

/-- Install the actual saved term at every occurrence of the recovered map. -/
def choices (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j)) : (C.family Term).Label H :=
  fun k => cast (congrArg Term (by rw [← d.checked, d.occ.apply_symm_apply])) (t (d.occ.symm k))

theorem choices_sigma (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j)) (j : J) :
    (⟨C.checked H (d.occ j), d.choices Term t (d.occ j)⟩ : Σ Q, Term Q) = ⟨R j,t j⟩ := by
  apply Sigma.ext (d.checked j)
  exact (cast_heq _ _).trans (by rw [d.occ.symm_apply_apply])

end Recovered

variable [Fintype J] (P : StubPairing (fun j => (R j).val.shape.Stub))
  (r : PatchRecord.vertices (records R)) (hc : (PatchRecord.graph (records R) P).ConnectedFrom r)

private abbrev oldMap := PatchRecord.asMap (records R) P r hc

variable (orient : ∀ e b, (P.ends (e,b)).2.val.side = b)
  (types : ∀ v, (oldMap R P r hc).typeAt v = (R v.1).val.shape.typeAt v.2)
  (pass : (tests N K ε).Pass (oldMap R P r hc) (PatchRecord.labels (records R)))
  (boundary : ∀ e, (R (P.ends (e,false)).1).patchId ≠ (R (P.ends (e,true)).1).patchId)

set_option maxHeartbeats 1600000 in
include orient types pass boundary in
/-- Re-reading the certified map on any isomorphic representative identifies
all of the decoded occurrences and their checked old records. -/
def recover (H : MapRep N) (f : (oldMap R P r hc).Iso H.map) : C.Recovered R H f.vertex := by
  let z := PatchRecord.labels (records R)
  let M := oldMap R P r hc
  have hz (v) : z v = C.label H (f.vertex v) := C.label_iso_of_pass H f z pass v
  have saved (v : PatchRecord.vertices (records R)) : patchName (z v) = (R v.1).patchId :=
    (R v.1).patchName_eq v.2
  have witness (j : J) : Nonempty (PatchRecord.pieces (records R) j).Vertex :=
    ⟨⟨0, (R j).val.shape.positive⟩⟩
  have checks := C.partition_checks M z pass
  have inj : Function.Injective (fun j => (R j).patchId) :=
    P.patchId_injective (PatchRecord.pieces (records R)) _ boundary _ saved (fun v => by
      have fiber : StubPairing.idFiber (PatchRecord.pieces (records R)) (fun x => patchName (z x)) v =
          RootedMap.patchFiber (fun x => patchName (z x)) v := by
        ext x
        simp [StubPairing.idFiber, RootedMap.patchFiber]
      rw [fiber]
      exact (checks.2.1 v).1) witness
  let chooseOcc (j : J) := C.part H (f.vertex ⟨j,(witness j).some⟩)
  have id_eq (v : PatchRecord.vertices (records R)) :
      (C.part H (f.vertex v)).val = (R v.1).patchId := (congrArg patchName (hz v).symm).trans (saved v)
  have choose_id (j : J) : (chooseOcc j).val = (R j).patchId := id_eq ⟨j,_⟩
  have part (v : PatchRecord.vertices (records R)) : C.part H (f.vertex v) = chooseOcc v.1 :=
    Subtype.ext ((id_eq v).trans (choose_id v.1).symm)
  let occ := Equiv.ofBijective chooseOcc <| by
    constructor
    · intro j k h
      exact inj (((choose_id j).symm.trans (congrArg Subtype.val h)).trans (choose_id k))
    · intro k
      obtain ⟨w,rfl⟩ := C.part_surjective H k
      obtain ⟨v,rfl⟩ := f.vertex.surjective w
      exact ⟨v.1, (part v).symm⟩
  refine ⟨occ,part,?_,hz⟩
  intro j
  apply Subtype.ext
  let nm : PatchRecord.vertices (records R) ↪ ℕ := ⟨fun v => vertexName (z v),checks.1⟩
  have flags (v : PatchRecord.vertices (records R)) :
      ((R v.1).val.shape.typeAt v.2).root = decide (v = r) := congrArg MapType.root (types v).symm
  have orig := PatchRecord.extract_asMap (records R) P orient r hc flags nm j (R j).property.sorted
  have block (v) : v ∈ PatchRecord.occurrence (records R) j ↔ f.vertex v ∈ C.block H (occ j) := by
    rw [PatchRecord.mem_occurrence, C.mem_block, part v]
    exact occ.injective.eq_iff.symm
  have he := PatchRecord.extract_iso f block nm (C.name H) (fun v => congrArg vertexName (hz v))
    z _ hz (PatchRecord.occurrence_nonempty _ j) (PatchRecord.occurrence_small _ j) (C.nonempty H _) (C.bounded H _)
  exact he.symm.trans orig

include orient types pass boundary in
/-- The old verifier supplies the cap and sphericity needed to put the actual
expanded map into the finite class sum. -/
def recoverToRep :
    let M := oldMap R P r hc
    let hm := C.member M _ pass
    C.Recovered R (M.toRep hm.1 hm.2) (M.toRepIso hm.1 hm.2).vertex :=
  C.recover R P r hc orient types pass boundary _ _

end System
end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementRecoveredIso.lean
section

/-! # Comparing the recovered old decorated maps

The patch identifier is a field of the checked record. Thus matching the saved
record also matches its unique occurrence on the recovered representative.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

universe u

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) {M H : MapRep N}

theorem checked_patchId (j : C.Occ M) : (C.checked M j).patchId = j.val :=
  C.record_patch M j _

theorem checked_injective : Function.Injective (C.checked M) := by
  intro j k h
  apply Subtype.ext
  exact ((C.checked_patchId j).symm.trans (congrArg Checked.patchId h)).trans (C.checked_patchId k)

/-- Equality of the transported record-term pairs at every occurrence suffices
for equality of the entire transported choice assignment. -/
theorem choice_iso_of_sigma (Term : Checked N K ε → Type u) (f : M.map.Iso H.map)
    (a : (C.family Term).Label M) (b : (C.family Term).Label H)
    (same : ∀ j, (⟨C.checked H (C.occEquiv f j), b (C.occEquiv f j)⟩ : Σ Q, Term Q) =
      ⟨C.checked M j, a j⟩) :
    (C.family Term).IsIso ⟨M,a⟩ ⟨H,b⟩ := by
  refine ⟨f,funext fun k => ?_⟩
  obtain ⟨j,rfl⟩ := (C.occEquiv f).surjective k
  exact (Sigma.mk.inj_iff.mp ((C.family_move_sigma Term f a j).trans (same j).symm)).2.eq

namespace Recovered

variable {C} {J : Type} {R : J → Checked N K ε} {fV}
  (d : C.Recovered R M fV) (Term : Checked N K ε → Type u) (t : ∀ j, Term (R j))

/-- The decoded choices agree with a given old summand as soon as the bare
maps are isomorphic and every saved term matches its advertised occurrence. -/
theorem isIso_of_terms (f : M.map.Iso H.map) (a : (C.family Term).Label H)
    (occ : J → C.Occ H)
    (terms : ∀ j, (⟨C.checked H (occ j), a (occ j)⟩ : Σ Q, Term Q) = ⟨R j,t j⟩) :
    (C.family Term).IsIso ⟨M,d.choices Term t⟩ ⟨H,a⟩ := by
  apply C.choice_iso_of_sigma Term f
  intro k
  obtain ⟨j,rfl⟩ := d.occ.surjective k
  have he : C.occEquiv f (d.occ j) = occ j := C.checked_injective
    (((C.checked_iso f _).symm.trans (d.checked j)).trans (congrArg Sigma.fst (terms j)).symm)
  rw [he]
  exact (terms j).trans (d.choices_sigma Term t j).symm

/-- Two recovered representatives of the same old data define isomorphic
old choices whenever their numbered bare maps are isomorphic. -/
theorem isIso {gV} (d' : C.Recovered R H gV) (f : M.map.Iso H.map) :
    (C.family Term).IsIso ⟨M,d.choices Term t⟩ ⟨H,d'.choices Term t⟩ :=
  d.isIso_of_terms Term t f _ d'.occ (d'.choices_sigma Term t)

end Recovered
end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementExtraction.lean
section

/-! # The original map recovered from its extracted records

The names of the two stubs of a cut wire are recovered from its two numbered
darts. Thus reassembly preserves both the original incidence and the original
port number, also for parallel edges and internal loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord
variable {V E A J : Type} [Fintype V] [Fintype E] [DecidableEq V] {K : ℕ}

/-- Nonempty bounded blocks indexed by an occurrence of each vertex. -/
structure Partition (V J : Type) [Fintype V] (K : ℕ) where
  part : V → J
  block : J → Finset V
  mem_block : ∀ j v, v ∈ block j ↔ part v = j
  nonempty : ∀ j, (block j).Nonempty
  bounded : ∀ j, (block j).card ≤ K

namespace Partition
variable (P : Partition V J K) (M : RootedMap V E) (z : V → A) (name : V ↪ ℕ)
include P

abbrev record (j : J) := extract M z (P.block j) name (P.nonempty j) (P.bounded j)
abbrev vertexAt (j : J) := slots (P.block j) name

omit [DecidableEq V] in
theorem owns (j : J) (i : Fin (P.block j).card) : P.part (P.vertexAt name j i) = j :=
  (P.mem_block j _).mp ((slotOrder (P.block j) name i).property)

omit [DecidableEq V] in
private theorem slot_range (j : J) (v : V) : (∃ i, P.vertexAt name j i = v) ↔ P.part v = j :=
  (mem_slots_iff (P.block j) name v).trans (P.mem_block j v)

/-- The occurrence and its sorted vertex number give every original vertex
exactly once. -/
def oldVertex : vertices (P.record M z name) ≃ V :=
  Equiv.ofBijective (fun q => P.vertexAt name q.1 q.2) <| by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ h
      change P.vertexAt name i u = P.vertexAt name j v at h
      obtain rfl : i = j := ((P.owns name i u).symm.trans (congrArg P.part h)).trans (P.owns name j v)
      exact congrArg (Sigma.mk i) ((P.vertexAt name i).injective h)
    · intro v
      obtain ⟨i,hi⟩ := (P.slot_range name (P.part v) v).mpr rfl
      exact ⟨⟨_,i⟩,hi⟩

abbrev oldDart (j : J) (p : (P.record M z name j).shape.Dart) : E × Bool :=
  actual M (P.vertexAt name j) p

theorem owner_dart (j : J) (p : (P.record M z name j).shape.Dart) :
    P.part (M.graph.vertex (P.oldDart M z name j p).1 (P.oldDart M z name j p).2) = j :=
  (congrArg P.part (actual_owner M _ p)).trans (P.owns name j p.1)

theorem isStub (j : J) (p : (P.record M z name j).shape.Dart) :
    (P.record M z name j).shape.opposite p = p ↔
    P.part (M.graph.vertex (P.oldDart M z name j p).1 (!(P.oldDart M z name j p).2)) ≠ j :=
  (extract_stub_iff M z (P.block j) name _ _ p).trans (not_congr (P.mem_block j _))

omit P [Fintype V] [Fintype E] [DecidableEq V] in
private theorem cross_of_side (G : PortGraph V E) (p : V → J) (j : J) (q : E × Bool)
    (h : p (G.vertex q.1 (!q.2)) ≠ j) (ho : p (G.vertex q.1 q.2) = j) :
    p (G.tail q.1) ≠ p (G.head q.1) := by
  obtain ⟨e,(_|_)⟩ := q
  · exact fun eq => h (eq.symm.trans ho)
  · exact fun eq => h (eq.trans ho)

/-- Reading the two endpoints of the named cut edges amounts exactly to
listing all fixed ports of all canonical records. -/
def cutDarts : (Σ j, (P.record M z name j).shape.Stub) ≃ M.graph.CrossEdge P.part × Bool :=
  Equiv.ofBijective (fun ⟨j,s⟩ =>
    let q := P.oldDart M z name j s.val
    have h := (P.isStub M z name j s.val).mp s.property
    have ho := P.owner_dart M z name j s.val
    (⟨q.1,by
      exact cross_of_side M.graph P.part j q h ho⟩, q.2)) <| by
    constructor
    · rintro ⟨j,s⟩ ⟨k,t⟩ h
      have hd : P.oldDart M z name j s.val = P.oldDart M z name k t.val :=
        Prod.ext (congrArg (fun d => d.1.val) h) (congrArg (fun d : M.graph.CrossEdge P.part × Bool => d.2) h)
      obtain rfl : j = k := ((P.owner_dart M z name j s.val).symm.trans
        (congrArg (fun q : E × Bool => P.part (M.graph.vertex q.1 q.2)) hd)).trans (P.owner_dart M z name k t.val)
      exact congrArg (Sigma.mk j) (Subtype.ext (actual_injective M _ hd))
    · rintro ⟨e,b⟩
      let j := P.part (M.graph.vertex e.val b)
      obtain ⟨p,hp⟩ := (actual_range M (P.vertexAt name j) (e.val,b)).mpr ((P.slot_range name _ _).mpr rfl)
      have hs : (P.record M z name j).shape.opposite p = p := by
        apply (P.isStub M z name j p).mpr
        change P.part (M.graph.vertex (actual M _ p).1 (!(actual M _ p).2)) ≠ j
        rw [hp]
        cases b
        · exact e.property.symm
        · exact e.property
      exact ⟨⟨j,p,hs⟩,Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (congrArg (fun d : E × Bool => d.2) hp)⟩

theorem cutDarts_read (j : J) (s : (P.record M z name j).shape.Stub) :
    ((P.cutDarts M z name ⟨j,s⟩).1.val,(P.cutDarts M z name ⟨j,s⟩).2) = P.oldDart M z name j s.val := rfl

theorem stubDart (q : M.graph.CrossEdge P.part × Bool) :
    P.oldDart M z name ((P.cutDarts M z name).symm q).1 ((P.cutDarts M z name).symm q).2.val =
      (q.1.val,q.2) :=
  (P.cutDarts_read M z name _ _).symm.trans
    (congrArg (fun d : M.graph.CrossEdge P.part × Bool => (d.1.val,d.2)) ((P.cutDarts M z name).apply_symm_apply q))

/-- Pair the actual old stubs along their original wires. -/
def pairing : StubPairing (fun j => (P.record M z name j).shape.Stub) where
  Wire := M.graph.CrossEdge P.part
  ends := (P.cutDarts M z name).symm
  cross e h := e.property <| by
    have ho (b : Bool) : P.part (M.graph.vertex e.val b) = ((P.cutDarts M z name).symm (e,b)).1 :=
      (congrArg (fun q : E × Bool => P.part (M.graph.vertex q.1 q.2)) (P.stubDart M z name (e,b))).symm.trans
        (P.owner_dart M z name _ _)
    exact ((ho false).trans h).trans (ho true).symm

theorem orient (e : (P.pairing M z name).Wire) (b : Bool) : ((P.pairing M z name).ends (e,b)).2.val.side = b :=
  congrArg Prod.snd (P.stubDart M z name (e,b))

/-- A record wire is exactly one internal old wire. -/
def wireEquiv (j : J) : (P.record M z name j).shape.Wire ≃ M.graph.PatchInternal P.part j :=
  Equiv.ofBijective (fun w =>
    let f := P.vertexAt name j
    let i := (Finset.card_pos.mpr (P.nonempty j))
    let h (b : Bool) := (congrArg P.part (wire_incidence M f z i (P.bounded j) w b)).trans (P.owns name j _)
    ⟨originalEdge M f z i (P.bounded j) w, h false, h true⟩) <| by
    constructor
    · intro u v h
      have hh := congrArg Subtype.val h
      change originalEdge M (P.vertexAt name j) z _ _ u = originalEdge M _ z _ _ v at hh
      apply Subtype.ext
      apply actual_injective M (P.vertexAt name j)
      exact (wire_darts M _ z _ _ u false).trans (by rw [hh]; exact (wire_darts M _ z _ _ v false).symm)
    · rintro ⟨e,ht,hh⟩
      obtain ⟨w,hw,_⟩ := existsUnique_wire M (P.vertexAt name j) z (Finset.card_pos.mpr (P.nonempty j))
        (P.bounded j) e ((P.slot_range name j _).mpr ht) ((P.slot_range name j _).mpr hh)
      exact ⟨w, Subtype.ext hw⟩

/-- After replacing each record's original internal edge names and each
cut wire by its actual old wire, all edges of the original map occur once. -/
def oldEdge : (P.pairing M z name).Edge (pieces (P.record M z name)) ≃ E :=
  ((Equiv.refl _).sumCongr (Equiv.sigmaCongrRight (P.wireEquiv M z name))).trans
    (M.graph.originalEdgeEquiv P.part)

/-- Reading a dart through its old vertex and slot returns its original
wire and side. -/
theorem read_wire (e : (P.pairing M z name).Edge (pieces (P.record M z name))) (b : Bool) :
    let d := namedDarts (P.record M z name) (P.pairing M z name) (e,b)
    P.oldDart M z name d.1.1 ⟨d.1.2,d.2⟩ = (P.oldEdge M z name e,b) := by
  rcases e with e | ⟨i,u⟩
  · exact P.stubDart M z name (e,b)
  · exact wire_darts M (P.vertexAt name i) z _ _ u b

theorem old_incidence (e : (P.pairing M z name).Edge (pieces (P.record M z name))) (b : Bool) :
    P.oldVertex M z name ((graph (P.record M z name) (P.pairing M z name)).vertex e b) =
      M.graph.vertex (P.oldEdge M z name e) b := by
  let d := namedDarts (P.record M z name) (P.pairing M z name) (e,b)
  rw [← namedDarts_owner (P.record M z name) (P.pairing M z name) (e,b)]
  exact (actual_owner M (P.vertexAt name d.1.1) ⟨d.1.2,d.2⟩).symm.trans
    (congrArg (fun q : E × Bool => M.graph.vertex q.1 q.2) (P.read_wire M z name e b))

variable [Fintype J]

def root := (P.oldVertex M z name).symm M.root

omit [Fintype J] in
theorem connected : (graph (P.record M z name) (P.pairing M z name)).ConnectedFrom (P.root M z name) := by
  let f := P.oldVertex M z name
  let g := P.oldEdge M z name
  intro v
  rw [← f.symm_apply_apply v]
  apply Relation.ReflTransGen.lift f.symm _ _ _ (M.connected _)
  rintro x y ⟨e,b,rfl,rfl⟩
  have hv (b : Bool) : f.symm (M.graph.vertex e b) =
      (graph (P.record M z name) (P.pairing M z name)).vertex (g.symm e) b := by
    apply f.injective
    rw [f.apply_symm_apply, P.old_incidence]
    exact congrArg (M.graph.vertex · b) (g.apply_symm_apply e).symm
  exact ⟨g.symm e,b,(hv b).symm,(hv (!b)).symm⟩

/-- Gluing all canonical old records recovers the original rooted, oriented,
port-numbered map. -/
def oldIso :
    (asMap (P.record M z name) (P.pairing M z name) (P.root M z name) (P.connected M z name)).Iso M where
  vertex := P.oldVertex M z name
  edge := P.oldEdge M z name
  incidence := P.old_incidence M z name
  root := (P.oldVertex M z name).apply_symm_apply _
  number e b := by
    let d := namedDarts (P.record M z name) (P.pairing M z name) (e,b)
    have hd := P.read_wire M z name e b
    have hs := actual_slot M (P.vertexAt name d.1.1) ⟨d.1.2,d.2⟩
    rw [asMap_portNumber]
    exact hs.symm.trans (congrArg (fun q : E × Bool => M.portNumber q.1 q.2) hd)

theorem oldIso_label (v) :
    labels (P.record M z name) v = z ((P.oldIso M z name).vertex v) := rfl

end Partition
end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementChoicePartition.lean
section

/-! # Pairing the canonical record occurrences of an old map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

open scoped BigOperators Classical
open UniformDecorations PatchRecord

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (M : MapRep N)

/-- The partition used by the old certificate, with the occurrences indexed
by their reported integer identifiers. -/
def partition : Partition (Fin M.vertexCount.val) (C.Occ M) K :=
  ⟨C.part M, C.block M, C.mem_block M, C.nonempty M, C.bounded M⟩

/-- Pair the checked records along the original cut edges of the old map. -/
abbrev pairing : StubPairing (fun j => (C.record M j).shape.Stub) :=
  (C.partition M).pairing M.map (C.label M) (C.name M)

variable {w : ℕ} {B : Type} [CommSemiring B]
    (Term : Checked N K ε → Type) (val : (R : Checked N K ε) → Term R → (R.val.shape.Stub → Bits w) → B)

/-- The selected open tensors, still contracted over the old-width exterior
variables. Different list indices contribute separately. -/
def choiceValue (choice : (C.family Term).Label M) : B :=
  ∑ x : (C.pairing M).Wire → Bits w, ∏ j,
    val (C.checked M j) (choice j) (fun s => x (((C.pairing M).ends.symm ⟨j,s⟩).1))

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementOldRoot.lean
section

/-! # Root and connectivity of the expanded old map

The unique mark on the smaller map identifies a single decoded tree occurrence.
In that copy, the saved old root flags identify one vertex. Connectivity of the
smaller map projects to the decoded occurrence graph and lifts through the
connected old records.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph

namespace StubPairing

/-- Change only the local names of the boundary stubs. This allows the decoder
and the old record to present the very same stubs by equivalent finite types. -/
def renameStubs {C : Type} {S D : C → Type} (p : StubPairing S) (stub : ∀ c, S c ≃ D c) :
    StubPairing D where
  Wire := p.Wire
  ends := p.ends.trans (Equiv.sigmaCongrRight stub)
  cross := p.cross

end StubPairing

namespace ReplacementTemplate

variable {V E J I : Type} {T : J → ReplacementTemplate.{0,0,0}} {H : PortGraph V E}
    {num : H.FourPortNumbering} {slot : Numbering T} {z : V → Σ j, (T j).Role}
    {patchId : J → I} {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
    (hv : ∀ v, VertexTest T num slot z v)
    (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

section Connectivity
variable [Fintype E] [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

/-- The accepted smaller map connects all decoded occurrences. -/
theorem decoded_occurrences_connected (r : V) (hconn : H.ConnectedFrom r) :
    (decodedPairing hv he).occurrenceGraph.ConnectedFrom (vertexEquiv hv he r).1 := by
  apply (decodedPairing hv he).occurrence_connected (treePiece (T := T) (z := z)) _
    (fun c => ⟨(T c.1).root⟩)
  intro y
  obtain ⟨v,rfl⟩ := (vertexEquiv hv he).surjective y
  apply Relation.ReflTransGen.lift (vertexEquiv hv he) _ _ _ (hconn v)
  rintro a b ⟨e,k,rfl,rfl⟩
  exact ⟨decodedEdge hv he e,k,(decoded_incidence hv he e k).symm,(decoded_incidence hv he e (!k)).symm⟩

end Connectivity

variable {A : Type} {K : ℕ} (record : J → PatchRecord K A)

/-- At every copy of a record containing an old root, precisely its designated
tree role carries the new root flag. A record without an old root marks no role. -/
def recordMark (chosen : ∀ j, (T j).Role) (a : Σ j, (T j).Role) : Prop :=
  (∃ i, ((record a.1).shape.typeAt i).root = true) ∧ a.2 = chosen a.1

abbrev oldRecords (c : Copies (T := T) z) := record c.1

/-- The boundary pairing for expansion, with the original stub names. -/
def recordPairing [Fintype E] (stub : ∀ j, (T j).Stub ≃ (record j).shape.Stub) :
    StubPairing (fun c : Copies (T := T) z => (oldRecords record c).shape.Stub) :=
  (decodedPairing hv he).renameStubs (fun c => stub c.1)

private theorem connectedFrom_of_underlying {W D : Type*} (G : PortGraph W D)
    (h : (PlanarPatch.underlying G.tail G.head).Connected) (w : W) : G.ConnectedFrom w := by
  intro u
  have walk := (SimpleGraph.reachable_iff_reflTransGen w u).mp (h.preconnected w u)
  induction walk with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨_, e, ⟨ht,hh⟩ | ⟨hh,ht⟩⟩ := hadj
    · exact ih.tail ⟨e,false,ht,hh⟩
    · exact ih.tail ⟨e,true,ht,hh⟩

variable (chosen : ∀ j, (T j).Role) (r : V)
  (checked : ∀ v, recordMark record chosen (z v) ↔ v = r)

include checked in
private theorem marked_iff_at_decoded (x : (c : Copies (T := T) z) × (T c.1).Role) :
    recordMark record chosen ⟨x.1.1,x.2⟩ ↔ x = vertexEquiv hv he r := by
  obtain ⟨v,rfl⟩ := (vertexEquiv hv he).surjective x
  rw [vertexEquiv_role, checked, (vertexEquiv hv he).injective.eq_iff]

variable {L : Type*} {readName : A → ℕ} {id : A → L}
    {vertex : MapType → A → Prop} {edge : Fin 4 → Fin 4 → A → A → Prop}
    (valid : ∀ c : Copies (T := T) z, (record c.1).Valid readName id vertex edge)

include checked valid in
/-- The old root is recovered from the type test of the smaller root and the
at-most-one-root test on each old record. Its occurrence is the occurrence
of the smaller root, a fact used when lifting paths. -/
theorem exists_old_root :
    ∃ old : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
      old.1 = (vertexEquiv hv he r).1 ∧
      ∀ v : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
        ((record v.1.1).shape.typeAt v.2).root = true ↔ v = old := by
  let a := vertexEquiv hv he r
  have mark := (marked_iff_at_decoded hv he record chosen r checked a).mpr rfl
  obtain ⟨i, hi⟩ := mark.1
  refine ⟨⟨a.1,i⟩,rfl,?_⟩
  rintro ⟨c,k⟩
  refine ⟨fun hk => ?_, fun h => ?_⟩
  · have marked : recordMark record chosen ⟨c.1,chosen c.1⟩ := ⟨⟨k,hk⟩,rfl⟩
    have equal := (marked_iff_at_decoded hv he record chosen r checked ⟨c,chosen c.1⟩).mp marked
    obtain rfl : c = a.1 := congrArg Sigma.fst equal
    exact congrArg (Sigma.mk a.1) ((valid a.1).uniqueRoot k i hk hi)
  · exact h.symm ▸ hi

private local instance (priority := high) : DecidableEq (Copies (T := T) z) := Classical.decEq _

variable (stub : ∀ j, (T j).Stub ≃ (record j).shape.Stub)

variable [Fintype E] [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

include checked valid in
/-- The decoded old graph has exactly one choice of root consistent with all
of the saved root flags, and all its vertices are connected to that root.
These are the two hypotheses consumed by `PatchRecord.asMap` and its type
and certificate checks. -/
theorem unique_old_root_connected (hconn : H.ConnectedFrom r) :
    ∃! old : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
      ((recordPairing hv he record stub).assemble (fun c => (record c.1).toPiece)).ConnectedFrom old ∧
      ∀ v : StubPairing.Vertex (fun c : Copies (T := T) z => (record c.1).toPiece),
        ((record v.1.1).shape.typeAt v.2).root = decide (v = old) := by
  obtain ⟨⟨c,i⟩,hc,flag⟩ := exists_old_root hv he record chosen r checked valid
  let C := recordPairing hv he record stub
  change c = (vertexEquiv hv he r).1 at hc
  have hocc : C.occurrenceGraph.ConnectedFrom c := by
    rw [hc]
    exact decoded_occurrences_connected hv he r hconn
  have pieces (c : Copies (T := T) z) : ∃ v, (record c.1).toPiece.graph.ConnectedFrom v :=
    ⟨⟨0,(record c.1).shape.positive⟩,connectedFrom_of_underlying _ (valid c).connected _⟩
  refine ⟨⟨c,i⟩, ⟨C.assemble_connected _ i hocc pieces, fun v => ?_⟩, ?_⟩
  · exact Bool.eq_iff_iff.mpr ((flag v).trans decide_eq_true_iff.symm)
  · intro old hold
    apply (flag old).mp
    simp [hold.2 old]

/-- Replace the tree template stub name by the corresponding old recorded name. -/
def recordedStub (s : Σ j, (T j).Stub) : Σ j, (record j).shape.Stub :=
  ⟨s.1,stub s.1 s.2⟩

include checked in
/-- Expanding an accepted smaller map yields a rooted old map passing the saved
map-label verifier. The hypotheses relating the catalogue stubs to the old
ones are local direction and old edge tests. -/
theorem exists_passing_old_map [Fintype (Copies (T := T) z)]
    (hconn : H.ConnectedFrom r) (tests : MapLabelTests A)
    (oldValid : ∀ c : Copies (T := T) z, (record c.1).Valid readName id tests.vertex tests.edge)
    (directed : ∀ j (s : (T j).Stub), (stub j s).val.side = (T j).direction s)
    (oldCheck : ∀ a b, oldEdge a b →
      PatchRecord.stubTest record tests (recordedStub record stub a) (recordedStub record stub b)) :
    let R := oldRecords (z := z) record
    let C := recordPairing hv he record stub
    ∃ (old : PatchRecord.vertices R) (conn : (PatchRecord.graph R C).ConnectedFrom old),
      tests.Pass (PatchRecord.asMap R C old conn) (PatchRecord.labels R) ∧
        ∀ v, (PatchRecord.asMap R C old conn).typeAt v = (R v.1).shape.typeAt v.2 := by
  let R := oldRecords (z := z) record
  let C := recordPairing hv he record stub
  obtain ⟨old, ⟨conn, hr⟩, _⟩ :=
    unique_old_root_connected hv he record chosen r checked oldValid stub hconn
  have orient (e : C.Wire) (b : Bool) : (C.ends (e,b)).2.val.side = b := by
    let s := endsEquiv hv he (e,b)
    exact (directed s.1.1 s.2).trans (stub_direction hv he e b)
  refine ⟨old,conn,PatchRecord.asMap_pass R C orient old conn hr tests readName id oldValid ?_,
    PatchRecord.asMap_typeAt R C orient old conn hr⟩
  intro e
  exact oldCheck _ _ (all_external_old_tests hv he e)

end ReplacementTemplate
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end
