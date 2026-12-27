-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CompleteMapLabelsPatchTransport
import OAI.LinearAlgebra.SpectralBooks.IndependentSetPadding
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarCertificateCounts
import Mathlib.Data.Finset.Preimage

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarCanonicalPartition.lean
section

/-! # Canonical small-boundary patch partitions of spherical port graphs -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

universe u v

/-- There is a uniform size bound for a nonempty connected candidate in every
nonempty induced subgraph of a spherical port graph of maximum degree four. -/
theorem uniform_spherical_candidates (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (V : Type u) (E : Type v) [DecidableEq V] [DecidableEq E] [Fintype E]
      (G : PortGraph V E) (ρ : G.Rotation), (underlying G.tail G.head).Connected →
      ρ.picture.GenusZero → (∀ v, Fintype.card (G.Port v) ≤ 4) →
      ∀ R : Finset V, R.Nonempty → ∃ P, Candidate G.tail G.head K ε R P := by
  have hδ : 0 < ε / (4 + ε) := by positivity
  obtain ⟨K, split⟩ := exists_smallPieces_of_balancedSeparators.{u} 11 _ (by norm_num) hδ
  refine ⟨K, ?_⟩
  intro V E _ _ _ G ρ hc hg hdeg R hR
  obtain ⟨D, hDR, blocks, hb, hsize, hcost⟩ := split V _ R (ρ.balancedSeparators hc hg R)
  have hcover : blocks.biUnion id = R \ D := by
    ext x
    exact Finset.mem_biUnion.trans ⟨fun ⟨P, hP, hx⟩ => hb.subset P hP hx, hb.cover x⟩
  obtain ⟨hsurv, hbudget⟩ := budget_of_deletion_fraction hR hDR hε.le hcost
  obtain ⟨P, _, hP⟩ := exists_candidate_of_deletions G.tail G.head R D blocks K ε hsurv
    hcover hb.disjoint (fun P hP => edgeClosed_of_adj _ _ _ _ (hb.closed P hP))
    (fun P hP => ⟨Finset.nonempty_coe_sort.mp (hb.connected P hP).nonempty, hb.connected P hP, hsize P hP⟩)
    (fun v _ => (card_incidentEdges_le_ports G v).trans (hdeg v)) hbudget
  exact ⟨P, hP⟩

/-- The canonical patch families on a spherical map partition its vertices,
cut at most `ε |V|` edge identifiers, and have uniquely accepted removal
records. The cutoff is fixed before the map or its vertex bound is given. -/
theorem uniform_spherical_patch_partition (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
      (G : PortGraph V E) (ρ : G.Rotation), (underlying G.tail G.head).Connected →
      ρ.picture.GenusZero → (∀ v, Fintype.card (G.Port v) ≤ 4) →
      ∀ (key : V ↪ ℕ) (N : ℕ), Fintype.card V ≤ N →
        let vertices : Finset V := Finset.univ
        let blocks := canonicalBlocks key G.tail G.head K ε vertices N
        blocks.biUnion id = vertices ∧ (↑blocks : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ P ∈ blocks, P.Nonempty ∧ Connected G.tail G.head P ∧ P.card ≤ K) ∧
        ((crossing G.tail G.head vertices blocks).card : ℝ) ≤ ε * Fintype.card V ∧
        ∃! record : V → ℕ × ℕ, RecordsValid key (candidatesOn G.tail G.head K ε) vertices N record := by
  obtain ⟨K, hk⟩ := uniform_spherical_candidates.{u,v} ε hε
  refine ⟨K, ?_⟩
  intro V E _ _ _ _ G ρ hc hg hdeg key N hN
  let C := candidatesOn G.tail G.head K ε
  have hex := hk V E G ρ hc hg hdeg
  have hsound : ∀ ⦃R P⦄, P ∈ C R → P.Nonempty ∧ P ⊆ R :=
    fun _ _ h => ⟨(mem_candidatesOn.mp h).1, (mem_candidatesOn.mp h).2.1⟩
  have hnon : ∀ ⦃R⦄, R.Nonempty → (C R).Nonempty := by
    intro R hR
    obtain ⟨P, hp⟩ := hex R hR
    exact ⟨P, mem_candidatesOn.mpr hp⟩
  have hn : (Finset.univ : Finset V).card ≤ N := by simpa using hN
  obtain ⟨cover, disj, sizes, bound⟩ :=
    (canonical_peeling key G.tail G.head K ε Finset.univ (fun R _ => hex R) hn).partition
  obtain ⟨record, hrecord⟩ := exists_recordsValid key C hsound hnon hn
  refine ⟨cover, disj, sizes, by simpa using bound, record, hrecord, ?_⟩
  intro other hother
  exact funext fun v => recordsValid_unique key C hsound hnon hother hrecord v (Finset.mem_univ _)

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CompleteMapLabelsCore.lean
section

/-! # Canonical records for rooted, numbered maps

The root-size and Euler checks use the very same tree as the preorder
certificate. Face minima are ordered by the certified names and the
actual port numbers. The patch records are indexed by those names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.RootedMap

open PlanarPatch PlanarCertSize
universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E)

/-- Embed the consecutive port numbers in the four-slot alphabet. -/
def slots : M.graph.FourPortNumbering :=
  fun v => (M.num v).toEmbedding.trans (Fin.castLEEmb (M.degree v))

/-- The tree uses the same order as the local tensor ports. -/
def slotNat (v : V) (p : M.graph.Port v) : ℕ := (M.num v p).val

theorem slotNat_injective (v : V) : Function.Injective (M.slotNat v) :=
  fun _ _ h => (M.num v).injective (Fin.ext h)

abbrev NameChecks (rec : TreeNameRecord V) :=
  TreeNameChecks M.graph M.root M.slotNat M.slotNat_injective rec

/-- All fields before replacing the face-minimum dart by its two integer coordinates. -/
@[ext] structure Certificate (V E : Type*) extends TreeNameRecord V where
  face : E × Bool → (E × Bool) × ℕ
  edges : V → ℕ
  faces : V → ℕ
  patch : V → ℕ × ℕ

variable [DecidableEq E]

/-- Tests on the unpacked records, with a single certified preorder shared by
the face, subtree, and patch checks. -/
structure CertificateChecks (N K : ℕ) (ε : ℝ) (c : Certificate V E) : Prop where
  tree : M.NameChecks c.toTreeNameRecord
  cap : c.size M.root ≤ N
  face : letI := M.graph.namedPortOrder ⟨c.name, tree.name_injective⟩ M.slots
         PlanarFace.Valid M.num.rotation.picture.face c.face
  edges : SubtreeTotals M.root
    (canonicalParent M.graph M.slotNat M.slotNat_injective tree.distances)
    (edgeWeight M.graph) c.edges
  faces : letI := M.graph.namedPortOrder ⟨c.name, tree.name_injective⟩ M.slots
          SubtreeTotals M.root
            (canonicalParent M.graph M.slotNat M.slotNat_injective tree.distances)
            (faceWeight M.graph c.face) c.faces
  euler : (c.size M.root : ℤ) - c.edges M.root + observedFaces M.graph M.root (c.faces M.root) = 2
  patches : RecordsValid ⟨c.name, tree.name_injective⟩
    (candidatesOn M.graph.tail M.graph.head K ε) Finset.univ N c.patch

theorem CertificateChecks.member {N K : ℕ} {ε : ℝ} {c : Certificate V E}
    (h : M.CertificateChecks N K ε c) : Fintype.card V ≤ N ∧ M.Spherical := by
  let := M.graph.namedPortOrder ⟨c.name, h.tree.name_injective⟩ M.slots
  exact ⟨h.tree.size_root ▸ h.cap,
    (rootEuler_iff_genusZero M.graph M.num.rotation
      (underlying_connected_of_connectedFrom _ _ M.connected) h.face h.tree.sizes h.edges h.faces).mp h.euler⟩

/-- The separator supplies a single patch bound for all sizes and maps. -/
def HasCandidates (K : ℕ) (ε : ℝ) : Prop :=
  ∀ R : Finset V, R.Nonempty → ∃ P, Candidate M.graph.tail M.graph.head K ε R P

omit [DecidableEq E] in
theorem CertificateChecks.unique {N K : ℕ} {ε : ℝ} (hcand : M.HasCandidates K ε)
    {c c' : Certificate V E} (h : M.CertificateChecks N K ε c) (h' : M.CertificateChecks N K ε c') :
    c = c' := by
  rcases c with ⟨a, f, e, b, p⟩
  rcases c' with ⟨a', f', e', b', p'⟩
  obtain rfl : a' = a := (existsUnique_treeNameRecord _ _ _ _ M.connected).unique h'.tree h.tree
  let := M.graph.namedPortOrder ⟨a'.name, h.tree.name_injective⟩ M.slots
  obtain rfl : f' = f := funext fun d => (h'.face.eq_canonical d).trans (h.face.eq_canonical d).symm
  have depth := canonicalParent_depth_lt M.graph M.slotNat M.slotNat_injective h.tree.distances
  obtain rfl : e' = e := (existsUnique_subtreeTotals M.root _ _ _ depth).unique h'.edges h.edges
  obtain rfl : b' = b := (existsUnique_subtreeTotals M.root _ _ _ depth).unique h'.faces h.faces
  obtain rfl : p' = p := funext fun x => recordsValid_unique _ _
    (fun _ _ h => ⟨(mem_candidatesOn.mp h).1, (mem_candidatesOn.mp h).2.1⟩)
    (fun _ hR => let ⟨P,hP⟩ := hcand _ hR; ⟨P, mem_candidatesOn.mpr hP⟩)
    h'.patches h.patches x (Finset.mem_univ x)
  rfl

/-- A spherical map under the size cap has exactly one simultaneous solution
of the tree, face, Euler, and removal-round equations. -/
theorem existsUnique_certificate {N K : ℕ} {ε : ℝ} (hN : Fintype.card V ≤ N)
    (hs : M.Spherical) (hcand : M.HasCandidates K ε) :
    ∃! c, M.CertificateChecks N K ε c := by
  obtain ⟨a, ht, -⟩ := existsUnique_treeNameRecord M.graph M.root M.slotNat M.slotNat_injective M.connected
  let key : V ↪ ℕ := ⟨a.name, ht.name_injective⟩
  let := M.graph.namedPortOrder key M.slots
  let φ := M.num.rotation.picture.face
  let f := fun d => (PlanarFace.leastPort φ d, PlanarFace.forwardDistance φ d)
  have hf : PlanarFace.Valid φ f := PlanarFace.canonical_valid φ
  have hd := canonicalParent_depth_lt M.graph M.slotNat M.slotNat_injective ht.distances
  obtain ⟨e, he, -⟩ := existsUnique_subtreeTotals M.root _ _ (edgeWeight M.graph) hd
  obtain ⟨b, hb, -⟩ := existsUnique_subtreeTotals M.root _ _ (faceWeight M.graph f) hd
  obtain ⟨p, hp⟩ := exists_recordsValid key (candidatesOn M.graph.tail M.graph.head K ε)
    (fun _ _ h => ⟨(mem_candidatesOn.mp h).1, (mem_candidatesOn.mp h).2.1⟩)
    (fun _ hR => let ⟨P,hP⟩ := hcand _ hR; ⟨P, mem_candidatesOn.mpr hP⟩)
    (show (Finset.univ : Finset V).card ≤ N by simpa using hN)
  let c : Certificate V E := ⟨a, f, e, b, p⟩
  have hc : M.CertificateChecks N K ε c :=
    ⟨ht, ht.size_root.trans_le hN, hf, he, hb,
      (rootEuler_iff_genusZero M.graph M.num.rotation
        (underlying_connected_of_connectedFrom _ _ M.connected) hf ht.sizes he hb).mpr hs, hp⟩
  exact ⟨c, hc, fun _ h => h.unique M hcand hc⟩

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CompleteMapLabelsPartition.lean
section

/-! # Reading the canonical partition from the vertex labels

Taking the fiber of a reported patch name recovers the entire selected patch.
In particular each crossing edge is counted exactly as in the partition
inequality, including when different wires have the same pair of endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarPatch
open Finset

variable {V E : Type*} [DecidableEq V] [Fintype E]
variable (key : V ↪ ℕ) (tail head : E → V) (K : ℕ) (ε : ℝ)

/-- Membership in the union of the families of the first `N` rounds. -/
theorem mem_canonicalBlocks {R P : Finset V} {N : ℕ} :
    P ∈ canonicalBlocks key tail head K ε R N ↔ ∃ t < N,
      P ∈ roundSelected key (candidatesOn tail head K ε)
        (residual key (candidatesOn tail head K ε) R t) := by
  let C := candidatesOn tail head K ε
  have mem_union (L : List (Finset (Finset V))) :
      P ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, P ∈ B := by
    induction L with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [canonicalBlocks, mem_union]
  constructor
  · rintro ⟨B,hB,hP⟩
    obtain ⟨t,ht,rfl⟩ := (mem_patchRounds key C).mp hB
    exact ⟨t,ht,hP⟩
  · rintro ⟨t,ht,hP⟩
    exact ⟨_,(mem_patchRounds key C).mpr ⟨t,ht,rfl⟩,hP⟩

/-- On each block every recorded patch name is its least vertex name. -/
theorem patchName_eq_of_mem {R P : Finset V} {N : ℕ} {record : V → ℕ × ℕ}
    (h : RecordsValid key (candidatesOn tail head K ε) R N record)
    (hP : P ∈ canonicalBlocks key tail head K ε R N) {x : V} (hx : x ∈ P) :
    (record x).2 = leastName key P := by
  obtain ⟨t,_,ht⟩ := (mem_canonicalBlocks ..).mp hP
  exact congrArg Prod.snd (record_eq_of_valid key _ (fun _ _ h => ⟨(mem_candidatesOn.mp h).1,
    (mem_candidatesOn.mp h).2.1⟩) h ht hx)

omit [DecidableEq V] [Fintype E] in
private theorem exists_name_eq_leastName {P : Finset V} (hp : P.Nonempty) :
    ∃ v ∈ P, key v = leastName key P := by
  simpa [leastName, hp] using (Finset.mem_map.mp (Finset.min'_mem (P.map key) (hp.map)))

/-- Two blocks with the same reported minimum meet at that named vertex. -/
theorem eq_of_eq_leastName {blocks : Finset (Finset V)} (hd : (↑blocks : Set (Finset V)).PairwiseDisjoint id)
    {P Q : Finset V} (hP : P ∈ blocks) (hQ : Q ∈ blocks) (hp : P.Nonempty) (hq : Q.Nonempty)
    (he : leastName key P = leastName key Q) : P = Q := by
  obtain ⟨x,hx,hxn⟩ := exists_name_eq_leastName key hp
  obtain ⟨y,hy,hyn⟩ := exists_name_eq_leastName key hq
  obtain rfl : x = y := key.injective ((hxn.trans he).trans hyn.symm)
  by_contra hn
  exact Finset.disjoint_left.mp (hd hP hQ hn) hx hy

end PlanarPatch

namespace PortGraph.RootedMap

open PlanarPatch Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) {N K : ℕ} {ε : ℝ} {c : Certificate V E}

/-- The partition specified by the label's minimum-name coordinate. -/
def patchFiber (id : V → ℕ) (v : V) : Finset V :=
  univ.filter (fun x => id x = id v)

/-- A patch-name fiber is one of the canonically selected blocks. -/
theorem CertificateChecks.patchFiber_mem (h : M.CertificateChecks N K ε c) (hc : M.HasCandidates K ε) (v : V) :
    patchFiber (fun x => (c.patch x).2) v ∈ canonicalBlocks ⟨c.name,h.tree.name_injective⟩
      M.graph.tail M.graph.head K ε univ N := by
  classical
  let key : V ↪ ℕ := ⟨c.name,h.tree.name_injective⟩
  let B := canonicalBlocks key M.graph.tail M.graph.head K ε univ N
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  obtain ⟨hcov,hd,hb,-⟩ := (canonical_peeling key M.graph.tail M.graph.head K ε univ
    (fun R _ => hc R) (by simpa using hcard)).partition
  have cover (v : V) : ∃ P ∈ B, v ∈ P :=
    Finset.mem_biUnion.mp (hcov ▸ mem_univ v : v ∈ B.biUnion id)
  have name {P : Finset V} (hP : P ∈ B) {v : V} (hv : v ∈ P) : (c.patch v).2 = leastName key P :=
    patchName_eq_of_mem key M.graph.tail M.graph.head K ε h.patches hP hv
  have fiber {v : V} {P : Finset V} (hP : P ∈ B) (hv : v ∈ P) :
      patchFiber (fun x => (c.patch x).2) v = P := by
    ext x
    simp only [patchFiber, mem_filter, mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨Q,hQ,hxQ⟩ := cover x
      have he := (name hQ hxQ).symm.trans (hx.trans (name hP hv))
      exact eq_of_eq_leastName key hd hQ hP (hb Q hQ).1 (hb P hP).1 he ▸ hxQ
    · intro hx
      exact (name hP hx).trans (name hP hv).symm
  obtain ⟨P,hP,hv⟩ := cover v
  rwa [fiber hP hv]

/-- The actual name fibers are connected, have at most `K` vertices, and cut
at most `ε|V|` edge identifiers. -/
theorem CertificateChecks.partition (h : M.CertificateChecks N K ε c) (hc : M.HasCandidates K ε) :
    (∀ v, Connected M.graph.tail M.graph.head (patchFiber (fun x => (c.patch x).2) v) ∧
      (patchFiber (fun x => (c.patch x).2) v).card ≤ K) ∧
      ((univ.filter (fun e : E => (c.patch (M.graph.tail e)).2 ≠ (c.patch (M.graph.head e)).2)).card : ℝ) ≤
        ε * Fintype.card V := by
  classical
  let key : V ↪ ℕ := ⟨c.name,h.tree.name_injective⟩
  let B := canonicalBlocks key M.graph.tail M.graph.head K ε univ N
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  obtain ⟨_,_,hb,hcut⟩ := (canonical_peeling key M.graph.tail M.graph.head K ε univ
    (fun R _ => hc R) (by simpa using hcard)).partition
  have name {P : Finset V} (hP : P ∈ B) {v : V} (hv : v ∈ P) : (c.patch v).2 = leastName key P :=
    patchName_eq_of_mem key M.graph.tail M.graph.head K ε h.patches hP hv
  have hfib := h.patchFiber_mem M hc
  refine ⟨fun v => (hb _ (hfib v)).2, ?_⟩
  have he : univ.filter (fun e : E => (c.patch (M.graph.tail e)).2 ≠ (c.patch (M.graph.head e)).2) =
        crossing M.graph.tail M.graph.head univ B := by
      ext e
      simp only [crossing, mem_filter, mem_univ, true_and]
      constructor
      · rintro hn ⟨P,hP,ht,hh⟩
        exact hn ((name hP ht).trans (name hP hh).symm)
      · intro hsep hsame
        exact hsep ⟨_,hfib (M.graph.tail e),mem_filter.mpr ⟨mem_univ _,rfl⟩,
          mem_filter.mpr ⟨mem_univ _,hsame.symm⟩⟩
  rw [he]
  simpa using hcut

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CompleteMapLabelsEncoding.lean
section

/-! # The bounded numeric alphabet of simultaneous map records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.RootedMap

open PlanarPatch PlanarCertSize

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) {N K : ℕ} {ε : ℝ} {c : Certificate V E}

/-- A zero parent field at the root and the one-based parent port elsewhere. -/
def parentField (ht : M.NameChecks c.toTreeNameRecord) (v : V) : ℕ :=
  if h : v = M.root then 0 else
    M.slotNat v (canonicalParentPort M.graph M.slotNat M.slotNat_injective ht.distances v h) + 1

/-- The exact eight coordinates recorded once at each vertex. -/
def vertexField (ht : M.NameChecks c.toTreeNameRecord) (v : V) : VertexField → ℕ
  | .distance => c.distance v
  | .parentPort => M.parentField ht v
  | .subtreeSize => c.size v
  | .preorderName => c.name v
  | .subtreeEdges => c.edges v
  | .subtreeFaces => c.faces v
  | .removalRound => (c.patch v).1
  | .patchName => (c.patch v).2

/-- The three fields at a slot, with the all-zero report on unused positions. -/
def portField (v : V) (i : Fin 4) : PortField → ℕ :=
  let z := slotFace M.graph M.slots c.name c.face v i
  fun f => match f with
    | .minimumVertex => z.1
    | .minimumPort => z.2.1
    | .forwardDistance => z.2.2

theorem vertexField_le (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) (i : VertexField) :
    M.vertexField h.tree v i ≤ 4*N := by
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  have hd := canonicalParent_depth_lt M.graph M.slotNat M.slotNat_injective h.tree.distances
  have hkey (w : V) : c.name w ≤ N := (h.tree.name_le_card w).trans hcard
  have hpatch := patchRecord_le ⟨c.name,h.tree.name_injective⟩ _ hkey h.patches (Finset.mem_univ v)
  let := M.graph.namedPortOrder ⟨c.name,h.tree.name_injective⟩ M.slots
  cases i with
  | distance => exact (h.tree.distance_lt_card M.connected v).le.trans (by omega)
  | parentPort =>
    change M.parentField h.tree v ≤ _
    unfold parentField
    split
    · omega
    · rename_i hn
      have hslot := (M.num v (canonicalParentPort M.graph M.slotNat M.slotNat_injective h.tree.distances v hn)).isLt
      change (M.num v _).val + 1 ≤ _
      have := M.degree v
      omega
  | subtreeSize => exact (subtreeSize_le_card hd h.tree.sizes v).trans (by omega)
  | preorderName => exact (hkey v).trans (by omega)
  | subtreeEdges =>
    exact (edgeTotal_le_card M.graph hd h.edges v).trans
        ((card_edges_le M.graph hcard M.degree).trans (by omega))
  | subtreeFaces =>
    exact (rawFaceTotal_le_card M.graph _ hd h.faces v).trans
        (card_ports_le M.graph hcard M.degree)
  | removalRound => exact hpatch.1.trans (by omega)
  | patchName => exact hpatch.2.trans (by omega)

theorem portField_le (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) (i : Fin 4)
    (j : PortField) : M.portField (c := c) v i j ≤ 4*N := by
  classical
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  by_cases hi : ∃ p, M.slots v p = i
  · obtain ⟨p,rfl⟩ := hi
    let := M.graph.namedPortOrder ⟨c.name,h.tree.name_injective⟩ M.slots
    cases j with
    | minimumVertex =>
      simp only [portField, slotFace_port, dartCode]
      exact (h.tree.name_le_card _).trans (by omega)
    | minimumPort =>
      simp only [portField, slotFace_port, dartCode]
      have := (M.slots _ ⟨(c.face p.val).1,rfl⟩).isLt
      omega
    | forwardDistance =>
      simp only [portField, slotFace_port]
      exact faceDistance_le _ hcard M.degree _ h.face _
  · cases j <;> simp [portField, slotFace_none _ _ _ _ _ _ hi]

/-- The type is copied at each walk endpoint. Vacant slots carry no direction. -/
def paddedDirection (θ : MapType) (i : Fin 4) : Option Bool :=
  if h : i.val < θ.degree.val then some (θ.direction ⟨i.val,h⟩) else none

/-- Pack the record into the single polynomial-size alphabet used at all maps. -/
def encodeBase (hN : 1 ≤ N) (h : M.CertificateChecks N K ε c) (v : V) : BaseAlphabet N :=
  ((M.typeAt v).root, paddedDirection (M.typeAt v), fun f => match f with
    | .inl s => ⟨M.vertexField h.tree v s, Nat.lt_succ_of_le (M.vertexField_le hN h v s)⟩
    | .inr (i,j) => ⟨M.portField (c := c) v i j, Nat.lt_succ_of_le (M.portField_le hN h v i j)⟩)

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CompleteMapLabelsViews.lean
section

/-! # Uniform type and edge tables for port-walk certificates

At each vertex a test reads its complete claimed view. Every occupied slot
compares its suffix with the truncated view at its opposite endpoint.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph
open PlanarCertSize
open RootedMap (paddedDirection)

namespace MapLabels

variable {N : ℕ}

def vertexVal (b : BaseAlphabet N) (f : VertexField) : ℕ := (b.2.2 (.inl f)).val
def portVal (b : BaseAlphabet N) (i : Fin 4) (f : PortField) : ℕ := (b.2.2 (.inr (i,f))).val

end MapLabels

namespace PortView

def center {A : Type*} : (r : ℕ) → PortView A r → A
  | 0, z => z
  | _+1, z => z.1

def shorten {A : Type*} : {r s : ℕ} → (s ≤ r) → PortView A r → PortView A s
  | 0, 0, _, z => z
  | r+1, s, h, z => if h' : s ≤ r then shorten h' (truncate r z)
      else cast (congrArg (PortView A) (by omega : r+1 = s)) z

variable {A : Type*}
variable {V E : Type*} {G : PortGraph V E} (num : G.FourPortNumbering) (b : V → A)

theorem center_actual (r : ℕ) (v : V) : center r (actual num b r v) = b v := by
  cases r <;> rfl

theorem shorten_actual {r s : ℕ} (h : s ≤ r) (v : V) :
    shorten h (actual num b r v) = actual num b s v := by
  induction r generalizing s with
  | zero =>
    obtain rfl : s = 0 := by omega
    rfl
  | succ r ih =>
    unfold shorten
    split
    · rename_i hs
      have trunc : ∀ (n : ℕ) (x : V), truncate n (actual num b (n+1) x) = actual num b n x := by
        intro n
        induction n with
        | zero => exact fun _ => rfl
        | succ n ih' =>
          intro x
          apply Prod.ext
          · rfl
          funext i
          simp only [actual, truncate, Option.map_map]
          cases G.portStep num x i with
          | none => rfl
          | some w => exact congrArg (fun t => some (w.2,t)) (ih' w.1)
      rw [trunc, ih hs]
    · obtain rfl : s = r + 1 := by omega
      rfl

end PortView

/-- A local verifier is one vertex predicate and one predicate per ordered
pair of port positions, independent of the underlying map. -/
structure MapLabelTests (A : Type*) where
  vertex : MapType → A → Prop
  edge : Fin 4 → Fin 4 → A → A → Prop

namespace MapLabelTests

variable {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (T : MapLabelTests A) (M : RootedMap V E)

/-- Evaluate the same two tables on a presentation of a rooted map. -/
def Pass (z : V → A) : Prop :=
  (∀ v, T.vertex (M.typeAt v) (z v)) ∧
    ∀ e, T.edge (M.slots _ ⟨(e,false),rfl⟩) (M.slots _ ⟨(e,true),rfl⟩)
      (z (M.graph.tail e)) (z (M.graph.head e))

/-- Adjoin the exact local consistency checks for a view of positive radius. -/
def views {N : ℕ} (r : ℕ) (valid : PortView (BaseAlphabet N) (r+1) → Prop) :
    MapLabelTests (PortView (BaseAlphabet N) (r+1)) where
  vertex θ z := valid z ∧ z.1.1 = θ.root ∧ z.1.2.1 = paddedDirection θ ∧
    ∀ i : Fin 4, θ.degree.val ≤ i.val → z.2 i = none
  edge i j z w := z.2 i = some (j, PortView.truncate r w) ∧
    w.2 j = some (i, PortView.truncate r z)

private theorem slot_exists (v : V) (i : Fin 4) :
    (∃ p, M.slots v p = i) ↔ i.val < (M.typeAt v).degree.val := by
  constructor
  · rintro ⟨p,rfl⟩
    exact (M.num v p).isLt
  · intro h
    refine ⟨(M.num v).symm ⟨i.val,h⟩, Fin.ext ?_⟩
    change ((M.num v) ((M.num v).symm _) : ℕ) = _
    simp

/-- Passing the two finite tables forces every label to be the true walk view
of its own base fields. Conversely genuine views pass exactly when their types
and local predicates do. -/
theorem pass_views_iff {N : ℕ} (r : ℕ) (valid : PortView (BaseAlphabet N) (r+1) → Prop)
    (z : V → PortView (BaseAlphabet N) (r+1)) :
    (views r valid).Pass M z ↔
      z = PortView.actual M.slots (fun v => (z v).1) (r+1) ∧
      ∀ v, valid (z v) ∧ (z v).1.1 = (M.typeAt v).root ∧
        (z v).1.2.1 = paddedDirection (M.typeAt v) := by
  let b := fun v => (z v).1
  have loc := PortView.localTests_iff_vertex_edge M.slots b (r+1) z
  rw [← PortView.localTests_iff, loc]
  constructor
  · rintro ⟨hv,he⟩
    exact ⟨⟨fun v => ⟨rfl,fun i hi => (hv v).2.2.2 i
      (Nat.le_of_not_gt (fun h => hi ((slot_exists M v i).mpr h)))⟩, he⟩,
      fun v => ⟨(hv v).1,(hv v).2.1,(hv v).2.2.1⟩⟩
  · rintro ⟨⟨hv,he⟩,ht⟩
    refine ⟨fun v => ⟨(ht v).1,(ht v).2.1,(ht v).2.2,fun i hi => ?_⟩,he⟩
    exact (hv v).2 i (fun h => (Nat.not_lt_of_ge hi) ((slot_exists M v i).mp h))

end MapLabelTests
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CompleteMapLabelsPatchObservation.lean
section

/-! # One-step records throughout the ball observed by a map label -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

/-- Adjacency of distinct vertices is witnessed by a departure and an arrival slot. -/
theorem adj_iff_step {v w : V} :
    (underlying M.graph.tail M.graph.head).Adj v w ↔
      v ≠ w ∧ ∃ i j, M.graph.portStep M.slots v i = some (w,j) := by
  constructor
  · rintro ⟨hne,e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨hne, _, _, portStep_port _ _ (v := M.graph.tail e) ⟨(e,false),rfl⟩⟩
    · exact ⟨hne, _, _, portStep_port _ _ (v := M.graph.head e) ⟨(e,true),rfl⟩⟩
  · rintro ⟨hne,i,j,h⟩
    by_cases hp : ∃ p, M.slots v p = i
    · obtain ⟨⟨⟨e,s⟩,rfl⟩,rfl⟩ := hp
      rw [portStep_port] at h
      have hh := congrArg Prod.fst (Option.some.inj h)
      cases s
      · exact ⟨hne, e, Or.inl ⟨rfl,hh⟩⟩
      · exact ⟨hne, e, Or.inr ⟨hh,rfl⟩⟩
    · rw [portStep_missing _ _ _ _ hp] at h
      contradiction

variable {A : Type*}

/-- Keep the centered one-step view of every vertex reached in at most `r` steps. -/
def patchRows : (r : ℕ) → PortView A (r+1) → Finset (PortView A 1)
  | 0, z => {z}
  | r+1, z => by
      classical
      exact insert (PortView.shorten (show 1 ≤ r+1+1 by omega) z)
        (Finset.univ.biUnion fun i : Fin 4 =>
          match z.2 i with
          | none => ∅
          | some (_,s) => patchRows r s)

theorem patchRows_actual (b : V → A) (r : ℕ) (v : V) (s : PortView A 1) :
    s ∈ patchRows r (PortView.actual M.slots b (r+1) v) ↔
      ∃ w, (underlying M.graph.tail M.graph.head).edist v w ≤ r ∧
        PortView.actual M.slots b 1 w = s := by
  classical
  let G := underlying M.graph.tail M.graph.head
  induction r generalizing v with
  | zero =>
    simp [patchRows, eq_comm (a := s)]
  | succ r ih =>
    have mem : s ∈ patchRows (r+1) (PortView.actual M.slots b (r+1+1) v) ↔
        PortView.actual M.slots b 1 v = s ∨
          ∃ w i j, M.graph.portStep M.slots v i = some (w,j) ∧
            s ∈ patchRows r (PortView.actual M.slots b (r+1) w) := by
      rw [patchRows, Finset.mem_insert, PortView.shorten_actual]
      apply or_congr eq_comm
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        change s ∈ (match (M.graph.portStep M.slots v i).map (fun a => (a.2, PortView.actual M.slots b (r+1) a.1)) with
          | none => ∅ | some (_,z) => patchRows r z) at hi
        cases h : M.graph.portStep M.slots v i with
        | none => simp [h] at hi
        | some p => exact ⟨p.1, i, p.2, h, by simpa [h] using hi⟩
      · rintro ⟨w,i,j,h,hs⟩
        exact ⟨i, by simpa [PortView.actual,h] using hs⟩
    rw [mem]
    constructor
    · rintro (hc | ⟨w,i,j,h,hw⟩)
      · exact ⟨v, by simp, hc⟩
      · obtain ⟨y,hy,hys⟩ := (ih w).mp hw
        have hd : G.edist v w ≤ 1 := SimpleGraph.edist_le_one_iff_adj_or_eq.mpr <| by
          by_cases hv : v = w
          · exact Or.inr hv
          · exact Or.inl ((adj_iff_step M).mpr ⟨hv,i,j,h⟩)
        exact ⟨y, SimpleGraph.edist_triangle.trans
          (by simpa [add_comm] using add_le_add hd hy), hys⟩
    · rintro ⟨y,hy,hys⟩
      have hc : G.Connected := underlying_connected_of_connectedFrom _ _ M.connected
      obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_edist v y
      have hp' : p.length ≤ r+1 := by exact_mod_cast hp.trans_le hy
      cases p with
      | nil => exact Or.inl hys
      | @cons _ w _ a p =>
        obtain ⟨_, i,j,hs⟩ := (adj_iff_step M).mp a
        refine Or.inr ⟨w,i,j,hs,(ih w).mpr ⟨y,p.edist_le.trans ?_,hys⟩⟩
        exact_mod_cast Nat.le_of_succ_le_succ hp'

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CompleteMapLabelsPatchCandidates.lean
section

/-! # Reconstructing the candidate tests on the named vertices of a port view -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

abbrev PatchRow (N : ℕ) := PortView (BaseAlphabet N) 1

variable {N : ℕ}

def rowName (s : PatchRow N) := vertexVal s.1 .preorderName
def rowRound (s : PatchRow N) := vertexVal s.1 .removalRound

def rowTarget (s : PatchRow N) (i : Fin 4) : Option ℕ :=
  (s.2 i).map fun p => vertexVal p.2 .preorderName

def namedStep (rows : Finset (PatchRow N)) (x : ℕ) (i : Fin 4) (y : ℕ) : Prop :=
  ∃ s ∈ rows, rowName s = x ∧ rowTarget s i = some y

def namedGraph (rows : Finset (PatchRow N)) : SimpleGraph ℕ where
  Adj x y := x ≠ y ∧ ((∃ i, namedStep rows x i y) ∨ (∃ i, namedStep rows y i x))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def namedRemaining (rows : Finset (PatchRow N)) (t : ℕ) : Finset ℕ :=
  (rows.filter fun s => t < rowRound s).image rowName

def namedBoundary (rows : Finset (PatchRow N)) (R P : Finset ℕ) : ℕ := by
  classical
  exact ∑ x ∈ P, (Finset.univ.filter (fun i : Fin 4 => ∃ y ∈ R \ P, namedStep rows x i y)).card

def namedCandidates (rows : Finset (PatchRow N)) (K : ℕ) (ε : ℝ) (R : Finset ℕ) :
    Finset (Finset ℕ) := by
  classical
  exact R.powerset.filter fun P => P.Nonempty ∧ ((namedGraph rows).induce (P : Set ℕ)).Connected ∧
    P.card ≤ K ∧ (namedBoundary rows R P : ℝ) ≤ ε * P.card

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N) (key : V ↪ ℕ) (hk : ∀ v, vertexVal (b v) .preorderName = key v)
variable (r : ℕ) (v : V)

abbrev observedRows := patchRows r (PortView.actual M.slots b (r+1) v)

def reportedBall (t : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun w =>
    t < vertexVal (b w) .removalRound ∧ (underlying M.graph.tail M.graph.head).edist v w ≤ r

include hk in
theorem namedRemaining_actual (t : ℕ) :
    namedRemaining (observedRows M b r v) t = (reportedBall M b r v t).map key := by
  classical
  ext x
  simp only [namedRemaining, Finset.mem_image, Finset.mem_filter, observedRows, patchRows_actual,
    Finset.mem_map, reportedBall, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s,⟨⟨w,hw,rfl⟩,ht⟩,rfl⟩
    exact ⟨w,⟨ht,hw⟩,(hk w).symm⟩
  · rintro ⟨w,⟨ht,hw⟩,rfl⟩
    exact ⟨_,⟨⟨w,hw,rfl⟩,ht⟩,hk w⟩

include hk in
theorem namedStep_actual {x y : V} (i : Fin 4)
    (hx : (underlying M.graph.tail M.graph.head).edist v x ≤ r) :
    namedStep (observedRows M b r v) (key x) i (key y) ↔
      ∃ j, M.graph.portStep M.slots x i = some (y,j) := by
  classical
  have target (a : V) : rowTarget (PortView.actual M.slots b 1 a) i =
      (M.graph.portStep M.slots a i).map (fun p => key p.1) := by
    cases h : M.graph.portStep M.slots a i <;> simp [rowTarget,PortView.actual,h,hk]
  constructor
  · rintro ⟨s,hs,hn,ht⟩
    obtain ⟨a,_,rfl⟩ := (patchRows_actual M b r v s).mp hs
    obtain rfl : a = x := key.injective ((hk a).symm.trans hn)
    rw [target] at ht
    cases h : M.graph.portStep M.slots a i with
    | none => simp [h] at ht
    | some p =>
      have he : p.1 = y := key.injective (by simpa [h] using ht)
      exact ⟨p.2, by simp [← he]⟩
  · rintro ⟨j,h⟩
    refine ⟨_, (patchRows_actual M b r v _).mpr ⟨x,hx,rfl⟩,hk x,?_⟩
    rw [target,h]
    rfl

include hk in
theorem namedConnected_actual {t : ℕ} {P : Finset V} (hP : P ⊆ reportedBall M b r v t) :
    ((namedGraph (observedRows M b r v)).induce (P.map key : Set ℕ)).Connected ↔
      Connected M.graph.tail M.graph.head P := by
  classical
  have hball {x : V} (hx : x ∈ P) :=
    (Finset.mem_filter.mp (hP hx)).2.2
  let iso : (underlying M.graph.tail M.graph.head).induce (P : Set V) ≃g
      (namedGraph (observedRows M b r v)).induce (P.map key : Set ℕ) :=
    { toEquiv := Finset.equivMap key P
      map_rel_iff' := by
        intro x y
        change (key x.val ≠ key y.val ∧ _) ↔ (underlying M.graph.tail M.graph.head).Adj x y
        simp only [ne_eq, key.injective.eq_iff]
        constructor
        · rintro ⟨hne,⟨i,hs⟩ | ⟨i,hs⟩⟩
          · exact (adj_iff_step M).mpr ⟨hne,i,(namedStep_actual M b key hk r v i (hball x.property)).mp hs⟩
          · exact ((adj_iff_step M).mpr ⟨Ne.symm hne,i,(namedStep_actual M b key hk r v i (hball y.property)).mp hs⟩).symm
        · intro h
          obtain ⟨hne,i,hs⟩ := (adj_iff_step M).mp h
          exact ⟨hne, Or.inl ⟨i, (namedStep_actual M b key hk r v i (hball x.property)).mpr hs⟩⟩ }
  exact iso.connected_iff.symm

include hk in
theorem namedBoundary_actual_slots {t : ℕ} {P : Finset V} (hP : P ⊆ reportedBall M b r v t) :
    namedBoundary (observedRows M b r v) ((reportedBall M b r v t).map key) (P.map key) =
      ∑ x ∈ P, (Finset.univ.filter (fun i : Fin 4 =>
        ∃ y j, M.graph.portStep M.slots x i = some (y,j) ∧ y ∈ reportedBall M b r v t ∧ y ∉ P)).card := by
  classical
  rw [namedBoundary, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x hx
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  have hball := (Finset.mem_filter.mp (hP hx)).2.2
  constructor
  · rintro ⟨a,⟨ha,hp⟩,hs⟩
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj⟩ := (namedStep_actual M b key hk r v i hball).mp hs
    exact ⟨y,j,hj,hy,fun h => hp (Finset.mem_map_of_mem _ h)⟩
  · rintro ⟨y,j,hj,hy,hp⟩
    exact ⟨key y,⟨Finset.mem_map_of_mem _ hy, fun h => hp ((Finset.mem_map' _).mp h)⟩,
      (namedStep_actual M b key hk r v i hball).mpr ⟨j,hj⟩⟩

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CompleteMapLabelsPatchBoundary.lean
section

/-! # Counting the distinct boundary wires from local numbered slots -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph.MapLabels

open PlanarPatch Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

private theorem local_card (R P : Finset V) (v : V) :
    (univ.filter (fun p : M.graph.Port v => otherEnd M.graph p ∈ R \ P)).card =
    (univ.filter (fun i : Fin 4 => ∃ w j, M.graph.portStep M.slots v i = some (w,j) ∧
      w ∈ R ∧ w ∉ P)).card := by
  apply card_nbij (M.slots v)
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, _, _, M.graph.portStep_port M.slots p,
      mem_sdiff.mp (mem_filter.mp hp).2⟩
  · exact (M.slots v).injective.injOn
  · intro i hi
    obtain ⟨w,j,hs,hw⟩ := (mem_filter.mp hi).2
    by_cases h : ∃ p, M.slots v p = i
    · obtain ⟨p,rfl⟩ := h
      rw [portStep_port, Option.some.injEq, Prod.mk.injEq] at hs
      rw [← hs.1] at hw
      exact ⟨p, mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr hw⟩, rfl⟩
    · rw [portStep_missing _ _ _ _ h] at hs
      contradiction

/-- The boundary counts wire identifiers. Each boundary wire has exactly one numbered
slot in the patch leading to another vertex of the remaining set outside the patch. -/
theorem boundary_card_eq_slots (R P : Finset V) :
    (boundary M.graph.tail M.graph.head R P).card = ∑ v ∈ P,
      (univ.filter (fun i : Fin 4 => ∃ w j, M.graph.portStep M.slots v i = some (w,j) ∧
        w ∈ R ∧ w ∉ P)).card := by
  classical
  let f (d : E × Bool) : ℕ := if M.graph.vertex d.1 d.2 ∈ P ∧
    M.graph.vertex d.1 (!d.2) ∈ R \ P then 1 else 0
  let e := Equiv.sigmaFiberEquiv (fun d : E × Bool => M.graph.vertex d.1 d.2)
  calc
    _ = ∑ d : E × Bool, f d := by
      rw [boundary, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro d _
      rw [Fintype.sum_bool]
      by_cases ht : M.graph.tail d ∈ P <;> by_cases hh : M.graph.head d ∈ P <;>
        simp [f, vertex, ht, hh]
    _ = ∑ v, ∑ p : M.graph.Port v, f p.val := by
      rw [← e.sum_comp f]
      exact Fintype.sum_sigma _
    _ = ∑ v, if v ∈ P then (univ.filter (fun p : M.graph.Port v =>
        otherEnd M.graph p ∈ R \ P)).card else 0 := by
      apply sum_congr rfl
      intro v _
      have src (p : M.graph.Port v) : M.graph.vertex p.val.1 p.val.2 = v := p.property
      simp only [f, src, otherEnd]
      by_cases hv : v ∈ P <;> simp [hv]
    _ = _ := by
      rw [← sum_filter]
      simp only [filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl (fun v _ => local_card M R P v)

end PortGraph.MapLabels

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CompleteMapLabelsFace.lean
section

/-! # Uniform one-edge tests for the face records

The proposed minimum is a pair of integers. Descent of the stated distance
forces it to be the code of an actual dart even on a malformed input.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarCertSize

variable {N : ℕ} {A D : Type*}

abbrev FaceKey := ℕ ×ₗ ℕ

/-- Current and reported dart identifiers are compared in lexicographic order. -/
def selfKey (b : BaseAlphabet N) (i : Fin 4) : FaceKey :=
  toLex (vertexVal b .preorderName, i.val + 1)

def faceKey (b : BaseAlphabet N) (i : Fin 4) : FaceKey :=
  toLex (portVal b i .minimumVertex, portVal b i .minimumPort)

def baseDegree (b : BaseAlphabet N) : ℕ :=
  (Finset.univ.filter (fun i => (b.2.1 i).isSome)).card

/-- Cyclically turn at the arrival end, using the type carried by that vertex. -/
def nextSlot (degree : ℕ) (i : Fin 4) : Fin 4 :=
  if h : i.val < degree ∧ degree ≤ 4 then
    Fin.castLE h.2 (finRotate degree ⟨i.val,h.1⟩) else 0

/-- Face equations at one port and at the successor at the opposite vertex. -/
def faceStep (b : BaseAlphabet N) (i : Fin 4) (w : BaseAlphabet N) (j : Fin 4) : Prop :=
  faceKey w j = faceKey b i ∧ faceKey b i ≤ selfKey b i ∧
    (faceKey b i = selfKey b i → portVal b i .forwardDistance = 0) ∧
    (faceKey b i ≠ selfKey b i →
      portVal b i .forwardDistance = portVal w j .forwardDistance + 1)

/-- At vacant slots all three face fields are zero. -/
def faceTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  ∀ i : Fin 4, match z.2 i with
    | none => ∀ f, portVal z.1 i f = 0
    | some (j,w) => faceStep z.1 i w (nextSlot (baseDegree w) j)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N)

/-- Dart codes read relative to a tentative base labeling. -/
def atDart (g : BaseAlphabet N → Fin 4 → A) (p : E × Bool) : A :=
  g (b (M.graph.vertex p.1 p.2)) (M.slots _ ⟨p,rfl⟩)

theorem baseDegree_eq (x : BaseAlphabet N) (θ : MapType)
    (hx : x.2.1 = RootedMap.paddedDirection θ) : baseDegree x = θ.degree.val := by
  unfold baseDegree
  rw [hx]
  let u : Fin θ.degree.val ↪ Fin 4 := Fin.castLEEmb (Nat.le_of_lt_succ θ.degree.isLt)
  have he : Finset.univ.filter (fun i => (RootedMap.paddedDirection θ i).isSome) =
      Finset.univ.map u := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    by_cases hi : i.val < θ.degree.val
    · exact ⟨fun _ => ⟨⟨i.val,hi⟩,Fin.ext rfl⟩,
        fun _ => by simp [RootedMap.paddedDirection, hi]⟩
    · simp only [RootedMap.paddedDirection, hi, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true,
        false_iff, not_exists]
      intro j hj
      exact hi (hj ▸ j.isLt)
  rw [he]
  simp

theorem nextSlot_port {v : V} (p : M.graph.Port v) :
    nextSlot (M.typeAt v).degree.val (M.slots v p) = M.slots v (M.num.successor v p) := by
  have h : (M.slots v p).val < (M.typeAt v).degree.val ∧ (M.typeAt v).degree.val ≤ 4 :=
    ⟨(M.num v p).isLt, M.degree v⟩
  apply Fin.ext
  simp only [nextSlot, dite_eq_left h, Fin.val_castLE]
  change _ = ((M.num v) ((M.num v).symm (finRotate _ ((M.num v) p)))).val
  simp
  rfl

theorem atDart_val {v : V} (p : M.graph.Port v) (g : BaseAlphabet N → Fin 4 → A) :
    atDart M b g p.val = g (b v) (M.slots v p) := by
  rcases p with ⟨p,rfl⟩
  rfl

/-- The coordinate form of the face recurrence; the comparison is between codes. -/
def CodedFaceEquations (φ : Equiv.Perm D) (own claim : D → FaceKey) (dist : D → ℕ) : Prop :=
  ∀ d, claim (φ d) = claim d ∧ claim d ≤ own d ∧
    (claim d = own d → dist d = 0) ∧ (claim d ≠ own d → dist d = dist (φ d) + 1)

theorem faceTest_iff (ht : ∀ v, (b v).2.1 = RootedMap.paddedDirection (M.typeAt v)) :
    (∀ v, faceTest (PortView.actual M.slots b 1 v)) ↔
      CodedFaceEquations M.num.rotation.picture.face (atDart M b selfKey)
        (atDart M b faceKey) (atDart M b (fun x i => portVal x i .forwardDistance)) ∧
      ∀ v i, (¬∃ p, M.slots v p = i) → ∀ f, portVal (b v) i f = 0 := by
  let check (v : V) (p : M.graph.Port v) :=
    faceStep (b v) (M.slots v p) (b (M.graph.vertex p.val.1 (!p.val.2))) (M.slots _ (M.num.successor _ (M.graph.pairedPort p)))
  have hact (v : V) (p : M.graph.Port v) :
      (PortView.actual M.slots b 1 v).2 (M.slots v p) =
        some (M.slots _ (M.graph.pairedPort p), b (M.graph.vertex p.val.1 (!p.val.2))) := by
    simp [PortView.actual]
    rfl
  have hn (v : V) (i : Fin 4) (hi : ¬∃ p, M.slots v p = i) :
      (PortView.actual M.slots b 1 v).2 i = none := by simp [PortView.actual, hi]
  have hc : (∀ v (p : M.graph.Port v), check v p) ↔
      CodedFaceEquations M.num.rotation.picture.face (atDart M b selfKey)
        (atDart M b faceKey) (atDart M b (fun x i => portVal x i .forwardDistance)) := by
    have hφ {v : V} (p : M.graph.Port v) :
        M.num.rotation.picture.face p.val = (M.num.successor _ (M.graph.pairedPort p)).val :=
      M.num.turn_port (M.graph.pairedPort p)
    let eqn := fun d => atDart M b faceKey (M.num.rotation.picture.face d) = atDart M b faceKey d ∧
      atDart M b faceKey d ≤ atDart M b selfKey d ∧
      (atDart M b faceKey d = atDart M b selfKey d →
        atDart M b (fun x i => portVal x i .forwardDistance) d = 0) ∧
      (atDart M b faceKey d ≠ atDart M b selfKey d →
        atDart M b (fun x i => portVal x i .forwardDistance) d =
        atDart M b (fun x i => portVal x i .forwardDistance) (M.num.rotation.picture.face d) + 1)
    have iff_at {v : V} (p : M.graph.Port v) : eqn p.val ↔ check v p := by
      simp only [eqn, hφ, atDart_val, check, faceStep]
    exact ⟨fun hh d => (iff_at (⟨d,rfl⟩ : M.graph.Port _)).mpr (hh _ _),
      fun hh v p => (iff_at p).mp (hh p.val)⟩
  rw [← hc]
  constructor
  · intro h
    refine ⟨fun v p => ?_, fun v i hi => ?_⟩
    · have hp := h v (M.slots v p)
      rw [hact] at hp
      simpa [PortView.actual, check, baseDegree_eq _ _ (ht _), nextSlot_port] using hp
    · have hp := h v i
      rwa [hn _ _ hi] at hp
  · rintro ⟨h,hnone⟩ v i
    by_cases hi : ∃ p, M.slots v p = i
    · obtain ⟨p,rfl⟩ := hi
      rw [hact]
      simpa [PortView.actual, check, baseDegree_eq _ _ (ht _), nextSlot_port] using h v p
    · rw [hn _ _ hi]
      exact hnone v i hi

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CompleteMapLabelsTreeDistance.lean
section

/-! # Radius-one distance and parent-port tests -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {N : ℕ}

/-- An occupied departure slot leads to a closer reported distance. -/
def closerSlot (z : PortView (BaseAlphabet N) 1) (i : Fin 4) : Prop :=
  ∃ j a, z.2 i = some (j,a) ∧ vertexVal a .distance < vertexVal z.1 .distance

def distanceParentTest (z : PortView (BaseAlphabet N) 1) : Prop :=
  (vertexVal z.1 .distance = 0 ↔ z.1.1 = true) ∧
  (∀ i j a, z.2 i = some (j,a) → vertexVal z.1 .distance ≤ vertexVal a .distance + 1) ∧
  (if z.1.1 then vertexVal z.1 .parentPort = 0 else
    ∃ i, closerSlot z i ∧ vertexVal z.1 .parentPort = i.val + 1 ∧
      ∀ k, closerSlot z k → i ≤ k)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) (b : V → BaseAlphabet N)

theorem treeView_port {v : V} (p : M.graph.Port v) :
    (PortView.actual M.slots b 1 v).2 (M.slots v p) =
      some (M.slots _ (reversePort M.graph p), b (otherEnd M.graph p)) := by
  simp only [PortView.actual, portStep_port, Option.map_some]
  rfl

theorem treeView_slot {v : V} {i j : Fin 4} {a : BaseAlphabet N}
    (h : (PortView.actual M.slots b 1 v).2 i = some (j,a)) :
    ∃ p : M.graph.Port v, M.slots v p = i ∧ M.slots _ (reversePort M.graph p) = j ∧
      b (otherEnd M.graph p) = a := by
  classical
  by_cases hi : ∃ p : M.graph.Port v, M.slots v p = i
  · obtain ⟨p,rfl⟩ := hi
    rw [treeView_port] at h
    exact ⟨p,rfl, congrArg Prod.fst (Option.some.inj h), congrArg Prod.snd (Option.some.inj h)⟩
  · simp [PortView.actual, portStep_missing _ _ _ _ hi] at h

private theorem closerSlot_port {v : V} (p : M.graph.Port v) :
    closerSlot (PortView.actual M.slots b 1 v) (M.slots v p) ↔
      vertexVal (b (otherEnd M.graph p)) .distance < vertexVal (b v) .distance := by
  constructor
  · rintro ⟨j,a,h,ha⟩
    rw [treeView_port] at h
    obtain rfl : b (otherEnd M.graph p) = a := congrArg Prod.snd (Option.some.inj h)
    exact ha
  · exact fun h => ⟨_,_,treeView_port M b p,h⟩

private theorem port_of_adjacency {v w : V} (h : (underlying M.graph.tail M.graph.head).Adj v w) :
    ∃ p : M.graph.Port v, otherEnd M.graph p = w := by
  obtain ⟨_, e, ⟨ht, hh⟩ | ⟨hh, ht⟩⟩ := h
  · exact ⟨⟨(e,false),ht⟩,hh⟩
  · exact ⟨⟨(e,true),ht⟩,hh⟩

private theorem adjacency_of_port {v : V} (p : M.graph.Port v) (hne : v ≠ otherEnd M.graph p) :
    (underlying M.graph.tail M.graph.head).Adj v (otherEnd M.graph p) := by
  obtain ⟨⟨e, s⟩, rfl⟩ := p
  exact ⟨hne,e,by cases s <;> simp [otherEnd, PortGraph.vertex]⟩

@[reducible] def parentCode (d : V → ℕ)
    (hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root d) (v : V) : ℕ :=
  if h : v = M.root then 0 else
    M.slotNat v (canonicalParentPort M.graph M.slotNat M.slotNat_injective hd v h) + 1

theorem distanceParentTest_iff (hroot : ∀ v, (b v).1 = (M.typeAt v).root) :
    (∀ v, distanceParentTest (PortView.actual M.slots b 1 v)) ↔
      ∃ hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root
        (fun v => vertexVal (b v) .distance),
        ∀ v, vertexVal (b v) .parentPort = parentCode M _ hd v := by
  classical
  have hr (v : V) : (b v).1 = decide (v = M.root) := hroot v
  let d := fun v => vertexVal (b v) .distance
  constructor
  · intro h
    have zero (v : V) : d v = 0 ↔ v = M.root := by
      simpa [d,hr] using (show vertexVal (b v) .distance = 0 ↔ (b v).1 = true from (h v).1)
    have step {v w : V} (adj : (underlying M.graph.tail M.graph.head).Adj v w) : d v ≤ d w + 1 := by
      obtain ⟨p,rfl⟩ := port_of_adjacency M adj
      exact (h v).2.1 _ _ _ (treeView_port M b p)
    have select (v : V) (hv : v ≠ M.root) : ∃ p : M.graph.Port v,
        IsParentPort M.graph M.slotNat d v p ∧ vertexVal (b v) .parentPort = M.slotNat v p + 1 := by
      have hc := (h v).2.2
      change (if (b v).1 then _ else _) at hc
      rw [hr,decide_eq_false hv] at hc
      obtain ⟨i,⟨j,a,hij,hlt⟩, hcode, hmin⟩ := hc
      obtain ⟨p,rfl,-,rfl⟩ := treeView_slot M b hij
      exact ⟨p,⟨hlt,fun q hq => hmin _ ((closerSlot_port M b q).mpr hq)⟩, hcode⟩
    have hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root d :=
      ⟨zero,fun ⦃_ _⦄ h => step h,fun v hv => by
        obtain ⟨p,⟨hlt,-⟩,-⟩ := select v hv
        exact ⟨_,adjacency_of_port M p (fun e => (ne_of_lt hlt) (congrArg d e.symm)),hlt⟩⟩
    refine ⟨hd, fun v => ?_⟩
    by_cases hv : v = M.root
    · have hc := (h v).2.2
      change (if (b v).1 then _ else _) at hc
      simpa [parentCode,hr,hv,PortView.actual] using hc
    · obtain ⟨p,hp,hc⟩ := select v hv
      rw [eq_canonicalParentPort _ _ _ hd _ hv p hp] at hc
      simpa [parentCode,hv] using hc
  · rintro ⟨hd,hp⟩ v
    refine ⟨?_,?_,?_⟩
    · change vertexVal (b v) .distance = 0 ↔ (b v).1 = true
      simpa [hr] using hd.zero v
    · intro i j a hij
      obtain ⟨p,-,-,rfl⟩ := treeView_slot M b hij
      by_cases he : v = otherEnd M.graph p
      · change d v ≤ d (otherEnd M.graph p) + 1
        rw [← he]
        omega
      · exact hd.step (adjacency_of_port M p he)
    · change (if (b v).1 then _ else _)
      rw [hr]
      split
      · rename_i hv
        have he : v = M.root := of_decide_eq_true hv
        simpa [parentCode,he,PortView.actual] using hp v
      · rename_i hv
        have he : v ≠ M.root := by simpa using hv
        let p := canonicalParentPort M.graph M.slotNat M.slotNat_injective hd v he
        have hs := canonicalParentPort_spec M.graph M.slotNat M.slotNat_injective hd v he
        refine ⟨M.slots v p,(closerSlot_port M b p).mpr hs.1,?_,?_⟩
        · change vertexVal (b v) .parentPort = M.slotNat v p + 1
          simpa [parentCode,he,p] using hp v
        · rintro k ⟨j,a,hka,hlt⟩
          obtain ⟨q,rfl,-,rfl⟩ := treeView_slot M b hka
          exact hs.2 q hlt

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CompleteMapLabelsTreeChildren.lean
section

/-! # Reading children from the two port numbers on a wire -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize PortView
open scoped Classical

/-- The arrival slot belongs to a tree child precisely when the child designates it as its parent. -/
def childAt {N : ℕ} (z : PortView (BaseAlphabet N) 1) (i : Fin 4) : Option (BaseAlphabet N) :=
  (z.2 i).bind fun (j,w) => if vertexVal w .parentPort = j.val+1 then some w else none

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

theorem portStep_reverse {v w : V} {i j : Fin 4}
    (h : M.graph.portStep M.slots v i = some (w,j)) : M.graph.portStep M.slots w j = some (v,i) := by
  by_cases hi : ∃ p, M.slots v p = i
  · obtain ⟨⟨⟨e,s⟩,rfl⟩,rfl⟩ := hi
    rw [portStep_port, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    cases s <;> exact M.graph.portStep_port M.slots _
  · rw [portStep_missing _ _ _ _ hi] at h
    contradiction

variable {N : ℕ} (b : V → BaseAlphabet N)
  (hd : DistanceChecks (underlying M.graph.tail M.graph.head) M.root (fun v => vertexVal (b v) .distance))
  (hp : ∀ v, vertexVal (b v) .parentPort = if h : v=M.root then 0 else
    M.slotNat v (canonicalParentPort M.graph M.slotNat M.slotNat_injective hd v h)+1)

private theorem childAt_iff_step (v : V) (i : Fin 4) (a : BaseAlphabet N) :
    childAt (actual M.slots b 1 v) i = some a ↔
      ∃ w j, M.graph.portStep M.slots v i = some (w,j) ∧ vertexVal (b w) .parentPort = j.val+1 ∧ b w=a := by
  cases he : M.graph.portStep M.slots v i with
  | none => simp [childAt, actual, he]
  | some p =>
    rcases p with ⟨w,j⟩
    by_cases eq : vertexVal (b w) .parentPort = j.val + 1 <;> simp [childAt, actual, he, eq]

include hp in
/-- Slots accepted by the local parent test recover exactly the children in the canonical
tree, retaining their parent's port order. -/
theorem childAt_actual_iff (v : V) (i : Fin 4) (a : BaseAlphabet N) :
    childAt (actual M.slots b 1 v) i = some a ↔
      ∃ w ∈ treeChildren M.root (canonicalParent M.graph M.slotNat M.slotNat_injective hd) v,
        canonicalSiblingSlot M.graph M.slotNat M.slotNat_injective hd w = i.val ∧ b w = a := by
  rw [childAt_iff_step]
  constructor
  · rintro ⟨w,j,he,hj,rfl⟩
    have hn : w ≠ M.root := by
      rintro rfl
      simp [hp] at hj
    let p := canonicalParentPort M.graph M.slotNat M.slotNat_injective hd w hn
    have hj' : M.slots w p = j := Fin.ext (by
      rw [hp, dite_eq_right hn] at hj
      exact Nat.add_right_cancel hj)
    have hrev := portStep_reverse M he
    rw [← hj', portStep_port, Option.some.injEq, Prod.mk.injEq] at hrev
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn,
      (canonicalParent_eq_otherEnd _ _ _ hd w hn).trans hrev.1⟩,
      (canonicalSiblingSlot_eq _ _ _ hd w hn).trans (congrArg Fin.val hrev.2), rfl⟩
  · rintro ⟨w,hw,hs,rfl⟩
    obtain ⟨hn, hv⟩ := (Finset.mem_filter.mp hw).2
    let p := canonicalParentPort M.graph M.slotNat M.slotNat_injective hd w hn
    have hdst : otherEnd M.graph p = v := (canonicalParent_eq_otherEnd _ _ _ hd w hn).symm.trans hv
    have hslot : M.slots _ (reversePort M.graph p) = i :=
      Fin.ext ((canonicalSiblingSlot_eq _ _ _ hd w hn).symm.trans hs)
    have he := M.graph.portStep_port M.slots p
    change M.graph.portStep M.slots w (M.slots w p) =
      some (otherEnd M.graph p, M.slots _ (reversePort M.graph p)) at he
    rw [hslot, hdst] at he
    exact ⟨w, M.slots w p, portStep_reverse M he, (hp w).trans (dite_eq_right hn), rfl⟩

end PortGraph.MapLabels

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/CompleteMapLabelsPatch.lean
section

/-! # The removal-round test on a single labeled port view

The last layer supplies all boundary incidences of the named vertices in the
closed ball of radius `2*K+1`. Selection there agrees with selection in the
full remainder for each candidate containing the center.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarPatch PlanarCertSize

variable {N : ℕ}

/-- The same bounded-view test is used on every rooted map. -/
def patchValid (K : ℕ) (ε : ℝ) (z : PortView (BaseAlphabet N) (2*K+2)) : Prop :=
  let rows := patchRows (2*K+1) z
  let d := vertexVal z.1 .removalRound
  let x := vertexVal z.1 .preorderName
  0 < d ∧ d ≤ N ∧ ∀ t < d,
    let B := selected (Function.Embedding.refl ℕ) (namedCandidates rows K ε (namedRemaining rows t))
    (d = t+1 ↔ ∃ P ∈ B, x ∈ P) ∧
      ∀ P ∈ B, x ∈ P → vertexVal z.1 .patchName = leastName (Function.Embedding.refl ℕ) P

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)
variable (b : V → BaseAlphabet N) (key : V ↪ ℕ) (hk : ∀ v, vertexVal (b v) .preorderName = key v)

include hk in
private theorem namedCandidates_actual (K r t : ℕ) (ε : ℝ) (v : V) :
    namedCandidates (observedRows M b r v) K ε (namedRemaining (observedRows M b r v) t) =
      (candidatesOn M.graph.tail M.graph.head K ε (reportedBall M b r v t)).image (Finset.map key) := by
  classical
  let R := reportedBall M b r v t
  let rows := observedRows M b r v
  have hc (P : Finset V) (hP : P ⊆ R) :
      P.map key ∈ namedCandidates rows K ε (R.map key) ↔ Candidate M.graph.tail M.graph.head K ε R P := by
    have hb : namedBoundary rows (R.map key) (P.map key) = (boundary M.graph.tail M.graph.head R P).card := by
      refine (namedBoundary_actual_slots M b key hk r v hP).trans ?_
      convert! (boundary_card_eq_slots M R P).symm using 3
    have hconn : ((namedGraph rows).induce (P.map key : Set ℕ)).Connected ↔
        Connected M.graph.tail M.graph.head P := namedConnected_actual M b key hk r v hP
    simp only [namedCandidates, Finset.mem_filter, Finset.mem_powerset, Finset.map_subset_map,
      Finset.map_nonempty, Finset.card_map, hconn, hb, Candidate]
    tauto
  rw [namedRemaining_actual M b key hk r v]
  ext Q
  constructor
  · intro h
    have hQ := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
    obtain ⟨P,hP,rfl⟩ := Finset.subset_map_iff.mp hQ
    exact Finset.mem_image.mpr ⟨P,mem_candidatesOn.mpr ((hc P hP).mp h),rfl⟩
  · intro h
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp h
    have hm := mem_candidatesOn.mp hP
    exact (hc P hm.2.1).mpr hm

def patchRecord (v : V) : ℕ × ℕ := (vertexVal (b v) .removalRound, vertexVal (b v) .patchName)

include hk in
private theorem centeredSelected_actual (K t : ℕ) (ε : ℝ) (v : V) (Q : Finset ℕ) :
    let rows := observedRows M b (2*K+1) v
    let C := candidatesOn M.graph.tail M.graph.head K ε
    let R := reportedRemaining Finset.univ (patchRecord b) t
    (Q ∈ selected (Function.Embedding.refl ℕ) (namedCandidates rows K ε (namedRemaining rows t)) ∧ key v ∈ Q) ↔
      ∃ P ∈ roundSelected key C R, v ∈ P ∧ P.map key = Q := by
  classical
  dsimp only
  rw [namedCandidates_actual M b key hk]
  have restrict (P : Finset V) (hv : v ∈ P) :
      P ∈ roundSelected key (candidatesOn M.graph.tail M.graph.head K ε)
          (reportedBall M b (2*K+1) v t) ↔
        P ∈ roundSelected key (candidatesOn M.graph.tail M.graph.head K ε)
          (reportedRemaining Finset.univ (patchRecord b) t) := by
    apply roundSelected_congr_of_agreeOnBall key hv
    intro u hu
    change (u ∈ Finset.univ.filter fun w => _ ∧ _) ↔ u ∈ Finset.univ.filter _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_iff_left hu
  constructor
  · rintro ⟨hs,hv⟩
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp ((mem_selected _).mp hs).1
    have hv' := (Finset.mem_map' key).mp hv
    exact ⟨P,(restrict P hv').mp ((mem_selected_map_iff key).mp hs),hv',rfl⟩
  · rintro ⟨P,hP,hv,rfl⟩
    exact ⟨(mem_selected_map_iff key).mpr ((restrict P hv).mpr hP), Finset.mem_map_of_mem _ hv⟩

/-- Under the injective preorder names enforced by the tree checks, the true
views pass the patch tables precisely for the valid reported rounds and names. -/
theorem patchValid_actual_iff (hk' : Function.Injective (fun v => vertexVal (b v) .preorderName))
    (K : ℕ) (ε : ℝ) :
    (∀ v, patchValid K ε (PortView.actual M.slots b (2*K+2) v)) ↔
      RecordsValid ⟨_,hk'⟩ (candidatesOn M.graph.tail M.graph.head K ε) Finset.univ N (patchRecord b) := by
  classical
  let key : V ↪ ℕ := ⟨_,hk'⟩
  let C := candidatesOn M.graph.tail M.graph.head K ε
  let R := fun t => reportedRemaining Finset.univ (patchRecord b) t
  have checks (v : V) (t : ℕ) :
      let rows := observedRows M b (2*K+1) v
      let B := selected (Function.Embedding.refl ℕ) (namedCandidates rows K ε (namedRemaining rows t))
      (((patchRecord b v).1 = t+1 ↔ ∃ Q ∈ B, key v ∈ Q) ∧
        ∀ Q ∈ B, key v ∈ Q → (patchRecord b v).2 = leastName (Function.Embedding.refl ℕ) Q) ↔
      (((patchRecord b v).1 = t+1 ↔ ∃ P ∈ roundSelected key C (R t), v ∈ P) ∧
        ∀ P ∈ roundSelected key C (R t), v ∈ P → (patchRecord b v).2 = leastName key P) := by
    dsimp only
    have equiv := centeredSelected_actual M b key (fun _ => rfl) K t ε v
    have hex :
        (∃ Q ∈ selected (Function.Embedding.refl ℕ) (namedCandidates (observedRows M b (2*K+1) v) K ε (namedRemaining (observedRows M b (2*K+1) v) t)), key v ∈ Q) ↔
        ∃ P ∈ roundSelected key C (R t), v ∈ P := by
      constructor
      · rintro ⟨Q,hQ,hv⟩
        obtain ⟨P,hP,hv',_⟩ := (equiv Q).mp ⟨hQ,hv⟩
        exact ⟨P,hP,hv'⟩
      · rintro ⟨P,hP,hv⟩
        have hh := (equiv (P.map key)).mpr ⟨P,hP,hv,rfl⟩
        exact ⟨_,hh.1,hh.2⟩
    rw [hex]
    apply and_congr_right
    intro _
    constructor
    · intro h P hP hv
      have hh := (equiv (P.map key)).mpr ⟨P,hP,hv,rfl⟩
      simpa only [leastName_map] using h _ hh.1 hh.2
    · intro h Q hQ hv
      obtain ⟨P,hP,hv',rfl⟩ := (equiv Q).mp ⟨hQ,hv⟩
      simpa only [leastName_map] using h _ hP hv'
  constructor
  · intro h
    exact ⟨fun v _ => ⟨(h v).1,(h v).2.1⟩, fun v _ t ht => (checks v t).mp ((h v).2.2 t ht)⟩
  · intro h v
    have hv := h.1 v (Finset.mem_univ _)
    exact ⟨hv.1,hv.2,fun t ht => (checks v t).mpr (h.2 v (Finset.mem_univ _) t ht)⟩

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI

end
