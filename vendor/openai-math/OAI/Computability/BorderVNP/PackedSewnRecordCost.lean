-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
import OAI.Computability.BorderVNP.CellPacketGeometryBoundaries
import OAI.Computability.BorderVNP.PackedCompilerRows
import OAI.Computability.BorderVNP.CellDirectoryLiteralLoops
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.PackedSubdivisionCompilerRows
import OAI.Computability.BorderVNP.PackedInheritedWorkSeedBank
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.PackedCompleteBoundary
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate

-- OAI/Computability/BorderVNP/CellPacketGeometryVolume.lean
section

/-! # Charging the true padded public geometry by its declared sparse row formats -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords
open private headers_length counts_length from OAI.Computability.BorderVNP.CellPacketGeometryDescriptorInverse

variable {s C : ℕ} {E I Orig : Type} [Fintype E]

omit [Fintype E] in
/-- The chronological word count is the sum of the fixed body lengths after
removing each source site's own record count. -/
theorem Template.recordSlots_sum (T : Template E I Orig s C) :
    T.recordSlots.length = ∑ i, ((tape (T.format i)).length-1) := by
  simp [Template.recordSlots,List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn]

/-- Site-tape and raw scalar source columns occur once in the source frame. -/
theorem Template.fields_count (T : Template E I Orig s C) :
    Fintype.card T.Fields = Fintype.card E+s+T.recordSlots.length := by
  have each (i : Fin s) : (tape (T.format i)).length = 1+((tape (T.format i)).length-1) := by simp [tape,Nat.add_comm]
  have summed := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => each i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    mul_one,←Template.recordSlots_sum] at summed
  simp only [Template.Fields,Template.RowPin,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,summed]
  omega

omit [Fintype E] in
/-- Raw source stream arity counts public boxes, fixed record fields and actual
report address vectors. Opaque factor payloads contribute no words. -/
theorem Template.atoms_count (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.atoms.length = 3*C+(∑ i, (boxWords (T.boxes i)).length)+T.recordSlots.length+
      ∑ c, T.reportWordCount c := by
  let args : E → ℕ := fun _ => 0
  let fields : Fin s → I → ℕ := fun _ _ => 0
  let D := T.directory baseOwner args fields
  have raw := D.recordPieces_words id
  have records : D.recordRows.length = T.recordSlots.length := by
    rw [← raw,List.length_map]
    exact T.recordSlots_length id args fields
  have boxes : D.boxRows.length = ∑ i, (boxWords (T.boxes i)).length := by
    simp only [Directory.boxRows,siteRows_length,D,Template.directory,←List.ofFn_eq_map,List.sum_ofFn]
  have reports : D.reportRows.length = ∑ c, T.reportWordCount c := by
    simp only [Directory.reportRows,cellRows,siteRows_length,←List.ofFn_eq_map,List.sum_ofFn]
    exact Finset.sum_congr rfl fun c _ => (T.reportWordCount_eq baseOwner args fields c).symm
  have eqn : D.words.length = T.atoms.length := T.wordCapacity baseOwner args fields
  simp only [Directory.words,List.length_append,headers_length,counts_length,boxes,records,reports] at eqn
  omega

/-- Expanded public volume in the exact true input shapes. The formula can be
applied before site assignments are known, including inactive sparse row slots. -/
theorem Template.publicVolume_fields (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.publicVolume = 1+2*s+9*C+3*T.recordSlots.length+Fintype.card E+
      (∑ i, (T.boxes i).length)+(∑ i, (boxWords (T.boxes i)).length)+(∑ c, T.reportWordCount c)+
      ∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes := by
  rw [Template.publicVolume,T.atoms_count baseOwner,T.chunkLabels_length,T.fields_count]
  simp only [List.length_flatMap,←List.ofFn_eq_map,List.sum_ofFn]
  omega

/-- A bounded number of expression nodes per scalar gives a pure sparse
shape estimate suitable for the physical time envelope. -/
theorem Template.publicVolume_le (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) (nodes : ℕ)
    (fields : ∀ z : T.RowPin, (tape (T.format z.1))[z.2].nodes ≤ nodes) :
    T.publicVolume ≤ 1+2*s+9*C+3*T.recordSlots.length+Fintype.card E+
      (∑ i, (T.boxes i).length)+(∑ i, (boxWords (T.boxes i)).length)+(∑ c, T.reportWordCount c)+
      (s+T.recordSlots.length)*nodes := by
  rw [T.publicVolume_fields baseOwner]
  apply Nat.add_le_add_left
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => fields i)
  have card : Fintype.card T.RowPin = s+T.recordSlots.length := by
    have eqn := T.fields_count
    simp only [Template.Fields,Fintype.card_sum] at eqn
    omega
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,card] using h

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryGateCost.lean
section

/-! # Charging the complete chronological source and the final bindings

Anchor boxes, frozen rows, final binding rows, and reports are charged at their
actual static counts. Private factor bytes do not enter the gate volume.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape Packing.BankPacket Packing.Word LiveWords SiteWords

variable {a C cap : ℕ} {R B U V E Orig : Type}

private theorem roster_sum (S : Schema R B) (L : Schema U V) (f : Slot a R U → ℕ) :
    (∑ i : Fin (roster a S L).length, f ((roster a S L).get i)) =
      (∑ j : Fin a, f (.inl j)) + f (.inr none) +
      (S.rows.map fun r => f (.inr (some (.inl r)))).sum +
      (L.rows.map fun u => f (.inr (some (.inr u)))).sum := by
  rw [←List.sum_ofFn]
  change (List.ofFn (fun i : Fin (roster a S L).length => f (roster a S L)[i.val])).sum = _
  rw [List.ofFn_getElem_eq_map]
  simp [roster,List.map_map,Function.comp_def,←List.ofFn_eq_map,List.sum_ofFn,Nat.add_assoc]

private theorem format_nodes (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ u, (L.tags u).length≤cap) (v : Slot a R U) :
    ∀ e ∈ tape (format S L sh lh v), e.nodes ≤ 3 := by
  rcases v with j | _ | r | u
  · simp [format,tape,WidthExpr.nodes]
  · simp [format,tape,WidthExpr.nodes]
  · intro e he
    simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
    rcases he with rfl | he
    · exact (by decide : 1 ≤ 3)
    · exact Stored.placed_fromTags_nodes _ _ _ _ _ he
  · intro e he
    simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
    rcases he with rfl | he
    · exact (by decide : 1 ≤ 3)
    · exact (Stored.fromTags_nodes _ _ _ he).le.trans (by decide)

/-- Number of immutable tag words of all declared row pieces, in chronological
order. Inactive rows are included because they still occupy source columns. -/
def tagWords (S : Schema R B) := (S.rows.map fun r => (S.tags r).length).sum

private theorem sum_bound {A : Type} (rows : List A) (f g : A → ℕ) (bound : ∀ r, f r ≤ 9*(g r+1)) :
    (rows.map f).sum ≤ 9*((rows.map g).sum+rows.length) := by
  induction rows with
  | nil => simp
  | cons r rows ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; have := bound r; omega

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))

local notation3 "T" => template S L boxes sh lh priv rep

/-- Number of body scalar columns in the complete history/final roster. A
malformed reserved slot uses at most nine words per input tag plus one tag. -/
theorem recordSlots_bound :
    (T).recordSlots.length ≤ 9*(tagWords S + S.rows.length + tagWords L + L.rows.length) := by
  let cost := fun v : Slot a R U => (tape (format S L sh lh v)).length-1
  have costS (r : R) : cost (.inr (some (.inl r))) ≤ 9*((S.tags r).length+1) := by
    simpa [cost,format,tape,Stored.placed_words_length] using Stored.fromTags_length_le (S.tags r) (pin _ (sh r))
  have costL (u : U) : cost (.inr (some (.inr u))) ≤ 9*((L.tags u).length+1) := by
    simpa [cost,format,tape] using Stored.fromTags_length_le (L.tags u) (pin _ (lh u))
  have hist := sum_bound S.rows (fun r => cost (.inr (some (.inl r)))) _ costS
  have final := sum_bound L.rows (fun u => cost (.inr (some (.inr u)))) _ costL
  have zero (j : Fin a) : cost (.inl j)=0 := rfl
  rw [Template.recordSlots_sum]
  change (∑ i, cost ((roster a S L).get i)) ≤ _
  rw [roster_sum S L cost]
  simp only [zero,Finset.sum_const_zero,show cost (.inr none)=0 from rfl,Nat.zero_add]
  unfold tagWords
  omega

/-- Public source volume in physical input units: original site anchors, both
chronological row tapes, cell report words, and the one-copy box directories. -/
def sourceVolume [Fintype E] :=
  1+a+C+S.rows.length+tagWords S+L.rows.length+tagWords L+Fintype.card E+
    (∑ i, (boxes i).length)+(∑ i, (boxWords (boxes i)).length)+
      ∑ c, (1+((rep c).map fun row => 1+row.length).sum)

private theorem box_sum (m : List (Source.Box Orig) → ℕ) (zero : m []=0) :
    (∑ i, m ((T).boxes i)) = ∑ j, m (boxes j) := by
  let f : Slot a R U → ℕ := fun v => m (v.elim boxes (fun _ => []))
  change (∑ i, f ((roster a S L).get i)) = _
  rw [roster_sum S L f]
  simp [f,zero]

/-- The actual sparse public volume of the template is linear in the source
records, independently of multiplicity values and original opaque factor tables. -/
theorem publicVolume_le_source [Fintype E] :
    (T).publicVolume ≤ 64 * sourceVolume S L boxes rep := by
  let base := fun _ : Fin (roster a S L).length => Fin.last C
  have nodes (z : (T).RowPin) : (tape ((T).format z.1))[z.2].nodes ≤ 3 :=
    format_nodes S L sh lh ((roster a S L).get z.1) _ (List.getElem_mem _)
  have bound := (T).publicVolume_le base 3 nodes
  have boxn := box_sum S L boxes sh lh priv rep List.length rfl
  have boxw := box_sum S L boxes sh lh priv rep (fun xs => (boxWords xs).length) rfl
  rw [boxn,boxw] at bound
  have r := recordSlots_bound S L boxes sh lh priv rep
  have slots : (roster a S L).length = a+1+S.rows.length+L.rows.length := by simp [roster]; omega
  have report (c : Fin (C+1)) : (T).reportWordCount c = 1+((rep c).map fun row => 1+row.length).sum := rfl
  simp only [report] at bound
  unfold sourceVolume
  omega

private theorem public_box_cap (xs : List (Source.Box Orig)) (cap : ℕ)
    (h : ∀ fs, Sum.inl fs ∈ xs → (fieldList factor fs).length ≤ cap) :
    (boxWords xs).length ≤ cap*(xs.filterMap Sum.getLeft?).length := by
  induction xs with
  | nil => simp [boxWords]
  | cons x xs ih =>
    have rest := ih (fun fs hm => h fs (List.mem_cons_of_mem _ hm))
    cases x with
    | inr a =>
      rw [show (Sum.inr a :: xs).filterMap Sum.getLeft? = xs.filterMap Sum.getLeft? from rfl]
      simpa only [boxWords,List.map_cons,List.flatMap_cons,Source.boxPart,Source.Part.publicBuffer,
        List.nil_append] using rest
    | inl fs =>
      have width := h fs List.mem_cons_self
      simpa only [boxWords,List.map_cons,List.flatMap_cons,Source.boxPart,Source.Part.publicBuffer,
        List.length_append,List.filterMap_cons,Sum.getLeft?,List.length_cons,Nat.mul_succ,Nat.add_comm _ cap] using
        Nat.add_le_add width rest

/-- When public one-copy boxes have at most the indicated serialization width,
their volume is bounded by that width times the count of public boxes. Original
opaque sites are absent from this count regardless of their delivered body size. -/
theorem publicBoxes_le (boxes : Fin a → List (Source.Box Orig)) (width : ℕ)
    (h : ∀ j fs, Sum.inl fs ∈ boxes j → (fieldList factor fs).length ≤ width) :
    (∑ j, (boxWords (boxes j)).length) ≤ width*(∑ j, ((boxes j).filterMap Sum.getLeft?).length) := by
  simpa only [Finset.mul_sum] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => public_box_cap (boxes j) width (h j))

variable {σ : Type} [Fintype σ] [Fintype E] {k w q : ℕ}

/-- Gate count of the actual ordered assembler with its canonical least padded
sort widths, charged against the physical chronological history volume. -/
theorem frame_size_le_source (up : VPVNP.VerifierNetwork.Frame σ (Base (roster a S L).length k w E (Field cap)))
    (anchors : VPVNP.VerifierNetwork.Frame σ (Fin (roster a S L).length × Fin q))
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (T).Fields)
    (pad : (roster a S L).length < 2^q) (dest H W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : (T).publicDepth≤W) (wd : (T).chunkDepth≤W)
    (wb : (T).recordDepth≤W) (wh : Nat.clog 2 ((roster a S L).length+(C+1)) ≤ W) :
    ((T).orderedFrame up anchors base pointer pad dest H).size ≤
      up.size+anchors.size+16000000*sourceVolume S L boxes rep*(W+1)^3 := by
  have h := (T).orderedFrame_cubic up anchors base pointer pad dest H W wk ww wq wp wd wb wh
  have cost := Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 250000 (publicVolume_le_source S L boxes sh lh priv rep))
  rw [← Nat.mul_assoc] at cost
  exact h.trans (Nat.add_le_add_left cost _)

/-- The physical compiled gate table has the same chronological charge, with
the factor of four of the Boolean frame serializer included. -/
theorem table_size_le_source {u : ℕ}
    (up : VPVNP.VerifierNetwork.Frame σ (Base (roster a S L).length k w E (Field cap)))
    (anchors : VPVNP.VerifierNetwork.Frame σ (Fin (roster a S L).length × Fin q))
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (T).Fields)
    (pad : (roster a S L).length < 2^q) (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : (T).publicDepth≤W) (wd : (T).chunkDepth≤W)
    (wb : (T).recordDepth≤W) (wh : Nat.clog 2 ((roster a S L).length+(C+1)) ≤ W) :
    ((T).orderedGeometry up anchors base pointer (T).sort_rooms.2.2 pad (T).chunkDepth (T).sort_rooms.1
      dest H pins).size ≤ 4*(up.size+anchors.size)+64000000*sourceVolume S L boxes rep*(W+1)^3 := by
  have h := (T).orderedGeometry_cubic up anchors base pointer pad dest H pins W wk ww wq wp wd wb wh
  have cost := Nat.mul_le_mul_right ((W+1)^3)
    (Nat.mul_le_mul_left 1000000 (publicVolume_le_source S L boxes sh lh priv rep))
  rw [← Nat.mul_assoc] at cost
  exact h.trans (Nat.add_le_add_left cost _)

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryLiteralFits.lean
section

/-! # Width of the true history counts and hardwired public scalar literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open CellSparse CellSparse.Packet Packing.Inherited FrozenTape LiveWords SiteWords
open private factor_fields small_list from OAI.Computability.BorderVNP.CellDirectoryLiteralLoops
open private group reportAtoms rowAtoms from OAI.Computability.BorderVNP.CellPacketGeometryArrays
open OAI.Computability.BorderVNP.CellPacketGeometry.History (roster_sum box_sum)

variable {a C cap w d t : ℕ} {R B U V E Orig : Type}

private def scalarBound {A : Type} (w : ℕ) : Atom A C → Prop
  | .literal n => n<2^w
  | _ => True

private theorem group_bound {A K X : Type} (xs : List X) (own : X → K) (f : X → List (Atom A C))
    (ok : ∀ i ∈ xs, ∀ z ∈ f i, scalarBound w z) :
    ∀ z ∈ group xs own f, scalarBound w z.2 := by
  intro z hz
  obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact ok i hi v hv

/-- Only the known-box natural words and the report-list arities enter the fixed
scalar literals. Dynamic site, count, and record pins require no literal width premise. -/
theorem LiveWords.Template.literal_fits {s : ℕ} {I : Type} (T : Template E I Orig s C)
    (boxes : ∀ i n, n ∈ boxWords (T.boxes i) → n<2^w)
    (rep : ∀ c, (T.reports c).length<2^w) (vector : ∀ c r, r∈T.reports c → r.length<2^w) :
    ∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2=.literal n → n<2^w := by
  have ok : ∀ z ∈ T.atoms, scalarBound w z.2 := by
    simp only [Template.atoms,List.forall_mem_append]
    refine ⟨⟨⟨⟨group_bound _ _ _ ?_,group_bound _ _ _ ?_⟩,group_bound _ _ _ ?_⟩,group_bound _ _ _ ?_⟩,
      group_bound _ _ _ ?_⟩
    · simp [scalarBound]
    · intro i _ v hv
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hv
      exact boxes i n hn
    · simp [scalarBound]
    · intro i _ v hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      trivial
    · intro c _ z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · exact rep c
      · obtain ⟨r,hr,hz⟩ := List.mem_flatMap.mp rest
        rcases List.mem_cons.mp hz with rfl | h
        · exact vector c r hr
        · obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
          trivial
  intro i n hn
  have hb := ok _ (List.getElem_mem i.isLt)
  rwa [hn] at hb

/-- Literal widths of public box words follow from the factor fields and the
one-copy factor count. The proof has no premise on the opaque delivered data. -/
theorem known_words_fit (xs : List (Source.Box Orig)) {bound : ℕ}
    (small : bound<2^w) (three : 3<2^w)
    (known : ∀ fs, Sum.inl fs∈xs → fs.length ≤ bound ∧ ∀ f∈fs, FactorFields f bound) :
    ∀ n ∈ boxWords xs, n<2^w := by
  intro n hn
  obtain ⟨part,hm,member⟩ := List.mem_flatMap.mp hn
  obtain ⟨b,hb,part_eq⟩ := List.mem_map.mp hm
  subst part
  cases b with
  | inr i => cases member
  | inl fs =>
    obtain ⟨hlen,hfields⟩ := known fs hb
    exact (small_list factor fs hlen (fun f hf => factor_fields f (hfields f hf)) n member).trans_lt
      (max_lt three small)

namespace History

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "T₀" => template S L boxes sh lh priv rep
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

private theorem total_le {n C : ℕ} (own : Fin n → Fin C) (weights : Fin n → ℕ) (c : Fin C) :
    total own weights c ≤ ∑ i, weights i :=
  Finset.sum_le_sum (fun i _ => by split <;> simp)

/-- Every real and skipped cell fits both list-count words once the global
physical box count and the total frozen and final row-slot count fit. -/
theorem cell_counts_fit (boxRoom : (∑ i, (boxes i).length) < 2^w)
    (rowRoom : S.rows.length+L.rows.length < 2^w) (c : Fin (C+1)) :
    ((G₀).cellBoxes c).length<2^w ∧ ((G₀).cellRecords c).length<2^w := by
  let owner := cellOf S L x y cells
  let vals := fun i : Fin (roster a S L).length => scalarArgs (cap := cap) S L x y off box ((roster a S L).get i)
  let D := (T₀).directory owner args vals
  change (D.cellBoxes c).length < _ ∧ ((D.regroup (anchor S L x y)).cellRecords c).length < _
  rw [D.regroup_counts _ rfl (anchored S L x y cells) c]
  constructor
  · change ((owned c owner (List.finRange _)).flatMap (T₀).boxes).length < _
    rw [←merged_length]
    apply (total_le owner _ c).trans_lt
    rwa [box_sum S L boxes sh lh priv rep List.length rfl]
  · change ((owned c owner (List.finRange _)).flatMap D.rows).length < _
    rw [←merged_length]
    apply (total_le owner _ c).trans_lt
    have len (i) : (D.rows i).length = (format (a := a) S L sh lh ((roster a S L).get i)).length := List.length_map ..
    simp only [len]
    rw [roster_sum S L (fun v => (format S L sh lh v).length)]
    simpa [format,List.map_const'] using rowRoom

/-- Literal-fit specialization at the actual chronological site roster; padded row
slots emit no box literals of their own. -/
theorem literal_fits (known : ∀ i n, n ∈ boxWords (boxes i) → n<2^w)
    (reports : ∀ c, (rep c).length<2^w) (vectors : ∀ c r, r∈rep c → r.length<2^w) :
    ∀ i : Fin (T₀).atoms.length, ∀ n, (T₀).atoms[i.val].2=.literal n → n<2^w := by
  apply (T₀).literal_fits _ reports vectors
  intro i n hn
  change n ∈ boxWords (((roster a S L).get i).elim boxes (fun _ => [])) at hn
  cases e : (roster a S L).get i with
  | inl v => rw [e] at hn; exact known v n hn
  | inr v => rw [e] at hn; simp [boxWords] at hn

end History
end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryHistoryFits.lean
section

/-! # Native arithmetic fits on the real final rows and the skipped history pieces -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening Packing CellSparse CellSparse.Packet Packing.Inherited FrozenTape Packing.BankPacket Packing.Word LiveWords SiteWords
open private record_fields from OAI.Computability.BorderVNP.CellDirectoryLiteralLoops
open private readScalar from OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys

variable {a C cap d t w : ℕ} {R B U V E Orig : Type}
variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "T₀" => template S L boxes sh lh priv rep
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

private theorem scalar_small {A Q : Type} {d' : ℕ} (F : Schema A Q) (v : Pins A Q d' → Bool) (r : A)
    (width : F.width r ≤ w) (j : ℕ) : readScalar F v r j < 2^w := by
  unfold readScalar
  split
  · exact (ParseBatchSort.value_lt _).trans_le (Nat.pow_le_pow_right (by decide) width)
  · exact Nat.two_pow_pos _

private theorem frozen_member (r : R) (hr : r ∈ S.rows) (j : Fin a) (active : name a x r=some j) :
    ((S.typed x r).shift (off j)).rebaseBox (box j) ∈ (G₀).cellRecords (cells j).castSucc := by
  rw [cell_rows S L boxes sh lh priv rep args x y cells off box]
  refine List.mem_flatMap.mpr ⟨j,by simp [owned],?_⟩
  rw [rows_at_anchor S L boxes sh lh priv rep args x y cells off box]
  apply List.mem_append_left
  apply List.mem_map.mpr
  have h := (name_eq x r j).mp active
  exact ⟨r,by simp [Schema.selected,hr,h.1,h.2],rfl⟩

private theorem historical_word (r : R) (hr : r ∈ S.rows) (width : S.width r≤w)
    (len : cap < 2^w) (three : 3<2^w)
    (small : ∀ c : Fin C, ∀ row ∈ (G₀).cellRecords c.castSucc, ∀ n ∈ record row, n<2^w) :
    let g := scalarArgs (cap := cap) S L x y off box (.inr (some (.inl r)) : Slot a R U)
    let code := (Stored.fromTags (S.tags r) (pin _ (sh r))).placed
      (.field (.inl false : Field cap)) (.field (.inl true))
    ∀ e ∈ code.words, e.Fits w g := by
  intro g code e he
  have inputs (j : Fin (S.tags r).length) : g (pin _ (sh r) j) < 2^w :=
    scalar_small S x r width j.val
  cases active : name a x r with
  | none =>
    apply Stored.placed_zero_fits _ _ (.inl false) (.inl true) g _ _ inputs three ((sh r).trans_lt len) e he
    · simp [g,scalarArgs,siteOf,active]
    · simp [g,scalarArgs,siteOf,active]
  | some j =>
    apply Stored.placed_word_fits _ _ (.inl false) (.inl true) g e he
    apply small (cells j) _ (frozen_member S L boxes sh lh priv rep args x y cells off box r hr j active)
    have read : code.read g = ((S.typed x r).shift (off j)).rebaseBox (box j) := by
      simpa only [format,rowRecords,active,Option.elim_some,List.map_cons,List.map_nil,List.cons.injEq,and_true,
        code,g] using format_read S L sh lh x y off box (.inr (some (.inl r)))
    rw [←read,←code.words_eval g]
    exact List.mem_map_of_mem he

/-- All intermediate arithmetic of every canonical native row-word expression
fits the machine. Active relocated rows use their genuine output values in the
final cells. Ignored history rows use zero offsets and arbitrary bounded input bits. -/
theorem rowPin_fits (widthS : ∀ r, S.width r≤w) (widthL : ∀ r, L.width r≤w)
    (len : cap<2^w) (three : 3<2^w)
    (small : ∀ c : Fin C, ∀ row ∈ (G₀).cellRecords c.castSucc, ∀ n ∈ record row, n<2^w)
    (z : (T₀).RowPin) :
    ((tape ((T₀).format z.1))[z.2.val]).Fits w
      (scalarArgs S L x y off box ((roster a S L).get z.1)) := by
  let v := (roster a S L).get z.1
  let g := scalarArgs (cap := cap) S L x y off box v
  have hm : v ∈ roster a S L := List.get_mem ..
  have all : ∀ e ∈ tape (format S L sh lh v), e.Fits w g := by
    intro e he
    rcases eqn : v with i | _ | r | u
    · simp [eqn,format,tape] at he
      subst e
      exact Nat.two_pow_pos _
    · simp [eqn,format,tape] at he
      subst e
      exact Nat.two_pow_pos _
    · rw [eqn] at hm he
      have hr : r∈S.rows := by simpa [roster] using hm
      simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
      rcases he with rfl | he
      · change 1<2^w; omega
      · change e.Fits w (scalarArgs S L x y off box v)
        rw [eqn]
        exact historical_word S L boxes sh lh priv rep args x y cells off box r hr (widthS r) len three small e he
    · rw [eqn] at he
      simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
      rcases he with rfl | he
      · change 1<2^w; omega
      · change e.Fits w (scalarArgs S L x y off box v)
        rw [eqn]
        exact Stored.fromTags_word_fits (L.tags u) (pin _ (lh u))
          (scalarArgs S L x y off box (.inr (some (.inr u)))) (fun j => scalar_small L y u (widthL u) j.val)
          three ((lh u).trans_lt len) e he
  exact all _ (List.getElem_mem z.2.isLt)

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- Bounds on the fields of the genuine final network directory imply the actual
intermediate-fit obligations of the native history emitter, including all skipped
pieces. Site and final binding sections identify each real cell's physical records. -/
theorem rowPin_fits_final (fs : Orig → List Factor)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N cell siteID edgeID portID state))
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v)
    (widthS : ∀ r, S.width r≤w) (widthL : ∀ r, L.width r≤w) (len : cap<2^w)
    (three : 3<2^w) (limit : Fin C → ℕ) (room : ∀ c, limit c<2^w)
    (bounded : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID
      portID state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (z : (T₀).RowPin) :
    ((tape ((T₀).format z.1))[z.2.val]).Fits w
      (scalarArgs S L x y off box ((roster a S L).get z.1)) := by
  apply rowPin_fits S L boxes sh lh priv rep args x y cells off box widthS widthL len three _ z
  intro c r hr b hb
  have eqn := congrArg CellSparse.Directory.records
    (placed_directory S L boxes sh lh priv rep args x y cells off box N cell siteID edgeID portID state c
      0 (fun _ => 0) fs 0 0 0 0 0 [] historical final resolved bitBase boxBase)
  change (directory S L boxes sh lh priv rep args x y cells off box).cellRecords c.castSucc =
    (FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID portID state c.val ((G₀).reports c.castSucc)).records at eqn
  exact (record_fields r (bounded c r (eqn ▸ hr)) b hb).trans_lt (max_lt three (room c))

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSchemaLeaves.lean
section

/-! # Enumerated rows and tagged scalar arities of the actual public schemas -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing CellSparse Shortening.StaticRows BankJoint
open private columns from OAI.Computability.BorderVNP.PackedCompilerRows
open private siteList siteRows from OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
open scoped Classical

/-- The count of stored rows in a complete site-major rectangle agrees with its dependent
sum of actual row counts, independently of the enumeration of sites. -/
private theorem flatLength {V R : Type*} [Fintype V] (f : V → List R) :
    ((List.ofFn (Fintype.equivFin V).symm).flatMap f).length = ∑ v, (f v).length := by
  simp only [List.length_flatMap,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  exact (Fintype.equivFin V).symm.sum_comp (fun v => (f v).length)

variable {V : Type} [Fintype V] (rs : V → List Record) (holes w : ℕ)

/-- The bottom tape enumerates all true birth rows and all reserved holes exactly once. -/
theorem bottom_length : (Bottom.schema rs holes w).rows.length = Fintype.card (Bottom.Row rs holes) := by
  rw [Bottom.card_rows]
  simp only [Bottom.schema,List.length_append,List.length_map,List.length_finRange,siteList]
  rw [flatLength]
  change (∑ v, ((List.finRange (rs v).length).map fun i => (Sum.inl ⟨v,i⟩ : Bottom.Row rs holes)).length)+holes = _
  simp only [List.length_map,List.length_finRange]

/-- A hole has no fields. On true bottom rows the tag arity equals the marked record arity. -/
theorem bottom_tags (cap : ℕ) (bound : ∀ v, ∀ r ∈ rs v, (marked r).length ≤ cap) :
    ∀ r, ((Bottom.schema rs holes w).tags r).length ≤ cap := by
  rintro (⟨v,i⟩|i)
  · simpa only [Bottom.schema,Bottom.fields,List.length_map] using bound v _ (List.getElem_mem i.isLt)
  · simp [Bottom.schema,Bottom.fields]

private theorem flatSum {V R : Type*} (L : List V) (rows : V → List R) (weight : R → ℕ) :
    ((L.flatMap rows).map weight).sum = (L.map fun v => ((rows v).map weight).sum).sum := by
  induction L with
  | nil => rfl
  | cons v L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

/-- The counted bottom tags are exactly the scalar fields of the true and reserved rows.
Consequently multiplying this count by the stored word width gives the payload bit count. -/
theorem bottom_tagWords :
    CellPacketGeometry.History.tagWords (Bottom.schema rs holes w) =
      ∑ r : Bottom.Row rs holes, (Bottom.fields rs holes r).length := by
  let weight (r : Bottom.Row rs holes) := (Bottom.fields rs holes r).length
  have one (v : V) : ((siteRows rs holes v).map weight).sum =
      ∑ i : Fin (rs v).length, weight (.inl ⟨v,i⟩) := by
    change (((List.finRange (rs v).length).map fun i => (Sum.inl ⟨v,i⟩ : Bottom.Row rs holes)).map weight).sum = _
    rw [←List.ofFn_eq_map,List.map_ofFn,List.sum_ofFn]
    rfl
  change ((((siteList (V := V)).flatMap (siteRows rs holes) ++ (List.finRange holes).map Sum.inr).map
    (fun r => ((Bottom.fields rs holes r).map Prod.fst).length)).sum) = _
  simp only [List.length_map,List.map_append,List.sum_append,Fintype.sum_sum_type,Fintype.sum_sigma]
  change (((siteList (V := V)).flatMap (siteRows rs holes)).map weight).sum +
    (((List.finRange holes).map Sum.inr).map weight).sum = _
  rw [flatSum,siteList,List.map_ofFn,List.sum_ofFn,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  apply congrArg₂ Nat.add
  · simp only [Function.comp_def,one]
    exact (Fintype.equivFin V).symm.sum_comp (fun v => ∑ i : Fin (rs v).length, weight (.inl ⟨v,i⟩))
  · rfl

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- The fixed template bounds every tagged seed row, even when scalar data depend on the profile. -/
noncomputable def birthTagBound := ∑ v : TemplateSite e, ∑ i : Fin (rows e first v).length,
  (markedCode (rows e first v)[i]).length

/-- Birth row count is linear in the number of seeds, including zero multiplicities. -/
theorem birth_length (S : Type*) [Fintype S] :
    (Birth.schema e first S w).rows.length = Fintype.card (Birth.Row e first S) := by
  simp only [Birth.schema,Birth.rowList,flatLength,List.length_ofFn,Birth.Row,Fintype.card_sigma,Fintype.card_fin]

/-- Every immutable birth row has at most the fixed seed-template tag bound. -/
theorem birth_tags (S : Type*) [Fintype S] (r : Birth.Row e first S) :
    ((Birth.schema e first S w).tags r).length ≤ birthTagBound e first := by
  let cost (v : TemplateSite e) (i : Fin (rows e first v).length) := (markedCode (rows e first v)[i]).length
  change ((markedCode (Birth.code e first S r)).map Prod.fst).length ≤ _
  rw [List.length_map]
  exact (Finset.single_le_sum (f := cost r.1.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r.2)).trans
    (Finset.single_le_sum (f := fun v => ∑ i, cost v i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r.1.2))

/-- The whole immutable seed schema stores at most one tag per emitted main-packet word.
The packet also reserves one count word at each seed site. -/
theorem birth_tagWords_le (S : Type) [Fintype S] :
    CellPacketGeometry.History.tagWords (Birth.schema e first S w) ≤ Fintype.card S*Fintype.card (Output e first) := by
  let words (z : S × TemplateSite e) := (BankPacket.tape (rows e first z.2)).length
  let weight (r : Birth.Row e first S) := (Birth.fieldTags e first S r).length
  let part (z : S × TemplateSite e) := List.ofFn (fun i : Fin (rows e first z.2).length => (⟨z,i⟩ : Birth.Row e first S))
  have localBound (z) : ((part z).map weight).sum ≤ words z := by
    simp only [part,List.map_ofFn,List.sum_ofFn,Function.comp_def,weight,columns,Birth.code]
    simp only [words,BankPacket.tape,List.length_cons,List.length_flatMap]
    rw [←List.ofFn_getElem_eq_map, List.sum_ofFn]
    exact Nat.le_succ _
  change (((List.ofFn (Fintype.equivFin (S × TemplateSite e)).symm).flatMap part).map weight).sum ≤ _
  rw [flatSum,List.map_ofFn,List.sum_ofFn]
  apply (Finset.sum_le_sum (fun i _ => localBound ((Fintype.equivFin (S × TemplateSite e)).symm i))).trans_eq
  rw [(Fintype.equivFin (S × TemplateSite e)).symm.sum_comp words]
  simp only [words,Output,Fintype.card_sigma,Fintype.card_fin,Fintype.sum_prod_type,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

/-- All fixed endpoint, port and relay slots of the subdivision contribute one nine-field row. -/
theorem subdivision_length (m np extra : ℕ) :
    (Subdivision.Gates.tapeSchema m np extra w).rows.length = Fintype.card (Subdivision.Gates.Row m np extra) := by
  simp [Subdivision.Gates.tapeSchema,NineWords.schema,Subdivision.Gates.Row,Subdivision.Gates.Old]

/-- All old cable-band and port candidates occur in the retained-row writer. -/
theorem layer_length (m D np : ℕ) :
    (LayerRows.schema m D np w).rows.length = Fintype.card (Layer.Row m D np) := by
  simp [LayerRows.schema,NineWords.schema,LayerRows.rectangle]

/-- The terminal writer's source list enumerates all cable-direction-orientation slots. -/
theorem hook_length (m D : ℕ) :
    (HookTape.schema m D w).rows.length = Fintype.card (InheritedHook.Row m D) := by
  simp [HookTape.schema,HookTape.rows,InheritedHook.Row]

/-- The final binding tape reserves both cable ends and one row per exterior port. -/
theorem final_length (m np : ℕ) :
    (FinalTies.tieSchema m np w).rows.length = 2*m+np := by
  simp [FinalTies.tieSchema,NineWords.schema,FinalTies.staticRows,Nat.mul_comm]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSchemaMeasures.lean
section

/-! # Exact scalar and row counts of the physical frozen tape combinators

The word count traverses the actual ordered source list and sums each stored tag
list. The pin counts include the entire reserved finite types, including holes.
Parallel copying and chronological append act additively on all four counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening CellPacketGeometry.History

variable {R B R' B' : Type}

/-- Parallel children repeat the complete ordered source list once per child. -/
theorem Schema.parallel_length (S : Schema R B) (k : ℕ) :
    (S.parallel k).rows.length = k*S.rows.length := by
  have h (xs : List (Fin k)) : (xs.flatMap (fun i => S.rows.map (i,·))).length = xs.length*S.rows.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]; omega
  simpa only [Schema.parallel,List.length_finRange] using h (List.finRange k)

/-- All tag lists are retained with every parallel copy, including disabled candidates. -/
theorem Schema.parallel_words (S : Schema R B) (k : ℕ) :
    tagWords (S.parallel k) = k*tagWords S := by
  let sum := fun xs : List (Fin k × R) => (xs.map (fun z => (S.tags z.2).length)).sum
  have h (xs : List (Fin k)) : sum (xs.flatMap (fun i => S.rows.map (i,·))) = xs.length*tagWords S := by
    induction xs with
    | nil => simp [sum]
    | cons a xs ih =>
      simp only [sum,tagWords,List.flatMap_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,
        List.length_cons,Nat.succ_mul] at ih ⊢
      omega
  simpa only [sum,tagWords,Schema.parallel,List.length_finRange] using h (List.finRange k)

/-- Chronological append preserves every slot, in order. -/
theorem Schema.append_length (S : Schema R B) (T : Schema R' B') :
    (S.append T).rows.length = S.rows.length+T.rows.length := by simp [Schema.append]

/-- The two stored blocks' scalar tag words occupy disjoint successive source intervals. -/
theorem Schema.append_words (S : Schema R B) (T : Schema R' B') :
    tagWords (S.append T) = tagWords S+tagWords T := by
  simp only [tagWords,Schema.append,List.map_append,List.sum_append,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr]

/-- Four finite source costs needed by the routing geometry and packet compiler. -/
inductive Measure where
  /-- The entire type of possible record slots. -/
  | slots
  /-- Number of entries traversed by the public physical roster. -/
  | rows
  /-- Number of scalar positions represented by that roster's relocation tags. -/
  | words
  /-- The entire type of immutable scalar-bit pins. -/
  | payload

/-- Read the cost of the actual named physical format. -/
def Measure.count : Measure → Format → ℕ
  | .slots,S => Fintype.card S.Rows
  | .rows,S => S.schema.rows.length
  | .words,S => tagWords S.schema
  | .payload,S => Fintype.card S.Payload

/-- Complete finite cost of all child copies. -/
theorem Measure.parallel (M : Measure) (S : Format) (k : ℕ) : M.count (S.parallel k) = k*M.count S := by
  cases M
  · change Fintype.card (Fin k × S.Rows) = _
    simp [count]
  · exact S.schema.parallel_length k
  · exact S.schema.parallel_words k
  · change Fintype.card (Fin k × S.Payload) = _
    simp [count]

/-- Complete finite cost of a chronological splice. -/
theorem Measure.append (M : Measure) (S T : Format) : M.count (S.append T) = M.count S+M.count T := by
  cases M
  · change Fintype.card (S.Rows ⊕ T.Rows) = _
    simp [count]
  · exact S.schema.append_length T.schema
  · exact S.schema.append_words T.schema
  · change Fintype.card (S.Payload ⊕ T.Payload) = _
    simp [count]

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The three actual fresh block types introduced by one combining node. -/
noncomputable def freshFormat (A : Type) [Fintype A] (old np w : ℕ) : Format :=
  Format.ofSchema ((LayerRows.schema old D np w).append
    ((Birth.schema e (0,false) A w).append (HookTape.schema old D w)))

/-- The actual node writer preserves all prior child slots and appends exactly
the retained interval, birth, and hook formats. -/
theorem Measure.round (M : Measure) (A : Type) [Fintype A] (k old np w : ℕ) (S : Format) :
    M.count (Format.round e A k old np w S) = k*M.count S+M.count (freshFormat e A old np w) := by
  change M.count ((S.parallel k).append (freshFormat e A old np w)) = _
  rw [M.append,M.parallel]

end Packing.Inherited.FrozenTape

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicDenseReceipt PackedHistoryCircuit.Normalized

variable {D m b : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {h H ν : ℝ}
    (path : SourcePath b e h H ν) (last high k : ℕ) (E : ℕ → ℕ) (np w : ℕ)

/-- Fresh source cost at an attained inner index. Indices outside the path have
no physical node and contribute no block. -/
noncomputable def innerIncrement (M : Measure) (j : ℕ) : ℕ :=
  if hj : j < b then M.count (freshFormat e (Seeds path last high ⟨j,hj⟩)
    (k*E j) (Parallel.nestedCapacity k np (j+1)) w) else 0

/-- All four measures follow the exact integer recurrence of the true inner
format, with the row counts and tag words read directly from the stored schema. -/
theorem inner_count (M : Measure) (base : Format) {j : ℕ} (hj : j ≤ b) :
    M.count (inner path last high k E np w base j) =
      combineSlots k (innerIncrement path last high k E np w M) (M.count base) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have lt : j < b := hj
    rw [inner_next path last high k E np w base ⟨j,lt⟩,innerRound,Measure.round,combineSlots,ih lt.le]
    simp only [innerIncrement,dite_eq_left lt]

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSelectedMeasures.lean
section

/-! # Exact measures at every saved boundary and every attained selected subround

The increments use the actual finite seed type selected at that epoch, the routed
endpoint rectangle, the parallel old cable capacity, and the grouped external port
count. In particular, payload bits are counted independently of the roster length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Row, roster, scalar, or bit cost of the actual subdivision block. -/
noncomputable def subIncrement (M : Measure) (t : ℕ) :=
  M.count (Format.subdivision (boundaryShape S start t).edges (portSlots S start t 0) (interiors S) w)

/-- Row, roster, scalar, or bit cost of the actual three fresh rectangles at an
attained round of the schedule. -/
noncomputable def roundIncrement (M : Measure) (t j : ℕ) :=
  if hj : j < S.rounds then
    let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) ⟨j,hj⟩
    M.count (freshFormat e A ((before S start t j).parallel S.fanIn).edges (portSlots S start t (j+1)) w)
  else 0

/-- Inside an epoch, every fresh node measure is added to all carried children. -/
theorem stage_from_epoch_count (M : Measure) (base : Format) (t j : ℕ) (hj : j ≤ S.rounds) :
    M.count (stage S start w base t j) = combineSlots S.fanIn (roundIncrement S start w M t)
      (M.count (epoch S start w base t)+subIncrement S start w M t) j := by
  induction j with
  | zero => rw [stage_zero,installed,M.append]; rfl
  | succ j ih =>
    have lt : j < S.rounds := hj
    rw [stage_next S start w base t ⟨j,lt⟩,innerRound,Measure.round,combineSlots,ih lt.le,stage_ports]
    simp only [roundIncrement,dite_eq_left lt,Shape.parallel]
    apply congrArg (fun z => _ + M.count z)
    exact congrArg (fun fin => @freshFormat D m _ K _ e _ fin _ _ w) (Subsingleton.elim _ _)

/-- At all outer boundaries the physical measures obey the exact outer cardinality
recurrence, with no previously computed child tape omitted. -/
theorem epoch_count (M : Measure) (base : Format) (t : ℕ) :
    M.count (epoch S start w base t) = epochSlots S.fanIn S.rounds (subIncrement S start w M)
      (roundIncrement S start w M) (M.count base) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [epoch_next,stage_from_epoch_count S start w M base t S.rounds le_rfl,ih]
    rfl

/-- Exact physical row, scalar and bit counts at a node of the true nested tree. -/
theorem stage_count (M : Measure) (base : Format) (t j : ℕ) (hj : j ≤ S.rounds) :
    M.count (stage S start w base t j) = combineSlots S.fanIn (roundIncrement S start w M t)
      (epochSlots S.fanIn S.rounds (subIncrement S start w M) (roundIncrement S start w M) (M.count base) t +
        subIncrement S start w M t) j := by
  rw [stage_from_epoch_count S start w M base t j hj,epoch_count S start w M base t]

/-- Subdivision row cardinality is exactly the number charged by the public owner-lookup tree. -/
theorem sub_slots (t : ℕ) : subIncrement S start w .slots t = subdividedSlots S start t := rfl

/-- The true finite seed type has the very same row cardinality as the indexed directory
used in the proved outer resource recurrence. -/
theorem round_slots {T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (i : Fin S.rounds) :
    roundIncrement S start w .slots t i.val = freshSlots S start t i.val := by
  rw [roundIncrement,dite_eq_left i.isLt]
  let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) i
  let old := ((before S start t i.val).parallel S.fanIn).edges
  let n := portSlots S start t (i.val+1)
  change Fintype.card (RoundRows e (0,false) A old n) =
    Fintype.card (RoundRows e (0,false) (Fin (seedCount S start t i.val)) old n)
  have a : Fintype.card A = seedCount S start t i.val := stage_seeds S start deep ht i
  simp only [RoundRows,Fintype.card_sum,main_card,a,Fintype.card_fin]

private theorem combine_congr (k base : ℕ) (f g : ℕ → ℕ) (j : ℕ) (he : ∀ i<j, f i = g i) :
    combineSlots k f base j = combineSlots k g base j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [combineSlots,combineSlots,ih (fun i h => he i (Nat.lt_succ_of_lt h)),he j (Nat.lt_succ_self j)]

/-- The actual finite row type at a completed epoch has the exact slot count used by
the parallel carry gate bound. -/
theorem epoch_slots (base : Format) {T : ℕ} (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t ≤ T) :
    Fintype.card (epoch S start w base t).Rows =
      epochSlots S.fanIn S.rounds (subdividedSlots S start) (freshSlots S start) (Fintype.card base.Rows) t := by
  change Measure.slots.count (epoch S start w base t) = _
  induction t with
  | zero => rfl
  | succ t ih =>
    have lt : t < T := ht
    rw [epoch_next,stage_from_epoch_count S start w .slots base t S.rounds le_rfl,ih lt.le,sub_slots,epochSlots]
    apply combine_congr
    intro i hi
    exact round_slots S start w deep lt ⟨i,hi⟩

/-- At every attained subround the actual finite row type is precisely the prior
immutable roster charged in the selected schedule's resource estimate. -/
theorem stage_slots (base : Format) {T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start)
    (ht : t < T) (j : ℕ) (hj : j ≤ S.rounds) :
    Fintype.card (stage S start w base t j).Rows = priorSlots S start (Fintype.card base.Rows) t j := by
  change Measure.slots.count (stage S start w base t j) = _
  rw [stage_from_epoch_count S start w .slots base t j hj,sub_slots]
  change combineSlots S.fanIn _ (Fintype.card (epoch S start w base t).Rows+_) j = _
  rw [epoch_slots S start w base deep ht.le]
  apply combine_congr
  intro i hi
  exact round_slots S start w deep ht ⟨i,hi.trans_le hj⟩

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenAttainedMeasures.lean
section

/-! # Physical tape bounds using only the reached epoch and round rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube


variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Bounds on real increments are needed only up to the selected terminal epoch. The
estimate counts every earlier parallel child, with exact physical capacities at both
outer boundaries and inner source stages. -/
theorem measure_bounds (M : Measure) (base : Format) (T C : ℕ)
    (initial : M.count base ≤ C*physicalRows (boundaryShape S start 0))
    (subdiv : ∀ t < T, subIncrement S start w M t ≤ C*physicalRows (before S start t 0))
    (fresh : ∀ t < T, ∀ j < S.rounds, roundIncrement S start w M t j ≤ C*physicalRows (before S start t (j+1))) :
    (∀ t ≤ T, M.count (epoch S start w base t) ≤
      ((t*(S.rounds+1)+1)*C)*physicalRows (boundaryShape S start t)) ∧
    ∀ t < T, ∀ j ≤ S.rounds, M.count (stage S start w base t j) ≤
      ((t*(S.rounds+1)+j+2)*C)*physicalRows (before S start t j) := by
  let sub := fun t => if t<T then subIncrement S start w M t else 0
  let new := fun t j => if t<T ∧ j<S.rounds then roundIncrement S start w M t j else 0
  have su (t) : sub t ≤ C*physicalRows (before S start t 0) := by
    dsimp only [sub]; split
    · exact subdiv t (by assumption)
    · exact Nat.zero_le _
  have fr (t j) : new t j ≤ C*physicalRows (before S start t (j+1)) := by
    dsimp only [new]; split
    · rename_i h
      exact fresh t h.1 j h.2
    · exact Nat.zero_le _
  have bounds := historySlots_le S start (M.count base) C sub new initial su fr
  have compare (t baseSize j : ℕ) (ht : t<T) (hj : j≤S.rounds) :
      combineSlots S.fanIn (roundIncrement S start w M t) baseSize j =
        combineSlots S.fanIn (new t) baseSize j :=
    combine_congr _ _ _ _ _ (fun i h => (ite_eq_left (And.intro ht (h.trans_le hj))).symm)
  have prev (t : ℕ) (ht : t≤T) : M.count (epoch S start w base t) =
      epochSlots S.fanIn S.rounds sub new (M.count base) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have lt : t<T := ht
      rw [epoch_next,stage_from_epoch_count S start w M base t S.rounds le_rfl,ih lt.le,epochSlots]
      simp only [sub,ite_eq_left lt]
      exact compare t _ _ lt le_rfl
  refine ⟨fun t ht => (prev t ht).trans_le (bounds.1 t),?_⟩
  intro t ht j hj
  have atNode := stage_from_epoch_count S start w M base t j hj
  rw [prev t ht.le,compare t _ j ht hj] at atNode
  have source : sub t = subIncrement S start w M t := ite_eq_left ht
  rw [←source] at atNode
  exact atNode.trans_le (bounds.2 t j)

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSchemaBounds.lean
section

/-! # Complete rosters and field-size bounds on the true selected tape formats

Every source row type enumerates its complete fixed rectangle. The template's
nine-field bindings and finite main packets keep a uniform scalar-count cap,
and every stored field retains its producing stage's bit width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening

/-- Physical roster completeness and the two bounds required by the final packet compiler. -/
structure Format.Bounded (S : Format) (cap W : ℕ) : Prop where
  /-- The physical roster contains as many entries as there are reserved row slots. -/
  roster : S.schema.rows.length = Fintype.card S.Rows
  /-- Each row's scalar tag vector fits the fixed relocation and packet-row capacity. -/
  fields : ∀ r, (S.schema.tags r).length ≤ cap
  /-- Its original scalar operands can be widened to the final word width. -/
  width : ∀ r, S.schema.width r ≤ W

variable {cap W : ℕ}

/-- Concatenating two real sources preserves completeness, field sizes, and widths. -/
theorem Format.Bounded.append {S T : Format} (hS : S.Bounded cap W) (hT : T.Bounded cap W) :
    (S.append T).Bounded cap W := by
  constructor
  · exact (S.schema.append_length T.schema).trans ((congrArg₂ (·+·) hS.roster hT.roster).trans
      (Measure.slots.append S T).symm)
  · rintro (r|t)
    · exact hS.fields r
    · exact hT.fields t
  · rintro (r|t)
    · exact hS.width r
    · exact hT.width t

/-- Parallel copies duplicate the whole roster while keeping each row's own word widths. -/
theorem Format.Bounded.parallel {S : Format} (hS : S.Bounded cap W) (k : ℕ) :
    (S.parallel k).Bounded cap W := by
  exact ⟨(S.schema.parallel_length k).trans ((congrArg (k*·) hS.roster).trans (Measure.slots.parallel S k).symm),
    fun r => hS.fields r.2,fun r => hS.width r.2⟩

/-- Every occupied bottom record or reserved hole has exactly its original scalar layout. -/
theorem Format.bounded_bottom {V : Type} [Fintype V] (rs : V → List CellSparse.Record) (holes w : ℕ)
    (tags : ∀ v, ∀ r ∈ rs v, (marked r).length ≤ cap) (width : w ≤ W) :
    (Format.bottom rs holes w).Bounded cap W :=
  ⟨bottom_length rs holes w,bottom_tags rs holes w cap tags,fun _ => width⟩

/-- Every new original endpoint or interior relay of the physical subdivision has nine scalar fields. -/
theorem Format.bounded_subdivision (m np extra w : ℕ) (nine : 9 ≤ cap) (hw : w ≤ W) :
    (Format.subdivision m np extra w).Bounded cap W := by
  refine ⟨subdivision_length w m np extra,fun r => ?_,fun _ => hw⟩
  change (List.ofFn Layer.kind).length ≤ _
  simpa only [List.length_ofFn] using nine

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The entire three-block update fits the stated cap even on malformed or rejected branch pins. -/
theorem bounded_fresh (A : Type) [Fintype A] (old np w : ℕ) (nine : 9 ≤ cap)
    (main : birthTagBound e (0,false) ≤ cap) (hw : w ≤ W) : (freshFormat e A old np w).Bounded cap W := by
  let l := Format.ofSchema (LayerRows.schema old D np w)
  let b := Format.ofSchema (Birth.schema e (0,false) A w)
  let h := Format.ofSchema (HookTape.schema old D w)
  have hl : l.Bounded cap W := by
    refine ⟨layer_length w old D np,fun _ => ?_,fun _ => hw⟩
    change (List.ofFn Layer.kind).length ≤ _
    simpa only [List.length_ofFn] using nine
  have hb : b.Bounded cap W := ⟨birth_length w e (0,false) A,
    fun r => (birth_tags w e (0,false) A r).trans main,fun _ => hw⟩
  have hh : h.Bounded cap W := ⟨hook_length w old D,fun _ => nine,fun _ => hw⟩
  exact hl.append (hb.append hh)

/-- Completeness of the original child tape and the fixed template caps suffice at the next round. -/
theorem Format.Bounded.round {S : Format} (h : S.Bounded cap W) (A : Type) [Fintype A] (k old np w : ℕ)
    (nine : 9 ≤ cap) (main : birthTagBound e (0,false) ≤ cap) (hw : w ≤ W) :
    (Format.round e A k old np w S).Bounded cap W :=
  (h.parallel k).append (bounded_fresh e A old np w nine main hw)

end Packing.Inherited.FrozenTape

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)
variable {cap W : ℕ} (nine : 9 ≤ cap) (main : birthTagBound e (0,false) ≤ cap) (hw : w ≤ W)

include nine main hw

/-- Preservation of exact rosters, tag cap and source width throughout one attained inner path. -/
theorem stage_from_epoch_bounded (base : Format) (t : ℕ) (prior : (epoch S start w base t).Bounded cap W)
    (j : ℕ) (hj : j ≤ S.rounds) : (stage S start w base t j).Bounded cap W := by
  induction j with
  | zero =>
    rw [stage_zero]
    exact prior.append (Format.bounded_subdivision _ _ _ w nine hw)
  | succ j ih =>
    rw [stage_next S start w base t ⟨j,hj⟩,innerRound]
    let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) ⟨j,hj⟩
    let m := S.fanIn*(before S start t j).edges
    let n := Parallel.nestedCapacity S.fanIn (portSlots S start t 0) (j+1)
    have h := (ih (Nat.le_of_succ_le hj)).round e A S.fanIn m n w nine main hw
    apply Eq.mp _ h
    apply congrArg (fun T : Format => T.Bounded cap W)
    exact congrArg (fun fin => @Format.round _ _ _ _ _ e A fin S.fanIn m n w (stage S start w base t j))
      (Subsingleton.elim _ _)

/-- Roster length and per-row physical field bounds on every boundary and every inner stage. -/
theorem all_bounded (base : Format) (initial : base.Bounded cap W) :
    (∀ t, (epoch S start w base t).Bounded cap W) ∧
      ∀ t j, j ≤ S.rounds → (stage S start w base t j).Bounded cap W := by
  have outer (t : ℕ) : (epoch S start w base t).Bounded cap W := by
    induction t with
    | zero => exact initial
    | succ t ih =>
      rw [epoch_next]
      exact stage_from_epoch_bounded S start w nine main hw base t ih S.rounds le_rfl
  exact ⟨outer,fun t j hj => stage_from_epoch_bounded S start w nine main hw base t (outer t) j hj⟩

/-- The list traversed by the actual public geometry compiler has the exact cardinality charged
in the carry-cost proof, for every attained inner step of every complete epoch. -/
theorem stage_roster (base : Format) (initial : base.Bounded cap W) {T t : ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (j : ℕ) (hj : j ≤ S.rounds) :
    (stage S start w base t j).schema.rows.length = priorSlots S start (Fintype.card base.Rows) t j :=
  ((all_bounded S start w nine main hw base initial).2 t j hj).roster.trans
    (stage_slots S start w base deep ht j hj)

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnRecordMeasures.lean
section

/-! # Physical row and immutable field counts of the exterior sewing tape

Every candidate fragment reserves its clamp and equality record slots. The
six clamp tags and nine equality tags are charged separately in the roster,
while both records read the same nine-word scalar bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open CellPacketGeometry.History Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule
open private tags count count_le from OAI.Computability.BorderVNP.PackedCompilerRows

/-- The chronological roster has two opcode slots at every possible fragment. -/
theorem schema_length (n w : ℕ) : (schema n w).rows.length = 2*n := by
  simp [schema,List.length_flatMap,Nat.mul_comm]

/-- The reserved row pin type has exactly the roster length. -/
theorem row_card (n : ℕ) : Fintype.card (Row n) = 2*n := by simp [Row,Nat.mul_comm]

/-- All immutable scalar bits use the one shared nine-word bank per fragment. -/
theorem payload_card (n w : ℕ) : Fintype.card (Payload n w) = 9*n*w := by simp [Payload]; ring

/-- The roster includes six clamp tags followed by nine equality tags for each candidate. -/
theorem schema_tagWords (n w : ℕ) : tagWords (schema n w) = 15*n := by
  have h (xs : List (Fin n)) : ((xs.flatMap (fun i => [(i,false),(i,true)])).map
      (fun r => (tags r.2).length)).sum = 15*xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        tags,List.length_ofFn,count,Bool.false_eq_true,ite_false,ite_true,List.sum_cons,List.sum_nil,
        List.length_cons] at ih ⊢
      omega
  exact (h (List.finRange n)).trans (congrArg (15*·) (@List.length_finRange n))

/-- The appended exterior section fits the same nine-field and word-width limits as final bindings. -/
theorem schema_bounded (n w : ℕ) {cap W : ℕ} (nine : 9≤cap) (width : w≤W) :
    (Format.ofSchema (schema n w)).Bounded cap W := by
  refine ⟨(schema_length n w).trans (row_card n).symm,fun r => ?_,fun _ => width⟩
  change (tags r.2).length ≤ cap
  simpa only [tags,List.length_ofFn] using (count_le r.2).trans nine

/-- Exact increment of each frozen format measure when sewing is appended to the true predecessor history. -/
theorem append_count (S : Format) (n w : ℕ) (M : Measure) :
    M.count (S.append (Format.ofSchema (schema n w))) = M.count S +
      match M with
      | .slots | .rows => 2*n
      | .words => 15*n
      | .payload => 9*n*w := by
  rw [M.append]
  congr 1
  cases M
  · exact row_card n
  · exact schema_length n w
  · exact schema_tagWords n w
  · exact payload_card n w

/-- The actual old site lookup rows, both directions of each old cable, and all six
reserved original team/tile fragments fit the selected terminal routing rectangle. -/
theorem fragment_slots_le (s : Shape) (cells original replicas tiles : ℕ) :
    s.sites + (2*s.edges + 6*(replicas+1)*tiles) + 1 ≤ routingRows s cells original ((replicas+1)*tiles) := by
  unfold routingRows CellAddressCircuit.count
  rw [Nat.mul_assoc 6]
  omega

/-- Additional source volume of the actual sewn format in the history template. -/
theorem schema_volume (s : Shape) (cells original replicas tiles w : ℕ) :
    let n := 2*s.edges+6*(replicas+1)*tiles
    (schema n w).rows.length + tagWords (schema n w) ≤ 17*routingRows s cells original ((replicas+1)*tiles) ∧
      Fintype.card (Payload n w) ≤ 9*routingRows s cells original ((replicas+1)*tiles)*w := by
  intro n
  have total := fragment_slots_le s cells original replicas tiles
  have h : n ≤ routingRows s cells original ((replicas+1)*tiles) := by dsimp [n]; omega
  rw [schema_length,schema_tagWords,payload_card]
  exact ⟨(by omega),Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)⟩

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSelectedCarry.lean
section

/-! # Uniform cost of the literal carried-tape circuit of a selected round -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Diagonal Filter TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork
open CellPacketGeometry.LiveWords
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- At every selected subround the actual finite schema's row count pays
for the literal fixed carry circuit used by the named saved-directory proof.
The one coefficient is chosen before the input, parallelism and base format. -/
theorem eventually_stage_carry {a x : ℕ} (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : Format, Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D := D) start) →
      S.floor+1+S.drop*(epochs s.τ n) ≤ start →
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds,
        let shape := before S start t j
        let fmt := stage S start w base t j
        ∀ {σ : Type*} [Fintype σ] (oldRoom : shape.sites ≤ 2^w) (newRoom : S.fanIn*shape.sites ≤ 2^w)
          (childPin : Fin S.fanIn × Pins fmt.Rows fmt.Payload w → σ),
          (carryFrame oldRoom newRoom childPin).size ≤ rowWork C V (logWidth r n) 4 (shape.parallel S.fanIn) := by
  obtain ⟨C,hC⟩ := eventually_carry_cost S s C₀
  refine ⟨C,?_⟩
  filter_upwards [hC] with n budget
  intro r hr start V w base small deep t ht j shape fmt σ inst oldRoom newRoom childPin
  apply (carryFrame_size oldRoom newRoom childPin).trans
  apply budget r hr (Fintype.card base.Rows) small t ht j
  exact (stage_slots S start w base deep ht j j.isLt.le).le

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenPrepCarryBudget.lean
section

/-! # Rekeying every inherited record at the real subdivision boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover BorderVNP.Epoch Shortening Shortening.PublicCapacity Diagonal Filter TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Reserving additional physical sites only increases the cost of this concrete padded sort. -/
theorem lookupCost_mono_slots {a b : ℕ} (h : a≤b) (queries d w : ℕ) :
    lookupCost a queries d w ≤ lookupCost b queries d w := by
  let x := Nat.clog 2 (a+queries)
  let y := Nat.clog 2 (b+queries)
  have hxy : x≤y := Nat.clog_mono_right 2 (Nat.add_le_add_right h queries)
  unfold lookupCost
  change 2^x * _ ≤ 2^y * _
  gcongr

/-- For the actual old format at any outer level, all owner queries in the
input subdivision fit a fixed quartic logarithm per reserved source row.
The entire outer fan is included, even when the intermediate format has
accumulated many retired record slots. -/
theorem eventually_subdivision_carry {a x : ℕ} (scale : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : Format, Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D:=D) start) →
      S.floor+1+S.drop*(epochs scale.τ n) ≤ start →
      ∀ t < epochs scale.τ n,
        let shape := boundaryShape S start t
        let fmt := epoch S start w base t
        EnrichedOuter.fan S * lookupCost shape.sites (Fintype.card fmt.Rows) w w ≤ rowWork C V (logWidth r n) 4 shape := by
  obtain ⟨C,hC⟩ := eventually_carry_cost S scale C₀
  let F := S.fanIn * (2*interiors S+1)
  refine ⟨EnrichedOuter.fan S*C*F,?_⟩
  filter_upwards [hC] with n bound
  intro r hr start V w base small deep t ht shape fmt
  let first : Fin S.rounds := ⟨0,S.rounds_pos⟩
  let sub := shape.subdivide (interiors S)
  let request := Fintype.card fmt.Rows
  have req : request ≤ priorSlots S start (Fintype.card base.Rows) t first.val := by
    change Fintype.card (epoch S start w base t).Rows ≤
      epochSlots S.fanIn S.rounds (subdividedSlots S start) (freshSlots S start) (Fintype.card base.Rows) t+subdividedSlots S start t
    rw [epoch_slots S start w base deep ht.le]
    exact Nat.le_add_right _ _
  have join := bound r hr (Fintype.card base.Rows) small t ht first request req
  change 1+S.fanIn*lookupCost sub.sites request w w ≤ rowWork C V (logWidth r n) 4 (sub.parallel S.fanIn) at join
  have monotone := lookupCost_mono_slots (Nat.le_add_right shape.sites (interiors S * shape.edges)) request w w
  have one : lookupCost shape.sites request w w ≤ rowWork C V (logWidth r n) 4 (sub.parallel S.fanIn) :=
    monotone.trans ((Nat.le_mul_of_pos_left _ S.positiveFanIn).trans ((Nat.le_add_left _ 1).trans join))
  have subvol : (sub.parallel S.fanIn).volume V ≤ F*shape.volume V :=
    ((sub.parallel_volume S.positiveFanIn V).trans (Nat.mul_le_mul_left _ (shape.subdivide_volume _ _))).trans_eq
      (Nat.mul_assoc _ _ _).symm
  calc
    _ ≤ EnrichedOuter.fan S*(C*((sub.parallel S.fanIn).volume V)*(logWidth r n)^4) :=
      Nat.mul_le_mul_left _ one
    _ ≤ EnrichedOuter.fan S*(C*(F*shape.volume V)*(logWidth r n)^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ subvol))
    _ = _ := by unfold rowWork; ring

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnRecordCost.lean
section

/-! # Gate budget of the complete authentic exterior sewing record compiler

The compiler charges the given physical raw-fragment frame once. The remaining
terms account for sorting and merging the raw rectangle, two actual site
lookups, and writing both candidate opcodes on their shared scalar bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork

variable {s n w R W : ℕ} {σ : Type*} [Fintype σ] (code : Fin s ↪ Fin (2^w))
    (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)

/-- Cost of the actual frame, uniformly bounded in the public word width and the
logarithm of the physical site-plus-fragment rectangle. -/
theorem tape_cubic (room : s+n+1 ≤ R) (logs : Nat.clog 2 R ≤ W) (bits : w ≤ W) :
    (tape code raw col).size ≤ raw.size + 27000*R*(W+1)^3 := by
  have hl := (Nat.clog_mono_right 2 (show s+n ≤ R by omega)).trans logs
  have small := (Nat.clog_mono_right 2 (show n ≤ R by omega)).trans logs
  have lookup := lookupCost_cubic s n w w W hl bits bits
  let unit := R*(W+1)^3
  have sort : 3000*(n+1)*(w+Nat.clog 2 n+1)^3 ≤ 24000*unit := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 3000 (show n+1 ≤ R by omega))
      (Nat.pow_le_pow_left (show w+Nat.clog 2 n+1 ≤ 2*(W+1) by omega) 3)).trans_eq (by dsimp [unit]; ring)
  have locations : 2*lookupCost s n w w ≤ 2000*unit :=
    (Nat.mul_le_mul_left 2 (lookup.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ room)))).trans_eq
      (by dsimp [unit]; ring)
  have fields : 2*n*(1+w)+9*n*w ≤ 11*R*(W+1) := by
    have h := (show n ≤ R by omega)
    apply (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (show 1+w ≤ W+1 by omega))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h) (show w ≤ W+1 by omega))).trans_eq
    ring
  have emit : (2*n*(1+w)+9*n*w)*(16*w+22) ≤ 242*unit := by
    have two : (W+1)^2 ≤ (W+1)^3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    exact (Nat.mul_le_mul fields (show 16*w+22 ≤ 22*(W+1) by omega)).trans
      ((by ring : 11*R*(W+1)*(22*(W+1))=242*(R*(W+1)^2)).trans_le
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left R two)))
  apply (tape_size code raw col).trans
  rw [Nat.mul_assoc 27000]
  change _ ≤ raw.size+27000*unit
  omega

/-- Charge the two concrete fragment input rectangles and the complete sewing
compiler at the terminal schedule's actual lookup capacity. -/
theorem joined_tape_cubic {τ : Type} [Fintype τ] (shape : Shape) (cells original replicas tiles : ℕ)
    (sites : Fin shape.sites ↪ Fin (2^w))
    (wires : Frame τ (Fragment.Pin (2*shape.edges) w))
    (ports : Frame τ (Fragment.Pin (6*(replicas+1)*tiles) w)) (fields : Amounts shape.sites w → τ)
    (logs : Nat.clog 2 (routingRows shape cells original ((replicas+1)*tiles)) ≤ W) (bits : w≤W) :
    (tape sites (Fragment.joinFrame wires ports) fields).size ≤
      wires.size + ports.size + 27000*routingRows shape cells original ((replicas+1)*tiles)*(W+1)^3 := by
  simpa only [Fragment.joinFrame_size] using tape_cubic sites (Fragment.joinFrame wires ports) fields
    (fragment_slots_le shape cells original replicas tiles) logs bits

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end
