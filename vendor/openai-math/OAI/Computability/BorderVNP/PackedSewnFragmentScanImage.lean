-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.ShortenPublicPopulationJoint
import OAI.Computability.BorderVNP.PackedBankEmitBound
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate
import OAI.Computability.BorderVNP.BranchCurveDimension
import OAI.Computability.BorderVNP.CellDirectoryLiteralLoops

-- OAI/Computability/BorderVNP/PackedInheritedProfileState.lean
section

/-! # Intrinsic origin and terminal states at birth

A newly inserted profile site stores one concrete packet block. An origin
checks its spokes, while a terminal adds the one hook row per cable of its
oriented pool. A virtual singleton owner gives both blocks their physical
site-local addresses before they are carried into further combining steps.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite BankJoint BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout

/-- Work allocation used by the virtual address pass for newly inserted profile sites. -/
noncomputable def workAt : (G e p bin perm positive first q).Site → ℕ
  | .inl _ => 0
  | .inr ⟨a,v⟩ => BankCharges.volume e (blocks p.layout bin perm m a) (q a).val v

variable (a : S) {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- Numeric profile operands installed by the site's virtual singleton cell. -/
noncomputable def raw := physicalRaw e p bin perm positive first q a id
  (workAt e p bin perm positive first q) siteID edgeID portID (fun _ => 0)

/-- One native origin block, with the selected first spoke and the fixed histogram. -/
noncomputable def originSite : Site :=
  let v := seedSite e p bin perm positive first q a (.inl ())
  let tape := emitted e first (raw e p bin perm positive first q a siteID edgeID portID) (.inl ())
  ⟨workAt e p bin perm positive first q v,incoming (G e p bin perm positive first q) v,[],[tape]⟩

variable (binName : S → ℕ)

/-- Charged cables at the terminal, in the allocator's stable physical cable order. -/
noncomputable def eligible (d : Fin D) : List {z : p.layout.Edge // bin z = some (perm d a)} :=
  let key := fun z : {z : p.layout.Edge // bin z = some (perm d a)} => Fintype.equivFin p.layout.Edge z.val
  letI := LinearOrder.lift' key ((Fintype.equivFin _).injective.comp Subtype.val_injective)
  Finset.univ.sort

omit [NeZero D] [Field K] [Fintype P] [Fintype S] in
/-- The physical cable numbers strictly increase through the complete hook enumeration. -/
theorem eligible_increasing (d : Fin D) :
    (eligible p bin perm a d).Pairwise (fun u v => cableName p.layout u.val < cableName p.layout v.val) := by
  let key := fun z : {z : p.layout.Edge // bin z = some (perm d a)} => Fintype.equivFin p.layout.Edge z.val
  let _ := LinearOrder.lift' key ((Fintype.equivFin _).injective.comp Subtype.val_injective)
  exact (Finset.sortedLT_sort (Finset.univ : Finset {z : p.layout.Edge // bin z = some (perm d a)})).pairwise

omit [NeZero D] [Field K] [Fintype P] [Fintype S] in
private theorem mem_eligible (d : Fin D) (z : {z : p.layout.Edge // bin z = some (perm d a)}) :
    z ∈ eligible p bin perm a d := by
  simp [eligible]

/-- For this orientation there is exactly one hook of each old matched cable at the terminal. -/
noncomputable def hookRows (t : Fin D × Bool) : List Record :=
  (eligible p bin perm a t.1).map fun z =>
    terminalHook e p bin perm positive first q a id (workAt e p bin perm positive first q)
      siteID edgeID portID binName t.1 z (decide (positive z.val = t.2))

/-- One native terminal block: selector, feeder and padding checks, followed by its
actual clipped hook rows in public old-cable order. -/
noncomputable def terminalSite (t : Fin D × Bool) : Site :=
  let v := seedSite e p bin perm positive first q a (.inr (.inl t))
  let tape := emitted e first (raw e p bin perm positive first q a siteID edgeID portID) (.inr (.inl t))
  ⟨workAt e p bin perm positive first q v,incoming (G e p bin perm positive first q) v,[],
    [tape ++ hookRows e p bin perm positive first q a siteID edgeID portID binName t]⟩

/-- The compact terminal hook block has one row per eligible old cable. -/
theorem hookRows_length (t : Fin D × Bool) :
    (hookRows e p bin perm positive first q a siteID edgeID portID binName t).length =
      Fintype.card {z : p.layout.Edge // bin z = some (perm t.1 a)} := by
  simp [hookRows,eligible]

/-- Validity of this native per-terminal row list is precisely validity of the
physical hook rows whose decoded direction and sign select this terminal. -/
theorem hookRows_valid_iff (siteName : p.layout.Site → ℕ) (t : Fin D × Bool)
    (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ hookRows e p bin perm positive first q a siteID edgeID portID binName t,r.Valid boxes bank) ↔
      ∀ d z src, let row := endpointRecord p.layout bin perm m binName siteName positive a d z src
        (d,row.side) = t → (terminalHook e p bin perm positive first q a id (workAt e p bin perm positive first q)
          siteID edgeID portID binName d z src).Valid boxes bank := by
  rcases t with ⟨d,side⟩
  simp only [hookRows,List.forall_mem_map,mem_eligible,true_implies]
  constructor
  · intro h d' z src he
    obtain rfl : d' = d := congrArg Prod.fst he
    have hv : (if src then positive z.val else !(positive z.val)) = side := congrArg Prod.snd he
    have hs : decide (positive z.val = side) = src := by
      cases src <;> cases hz : positive z.val <;> cases side <;> simp_all
    simpa only [hs] using h z
  · intro h z
    apply h d z (decide (positive z.val = side))
    refine Prod.ext ?_ ?_
    · rfl
    change (if decide (positive z.val = side) then positive z.val else !(positive z.val)) = side
    cases hz : positive z.val <;> cases side <;> decide

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankProfileBirthCharges.lean
section

/-! # Cumulative costs of the intrinsic origin and terminal programs

Every compressed terminal hook is charged to its own live sewn edge at
that terminal. The origin and terminal work areas have the exact fixed-profile
shape and do not introduce any private factor visit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  Inherited InheritedBank BankPacket BankJoint BankSite BankCharges CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (a : S)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (binName : S → ℕ)

private noncomputable abbrev fields := raw e p bin perm positive first q a siteID edgeID portID

/-- The entire origin directory has precisely its static template and
the selected auxiliary rectangular capacity. -/
theorem origin_charges :
    let s := originSite e p bin perm positive first q a siteID edgeID portID
    let j := blocks p.layout bin perm m a
    s.staticNodes = staticLoad e first (.inl ()) ∧ s.expandedLoad = volume e j (q a).val (.inl ()) := by
  intro s j
  let x := originWords e (fields e p bin perm positive first q a siteID edgeID portID)
  have hrows : s.rows = (format e first (.inl ())).2.map (RecordCode.read x) ++ [] := by
    simp [s,originSite,Site.rows,format,x,fields,emitted,BankJoint.rows]
    rfl
  have h := s.birth_metrics e (fun _ => 0) first (.inl ()) x [] j (q a).val rfl hrows (by simp) trivial
  refine ⟨by simpa using h.1,?_⟩
  have hw : s.work = volume e j (q a).val (.inl ()) := rfl
  rw [← hw]
  simpa only [bankUses,Nat.add_zero] using h.2

/-- The terminal's actual compact hook rows each fit a distinct gather wire
charged at this exact newly inserted terminal. -/
theorem terminal_hooks_le (t : Fin D × Bool) :
    let site := seedSite e p bin perm positive first q a (.inr (.inl t))
    (hookRows e p bin perm positive first q a siteID edgeID portID binName t).length ≤
      tieRows (L e p bin perm positive first q) (gathered e p bin perm positive first q site) site := by
  intro site
  rw [hookRows_length]
  let G := L e p bin perm positive first q
  let Old := {z : p.layout.Edge // bin z = some (perm t.1 a)}
  let E := {c : G.Edge // gathered e p bin perm positive first q site c ∧ (G.src c = site ∨ G.dst c = site)}
  let side (z : Old) := decide (positive z.val = t.2)
  let edge (z : Old) := seedHook e p bin perm a t.1 z (side z)
  have dst (z : Old) : G.dst (edge z) = site := by
    apply (hook_fields e p bin perm positive first q binName a t.1 z (side z)).2.1.trans
    have he : (if side z then positive z.val else !(positive z.val)) = t.2 := by
      cases hp : positive z.val <;> cases ht : t.2 <;> simp [side,hp,ht]
    rw [he]
    rfl
  let f (z : Old) : E := ⟨edge z,trivial,Or.inr (dst z)⟩
  let recover : G.Edge → Option p.layout.Edge :=
    Sum.elim (Sum.elim (fun z => some z.val.1) (fun z => some z.val.1)) (fun _ => none)
  have back (z : Old) : recover (f z).val = some z.val := by
    change recover (seedHook e p bin perm a t.1 z (side z)) = _
    cases side z <;> rfl
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (Option.some.inj ((back x).symm.trans ((congrArg (fun z : E => recover z.val) h).trans (back y))))
  exact (Fintype.card_le_of_injective f inj).trans (Nat.le_add_right _ _)

/-- Exact costs of the terminal program before relocation. Every additional
word and guard comes from the actual stable cable-ordered hook row list. -/
theorem terminal_charges (t : Fin D × Bool) :
    let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let rows := hookRows e p bin perm positive first q a siteID edgeID portID binName t
    let v : TemplateSite e := .inr (.inl t)
    s.staticNodes = staticLoad e first v + 1034*rows.length ∧
      s.expandedLoad = volume e (blocks p.layout bin perm m a) (q a).val v := by
  intro s rows v
  let x := terminalWords e (fields e p bin perm positive first q a siteID edgeID portID) t
  have hrows : s.rows = (format e first v).2.map (RecordCode.read x) ++ rows := by
    simp [s,terminalSite,Site.rows,format,x,fields,emitted,BankJoint.rows,v,rows]
    rfl
  have he : ∀ r ∈ rows, ∃ n w a b, r = .equal n w a b := by
    intro r hr
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨_,_,_,_,rfl⟩
  have h := s.birth_metrics e (fun _ => 0) first v x rows (blocks p.layout bin perm m a) (q a).val
    rfl hrows he trivial
  refine ⟨h.1,?_⟩
  have hw : s.work = volume e (blocks p.layout bin perm m a) (q a).val v := rfl
  rw [← hw]
  simpa only [v,bankUses,Nat.add_zero] using h.2

/-- The actual born terminal fits the cumulative static and expanded charges
propagated in the selected physical history. -/
theorem terminal_within (t : Fin D × Bool) (prior payload : p.layout.Site → ℕ) :
    let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let site := seedSite e p bin perm positive first q a (.inr (.inl t))
    s.staticNodes ≤ nextPrior e p bin perm positive first q prior site ∧
      s.expandedLoad ≤ nextPayload e p bin perm positive first q payload site := by
  obtain ⟨hs,hv⟩ := terminal_charges e p bin perm positive first q a siteID edgeID portID binName t
  refine ⟨hs.le.trans (Nat.add_le_add_left (Nat.mul_le_mul (by decide : 1034 ≤ 1100) ?_) _),hv.le⟩
  exact terminal_hooks_le e p bin perm positive first q a siteID edgeID portID binName t

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedDenseValue.lean
section

/-! # The same private program models a densely saved site

The dense input vector and the original vector agree at every physical
ordinal. Consequently the stored site program, including its private
choices and weights, realizes the reindexed table on all input words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening DirectoryCircuit

variable {D M np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (v : N.Site)

private noncomputable abbrev dense := Names.denseLayout N rows
private noncomputable abbrev savedID := CutCircuit.denseRows N rows

/-- Each stored wire lane keeps its numerical ordinal in the full local input. -/
theorem dense_wireOrdinal (z : Incident N v) (k : Fin (N.width z.val)) :
    sourceOrder (dense N rows) (savedID N rows) portID v
      (.inl ⟨denseIncident N rows v z, Fin.cast (dense_width N rows z.val).symm k⟩) =
    Fin.cast (dense_incoming N rows v).symm (sourceOrder N rows portID v (.inl ⟨z,k⟩)) := by
  apply Fin.ext
  rw [Fin.val_cast,wireOrdinal,wireOrdinal,dense_wireStart]
  rfl

/-- Every lane of an exterior argument keeps its original full-input ordinal. -/
theorem dense_portOrdinal (u : Attached N v) (k : Fin (bits u.val)) :
    sourceOrder (dense N rows) (savedID N rows) portID v (.inr ⟨u,k⟩) =
      Fin.cast (dense_incoming N rows v).symm (sourceOrder N rows portID v (.inr ⟨u,k⟩)) := by
  apply Fin.ext
  rw [Fin.val_cast,portOrdinal,portOrdinal,dense_portStart]

/-- Reading a vector packed from the saved layout gives the old site's live words at every address. -/
theorem dense_inputWords
    (z : ∀ c : Incident (dense N rows) v, Fin ((dense N rows).width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (k : Fin (incoming N v)) :
    inputWords (dense N rows) (savedID N rows) portID v z x (Fin.cast (dense_incoming N rows v).symm k) =
      inputWords N rows portID v
        (liveWords N (Names.denseRank N rows).toEmbedding (fun i => N.src ((Names.denseRank N rows).symm i)) v z) x k := by
  obtain ⟨t,rfl⟩ := (sourceOrder N rows portID v).surjective k
  rcases t with ⟨c,k⟩ | ⟨u,k⟩
  · rw [←dense_wireOrdinal,inputWords_wire,inputWords_wire]
    rfl
  · rw [←dense_portOrdinal,inputWords_port,inputWords_port]

/-- Dense save reuses the old site's stored private program without modifying its records. -/
theorem Site.Models.densePack {R : Type*} [AddCommMonoid R] (p : Pack D P bits R)
    (rows : p.layout.Edge ↪ Fin M) (portID : P ↪ Fin np) (v : p.layout.Site)
    (s : Site) (hsize : s.incoming = Inherited.incoming p.layout v) (weight : List (Bool × Option ℕ) → R)
    (models : s.Models p.layout rows portID v hsize weight p.table) :
    let saved := DirectoryCircuit.densePack p rows
    s.Models saved.layout (CutCircuit.denseRows p.layout rows) portID v
      (hsize.trans (dense_incoming p.layout rows v).symm) weight saved.table := by
  dsimp only
  intro z x
  have hbits (k : Fin s.incoming) := dense_inputWords p.layout rows portID v z x (Fin.cast hsize k)
  exact (congrArg (s.value weight) (funext hbits)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryBankFields.lean
section

/-! # A shared operand type for the sparse records of heterogeneous seed sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Word.WidthExpr

variable {I J : Type*}

/-- Connect a site's local operand name to the corresponding common field. -/
def rewire (f : I → J) : WidthExpr I → WidthExpr J
  | .const n => .const n
  | .field i => .field (f i)
  | .binary op a b => .binary op (a.rewire f) (b.rewire f)

/-- Rewiring evaluates the very same arithmetic expression on the selected fields. -/
theorem rewire_eval (f : I → J) (x : J → ℕ) (a : WidthExpr I) :
    (a.rewire f).eval x = a.eval (x ∘ f) := by induction a <;> simp [rewire,eval, *]

/-- Rewiring adds zero arithmetic nodes to the expression. -/
theorem rewire_nodes (f : I → J) (a : WidthExpr I) : (a.rewire f).nodes = a.nodes := by
  induction a <;> simp [rewire,nodes, *]

/-- Every intermediate word has the same fit condition after pin selection. -/
theorem rewire_fits (f : I → J) (x : J → ℕ) (w : ℕ) (a : WidthExpr I) :
    (a.rewire f).Fits w x ↔ a.Fits w (x ∘ f) := by induction a <;> simp [rewire,Fits,rewire_eval, *]

end Packing.Word.WidthExpr

namespace Packing.BankPacket

open Word Inherited CellSparse
open private portWords routeWords from OAI.Computability.BorderVNP.PackedBankPacket

variable {I J : Type*}

/-- Select the three common port fields of a local record. -/
def PortCode.rewire (f : I → J) (p : PortCode I) : PortCode J :=
  ⟨p.base.rewire f,p.copyStride.rewire f,p.laneStride.rewire f⟩

/-- Select the common field names of both sides of a compact profile route. -/
def RouteCode.rewire (f : I → J) (r : RouteCode I) : RouteCode J :=
  ⟨r.term.rewire f,r.lanes.rewire f,r.original.rewire f,r.compact.rewire f⟩

/-- All record constructors and packet lengths are preserved by the common wiring. -/
def RecordCode.rewire (f : I → J) : RecordCode I → RecordCode J
  | .zero n w p => .zero (n.rewire f) (w.rewire f) (p.rewire f)
  | .equal n w p q => .equal (n.rewire f) (w.rewire f) (p.rewire f) (q.rewire f)
  | .box i b n d => .box (i.rewire f) (b.rewire f) (n.rewire f) (d.rewire f)
  | .profile n p w h rs => .profile (n.rewire f) (p.rewire f) (w.rewire f)
      (h.map (WidthExpr.rewire f)) (rs.map (RouteCode.rewire f))

private theorem port_read (f : I → J) (x : J → ℕ) (p : PortCode I) :
    (p.rewire f).read x = p.read (x ∘ f) := by simp [PortCode.rewire,PortCode.read,WidthExpr.rewire_eval]

private theorem route_read (f : I → J) (x : J → ℕ) (r : RouteCode I) :
    (r.rewire f).read x = r.read (x ∘ f) := by simp [RouteCode.rewire,RouteCode.read,port_read,WidthExpr.rewire_eval]

/-- The site's typed record uses the same real numerical operands on every branch. -/
theorem RecordCode.rewire_read (f : I → J) (x : J → ℕ) (r : RecordCode I) :
    (r.rewire f).read x = r.read (x ∘ f) := by
  cases r <;> simp [RecordCode.rewire,RecordCode.read,WidthExpr.rewire_eval,port_read,route_read,
    List.map_map,Function.comp_def]

private theorem port_words (f : I → J) (p : PortCode I) :
    portWords (p.rewire f) = (portWords p).map (WidthExpr.rewire f) := rfl

private theorem route_words (f : I → J) (r : RouteCode I) :
    routeWords (r.rewire f) = (routeWords r).map (WidthExpr.rewire f) := rfl

/-- The tagged packet expressions use the same word ordinal before and after wiring. -/
theorem RecordCode.rewire_words (f : I → J) (r : RecordCode I) :
    (r.rewire f).words = r.words.map (WidthExpr.rewire f) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    simp [RecordCode.rewire,RecordCode.words,List.flatMap_map,List.map_flatMap,port_words,route_words,WidthExpr.rewire]

/-- Counts and each indexed word of the entire physical record stream survive the wiring. -/
theorem tape_rewire (f : I → J) (rs : List (RecordCode I)) :
    tape (rs.map (RecordCode.rewire f)) = (tape rs).map (WidthExpr.rewire f) := by
  simp only [tape,List.length_map,List.map_cons,WidthExpr.rewire,List.flatMap_map,List.map_flatMap]
  congr 1
  exact List.flatMap_congr fun r _ => r.rewire_words f

end Packing.BankPacket

namespace Packing.BankJoint

open BankPacket Crossing Shortening.StaticRows CellSparse Word
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- Fixed record formats in a common operand type for all origin, terminal and
paid sites of a seed. The actual input pin map is the physical bank's own map. -/
noncomputable def commonRows (v : TemplateSite e) : List (RecordCode (Prepared e)) :=
  (rows e first v).map (RecordCode.rewire (pin e v))

/-- Reading common fields produces the real bank's origin, terminal, or paid records. -/
theorem commonRows_read (raw : Raw e → ℕ) (v : TemplateSite e) :
    (commonRows e first v).map (RecordCode.read (word e raw)) = emitted e first raw v := by
  simp [commonRows,emitted,List.map_map,Function.comp_def,RecordCode.rewire_read]

/-- The true bank output ordinal is also the ordinal in the common geometry format. -/
theorem commonRows_tape (v : TemplateSite e) :
    tape (commonRows e first v) = (tape (rows e first v)).map (WidthExpr.rewire (pin e v)) :=
  tape_rewire ..

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryBankPlaced.lean
section

/-! # Compiling the final placement of a frozen heterogeneous bank row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word Inherited CellSparse
open private portWords routeWords from OAI.Computability.BorderVNP.PackedBankPacket
open private rawCode portCode routeCode from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

variable {I : Type*}

/-- The final offsets move the first bit of the port and preserve its internal layout. -/
def PortCode.placed (off : WidthExpr I) (p : PortCode I) : PortCode I :=
  {p with base := .binary .add off p.base}

/-- Both ends of each compact route live in the site's final bit bank. -/
def RouteCode.placed (off : WidthExpr I) (r : RouteCode I) : RouteCode I :=
  {r with original := r.original.placed off,compact := r.compact.placed off}

/-- Shift the cell-local bit addresses and the merged box ID of a frozen record. -/
def RecordCode.placed (off idx : WidthExpr I) : RecordCode I → RecordCode I
  | .zero n w p => .zero n w (p.placed off)
  | .equal n w p q => .equal n w (p.placed off) (q.placed off)
  | .box i b n d => .box (.binary .add idx i) (.binary .add off b) n d
  | .profile n p w h rs => .profile n (p.placed off) w h (rs.map (RouteCode.placed off))

private theorem port_placed (x : I → ℕ) (off : WidthExpr I) (p : PortCode I) :
    (p.placed off).read x = (p.read x).shift (off.eval x) := rfl

private theorem route_placed (x : I → ℕ) (off : WidthExpr I) (r : RouteCode I) :
    (r.placed off).read x = (r.read x).shift (off.eval x) := rfl

/-- Compiling the final placement is exactly the semantic relocation of the frozen row. -/
theorem RecordCode.placed_read (x : I → ℕ) (off idx : WidthExpr I) (r : RecordCode I) :
    (r.placed off idx).read x = ((r.read x).shift (off.eval x)).rebaseBox (idx.eval x) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs => simp [placed,read,Record.shift,Record.rebaseBox,List.map_map,Function.comp_def,port_placed,route_placed]

/-- Each scalar of the marked public history incurs at most one addition at final placement. -/
def moved (off idx : WidthExpr I) : Kind × WidthExpr I → WidthExpr I
  | (.plain,a) => a
  | (.bitAddress,a) => .binary .add off a
  | (.boxID,a) => .binary .add idx a

/-- The scalar address tags are precisely those used by the true physical relocation pass. -/
theorem RecordCode.placed_words (off idx : WidthExpr I) (r : RecordCode I) :
    (r.placed off idx).words = (markedCode r).map (moved off idx) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    have raw (xs : List (WidthExpr I)) : (rawCode xs).map (moved off idx) = xs := by
      simp [rawCode,List.map_map,Function.comp_def,moved]
    have port (z : PortCode I) : (portCode z).map (moved off idx) = portWords (z.placed off) := rfl
    have route (z : RouteCode I) : (routeCode z).map (moved off idx) = routeWords (z.placed off) := rfl
    simp [placed,words,markedCode,List.map_flatMap,List.flatMap_map,raw,port,route,moved]

/-- Only the checked bit and directory prefix words and their resulting sum must fit. -/
theorem moved_fits (x : I → ℕ) (w : ℕ) (off idx : WidthExpr I) (k : Kind) (v : WidthExpr I)
    (a : off.Fits w x) (b : idx.Fits w x) (c : v.Fits w x)
    (total : k.move (off.eval x) (idx.eval x) (v.eval x) < 2^w) :
    (moved off idx (k,v)).Fits w x := by
  cases k with
  | plain => exact c
  | bitAddress => exact ⟨a,c,total⟩
  | boxID => exact ⟨b,c,total⟩

/-- The output gate charge grows by at most two nodes per serialized word
when both final offsets come directly from shared source fields. -/
theorem moved_nodes (off idx : I) (k : Kind) (v : WidthExpr I) :
    (moved (.field off) (.field idx) (k,v)).nodes ≤ v.nodes+2 := by
  cases k <;> simp [moved,WidthExpr.nodes] <;> omega

end Packing.BankPacket

namespace Packing.BankJoint

open BankPacket Crossing Shortening.StaticRows CellSparse Word

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- Operand names for frozen paid sites, together with their two final offsets. -/
abbrev PlacedFields := Bool ⊕ Prepared e

/-- Final sparse record template for a newly born or later retained seed site. -/
noncomputable def placedRowsCode (v : TemplateSite e) : List (RecordCode (PlacedFields e)) :=
  (commonRows e first v).map fun r => (r.rewire Sum.inr).placed (.field (.inl false)) (.field (.inl true))

/-- The only extra operands at final placement are the site's bit and box prefix.
Every origin, terminal and paid record uses its stored one-copy birth fields. -/
theorem placedRowsCode_read (birth : Raw e → ℕ) (off idx : ℕ) (v : TemplateSite e) :
    let x := Sum.elim (fun b => if b then idx else off) (word e birth)
    (placedRowsCode e first v).map (RecordCode.read x) =
      (emitted e first birth v).map fun r => (r.shift off).rebaseBox idx := by
  intro x
  rw [← commonRows_read e first birth v]
  simp [placedRowsCode,List.map_map,Function.comp_def,RecordCode.placed_read,RecordCode.rewire_read,
    WidthExpr.eval,x]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedPlacement.lean
section

/-! # Guard and observation semantics of final site relocation

The final directory points each reachable box reference into the common
one-copy list and adds the site's physical bit offset to each record. A
table whose factor wires are relative to its box keeps the same observation
at the new address. Both the guard and every accepted observation are
transported on arbitrary physical banks, before taking the private sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- Records for one site in the cell packet, with its original box table represented by a subinterval. -/
def Site.placedDirectory (s : Site) (merged : List (List Factor)) (off base : ℕ) : Directory :=
  ⟨merged,s.placedRows off base,[]⟩

/-- The observations accepted by the site's physical records before the cell combines count reports. -/
noncomputable def Site.placedObserve (s : Site) (merged : List (List Factor)) (off base : ℕ) (bank : ℕ → Bool) :
    Option (List (Bool × Option ℕ)) :=
  let d := s.placedDirectory merged off base
  if ∀ r ∈ d.records, r.Valid d.boxes bank then d.observations bank else none

private def shifted (s : Site) (off : ℕ) : Directory := ⟨s.boxes,s.rows.map (Record.shift · off),[]⟩

private theorem placed_eq (s : Site) (merged : List (List Factor)) (off base : ℕ) :
    s.placedDirectory merged off base = (shifted s off).rebaseBoxes merged base := by
  simp [Site.placedDirectory,Site.placedRows,shifted,Directory.rebaseBoxes,List.map_map,Function.comp_def]

private theorem shifted_refs (s : Site) (off : ℕ) (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length) :
    ∀ r ∈ (shifted s off).records, r.BoxRefFits (shifted s off).boxes.length := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  have ok := fit t ht
  cases t <;> exact ok

/-- Physical guards are exactly the old record checks on the subbank at the given offset. -/
theorem Site.placed_valid (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length) (span : base+s.boxes.length ≤ merged.length) (bank : ℕ → Bool) :
    (∀ r ∈ s.placedRows off base, r.Valid merged bank) ↔ ∀ r ∈ s.rows, r.Valid s.boxes (fun j => bank (off+j)) := by
  have hr := Directory.records_valid_rebaseBoxes (shifted s off) merged base bank (shifted_refs s off fit) span
  rw [←placed_eq] at hr
  exact hr.trans (by simp only [shifted,List.forall_mem_map,Record.valid_shift])

private def atOffset (off : ℕ) (o : Occurrence) : Occurrence := {o with offset := off+o.offset}

private theorem shifted_occurrences (s : Site) (off : ℕ) :
    (shifted s off).occurrences = s.directory.occurrences.map (atOffset off) := by
  simp only [shifted,Site.directory,Directory.occurrences,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  cases r with
  | box id base copies stride =>
    simp only [Record.shift,List.map_flatMap,List.map_map,Function.comp_def,atOffset,Nat.add_assoc]
  | _ => rfl

private theorem placed_occurrences (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i []) :
    (s.placedDirectory merged off base).occurrences = s.directory.occurrences.map (atOffset off) := by
  rw [placed_eq,←Directory.blocks_visits,Directory.blocks_rebaseBoxes_of_getD _ _ _ (shifted_refs s off fit) get,
    Directory.blocks_visits,shifted_occurrences]

/-- Every reachable immutable factor is evaluated on its original relative wire list.
Unreferenced boxes need no shift condition. -/
theorem Site.placed_observations (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i [])
    (fixed : ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor) (bank : ℕ → Bool) :
    (s.placedDirectory merged off base).observations bank = s.directory.observations (fun j => bank (off+j)) := by
  unfold Directory.observations
  rw [placed_occurrences s merged off base fit get,List.mapM_map]
  have go (xs : List Occurrence) (h : ∀ o ∈ xs, o.factor.shift off = o.factor) :
      xs.mapM (fun o => o.factor.observe bank (off+o.offset) o.copy) =
      xs.mapM (fun o => o.factor.observe (fun j => bank (off+j)) o.offset o.copy) := by
    induction xs with
    | nil => rfl
    | cons o xs ih =>
      have hr := o.factor.observe_shift off o.offset o.copy bank
      rw [h o List.mem_cons_self] at hr
      simp only [List.mapM_cons,hr,ih (fun x hx => h x (List.mem_cons_of_mem o hx))]
      rfl
  exact go _ fixed

/-- Final relocation preserves rejection, signs, gadget IDs, and their order for every bank. -/
theorem Site.placed_observe (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length) (span : base+s.boxes.length ≤ merged.length)
    (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i [])
    (fixed : ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor) (bank : ℕ → Bool) :
    s.placedObserve merged off base bank = s.observe (fun j => bank (off+j)) := by
  unfold Site.placedObserve Site.observe
  have guards := s.placed_valid merged off base fit span bank
  change (∀ r ∈ (s.placedDirectory merged off base).records, r.Valid (s.placedDirectory merged off base).boxes bank) ↔ _ at guards
  simp only [guards,s.placed_observations merged off base fit get fixed bank]

/-- If the site's finite physical extent contains its own work and input words, summing
the placed observations over its private work gives its intrinsic table value. -/
theorem Site.placed_value {R : Type*} [AddCommMonoid R] (s : Site) (locality : s.Local)
    (merged : List (List Factor)) (off base : ℕ) (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (span : base+s.boxes.length ≤ merged.length) (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i [])
    (fixed : ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) (bank : (Fin s.work → Bool) → ℕ → Bool)
    (extent : ∀ work j, j < s.size → bank work (off+j) = bits work input j) :
    (∑ work, (s.placedObserve merged off base (bank work)).elim 0 weight) = s.value weight input := by
  unfold Site.value
  apply Finset.sum_congr rfl
  intro work _
  rw [s.placed_observe merged off base fit span get fixed]
  exact congrArg (Option.elim · 0 weight) (locality _ _ (extent work))

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedPlacementTies.lean
section

/-! # Final compressed incidence ties in the owning cell

Each persistent site receives one staging slab for its complete finite state.
One contiguous equality per live cable or port binds its incidence region to
the cell's canonical assignment. A loop has one equality, and empty-width
rows are harmless. The ties fix exactly the incidence bits, for arbitrary
choices of all remaining site work bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)

/-- One final binding row per cable or attached argument at a virtual site. -/
abbrev Row (v : N.Site) := Incident N v ⊕ Attached N v

/-- Number of lanes tied by this single final binding row. -/
def width (v : N.Site) : Row N v → ℕ := Sum.elim (fun e => N.width e.val) (fun p => bits p.val)

/-- Persistent site's intrinsic start for the incident word. -/
noncomputable def localStart (v : N.Site) : Row N v → ℕ :=
  Sum.elim (wireStart N edgeID portID v) (portStart N edgeID portID v)

/-- Start of the same physical word in its owning cell's guessed or supplied regions. -/
noncomputable def physicalStart (v : {v : N.Site // cell v = c}) : Row N v.val → ℕ :=
  Sum.elim (wireBase N cell c edgeID portID (fun u => (state u).size) v)
    (portBase N cell c edgeID portID (fun u => (state u).size) v)

private noncomputable abbrev offset (v : {v : N.Site // cell v = c}) :=
  siteBase N cell c siteID (fun u => (state u).size) v

/-- One contiguous equality tying a site's staged word to the real shared cable or port. -/
noncomputable def tie (v : {v : N.Site // cell v = c}) (r : Row N v.val) : Record :=
  .equal 1 (width N v.val r) ⟨offset N cell c siteID state v+(state v.val).work+localStart N edgeID portID v.val r,0,1⟩
    ⟨physicalStart N cell c edgeID portID state v r,0,1⟩

/-- Directory order uses the stable sparse IDs of the cables followed by the stable port IDs. -/
def rowID (v : N.Site) : Row N v ↪ Fin (M+np) :=
  ((((Function.Embedding.subtype _).trans edgeID).sumMap ((Function.Embedding.subtype _).trans portID))).trans finSumFinEquiv.toEmbedding

/-- Live rows at one site, in public ID order. -/
noncomputable def ordered (v : N.Site) : List (Row N v) :=
  let _ := LinearOrder.lift' (rowID N edgeID portID v) (rowID N edgeID portID v).injective
  Finset.univ.sort

/-- Final binding rows for the complete persistent input region. -/
noncomputable def ties (v : {v : N.Site // cell v = c}) : List Record :=
  (ordered N edgeID portID v.val).map (tie N cell c siteID edgeID portID state v)

/-- Each live wire and port has one record, including any empty word. -/
theorem length_ties (v : {v : N.Site // cell v = c}) :
    (ties N cell c siteID edgeID portID state v).length =
    Fintype.card (Incident N v.val) + Fintype.card (Attached N v.val) := by
  simp only [ties,List.length_map,ordered,Finset.length_sort,Finset.card_univ,Fintype.card_sum]

/-- The full width of the binding rows equals the site's complete incoming array. -/
theorem sum_width (v : N.Site) : (∑ r : Row N v, width N v r) = incoming N v := by
  have h := Fintype.card_congr (sourceOrder N (Fintype.equivFin N.Edge).toEmbedding (Fintype.equivFin P).toEmbedding v)
  simp only [InputLane,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] at h
  simpa only [Row,Fintype.sum_sum_type,width,Sum.elim_inl,Sum.elim_inr] using h

private noncomputable def ord (v : N.Site) (r : Row N v) (j : Fin (width N v r)) : Fin (incoming N v) :=
  match r with
  | .inl e => sourceOrder N edgeID portID v (.inl ⟨e,j⟩)
  | .inr p => sourceOrder N edgeID portID v (.inr ⟨p,j⟩)

private theorem ord_val (v : N.Site) (r : Row N v) (j : Fin (width N v r)) :
    (ord N edgeID portID v r j).val = localStart N edgeID portID v r+j.val := by
  rcases r with e|p
  · exact wireOrdinal N edgeID portID v e j
  · exact portOrdinal N edgeID portID v p j

variable (v : {v : N.Site // cell v = c}) (hs : (state v.val).incoming = incoming N v.val)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun u => (state u).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

private abbrev aux := fun u => (state u).size
private noncomputable abbrev bankBits := lookup (bank N cell c (aux N state) g a x)

/-- Incoming vector that the physical assignment presents to the private site. -/
noncomputable def canonical : Fin (incoming N v.val) → Bool :=
  inputWords N edgeID portID v.val (fun e j => (wire N cell c edgeID portID v e j).elim g x)
    (fun p j => x (port N cell c edgeID portID v p j))

/-- Incoming portion of the guessed site slab, in its exact local order. -/
noncomputable def staged (j : Fin (incoming N v.val)) : Bool :=
  siteWords N cell c siteID (aux N state) a v (Fin.natAdd (state v.val).work (Fin.cast hs.symm j))

private theorem physical_at (r : Row N v.val) (j : Fin (width N v.val r)) :
    bankBits N cell c state g a x (physicalStart N cell c edgeID portID state v r+j.val) =
      canonical N cell c edgeID portID v g x (ord N edgeID portID v.val r j) := by
  rcases r with e|p
  · exact (wire_at N cell c edgeID portID (aux N state) g a x v e j).trans
      (inputWords_wire N edgeID portID v.val (fun t k => (wire N cell c edgeID portID v t k).elim g x)
        (fun t k => x (port N cell c edgeID portID v t k)) e j).symm
  · exact (port_at N cell c edgeID portID (aux N state) g a x v p j).trans
      (inputWords_port N edgeID portID v.val (fun t k => (wire N cell c edgeID portID v t k).elim g x)
        (fun t k => x (port N cell c edgeID portID v t k)) p j).symm

private theorem staged_at (r : Row N v.val) (j : Fin (width N v.val r)) :
    bankBits N cell c state g a x (offset N cell c siteID state v+(state v.val).work+localStart N edgeID portID v.val r+j.val) =
    staged N cell c siteID state v hs a (ord N edgeID portID v.val r j) := by
  let z := Fin.natAdd (state v.val).work (Fin.cast hs.symm (ord N edgeID portID v.val r j))
  have loc : z.val = (state v.val).work + (localStart N edgeID portID v.val r+j.val) := by
    change _ + (ord N edgeID portID v.val r j).val = _
    rw [ord_val]
  have atBit := site_at N cell c (aux N state) siteID g a x v z
  rw [loc] at atBit
  change lookup (bank N cell c (aux N state) g a x)
      (siteBase N cell c siteID (aux N state) v+(state v.val).work+localStart N edgeID portID v.val r+j.val) =
      siteWords N cell c siteID (aux N state) a v z
  simpa only [Nat.add_assoc] using atBit

private theorem tie_iff (boxes : List (List Factor)) (r : Row N v.val) :
    (tie N cell c siteID edgeID portID state v r).Valid boxes (bankBits N cell c state g a x) ↔
    ∀ j : Fin (width N v.val r),
      staged N cell c siteID state v hs a (ord N edgeID portID v.val r j) =
      canonical N cell c edgeID portID v g x (ord N edgeID portID v.val r j) := by
  change (∀ i < 1, ∀ j < _, _ = _) ↔ _
  constructor
  · intro valid j
    have eq := valid 0 Nat.zero_lt_one j.val j.isLt
    simp only [Port.atBit,Nat.mul_zero,Nat.add_zero,Nat.mul_one] at eq
    exact (staged_at N cell c siteID edgeID portID state v hs g a x r j).symm.trans
      (eq.trans (physical_at N cell c edgeID portID state v g a x r j))
  · intro valid i _ j hj
    have eq := (staged_at N cell c siteID edgeID portID state v hs g a x r ⟨j,hj⟩).trans
      ((valid ⟨j,hj⟩).trans (physical_at N cell c edgeID portID state v g a x r ⟨j,hj⟩).symm)
    simpa only [Port.atBit,Nat.mul_zero,Nat.add_zero,Nat.mul_one] using eq

/-- Satisfying all final sparse ties is exactly equality of the staged and physical incoming vectors. -/
theorem ties_valid (boxes : List (List Factor)) :
    (∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid boxes (bankBits N cell c state g a x)) ↔
      staged N cell c siteID state v hs a = canonical N cell c edgeID portID v g x := by
  simp only [ties,List.forall_mem_map,ordered,Finset.mem_sort,Finset.mem_univ,true_implies,tie_iff N cell c siteID edgeID portID state v hs g a x]
  constructor
  · intro h
    funext j
    obtain ⟨t,rfl⟩ := (sourceOrder N edgeID portID v.val).surjective j
    rcases t with ⟨e,k⟩|⟨p,k⟩
    · exact h (.inl e) k
    · exact h (.inr p) k
  · intro h r j
    exact congrFun h _

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSubdivisionSlices.lean
section

/-! # Exact incidence intervals at a retained site of a wire subdivision

A former source reads hop zero; a destination reads the last hop. When a
subdivided loop returns to its source, the old table's single word comes from
hop zero. Equality relays test all adjacent hops separately. Exterior ports
keep their original attachments. One whole-word interval per nonempty input
binds the old sparse tape to the corresponding new physical lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Placement
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site)
local notation "G" => N.subdivide route

/-- Source-first endpoint choice of the subdivided local table, including self-loops. -/
noncomputable def endpoint (e : Incident N v) : Incident G (.inl v) :=
  if h : N.src e.val = v then ⟨⟨e.val,0⟩,Or.inl (congrArg Sum.inl h)⟩
  else ⟨⟨e.val,Fin.last _⟩,Or.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩

omit [Fintype P] in
/-- The subdivided table always reads a word of exactly the old width. -/
@[simp] theorem endpoint_width (e : Incident N v) : (G).width (endpoint N route v e).val = N.width e.val := by
  unfold endpoint
  split <;> rfl

/-- An exterior port keeps its old name and attaches to the retained source site. -/
def attached (p : Attached N v) : Attached G (.inl v) := ⟨p.val,congrArg Sum.inl p.property⟩

/-- The actual new incident word used by the prior site table. -/
noncomputable def nextRow : Row N v → Row G (.inl v) :=
  Sum.map (endpoint N route v) (attached N route v)

variable (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- One physical copy from a chosen endpoint word into its old site-local input slot. -/
noncomputable def slice (r : Row N v) : Slice :=
  ⟨localStart N oldID portID v r,localStart G newID portID (.inl v) (nextRow N route v r),width N v r⟩

/-- The public rows are emitted in source ID order. Empty old words consume no records. -/
noncomputable def cuts : List Slice :=
  ((ordered N oldID portID v).filter fun r => decide (0 < width N v r)).map (slice N route v oldID newID portID)

/-- The location of each old input bit in the newly presented incidence array. -/
noncomputable def nextLane : InputLane N v → InputLane G (.inl v)
  | .inl ⟨e,j⟩ => .inl ⟨endpoint N route v e,Fin.cast (endpoint_width N route v e).symm j⟩
  | .inr ⟨p,j⟩ => .inr ⟨attached N route v p,j⟩

/-- Project the subdivided incidence vector onto the old source-first table input. -/
noncomputable def read : Fin (incoming N v) → Fin (incoming G (.inl v)) :=
  sourceOrder G newID portID (.inl v) ∘ nextLane N route v ∘ (sourceOrder N oldID portID v).symm

private theorem limits (r : Row N v) :
    (slice N route v oldID newID portID r).oldStart+width N v r ≤ incoming N v ∧
    (slice N route v oldID newID portID r).newStart+width N v r ≤ incoming G (.inl v) := by
  cases r with
  | inl e =>
    refine ⟨wireEnd_le N oldID portID v e,?_⟩
    change wireStart G newID portID (.inl v) (endpoint N route v e) + N.width e.val ≤ _
    rw [←endpoint_width N route v e]
    exact wireEnd_le G newID portID (.inl v) (endpoint N route v e)
  | inr p =>
    exact ⟨portEnd_le N oldID portID v p,portEnd_le G newID portID (.inl v) (attached N route v p)⟩

private theorem lane (r : Row N v) (j : Fin (width N v r)) :
    ∃ k : Fin (incoming N v), k.val = (slice N route v oldID newID portID r).oldStart+j.val ∧
      (read N route v oldID newID portID k).val = (slice N route v oldID newID portID r).newStart+j.val := by
  cases r with
  | inl e =>
    refine ⟨sourceOrder N oldID portID v (.inl ⟨e,j⟩),wireOrdinal N oldID portID v e j,?_⟩
    simp only [read,Function.comp_apply,Equiv.symm_apply_apply,nextLane]
    exact wireOrdinal G newID portID (.inl v) (endpoint N route v e) _
  | inr p =>
    refine ⟨sourceOrder N oldID portID v (.inr ⟨p,j⟩),portOrdinal N oldID portID v p j,?_⟩
    simp only [read,Function.comp_apply,Equiv.symm_apply_apply,nextLane]
    exact portOrdinal G newID portID (.inl v) (attached N route v p) j

private theorem has_cut (r : Row N v) (positive : 0 < width N v r) :
    slice N route v oldID newID portID r ∈ cuts N route v oldID newID portID := by
  apply List.mem_map.mpr ⟨r,?_,rfl⟩
  apply List.mem_filter.mpr
  exact ⟨by simp [ordered],decide_eq_true positive⟩

/-- The sparse whole-word rows cover exactly the canonical reading of every old bit. -/
theorem covers : Covers (incoming N v) (incoming G (.inl v)) (cuts N route v oldID newID portID)
    (read N route v oldID newID portID) := by
  refine { oldFit := ?old, newFit := ?new, agrees := ?agrees, covers := ?covers }
  case old =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact (limits N route v oldID newID portID r).1
  case new =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact (limits N route v oldID newID portID r).2
  case agrees =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    intro j
    obtain ⟨k,ho,hn⟩ := lane N route v oldID newID portID r j
    exact (congrArg (fun t => (read N route v oldID newID portID t).val) (Fin.ext ho).symm).trans hn
  case covers =>
    intro k
    obtain ⟨a,rfl⟩ := (sourceOrder N oldID portID v).surjective k
    rcases a with ⟨e,j⟩ | ⟨p,j⟩
    · exact ⟨_,has_cut N route v oldID newID portID (.inl e) (Nat.zero_lt_of_lt j.isLt),j,
        (wireOrdinal N oldID portID v e j).symm⟩
    · exact ⟨_,has_cut N route v oldID newID portID (.inr p) (Nat.zero_lt_of_lt j.isLt),j,
        (portOrdinal N oldID portID v p j).symm⟩

/-- One record per nonempty old incidence, independent of each represented word's width. -/
theorem cuts_count : (cuts N route v oldID newID portID).length ≤
    Fintype.card (Incident N v)+Fintype.card (Attached N v) := by
  simp only [cuts,List.length_map]
  exact (List.length_filter_le ..).trans_eq (by simp [ordered,Row])

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedTieFields.lean
section

/-! # Numeric fields of the installed final incidence ties

Both half-open intervals of a tie fit the physical assignment bank. The
proof uses the ends of the allocated words, including a zero-width word at
the very end of its region. The finite row IDs determine ordering only.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
    (v : {v : N.Site // cell v = c})

/-- The physical cable or port word ends within the owning cell's three allocated regions. -/
theorem physicalStart_end_le (r : Row N v.val) :
    physicalStart N cell c edgeID portID state v r + width N v.val r ≤
      guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c := by
  let aux := fun u => (state u).size
  cases r with
  | inl e =>
    change wireBase N cell c edgeID portID aux v e + N.width e.val ≤
      externalBase N cell c aux + suppliedSize N cell c
    unfold wireBase
    split
    · apply (CellSlabs.end_le_capacity _ _ _).trans
      change guessedSize N cell c ≤ guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c
      omega
    · rw [Nat.add_assoc]
      exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _
  | inr p =>
    change portBase N cell c edgeID portID aux v p + bits p.val ≤
      externalBase N cell c aux + suppliedSize N cell c
    rw [portBase,Nat.add_assoc]
    exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

/-- The staged copy of the row ends within the site's actual allocated slab. -/
theorem stagedStart_end_le (hin : (state v.val).incoming = incoming N v.val) (r : Row N v.val) :
    siteBase N cell c siteID (fun u => (state u).size) v + (state v.val).work +
      localStart N edgeID portID v.val r + width N v.val r ≤
      guessedSize N cell c + siteSize N cell c (fun u => (state u).size) := by
  have localEnd : localStart N edgeID portID v.val r + width N v.val r ≤ incoming N v.val := by
    cases r with
    | inl e => exact wireEnd_le N edgeID portID v.val e
    | inr p => exact portEnd_le N edgeID portID v.val p
  have h := siteBase_fits N cell c siteID (fun u => (state u).size) v
  change siteBase N cell c siteID (fun u => (state u).size) v + ((state v.val).work+(state v.val).incoming) ≤ _ at h
  rw [hin] at h
  omega

/-- All numeric guard fields of one installed equality are bounded by the bank
length plus one. The extra one also covers the unit lane stride when the bank is empty. -/
theorem tie_guardBound (hin : (state v.val).incoming = incoming N v.val) (r : Row N v.val) :
    (tie N cell c siteID edgeID portID state v r).GuardBound
      (guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c + 1) := by
  have hl := stagedStart_end_le N cell c siteID edgeID portID state v hin r
  have hr := physicalStart_end_le N cell c edgeID portID state v r
  let U := guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c + 1
  change 1 ≤ U ∧ width N v.val r ≤ U ∧
    (siteBase N cell c siteID (fun u => (state u).size) v+(state v.val).work+localStart N edgeID portID v.val r ≤ U ∧
      0 ≤ U ∧ 1 ≤ U) ∧ (physicalStart N cell c edgeID portID state v r ≤ U ∧ 0 ≤ U ∧ 1 ≤ U)
  dsimp only [U]
  omega

/-- Every installed final tie satisfies the compact guard bound, in its actual public row order. -/
theorem ties_guardBound (hin : (state v.val).incoming = incoming N v.val) (r : Record)
    (hr : r ∈ ties N cell c siteID edgeID portID state v) :
    r.GuardBound (guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c + 1) := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hr
  exact tie_guardBound N cell c siteID edgeID portID state v hin row

/-- The full transported fields of every final binding record satisfy the same local bound. -/
theorem ties_recordFields (hin : (state v.val).incoming = incoming N v.val) (r : Record)
    (hr : r ∈ ties N cell c siteID edgeID portID state v) :
    Packet.RecordFields r (guessedSize N cell c + siteSize N cell c (fun u => (state u).size) +
      suppliedSize N cell c + 1) := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨tie_guardBound N cell c siteID edgeID portID state v hin row,trivial⟩

/-- The transported equality has nine scalar fields regardless of its width and base addresses. -/
theorem ties_record_length (r : Record) (hr : r ∈ ties N cell c siteID edgeID portID state v) :
    (Packet.record r).length = 9 := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hr
  rfl

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedPlacementSum.lean
section

/-! # Eliminating the final canonical incidence staging

For each assignment of the cell's internal wires, the sparse ties force one
incidence word vector at each site. Its earlier private work remains free.
The packed cell-wide staging sum therefore factors into the actual private
site sums, with all multiplicities and weights retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical

private def extent (s : Site) (z : Fin s.size → Bool) (j : ℕ) : Bool :=
  if h : j < s.size then z ⟨j,h⟩ else false

private noncomputable def slabValue {R : Type*} [Zero R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) (z : Fin s.size → Bool) : R :=
  if (fun j => z (Fin.natAdd s.work j)) = input then (s.observe (extent s z)).elim 0 weight else 0

private theorem sum_slab {R : Type*} [AddCommMonoid R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) :
    (∑ z, slabValue s weight input z) = s.value weight input := by
  have split : (∑ z : Fin s.size → Bool, slabValue s weight input z) =
      ∑ gx : (Fin s.work → Bool) × (Fin s.incoming → Bool), slabValue s weight input (Fin.append gx.1 gx.2) :=
    ((Fin.appendEquiv (α := Bool) s.work s.incoming).sum_comp (slabValue s weight input)).symm
  rw [split,Fintype.sum_prod_type]
  unfold Site.value
  apply Finset.sum_congr rfl
  intro g _
  have h (x : Fin s.incoming → Bool) : slabValue s weight input (Fin.append g x) =
      if x = input then (s.observe (bits g x)).elim 0 weight else 0 := by
    unfold slabValue
    rw [show (fun j => Fin.append g x (Fin.natAdd s.work j)) = x from funext (Fin.append_right g x)]
    rfl
  change (∑ x, slabValue s weight input (Fin.append g x)) = _
  simp_rw [h]
  simp

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
variable {R : Type*} [CommSemiring R] (weight : N.Site → List (Bool × Option ℕ) → R)
    (merged : List (List Factor)) (base : N.Site → ℕ) (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

private abbrev sizes := fun v => (state v).size
private noncomputable abbrev address (v : {v : N.Site // cell v = c}) := siteBase N cell c siteID (sizes N state) v

/-- Contribution of a physically located site program and all of its final binding rows on the cell bank. -/
noncomputable def siteFactor (v : {v : N.Site // cell v = c}) (a : Fin (siteSize N cell c (sizes N state)) → Bool) : R :=
  let bankBits := lookup (bank N cell c (sizes N state) g a x)
  if ∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged bankBits then
    ((state v.val).placedObserve merged (address N cell c siteID state v) (base v.val) bankBits).elim 0 (weight v.val)
  else 0

variable (hs : ∀ v, (state v).incoming = incoming N v) (loc : ∀ v, (state v).Local)
    (fit : ∀ v r, r ∈ (state v).rows → r.BoxRefFits (state v).boxes.length)
    (span : ∀ v : {v : N.Site // cell v = c}, base v.val + (state v.val).boxes.length ≤ merged.length)
    (get : ∀ v : {v : N.Site // cell v = c}, ∀ j < (state v.val).boxes.length,
      merged.getD (base v.val+j) [] = (state v.val).boxes.getD j [])
    (fixed : ∀ v : {v : N.Site // cell v = c}, ∀ o ∈ (state v.val).directory.occurrences,
      o.factor.shift (address N cell c siteID state v) = o.factor)

private noncomputable abbrev expected (v : {v : N.Site // cell v = c}) :=
  canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val)

include loc fit span get fixed in
private theorem siteFactor_eq (v : {v : N.Site // cell v = c}) (a : Fin (siteSize N cell c (sizes N state)) → Bool) :
    siteFactor N cell c siteID edgeID portID state weight merged base g x v a =
    slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v)
      (siteWords N cell c siteID (sizes N state) a v) := by
  let s := state v.val
  let z := siteWords N cell c siteID (sizes N state) a v
  let off := address N cell c siteID state v
  let bankBits := lookup (bank N cell c (sizes N state) g a x)
  have guards : (∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged bankBits) ↔
      (fun j => z (Fin.natAdd s.work j)) = expected N cell c edgeID portID state g x hs v := by
    refine (ties_valid N cell c siteID edgeID portID state v (hs v.val) g a x merged).trans ?_
    constructor
    · intro eq
      funext j
      exact congrFun eq (Fin.cast (hs v.val) j)
    · intro eq
      funext j
      exact congrFun eq (Fin.cast (hs v.val).symm j)
  have value_eq : s.placedObserve merged off (base v.val) bankBits = s.observe (extent s z) := by
    rw [s.placed_observe merged off (base v.val) (fit v.val) (span v) (get v) (fixed v) bankBits]
    apply loc v.val
    intro j hj
    rw [extent,dite_eq_left hj]
    exact site_at N cell c (sizes N state) siteID g a x v ⟨j,hj⟩
  unfold siteFactor slabValue
  exact if_congr guards (congrArg (Option.elim · 0 (weight v.val)) value_eq) rfl

set_option maxHeartbeats 900000 in
include loc fit span get fixed in
/-- Eliminating all final staging guesses yields exactly the tensor's local product
for this cell, with the shared internal wire assignment held fixed. -/
theorem sum_siteFactor (table : N.Tables R)
    (models : ∀ v, (state v).Models N edgeID portID v (hs v) (weight v) table) :
    (∑ a, ∏ v : {v : N.Site // cell v = c},
      siteFactor N cell c siteID edgeID portID state weight merged base g x v a) =
    CellAddresses.factor N cell c edgeID portID table g x := by
  let term := fun z : ∀ v : {v : N.Site // cell v = c}, Fin ((state v.val).size) → Bool =>
    ∏ v, slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v) (z v)
  calc
    _ = ∑ a, term (siteWords N cell c siteID (sizes N state) a) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.prod_congr rfl; intro v _
      exact siteFactor_eq N cell c siteID edgeID portID state weight merged base g x hs loc fit span get fixed v a
    _ = ∑ z, term z := (siteWords N cell c siteID (sizes N state)).sum_comp term
    _ = ∏ v : {v : N.Site // cell v = c}, ∑ z : Fin ((state v.val).size) → Bool,
        slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v) z :=
      (Fintype.prod_sum (fun (v : {v : N.Site // cell v = c}) z =>
        slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v) z)).symm
    _ = CellAddresses.factor N cell c edgeID portID table g x := by
      unfold CellAddresses.factor
      apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      intro v _
      exact (sum_slab (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v)).trans
        (models v.val (fun e j => (wire N cell c edgeID portID v e j).elim g x) (fun p j => x (port N cell c edgeID portID v p j)))

include loc fit span get fixed in
/-- The complete sum of the physically relocated programs and their sparse bindings is
the contracted cell tensor on its actual crossing words and attached exterior ports. -/
theorem sum_cell [Fintype C] [DecidableEq C]
    (position : C → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1}) (table : N.Tables R)
    (models : ∀ v, (state v).Models N edgeID portID v (hs v) (weight v) table)
    (w : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (args : ∀ u : {u : P // cell (N.attach u) = c}, Fin (bits u.val) → Bool) :
    let values : ∀ u : Supplied N cell c, Fin (suppliedWidth N cell c u) → Bool := fun u =>
      match u with | .inl e => w e | .inr p => args p
    let x := (suppliedWords N cell c edgeID portID).symm values
    (∑ g, ∑ a, ∏ v : {v : N.Site // cell v = c},
      siteFactor N cell c siteID edgeID portID state weight merged base g x v a) =
    N.cellTables cell position table c w args := by
  intro values x
  refine (Finset.sum_congr rfl (fun g _ => ?_)).trans (sum_factor N cell c edgeID portID position table w args)
  refine Eq.trans ?_ (sum_siteFactor N cell c siteID edgeID portID state
    weight merged base g x hs loc fit span get fixed table models)
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentScan.lean
section

/-! # Sparse right-to-left coalescing of adjacent physical intervals

Only the first two slots of a suffix are updated. The whole older suffix
passes through on its existing wires, so each new position charges one
two-fragment circuit regardless of the number of physical lanes it spans.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

variable {w n : ℕ} (p : Frame (Bool × Column w) (Bool × Column w))
local notation3 "Joint" => Pin (n+2) w ⊕ Pin (n+1) w

private def pairInput (z : Bool × Column w) : Joint :=
  if z.1 then .inr (0,z.2) else .inl (0,z.2)

private def deliver (z : Pin (n+2) w) : Joint ⊕ (Bool × Column w) :=
  Fin.cases (.inr (false,z.2))
    (fun i => Fin.cases (.inr (true,z.2)) (fun k => .inl (.inr (k.succ,z.2))) i) z.1

/-- Add one raw fragment at the left of a previously coalesced physical suffix. -/
noncomputable def advance (prior : Frame (Pin (n+1) w) (Pin (n+1) w)) :
    Frame (Pin (n+2) w) (Pin (n+2) w) :=
  let past := prior.subst (Frame.initial (fun z : Pin (n+1) w => (z.1.succ,z.2)))
  let edge := p.subst (Frame.initial (pairInput (n := n)))
  (edge.withInput.select deliver).subst past.withInput

/-- Each physical sparse position charges one pair of interval headers. -/
noncomputable def scan : (n : ℕ) → Frame (Pin n w) (Pin n w)
  | 0 => Frame.initial id
  | 1 => Frame.initial id
  | n+2 => advance p (scan (n+1))

/-- The coalescing pass uses at most one local pair circuit per reserved fragment. -/
theorem scan_size (n : ℕ) : (scan p n).size ≤ n*p.size := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    cases n with
    | zero => simp [scan]
    | succ n =>
      calc
        _ = (scan p (n+1)).size+p.size := by simp only [scan,advance,Frame.subst_size,Frame.initial_size,
          Frame.select_size,Frame.withInput_size,Nat.zero_add]
        _ ≤ (n+1)*p.size+p.size := Nat.add_le_add_right ih _
        _ = _ := (Nat.succ_mul (n+1) p.size).symm

/-- Remove the leftmost physical slot by fixed input wiring. -/
def tail (x : Pin (n+1) w → Bool) : Pin n w → Bool := fun z => x (z.1.succ,z.2)

/-- The decoded chronological input splits at the first reserved slot. -/
theorem list_cons (x : Pin (n+1) w → Bool) :
    list x = (read (fun j => x (0,j))).toList ++ list (tail x) := by
  simp only [list,List.finRange_succ,List.filterMap_cons,List.filterMap_map,Function.comp_def]
  cases h : x (0,.inl false) <;> simp [active,read,h,tail,parse] <;> rfl

private def input (x : Pin (n+2) w → Bool) (y : Pin (n+1) w → Bool) : Bool × Column w → Bool :=
  fun z => if z.1 then y (0,z.2) else x (0,z.2)

private theorem advance_bit (prior : Frame (Pin (n+1) w) (Pin (n+1) w)) (x : Pin (n+2) w → Bool) :
    let y := prior.eval (tail x)
    let joined := p.eval (input x y)
    ∀ i : Fin (n+2), ∀ j, (advance p prior).eval x (i,j) =
      Fin.cases (joined (false,j)) (fun k => Fin.cases (joined (true,j)) (fun r => y (r.succ,j)) k) i := by
  intro y joined i j
  let f := prior.subst (Frame.initial (fun z : Pin (n+1) w => (z.1.succ,z.2)))
  have prev (r : Pin (n+1) w) : f.eval x r = y r := by
    have eqn : (Frame.initial (fun z : Pin (n+1) w => (z.1.succ,z.2))).eval x = tail x :=
      funext (Frame.initial_eval _ _)
    exact (Frame.subst_eval ..).trans (congrArg (fun a => prior.eval a r) eqn)
  have dat : (Frame.initial (pairInput (w := w) (n := n))).eval (f.withInput.eval x) = input x y := by
    funext z
    rcases z with ⟨b,j⟩
    cases b <;> simp [pairInput,input,Frame.initial_eval,prev]
  have bit (b : Bool) : (p.subst (Frame.initial (pairInput (n := n)))).eval (f.withInput.eval x) (b,j) =
      joined (b,j) := by rw [Frame.subst_eval,dat]
  rw [advance,Frame.subst_eval]
  change ((p.subst (Frame.initial (pairInput (n := n)))).withInput.select deliver).eval (f.withInput.eval x) (i,j) = _
  induction i using Fin.cases with
  | zero => simpa only [deliver,Fin.cases_zero,Frame.select_eval,Frame.withInput_eval_inr] using bit false
  | succ i =>
    induction i using Fin.cases with
    | zero => simpa only [deliver,Fin.cases_succ,Fin.cases_zero,Frame.select_eval,Frame.withInput_eval_inr] using bit true
    | succ r => simpa only [deliver,Fin.cases_succ,Frame.select_eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr] using prev (r.succ,j)

/-- True sparse rows occupy a prefix of the sorted physical array. -/
def Compact {n w : ℕ} (x : Pin n w → Bool) : Prop :=
  ∀ i j : Fin n, i ≤ j → active x j = true → active x i = true

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentScanImage.lean
section

/-! # Exact chronological image of the sparse physical coalescing circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork


variable {w n : ℕ} (p : Frame (Bool × Column w) (Bool × Column w))

private theorem list_mem (x : Pin n w → Bool) (i : Fin n) {a : Parsed}
    (ha : a ∈ read (fun j => x (i,j))) : a ∈ list x := by
  apply List.mem_filterMap.mpr
  exact ⟨i,List.mem_finRange i,ha⟩

private theorem no_rows (x : Pin (n+1) w → Bool) (hc : Compact x) (h : active x 0 = false) : list x = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro i _
  have dead : active x i = false := by
    by_contra! live
    exact Bool.noConfusion (h.symm.trans (hc 0 i (Fin.zero_le _) (Bool.eq_true_of_not_eq_false live)))
  simp only [dead,Bool.false_eq_true,ite_false]

private theorem tail_compact (x : Pin (n+1) w → Bool) (hc : Compact x) : Compact (tail x) :=
  fun i j h => hc i.succ j.succ (Fin.succ_le_succ_iff.mpr h)

private theorem absorb_front (a b : Option Parsed) : (absorb a b).1.isSome = a.isSome := by
  cases a <;> cases b <;> simp [absorb,apply_ite Prod.fst,apply_ite Option.isSome]

private theorem absorb_list (a b : Option Parsed) (rest : List Parsed) (empty : b=none → rest=[]) :
    (absorb a b).1.toList ++ ((absorb a b).2.toList ++ rest) =
      a.elim (b.toList ++ rest) (fun r => prepend r (b.toList ++ rest)) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rw [empty rfl]; rfl
    | some b => by_cases h : a.compatible b <;> simp [absorb,prepend,h]

private theorem read_flag (x : Column w → Bool) : (read x).isSome = x (.inl false) := by
  cases h : x (.inl false) <;> simp [read,h]

private theorem identity_eval (x : Pin n w → Bool) : (Frame.initial (id : Pin n w → _)).eval x = x :=
  funext (Frame.initial_eval _ _)

/-- Every enabled output is one maximal run, in the old-lane order of the sorted
positive source, and the first source position is retained whenever it is live. -/
theorem scan_state (hp : PairSpec p) (n : ℕ) (x : Pin n w → Bool) (hc : Compact x)
    (fit : ∀ a ∈ list x, a.Fits w) :
    list ((scan p n).eval x) = coalesce (list x) ∧
      ∀ i : Fin n, i.val = 0 → active ((scan p n).eval x) i = active x i := by
  induction n with
  | zero => exact ⟨rfl,fun i => i.elim0⟩
  | succ n ih =>
    cases n with
    | zero =>
      rw [scan,identity_eval]
      refine ⟨?_,fun _ _ => rfl⟩
      rw [list_cons]
      change _ ++ [] = coalesce (_ ++ [])
      cases read (fun j => x (0,j)) <;> rfl
    | succ n =>
      let xx := tail x
      let y := (scan p (n+1)).eval xx
      let z := (scan p (n+2)).eval x
      let u := input x y
      let a := read (fun j => x (0,j))
      let b := read (fun j => y (0,j))
      have priorImage := ih xx (tail_compact x hc) (fun r hr => fit r (list_cons x ▸ List.mem_append_right _ hr))
      have raw : (∀ k : Bool, ∀ t ∈ read (fun j => u (k,j)), t.Fits w) := by
        rintro (_|_) t h
        · exact fit t (list_mem x 0 h)
        · exact coalesce_fits (fun r hr => fit r (list_cons x ▸ List.mem_append_right _ hr)) t
            (priorImage.1 ▸ list_mem y 0 h)
      have update := hp u raw
      have same := advance_bit p (scan p (n+1)) x
      have left : (fun j => z (0,j)) = (fun j => p.eval u (false,j)) :=
        funext (same 0)
      have right : (fun j => z ((0 : Fin (n+1)).succ,j)) = (fun j => p.eval u (true,j)) :=
        funext (same (0 : Fin (n+1)).succ)
      have later : tail (tail z) = tail y := by
        funext q
        exact same q.1.succ.succ q.2
      have pairEq : (read (fun j => z (0,j)),read (fun j => (tail z) (0,j))) = absorb a b := by
        change (read (fun j => z (0,j)),read (fun j => z ((0 : Fin (n+1)).succ,j))) = _
        rw [left,right]
        exact update
      have lh : read (fun j => z (0,j)) = (absorb a b).1 := congrArg Prod.fst pairEq
      have rh : read (fun j => (tail z) (0,j)) = (absorb a b).2 := congrArg Prod.snd pairEq
      have head : active z 0 = active x 0 := by
        simpa only [a,read_flag,active] using (congrArg Option.isSome (congrArg Prod.fst pairEq)).trans (absorb_front a b)
      have vacant (h : b=none) : list (tail y) = [] := by
        have first : active xx 0 = false := by
          have val := congrArg Option.isSome h
          rw [←priorImage.2 0 rfl]
          exact (read_flag (fun j => y (0,j))).symm.trans val
        have noneLeft := no_rows xx (tail_compact x hc) first
        have nil : list y = [] := priorImage.1.trans ((congrArg coalesce noneLeft).trans rfl)
        rw [list_cons] at nil
        exact (List.append_eq_nil_iff.mp nil).2
      refine ⟨?_,?_⟩
      · change list z = _
        rw [list_cons z,list_cons (tail z),later,lh,rh,
          absorb_list a b (list (tail y)) vacant]
        rw [show b.toList ++ list (tail y) = list y from (list_cons y).symm,show list y = coalesce (list xx) from priorImage.1,list_cons x]
        cases aeq : read (fun j => x (0,j)) <;> simp [a,aeq,xx,coalesce]
      · intro i hi
        have eqn : i = 0 := Fin.ext hi
        exact eqn ▸ head

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end
