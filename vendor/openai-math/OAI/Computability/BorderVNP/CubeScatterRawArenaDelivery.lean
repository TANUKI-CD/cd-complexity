-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalReadback
import OAI.Computability.BorderVNP.BranchCurveComponentField
import OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation
import OAI.Computability.BorderVNP.PackedSewnTileFragments
import OAI.Computability.BorderVNP.CubeScatterRawCopy
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.PackedBottomScalarWiring
import OAI.Computability.BorderVNP.PackedCompleteInnerHistory
import OAI.Computability.BorderVNP.DiagonalCubeNetwork
import OAI.Computability.BorderVNP.BranchChartIndependent
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection
import OAI.Computability.BorderVNP.DiagonalPhysicalMeanOwner
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.PackedGridPadding
import OAI.Computability.BorderVNP.DiagonalSignedPublicationPins
import OAI.Computability.BorderVNP.RoutingISAScheduleClockLocalRoles
import OAI.Computability.BorderVNP.CubeTeamRowCoverage
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.RoutingISATableProof
import OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows
import OAI.Computability.BorderVNP.CubeScatterTransmissionInventory

-- OAI/Computability/BorderVNP/CubePhysicalNativeAssignments.lean
section

/-! # Reconstructing one physical cube path from routed payloads and staged private cell bits

A cell's flat private vector consists of internal cable lanes followed by the site's
staging slabs. Once the delivered exterior data and internal cables are known, the
passing staging checks fix each of the latter words. Combining this bijection with the
selector-dependent division of cube payloads leaves exactly one full assignment per path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Cube.Scatter.Assignment
open scoped BigOperators Classical

variable {D m vMax : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} (N : Network D P bits)
    (cell : N.Site → Cell) (edgeID : N.Edge ↪ Fin m) (siteID : N.Site ↪ Fin vMax) (aux : N.Site → ℕ)

/-- The internal-wire part of the actual flat choice vector of a cell. -/
noncomputable def privateWires (c : Cell) (raw : Fin (externalBase N cell c aux) → Bool) :
    Fin (guessedSize N cell c) → Bool := fun i => raw (Fin.castAdd (siteSize N cell c aux) i)

/-- The site-staging part of the same choice vector. -/
noncomputable def privateStaging (c : Cell) (raw : Fin (externalBase N cell c aux) → Bool) :
    Fin (siteSize N cell c aux) → Bool := fun i => raw (Fin.natAdd (guessedSize N cell c) i)

@[simp] private theorem privateWires_append (c : Cell) (g : Fin (guessedSize N cell c) → Bool)
    (st : Fin (siteSize N cell c aux) → Bool) : privateWires N cell aux c (Fin.append g st) = g := by
  funext i
  exact Fin.append_left ..

@[simp] private theorem privateStaging_append (c : Cell) (g : Fin (guessedSize N cell c) → Bool)
    (st : Fin (siteSize N cell c aux) → Bool) : privateStaging N cell aux c (Fin.append g st) = st := by
  funext i
  exact Fin.append_right ..

/-- Site staging words required for this fixed outside data and choice of internal wires. -/
abbrev Expected := (c : Cell) → (Fin (guessedSize N cell c) → Bool) →
  ∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool

/-- The flat native private wires accepted by the site staging checks, before filtering
by the actual arithmetic and Boolean local table entries. -/
abbrev Staged (expected : Expected N cell aux) :=
  {raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool // ∀ c,
    siteWords N cell c siteID aux (privateStaging N cell aux c (raw c)) =
      expected c (privateWires N cell aux c (raw c))}

/-- The staged physical private vectors and the internal edge assignments are in
bijection for this outside data. Both directions use the actual slab index maps. -/
noncomputable def insideEquiv (expected : Expected N cell aux) :
    Staged N cell siteID aux expected ≃ ((c : Cell) → N.InsideAssignment cell c) where
  toFun z c := guessedWords N cell c edgeID (privateWires N cell aux c (z.val c))
  invFun inside := ⟨fun c => let wire := (guessedWords N cell c edgeID).symm (inside c)
    Fin.append wire ((siteWords N cell c siteID aux).symm (expected c wire)),by
      intro c
      simp⟩
  left_inv z := by
    apply Subtype.ext
    funext c i
    simp only [Equiv.symm_apply_apply]
    have he := (siteWords N cell c siteID aux).symm_apply_eq.mpr (z.property c).symm
    cases i using Fin.addCases with
    | left i => simp [privateWires,Fin.append_left]
    | right i => rw [Fin.append_right,he]; rfl
  right_inv inside := by
    funext c
    simp

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Cell]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

/-- The public cube selectors followed by the actual shared and team-private payload
indices. The assignment of symbols to teams can depend on the entire selector tuple. -/
abbrev Routed := (u : Packet n d blocks → Selector n K h) × Choices b s u (chosen b s u) (owners u)

/-- Physical chronological assignment space after fixing the outer epoch and bottom-grid
choices: routed packet data first, then one flat, correctly staged private vector per cell. -/
abbrev ChoicesWithCells (expected : Routed (b := b) (s := s) owners → Expected N cell aux) :=
  (q : Routed (b := b) (s := s) owners) × Staged N cell siteID aux (expected q)

/-- Every reconstructed physical path has exactly one set of routed choices and correctly
staged private cell bits, and conversely. The exterior term and team owners are read from
its own selectors. -/
noncomputable def pathEquiv (expected : Routed (b := b) (s := s) owners → Expected N cell aux) :
    ChoicesWithCells N cell siteID aux owners expected ≃ Path N cell n d blocks b h K s := by
  let e : ChoicesWithCells N cell siteID aux owners expected ≃
      AdaptiveDistributedPath N cell n d blocks b h K s owners :=
    { toFun z := (insideEquiv N cell edgeID siteID aux (expected z.1) z.2,z.1)
      invFun z := ⟨z.2,(insideEquiv N cell edgeID siteID aux (expected z.2)).symm z.1⟩
      left_inv := fun ⟨q,z⟩ => by simp
      right_inv := fun ⟨inside,q⟩ => by simp }
  exact e.trans (adaptivePathEquiv N cell n d blocks b h K s owners).symm

omit [DecidableEq Cell] in
/-- Reindex the signed sum on the actual staged-wire choice space by all physical
paths, carrying arbitrary further path-dependent tally or residue factors along. -/
theorem sum_paths {A : Type*} [AddCommMonoid A] (expected : Routed (b := b) (s := s) owners → Expected N cell aux)
    [Fintype (ChoicesWithCells N cell siteID aux owners expected)]
    [Fintype (Path N cell n d blocks b h K s)] (f : Path N cell n d blocks b h K s → A) :
    (∑ z : ChoicesWithCells N cell siteID aux owners expected,
      f (pathEquiv N cell edgeID siteID aux owners expected z)) = ∑ a, f a :=
  (pathEquiv N cell edgeID siteID aux owners expected).sum_comp f

variable {Hidden : Type*}

/-- The original bottom-grid choices are read from actual flat private vectors before
the remaining staging words are checked against the appropriate completion. -/
abbrev CheckedCells (expected : Hidden → Routed (b := b) (s := s) owners → Expected N cell aux)
    (extract : Routed (b := b) (s := s) owners → ((c : Cell) → Fin (externalBase N cell c aux) → Bool) → Hidden) :=
  (q : Routed (b := b) (s := s) owners) × {raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool //
    ∀ c, siteWords N cell c siteID aux (privateStaging N cell aux c (raw c)) =
      expected (extract q raw) q c (privateWires N cell aux c (raw c))}

/-- Factoring out the independent bottom-grid witnesses is a bijection whenever their
bits can be recovered from the actual completed private slabs. Thus the native ordering
of selector, routed bits and private cell guesses yields one bottom witness and one
physical path, with no duplicate completions. -/
noncomputable def checkedPathEquiv
    (expected : Hidden → Routed (b := b) (s := s) owners → Expected N cell aux)
    (extract : Routed (b := b) (s := s) owners → ((c : Cell) → Fin (externalBase N cell c aux) → Bool) → Hidden)
    (recovered : ∀ q z (raw : Staged N cell siteID aux (expected z q)), extract q raw.val = z) :
    CheckedCells N cell siteID aux owners expected extract ≃ (Hidden × Path N cell n d blocks b h K s) := by
  let recover : CheckedCells N cell siteID aux owners expected extract ≃
      (Σ z, ChoicesWithCells N cell siteID aux owners (expected z)) :=
    { toFun := fun ⟨q,raw⟩ => ⟨extract q raw.val,q,raw.val,raw.property⟩
      invFun := fun ⟨z,q,raw⟩ => ⟨q,raw.val,by
        rw [recovered q z raw]
        exact raw.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨z,q,⟨raw,stage⟩⟩
        have eq : extract q raw = z := recovered q z ⟨raw,stage⟩
        subst z
        rfl }
  exact (recover.trans (Equiv.sigmaCongrRight fun z => pathEquiv N cell edgeID siteID aux owners (expected z))).trans
    (Equiv.sigmaEquivProd Hidden (Path N cell n d blocks b h K s))

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCubeRawTapes.lean
section

/-! # Actual selector-dependent routed payloads and flat private cell work bits

The flat private vector of each cell starts with its internal cables and
then carries all inherited work slabs. These slabs include every underlying
bottom choice and every value tested by the stored sparse directory. Reading
them at their numbered site intervals is inverse to constructing the raw
private vector, before any field value or sign has been discarded.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldSiteDirectory

open Crossing Packing.CellAddresses BorderVNP.Cube BorderVNP.Cube.Physical Physical.NativeAssignments
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {D m teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)
  (siteID : N.Site ↪ Fin m)
  (owners : (Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) →
    Fin L.alphabet → Fin teams)

/-- The true size of each inherited work slab. -/
abbrev workWidth (v : N.Site) := (S.site v).work

/-- Every bit of the actual flat private region of each cell. -/
abbrev FlatWork := ∀ c : L.Cell, Fin (externalBase N L.cell c S.workWidth) → Bool

/-- Read the unique inherited work word at its real local site interval. -/
noncomputable def workOfFlat (raw : S.FlatWork L) : S.Work := fun v =>
  siteWords N L.cell (L.cell v) siteID S.workWidth
    (privateStaging N L.cell S.workWidth (L.cell v) (raw (L.cell v))) ⟨v,rfl⟩

/-- In each cell the private suffix of the real tape recovers all its
sites' private work vectors at their physical slab offsets. -/
theorem workOfFlat_cell (raw : S.FlatWork L) (c : L.Cell) (v : {v : N.Site // L.cell v = c}) :
    S.workOfFlat L siteID raw v.val =
    siteWords N L.cell c siteID S.workWidth (privateStaging N L.cell S.workWidth c (raw c)) v := by
  rcases v with ⟨v,hv⟩
  subst c
  rfl

/-- One assignment of the actual shared and co-located payload lanes and
one independent physical work vector per cell. -/
abbrev RoutedRaw :=
  Routed (b := L.bitWidth) (s := L.supply) owners × S.FlatWork L

/-- The entire raw field evaluator choice space is the product of the
original site work vectors and all independently assigned post-cube bits. -/
noncomputable def routedRawEquiv : S.RoutedRaw L owners ≃ (S.Work × L.Path) := by
  let expected (work : S.Work) (_ : Routed (b := L.bitWidth) (s := L.supply) owners) :
      Expected N L.cell S.workWidth := fun _ _ v => work v.val
  let extract (_ : Routed (b := L.bitWidth) (s := L.supply) owners) (raw : S.FlatWork L) :=
    S.workOfFlat L siteID raw
  let checked : S.RoutedRaw L owners ≃ CheckedCells N L.cell siteID S.workWidth owners expected extract :=
    { toFun := fun ⟨q,raw⟩ => ⟨q,raw,fun c => funext (fun v => (S.workOfFlat_cell L siteID raw c v).symm)⟩
      invFun := fun ⟨q,raw⟩ => ⟨q,raw.val⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply checked.trans
  apply NativeAssignments.checkedPathEquiv N L.cell S.edgeID siteID S.workWidth owners expected extract
  intro q work raw
  funext v
  exact congrFun (raw.property (L.cell v)) ⟨v,rfl⟩

private theorem sum_prod_explicit {A B K : Type*} [AddCommMonoid K]
    (a : Fintype A) (b : Fintype B) (c : Fintype (A × B)) (f : A × B → K) :
    (∑ i ∈ @Finset.univ A a, ∑ j ∈ @Finset.univ B b, f (i,j)) =
      ∑ v ∈ @Finset.univ (A × B) c, f v := by
  let := a
  let := b
  refine (Fintype.sum_prod_type f).symm.trans ?_
  exact congrArg (fun inst : Fintype (A × B) => ∑ v ∈ @Finset.univ _ inst, f v)
    (Subsingleton.elim _ c)

/-- The sum over actual flat local private vectors and selector-dependent
payloads equals the field tensor on all independently supplied port values. -/
theorem value_eq_raw_sum (x : Ports bits) :
    N.value T x = ∑ raw : S.RoutedRaw L owners,
      let a := S.routedRawEquiv L siteID owners raw
      S.pathValue L x a.2 a.1 := by
  rw [L.value_eq_sum T x]
  calc
    (∑ a : L.Path, L.weight T x a) =
        ∑ a : L.Path, ∑ work : S.Work, S.pathValue L x a work :=
      Finset.sum_congr rfl (fun a _ => S.weight_eq_sum L x a)
    _ = ∑ work : S.Work, ∑ a : L.Path, S.pathValue L x a work := Finset.sum_comm
    _ = ∑ p : S.Work × L.Path, S.pathValue L x p.2 p.1 := sum_prod_explicit _ _ _ (fun p : S.Work × L.Path => S.pathValue L x p.2 p.1)
    _ = _ := ((S.routedRawEquiv L siteID owners).sum_comp (fun p => S.pathValue L x p.2 p.1)).symm

end FiniteDiagonal.FieldSiteDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterTransmissionRouted.lean
section

/-! # The complete native transmission and private tapes of a routed cube

The received data includes one checked declaration and the selector prefix
and crossing suffix of every strict row. Those prefixes fix the tuple of
selectors, hence also its greedy owners and the lengths of all their private
tapes. Every accepted collection of words has one routed physical assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment.Routed

open Physical Physical.NativeAssignments

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

/-- The three physically observable components of a routed execution. -/
@[ext] structure Words (n d : ℕ) (Team : Type*) where
  /-- Public grouping coordinate and all claimed directional widths. -/
  declaration : LengthDeclaration n d
  /-- Each entire shared raw list, including its selector prefix. -/
  shared : Symbols d → List Bool
  /-- The private chronological bits of each executing team. -/
  tapes : Team → List Bool

/-- The true public lengths and least minimizing grouping coordinate of this selector tuple. -/
def trueDeclaration (b s : ℕ) (u : Packet n d blocks → Selector n K h) : LengthDeclaration n d :=
  (chosen b s u,subtotals itemRow (crossCount b s u) (chosen b s u))

/-- Encoding the full declaration, selector-bearing shared transmission and
all chronological team tapes of one routed assignment. -/
noncomputable def encode (q : NativeAssignments.Routed (b := b) (s := s) owners) : Words n d Team :=
  let i := chosen b s q.1
  let words := nativeWordsEquiv b s q.1 i (owners q.1) q.2
  ⟨trueDeclaration b s q.1,fun pair => commonSelectors q.1 i pair ++ (words.1 pair).val,
    fun t => (words.2 t).val⟩

/-- The mathematical payload read from the native declaration and full shared words. -/
def physicalShared (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    DeclaredShared blocks b h K s (trueDeclaration b s q.1) :=
  ⟨⟨q.1,(passesLengths_iff ..).mpr rfl⟩,fun _ => rowCrossValue (supplies q.2) (fun z => lookup q.2 (.inl z))⟩

/-- Encoding uses exactly the physical selector and active crossing bits in every received row. -/
theorem encode_shared (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    (encode owners q).shared = sharedWords (trueDeclaration b s q.1) (physicalShared owners q) := by
  funext pair
  exact congrArg (commonSelectors q.1 (chosen b s q.1) pair ++ ·)
    ((nativeWordsEquiv_shared q.2 pair).trans (commonCrossings_eq_keys ..))

/-- Checking the widths of the private words takes place after decoding the entire selector-bearing common input. -/
structure Accepts (b s : ℕ) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (words : Words n d Team) : Prop where
  /-- Native selector bounds, row lengths and declaration checks on all shared words. -/
  common : AcceptsShared blocks b h K s words.declaration words.shared
  /-- Actual private tape lengths in the dispatcher order of the unique decoded selectors. -/
  sizes : ∀ a : DeclaredShared blocks b h K s words.declaration, sharedWords words.declaration a = words.shared →
    ∀ t, (words.tapes t).length = (teamPrivateKeys b s a.1.val words.declaration.1 (owners a.1.val) t).length

/-- Physical encoding passes the real decoder and the team-tape length checks. -/
theorem encode_accepts (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    Accepts b s owners (encode owners q) := by
  have he := encode_shared owners q
  have pass := sharedWords_accept _ (physicalShared owners q)
  constructor
  · exact he ▸ pass
  · intro a ha t
    have unique := (sharedWords_iff _ _).mp pass
    have eq := unique.unique (ha.trans he) (show sharedWords _ (physicalShared owners q) = _ from rfl)
    subst a
    exact (((nativeWordsEquiv b s q.1 (chosen b s q.1) (owners q.1)) q.2).2 t).property

private theorem native_injective : Function.Injective (encode (b := b) (s := s) owners) := by
  rintro ⟨u,f⟩ ⟨v,g⟩ eq
  have hd : trueDeclaration b s u = trueDeclaration b s v := congrArg Words.declaration eq
  have hi := congrArg Prod.fst hd
  change chosen b s u = chosen b s v at hi
  have raw := congrArg Words.shared eq
  have prefixes (pair : Symbols d) : commonSelectors u (chosen b s u) pair = commonSelectors v (chosen b s u) pair := by
    let width := rowSelectorBits n d blocks K h (chosen b s u) (Sym2.mk pair.val.1 pair.val.2)
    have left : (commonSelectors u (chosen b s u) pair).length = width := commonSelectors_length ..
    have right : (commonSelectors v (chosen b s v) pair).length = width := by rw [← hi]; exact commonSelectors_length ..
    have bits := congrArg (List.take width) (congrFun raw pair)
    change (commonSelectors u (chosen b s u) pair ++ _).take width =
      (commonSelectors v (chosen b s v) pair ++ _).take width at bits
    have take {x y : List Bool} (hx : x.length = width) : (x++y).take width = x := hx ▸ List.take_append_length
    exact (take left).symm.trans (bits.trans ((take right).trans (congrArg (fun j => commonSelectors v j pair) hi.symm)))
  have uv := commonSelectors_injective (chosen b s u) prefixes
  subst v
  congr 1
  apply (nativeWordsEquiv b s u (chosen b s u) (owners u)).injective
  apply Prod.ext
  · funext pair
    apply Subtype.ext
    exact List.append_cancel_left (congrFun raw pair)
  · funext t
    exact Subtype.ext (congrFun (congrArg Words.tapes eq) t)

/-- A valid declaration with complete native lists and arbitrary proper-length
private tapes decodes to exactly one routed assignment, with the correct
selector-dependent owners even when both sides of a row are co-owned. -/
theorem accepts_iff_existsUnique (words : Words n d Team) :
    Accepts b s owners words ↔ ∃! q : NativeAssignments.Routed (b := b) (s := s) owners, encode owners q = words := by
  constructor
  · rcases words with ⟨decl,raw,tapes⟩
    intro ok
    obtain ⟨⟨⟨u,pass⟩,pay⟩,emit,_⟩ := (sharedWords_iff _ _).mp ok.common
    have canonical : decl = trueDeclaration b s u := (passesLengths_iff ..).mp pass
    subst decl
    let i := chosen b s u
    let cross : StrictCrossWords b s u i := fun p => rowCrossEquiv b s u i p (pay p)
    let localWords : TeamPrivateWords b s u i (owners u) :=
      fun t => ⟨tapes t,ok.sizes ⟨⟨u,pass⟩,pay⟩ emit t⟩
    let e := nativeWordsEquiv b s u i (owners u)
    let f := e.symm (cross,localWords)
    have ef : e f = (cross,localWords) := e.apply_symm_apply _
    have enc : encode owners (⟨u,f⟩ : NativeAssignments.Routed owners) =
        (⟨trueDeclaration b s u,raw,tapes⟩ : Words n d Team) := by
      apply Words.ext
      · rfl
      · funext p
        change commonSelectors u i p ++ ((e f).1 p).val = raw p
        rw [ef]
        exact congrFun emit p
      · funext t
        change ((e f).2 t).val = tapes t
        rw [ef]
    exact ⟨⟨u,f⟩,enc,fun q hq => native_injective owners (hq.trans enc.symm)⟩
  · rintro ⟨q,rfl,_⟩
    exact encode_accepts owners q

/-- Exact replacement of the routed first coordinate of the native cell evaluator
by the actual valid common transmissions and independent team tapes. -/
noncomputable def wordsEquiv (b s : ℕ) :
    NativeAssignments.Routed (b := b) (s := s) owners ≃ {z : Words n d Team // Accepts b s owners z} := by
  apply Equiv.ofBijective (fun q => ⟨encode owners q,encode_accepts owners q⟩)
  constructor
  · exact fun _ _ he => native_injective owners (congrArg Subtype.val he)
  · intro z
    obtain ⟨q,eq,_⟩ := (accepts_iff_existsUnique owners z.val).mp z.property
    exact ⟨q,Subtype.ext eq⟩

end Cube.Scatter.Assignment.Routed

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterTransmissionRoutedDispatch.lean
section

/-! # Reading the complete routed transmission in the native callback order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment.Routed

open Physical Physical.NativeAssignments

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
variable (code : Team ↪ ℕ) (layouts : Team → TeamRowPrepare.Layout) (packetBase singleBase : Team → ℕ)

/-- Chronological private word consumed by the native row dispatcher for this team. -/
def dispatchWord (q : NativeAssignments.Routed (b := b) (s := s) owners) (t : Team) : List Bool :=
  TeamRows.choices (layouts t) (TeamRows.wordOwner (code ∘ owners q.1))
    ((bankData q.2 (packetBase t) (singleBase t)).privateTapeAt (layouts t))

/-- The raw private part of the complete encoding equals the literal physical callback tape. -/
theorem encode_tapes (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    (encode owners q).tapes = dispatchWord owners code layouts packetBase singleBase q := by
  funext t
  exact nativeWordsEquiv_teamRows code q.2 t (layouts t) (dims t) (ids t) (packetBase t) (singleBase t)

/-- Literal observation of an execution at the common transmission and all private callback tapes. -/
def Realizes (q : NativeAssignments.Routed (b := b) (s := s) owners) (z : Words n d Team) : Prop :=
  trueDeclaration b s q.1 = z.declaration ∧
    sharedWords (trueDeclaration b s q.1) (physicalShared owners q) = z.shared ∧
    dispatchWord owners code layouts packetBase singleBase q = z.tapes

/-- Replacing the semantic coordinates by the exact row streams gives the same observable record. -/
theorem realizes_iff (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (q : NativeAssignments.Routed (b := b) (s := s) owners) (z : Words n d Team) :
    Realizes owners code layouts packetBase singleBase q z ↔ encode owners q = z := by
  rw [Realizes,← encode_shared owners q,← encode_tapes owners code layouts packetBase singleBase dims ids q]
  change ((encode owners q).declaration = z.declaration ∧ _) ↔ _
  exact (Words.ext_iff (x := encode owners q) (y := z)).symm

/-- There is exactly one full routed assignment realizing the native shared
transmissions and actual private callbacks of a valid collection of tapes. -/
theorem accepts_iff_unique_dispatch (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (z : Words n d Team) :
    Accepts b s owners z ↔ ∃! q, Realizes (b := b) (s := s) owners code layouts packetBase singleBase q z := by
  simp_rw [realizes_iff owners code layouts packetBase singleBase dims ids]
  exact accepts_iff_existsUnique owners z

/-- The inverse of the complete tape bijection gives the actual physical streams
and private callbacks and uniquely determines the routed evaluator input. -/
theorem recovered_dispatch (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (z : {z : Words n d Team // Accepts b s owners z}) :
    let q := (wordsEquiv owners b s).symm z
    Realizes owners code layouts packetBase singleBase q z.val ∧
      ∀ q', Realizes owners code layouts packetBase singleBase q' z.val → q' = q := by
  intro q
  have eq : encode owners q = z.val := congrArg Subtype.val ((wordsEquiv owners b s).apply_symm_apply z)
  have ok := (realizes_iff owners code layouts packetBase singleBase dims ids q z.val).mpr eq
  exact ⟨ok,fun q' hq' => ((accepts_iff_unique_dispatch owners code layouts packetBase singleBase dims ids z.val).mp
    z.property).unique hq' ok⟩

/-- A raw broadcast whose decoded coordinate and dense rows supply a valid
transmission is the canonical binary broadcast of the recovered selectors. -/
theorem recovered_broadcast (z : {z : Words n d Team // Accepts b s owners z})
    (raw : Broadcast n d (declarationCap n d blocks b h s))
    (axis : readCode _ raw.1 = z.val.declaration.1.val)
    (rows : ∀ pair j, readCode _ (raw.2 pair j) = z.val.declaration.2 pair j) :
    let q := (wordsEquiv owners b s).symm z
    raw = broadcast b s q.1 := by
  intro q
  have eq : encode owners q = z.val := congrArg Subtype.val ((wordsEquiv owners b s).apply_symm_apply z)
  have decl : trueDeclaration b s q.1 = z.val.declaration := congrArg Words.declaration eq
  apply (passesBroadcast_iff ..).mp
  refine ⟨z.val.declaration.1,axis,?_⟩
  apply (passesLengths_iff ..).mpr
  change (z.val.declaration.1,fun pair j => readCode _ (raw.2 pair j)) = trueDeclaration b s q.1
  rw [decl]
  exact Prod.ext rfl (funext fun pair => funext (rows pair))

/-- A single decoded shared payload suffices to check the lengths of arbitrary
private tapes. Uniqueness of the common decoder transfers those lengths to
every possible witness in the definition of acceptance. -/
theorem accepts_of_decoded (z : Words n d Team) (a : DeclaredShared blocks b h K s z.declaration)
    (emits : sharedWords z.declaration a = z.shared)
    (sizes : ∀ t, (z.tapes t).length =
      (teamPrivateKeys b s a.1.val z.declaration.1 (owners a.1.val) t).length) : Accepts b s owners z := by
  have pass := emits ▸ sharedWords_accept z.declaration a
  refine ⟨pass,?_⟩
  intro a' emits' t
  have same := ((sharedWords_iff z.declaration z.shared).mp pass).unique emits' emits
  exact same ▸ sizes t

private theorem decoded_selector (q : NativeAssignments.Routed (b := b) (s := s) owners) {decl : LengthDeclaration n d}
    (a : DeclaredShared blocks b h K s decl) (declaration : decl = trueDeclaration b s q.1)
    (emits : sharedWords decl a = (encode owners q).shared) : a.1.val = q.1 := by
  subst decl
  have ok := sharedWords_accept _ (physicalShared owners q)
  have same := ((sharedWords_iff _ _).mp ok).unique (emits.trans (encode_shared owners q)) rfl
  exact congrArg (fun x => x.1.val) same

/-- An actual common decoder result and arbitrary proper-length private words
force exactly one complete routed assignment. Its selector tuple is precisely
the one decoded from the returned common RAM lists. -/
theorem unique_dispatch_of_decoded (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (z : Words n d Team) (a : DeclaredShared blocks b h K s z.declaration)
    (emits : sharedWords z.declaration a = z.shared)
    (sizes : ∀ t, (z.tapes t).length =
      (teamPrivateKeys b s a.1.val z.declaration.1 (owners a.1.val) t).length) :
    ∃! q : NativeAssignments.Routed (b := b) (s := s) owners, q.1 = a.1.val ∧
      Realizes owners code layouts packetBase singleBase q z := by
  have ok := accepts_of_decoded owners z a emits sizes
  obtain ⟨q,real,unique⟩ := (accepts_iff_unique_dispatch owners code layouts packetBase singleBase dims ids z).mp ok
  have eq := (realizes_iff owners code layouts packetBase singleBase dims ids q z).mp real
  have sel := decoded_selector owners q a real.1.symm (emits.trans (congrArg Words.shared eq).symm)
  exact ⟨q,⟨sel.symm,real⟩,fun q' hq' => unique q' hq'.2⟩

end Cube.Scatter.Assignment.Routed

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFundedRawOwner.lean
section

/-! # The registered owner on the exact routed declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open BorderVNP.Cube Physical Scatter.Assignment

variable {n d blocks b h K s R cells : ℕ} {A : Type*} [Fintype A]
    {label : Fin cells → Label (n+1) d} {recv : A → Fin cells} {amount : A → ℕ}
    {decl : LengthDeclaration n d}

local notation3 (prettyPrint := false) "owns" =>
  greedyOwner (blocks:=blocks) (K:=K) (h:=h) R b s label recv amount

/-- Each original cell lies in the allocated range. The native owner selected
by its decoded label is the greedy owner of the routed selector's chosen axis
when the advertised declaration is the one spelled by that route. -/
theorem fundedOwnerOfRoute {q : NativeAssignments.Routed (b:=b) (s:=s) owns}
    (matched : (Routed.encode owns q).declaration=decl) (c : Fin cells) :
    (if hc : c.val<cells then
      TeamNative.owner R (declarationWeight blocks b K h decl label recv amount) (label ⟨c.val,hc⟩ decl.1).val
     else 0).val = (owns q.1 (label c (chosen b s q.1))).val := by
  simp only [dite_eq_left c.isLt,Fin.eta]
  have same : Routed.trueDeclaration b s q.1 = decl := matched
  exact (congrArg (fun d' : LengthDeclaration n d =>
    (TeamNative.owner R (declarationWeight blocks b K h d' label recv amount) (label c d'.1).val).val) same).symm

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalBottomExtraction.lean
section

/-! # Extracting bottom-grid private choices from true staged physical cell vectors

Each original bottom copy keeps its independent fine-wire bits at the front of its
private slab. The final stage may place many such copies at one host site. Their
addresses use the actual source offset, copy ordinal and one-copy stride.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports
open scoped Classical

variable {D m siteMax n d blocks b h K s : ℕ} {P : Type*} {bits : P → ℕ}
    {Cell : Type} [DecidableEq Cell] (N : Network D P bits) (cell : N.Site → Cell)
    (siteID : N.Site ↪ Fin siteMax) (aux : N.Site → ℕ)

/-- Location of a bottom bundle inside the retained auxiliary bank of an actual final site. -/
structure BottomLocation (slab : Slab) (copies : ℕ) where
  /-- Final host of the inherited original site. -/
  site : N.Site
  /-- First bit of the packed original copies in the site's final staging bank. -/
  offset : ℕ
  /-- All copies fit the declared site-local interval. -/
  fits : offset + copies*slab.stride ≤ aux site

variable {slab : Slab} {copies : ℕ}

/-- Physical site-local address of the selected original copy and one-copy bit. -/
def BottomLocation.lane (p : BottomLocation N aux slab copies) (i : Fin copies) (j : Fin slab.stride) :
    Fin (aux p.site) :=
  ⟨p.offset+(finProdFinEquiv (i,j)).val,(Nat.add_lt_add_left (finProdFinEquiv (i,j)).isLt _).trans_le p.fits⟩

/-- Read a complete original bottom copy from its true site slot in the flat private
vector of its current host cell. -/
noncomputable def BottomLocation.read (p : BottomLocation N aux slab copies)
    (raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool) (i : Fin copies) : Fin slab.stride → Bool :=
  fun j => siteWords N cell (cell p.site) siteID aux
    (privateStaging N cell aux (cell p.site) (raw (cell p.site))) ⟨p.site,rfl⟩ (BottomLocation.lane N aux p i j)

variable {Team : Type*} {J : Type*} (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slabs : J → Slab) (mult : J → ℕ)

/-- The independent original within-cell wire choices in every bottom copy. -/
abbrev BottomChoices := (j : J) → Fin (mult j) → Fin (slabs j).guessed → Bool

variable (locations : ∀ _q : Routed (b := b) (s := s) owners, ∀ j, BottomLocation N aux (slabs j) (mult j))

/-- Decode every original fine-wire choice from the actual physical bank, independently
of any field values of the selected table entries. -/
noncomputable def extractBottom (q : Routed (b := b) (s := s) owners)
    (raw : (c : Cell) → Fin (externalBase N cell c aux) → Bool) : BottomChoices slabs mult :=
  fun j i => (slabs j).extractGuess (BottomLocation.read N cell siteID aux (locations q j) raw i)

variable (expected : BottomChoices slabs mult → Routed (b := b) (s := s) owners → Expected N cell aux)

/-- The inherited stage retains the one-copy original completion at the true location.
Only the non-guess fields can depend on the supplied data, input pins and use flags. -/
def BottomImages : Prop :=
  ∀ z q j i (g : Fin (guessedSize N cell (cell (locations q j).site)) → Bool),
    ∃ supplied incoming use, ∀ k,
      expected z q (cell (locations q j).site) g ⟨(locations q j).site,rfl⟩ (BottomLocation.lane N aux (locations q j) i k) =
        (slabs j).complete (z j i) supplied incoming use k

omit [DecidableEq Cell] in
/-- The actual decoder is a left inverse for the staged choices of every bottom bundle.
The rest of the current site bank may contain additional inherited data. -/
theorem recover_bottom (images : BottomImages N cell aux owners slabs mult locations expected)
    (q : Routed (b := b) (s := s) owners) (z : BottomChoices slabs mult)
    (raw : Staged N cell siteID aux (expected z q)) :
    extractBottom N cell siteID aux owners slabs mult locations q raw.val = z := by
  funext j i
  let p := locations q j
  let g := privateWires N cell aux (cell p.site) (raw.val (cell p.site))
  obtain ⟨u,x,r,body⟩ := images z q j i g
  have atSite := raw.property (cell p.site)
  have read : BottomLocation.read N cell siteID aux p raw.val i = (slabs j).complete (z j i) u x r := by
    funext k
    exact (congrFun (congrFun atSite ⟨p.site,rfl⟩) (BottomLocation.lane N aux p i k)).trans (body k)
  change (slabs j).extractGuess (BottomLocation.read N cell siteID aux p raw.val i) = z j i
  rw [read,Slab.extract_complete]

/-- Reindex native selectors, routed payloads and all complete private vectors by the
actual bottom-grid witnesses and cube path. No abstract decoder or assumed inverse
is required once the final site banks contain the true bottom-copy images. -/
noncomputable def bottomPathEquiv (edgeID : N.Edge ↪ Fin m)
    (images : BottomImages N cell aux owners slabs mult locations expected) :
    CheckedCells N cell siteID aux owners expected (extractBottom N cell siteID aux owners slabs mult locations) ≃
      (BottomChoices slabs mult × Path N cell n d blocks b h K s) :=
  checkedPathEquiv N cell edgeID siteID aux owners expected (extractBottom N cell siteID aux owners slabs mult locations)
    (recover_bottom N cell siteID aux owners slabs mult locations expected images)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedMergedEnds.lean
section

/-! # Merged cell readback on the independently opened cube endpoints

The external vector orders the source end, destination end and exterior
port lanes of this cell. Combining it with the true raw work choice gives
the sparse private contribution on the original network, even when the two
opened packet ends differ. The installed physical tape uses the forced
incidence words, and the checker reads its count operands on that tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open CellSparse CellAddresses Crossing Cube.Physical Cube.Physical.NativeAssignments
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} [DecidableEq C] (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)

variable (ports : Ports bits) (ends : Bool → LiveBit N cell → Bool)

private noncomputable def delivered (u : Supplied N cell c) : Fin (suppliedWidth N cell c u) → Bool :=
  match u with
  | .inl e => fun j => ends (decide (cell (N.src e.val.val) ≠ c)) ⟨e.val,j⟩
  | .inr p => ports p.val

/-- Flatten all independently delivered cable endpoints and external ports into the cell's supplied order. -/
noncomputable def endSupply : Fin (suppliedSize N cell c) → Bool :=
  (suppliedWords N cell c edgeID portID).symm (delivered N cell c ports ends)

/-- The per-cell raw vector comprises the original internal cables and only the prior site work bits. -/
abbrev RawWork := ∀ c, Fin (externalBase N cell c (fun u => (state u).work)) → Bool

variable (raw : RawWork N cell state)

private noncomputable abbrev wires (v : C) := privateWires N cell (fun u => (state u).work) v (raw v)

/-- The original shared internal cable values extracted at the exact finite cell addresses. -/
noncomputable def insideOfRaw (v : C) : N.InsideAssignment cell v := guessedWords N cell v edgeID (wires N cell state raw v)

/-- All original per-site choices from the raw work part of this cell. -/
noncomputable def workOfRaw : Work N cell c state :=
  siteWords N cell c siteID (fun u => (state u).work)
    (privateStaging N cell (fun u => (state u).work) c (raw c))

private theorem supplied_at (u : Supplied N cell c) (j : Fin (suppliedWidth N cell c u)) :
    endSupply N cell c edgeID portID ports ends (suppliedOrdinal N cell c edgeID portID u j) =
      delivered N cell c ports ends u j :=
  congrFun (congrFun ((suppliedWords N cell c edgeID portID).apply_symm_apply (delivered N cell c ports ends)) u) j

private theorem wire_ends (v : {v : N.Site // cell v = c}) (e : Incident N v.val) (j : Fin (N.width e.val)) :
    (wire N cell c edgeID portID v e j).elim (wires N cell state raw c) (endSupply N cell c edgeID portID ports ends) =
      siteWord N cell v.val e (insideOfRaw N cell edgeID state raw) ends j := by
  by_cases hc : cell (N.src e.val) = cell (N.dst e.val)
  · have hsrc : cell (N.src e.val) = c := by
      rcases e.property with h|h
      · exact (congrArg cell h).trans v.property
      · exact hc.trans ((congrArg cell h).trans v.property)
    have transport (f : N.Edge) (c' : C) (h : cell (N.src f) = c') (same : cell (N.src f) = cell (N.dst f)) (k : Fin (N.width f)) :
        insideOfRaw N cell edgeID state raw c' ⟨f,h,same.symm.trans h⟩ k =
        insideOfRaw N cell edgeID state raw (cell (N.src f)) ⟨f,rfl,same.symm⟩ k := by subst c'; rfl
    simp only [wire,siteWord,dite_eq_left hc]
    exact transport e.val c hsrc hc j
  · have dir : cell (N.src e.val) ≠ c ↔ N.src e.val ≠ v.val := by
      constructor
      · intro h he; exact h ((congrArg cell he).trans v.property)
      · intro h he
        rcases e.property with hit|hit
        · exact h hit
        · exact hc (he.trans ((congrArg cell hit).trans v.property).symm)
    simp only [wire,siteWord,dite_eq_right hc,Sum.elim_inr]
    have hr := supplied_at N cell c edgeID portID ports ends (.inl ⟨⟨e.val,hc⟩,
      e.property.imp (fun h => (congrArg cell h).trans v.property) (fun h => (congrArg cell h).trans v.property)⟩) j
    exact hr.trans (congrArg (fun b => ends b ⟨⟨e.val,hc⟩,j⟩) (Bool.decide_congr dir))

/-- The true packed local input vector agrees with the original site's independent
source/destination read at every incidence ordinal. -/
theorem canonical_ends (v : {v : N.Site // cell v = c}) :
    canonical N cell c edgeID portID v (wires N cell state raw c) (endSupply N cell c edgeID portID ports ends) =
    inputWords N edgeID portID v.val (fun e => siteWord N cell v.val e (insideOfRaw N cell edgeID state raw) ends)
      (fun p => ports p.val) := by
  unfold canonical
  congr 1
  · funext e j
    exact wire_ends N cell c edgeID portID state ports ends raw v e j
  · funext p j
    exact supplied_at N cell c edgeID portID ports ends (.inr ⟨p.val,(congrArg cell p.property).trans v.property⟩) j

variable {K : Type*} [Field K] [Fintype K] (hs : ∀ v, (state v).incoming = incoming N v)
    (loc : ∀ v, (state v).Local) (schema : ∀ v, (state v).Schema) (relative : ∀ v, (state v).RelativeBoxes)

include loc schema relative in
/-- Full signed packet/scanner result on the installed version of every actual raw work
tape, with independently routed cube ends and the real supplied exterior port bits. -/
theorem checked_raw (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool) :
    let g := wires N cell state raw c
    let x := endSupply N cell c edgeID portID ports ends
    let work := workOfRaw N cell c siteID state raw
    let a := install N cell c siteID edgeID portID state hs g x work
    let b := lookup (bank N cell c (fun v => (state v).size) g a x ++ tail)
    let D := packet N cell c siteID edgeID portID state reports
    MergeField.checked D b values = if MergeField.Matches D b then
      ∏ v : {v : N.Site // cell v = c},
        ((state v.val).observe (Inherited.bits (work v) (fun j => inputWords N edgeID portID v.val
          (fun e => siteWord N cell v.val e (insideOfRaw N cell edgeID state raw) ends)
          (fun p => ports p.val) (Fin.cast (hs v.val) j)))).elim 0 (fieldWeight (FieldPowers.entry values))
      else 0 := by
  intro g x work a b D
  have eq := checked_install N cell c siteID edgeID portID state hs loc schema relative g x reports values tail work
  refine eq.trans (if_congr Iff.rfl (Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun v _ => ?_)) rfl)
  have h := canonical_ends N cell c edgeID portID state ports ends raw v
  exact congrArg (fun f : Fin (incoming N v.val) → Bool =>
    ((state v.val).observe (Inherited.bits (work v) (f ∘ Fin.cast (hs v.val)))).elim 0 (fieldWeight (FieldPowers.entry values))) h

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPhysicalPassGuard.lean
section

/-! # Native zero-padding and original site checks for a physical cube path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries
open scoped Classical BigOperators

variable {n d blocks b h K s D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} {Param Gadget : Type*}
    [Fintype Cell] [DecidableEq Cell] (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget))
    (ports : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- The two real endpoint pins on all padded physical slots, including
every unused slot of the common packet capacity. -/
def Path.Pins (a : Path N cell n d blocks b h K s) : Prop :=
  ∀ i ∉ Set.range slot, readEnd a.2.1 a.2.2.1 false i = false ∧ readEnd a.2.1 a.2.2.1 true i = false

/-- The physical path's tagged guard consists exactly of all native
padding pins and all original site checks. Each selected cube table
address is a passing scalar occurrence, irrespective of its field value. -/
theorem pathTag_nonzero_iff (a : Path N cell n d blocks b h K s) :
    pathTag N cell slot tags ports pos a ≠ 0 ↔ Path.Pins N cell slot a ∧
      ∀ v, tags v (pathEdges slot a v) (fun p => ports p.val) ≠ 0 := by
  unfold pathTag globalEntry
  have cubes : ∏ i, assignmentEntry (packetNetwork D b s (a.2.2.2.1 i))
      (packetTables (fun p => gadget (Param:=Param) (pos i p)) D (a.2.2.2.1 i))
      (a.2.2.2.2 i) (a.2.2.1 i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    exact WithZero.coe_ne_zero
  rw [mul_ne_zero_iff]
  refine (and_iff_left cubes).trans ?_
  unfold host
  split_ifs with pad
  · change (∏ c, ∏ v : {v : N.Site // cell v=c}, _) ≠ 0 ↔ _
    constructor
    · intro nz
      refine ⟨pad,fun v => ?_⟩
      have hc := Finset.prod_ne_zero_iff.mp nz (cell v) (Finset.mem_univ _)
      exact Finset.prod_ne_zero_iff.mp hc ⟨v,rfl⟩ (Finset.mem_univ _)
    · rintro ⟨_,sites⟩
      exact Finset.prod_ne_zero_iff.mpr fun c _ => Finset.prod_ne_zero_iff.mpr fun v _ => sites v.val
  · exact ⟨fun h => (h rfl).elim,fun h => (pad h.1).elim⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBottomChoices.lean
section

/-! # The true original parse-grid hidden choices in the native private bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellAddresses GridPlacement Cover TeamContraction ParseBatch.Prewire
open BorderVNP.Cube.Physical.NativeAssignments BottomReports
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- A leaf and original routed tile name the physical bottom slab inherited
by a final site. Each copy reads all private fine wires in that tile. -/
abbrev OriginalTile (leaves q depth : ℕ) := Fin leaves × (Fin q → Deck (depth+2))

variable {leaves copies rows : ℕ} (edgeID : (W.routedFine position).Edge ↪ Fin rows)
    (slabs : OriginalTile leaves q depth → Slab)
    (widths : ∀ j, (slabs j).guessed = guessedSize (W.routedFine position) (cell position W.route) j.2)

/-- The physical flat guessed prefix of one original tile is the named
wire assignment used by the routed private factor semantics. -/
noncomputable def tileGuesses (j : OriginalTile leaves q depth) :
    (Fin (slabs j).guessed → Bool) ≃ (W.routedFine position).InsideAssignment (cell position W.route) j.2 :=
  ((finCongr (widths j)).arrowCongr (Equiv.refl Bool)).trans
    (guessedWords (W.routedFine position) (cell position W.route) j.2 edgeID)

/-- Bijection from the original slabs extracted by the physical private
machine to exactly the independently conditioned fine bits in every batch.
The copy and tile indices are transposed but every named cable remains
at its genuine sparse row and within-word position. -/
noncomputable def bottomChoicesEquiv :
    BottomChoices slabs (fun _ => copies) ≃ (Fin leaves → Fin copies → W.Hidden position) where
  toFun z leaf copy tile := W.tileGuesses position edgeID slabs widths (leaf,tile) (z (leaf,tile) copy)
  invFun z j copy := (W.tileGuesses position edgeID slabs widths j).symm (z j.1 copy j.2)
  left_inv z := by funext j copy; exact (W.tileGuesses position edgeID slabs widths j).symm_apply_apply _
  right_inv z := by funext leaf copy tile; exact (W.tileGuesses position edgeID slabs widths _).apply_symm_apply _

/-- Reading back an original cell's private cable directly from the raw bank,
after cast of the declared guessed width. -/
theorem bottomChoicesEquiv_read (z : BottomChoices slabs (fun _ => copies))
    (leaf : Fin leaves) (copy : Fin copies) (tile : Fin q → Deck (depth+2)) :
    W.bottomChoicesEquiv position edgeID slabs widths z leaf copy tile =
      guessedWords (W.routedFine position) (cell position W.route) tile edgeID
        (fun j => z (leaf,tile) copy (Fin.cast (widths (leaf,tile)).symm j)) := rfl

end Packing.DeckGrid.WiredWitness

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical

variable {D cn cd cb ch cK cs exp : ℕ} {Team Param Gadget Hidden Native : Type}
    [Fintype Team] [Fintype Param] {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (packet : PacketPlacement Team cn cd cb ch cK N) (tags : Hidden → Tracked Team Param Gadget exp N)
    (bank : Ports bits) (pos : TableEntry cn cb ch cK cs → Gadget)
    (decode : Native ≃ Hidden × Physical.Path N packet.cell cn cd packet.blocks cb ch cK cs)

/-- Filter exactly the real local tagged zero-one and padding guards after
reconstructing the original hidden assignments and final cube payloads.
The resulting fiber is the one inside the public row's Assigned.Path. -/
noncomputable def passingEquiv :
    {u : Native // pathTag N packet.cell packet.slot (tags (decode u).1).tags bank (fun _ => pos) (decode u).2 ≠ 0} ≃
      (Σ z : Hidden, packet.Passing (tags z) bank pos) := by
  let test := fun (x : Hidden × Physical.Path N packet.cell cn cd packet.blocks cb ch cK cs) =>
    pathTag N packet.cell packet.slot (tags x.1).tags bank (fun _ => pos) x.2 ≠ 0
  let fiber : {x // test x} ≃ (Σ z : Hidden, packet.Passing (tags z) bank pos) :=
    { toFun := fun x => ⟨x.val.1,x.val.2,x.property⟩
      invFun := fun v => ⟨(v.1,v.2.val),v.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.subtypeEquivOfSubtype (p := test) decode).trans fiber

end Diagonal.CellEntries.PacketPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalRetainedBottom.lean
section

/-! # Recovering bottom wire choices from the actual installed private banks

Each original site has a unique final host. Its intrinsic private bank is the
row-major array of completed original copies. All inherited cut and subdivision
records append forced work, and final cell placement appends the current incident
words. The decoder reads the original prefix in the true installed cell slab.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open scoped Classical

variable {D m np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {Cell : Type}
    (N : Network D P bits) (cell : N.Site → Cell) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np) (state : Site.Programs N)
    {J : Type*} (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)

/-- Work and incidence width physically allocated for a whole host program. -/
abbrev placedSize (state : Site.Programs N) (v : N.Site) := (state v).program.size

/-- Each original copy starts at its old offset in the actual final site, even
after its private program has retained several subdivisions and crossing epochs. -/
def retainedLocation (j : J) : BottomLocation N (placedSize N state) (slabs j) (mult j) where
  site := host j
  offset := 0
  fits := (Nat.zero_add _).le.trans ((birthWidth j).symm.le.trans
    ((state (host j)).retention.work_le.trans (Nat.le_add_right ..)))

/-- All non-private fields in a completed one-copy bottom slab. -/
abbrev BottomFields (s : Slab) := (Fin s.supplied → Bool) × (Fin s.incoming → Bool) × (Fin s.used → Bool)

/-- The complete work tape at a retained original site at its birth. -/
def originalWork (z : BottomChoices slabs mult) (data : ∀ j, Fin (mult j) → BottomFields (slabs j))
    (j : J) (k : Fin (state (host j)).birth.work) : Bool :=
  let coord := finProdFinEquiv.symm (Fin.cast (birthWidth j) k)
  let f := data j coord.1
  (slabs j).complete (z j coord.1) f.1 f.2.1 f.2.2 coord.2

/-- The intrinsic work of a site, using the actual bottom copy contents exactly
when this is the retained host of an original input. -/
noncomputable def sourceWork (z : BottomChoices slabs mult) (data : ∀ j, Fin (mult j) → BottomFields (slabs j))
    (other : ∀ v : N.Site, Fin (state v).birth.work → Bool) (v : N.Site) : Fin (state v).birth.work → Bool := by
  by_cases hv : ∃ j, host j = v
  · let j := hv.choose
    exact (hv.choose_spec ▸ originalWork N state host slabs mult birthWidth z data j)
  · exact other v

/-- Host injectivity retrieves the prescribed original copy at its own birth address. -/
theorem sourceWork_at (z : BottomChoices slabs mult) (data : ∀ j, Fin (mult j) → BottomFields (slabs j))
    (other : ∀ v : N.Site, Fin (state v).birth.work → Bool) (j : J) :
    sourceWork N state host slabs mult birthWidth z data other (host j) =
      originalWork N state host slabs mult birthWidth z data j := by
  have hx : ∃ k, host k = host j := ⟨j,rfl⟩
  have agree (k : J) (e : host k = host j) :
      (e ▸ originalWork N state host slabs mult birthWidth z data k) =
        originalWork N state host slabs mult birthWidth z data j := by
    obtain rfl := host.injective e
    rfl
  unfold sourceWork
  rw [dite_eq_left hx]
  exact agree _ hx.choose_spec

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Cell]
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

variable (supply : Routed (b := b) (s := s) owners → ∀ c, Fin (suppliedSize N cell c) → Bool)
    (fields : BottomChoices slabs mult → Routed (b := b) (s := s) owners → ∀ c, (Fin (guessedSize N cell c) → Bool) → ∀ j, Fin (mult j) → BottomFields (slabs j))
    (other : BottomChoices slabs mult → Routed (b := b) (s := s) owners → ∀ c, (Fin (guessedSize N cell c) → Bool) → ∀ v : N.Site, Fin (state v).birth.work → Bool)

/-- The actual installed incidence data and the uniquely extended intrinsic work
at each site, as addressed by the physical cell's site-word map. -/
noncomputable def retainedExpected (z : BottomChoices slabs mult) (q : Routed (b := b) (s := s) owners) : Expected N cell (placedSize N state) := fun c g =>
  let input := fun v : {v : N.Site // cell v=c} =>
    Placement.canonical N cell c edgeID portID v g (supply q c) ∘ Fin.cast (state v.val).size
  let work := fun v : {v : N.Site // cell v=c} => (state v.val).retention.complete (input v)
    (sourceWork N state host slabs mult birthWidth z (fields z q c g) (other z q c g) v.val)
  siteWords N cell c siteID (placedSize N state)
    (Placement.install N cell c siteID edgeID portID (fun v => (state v).program) (fun v => (state v).size)
      g (supply q c) work)

omit [DecidableEq Cell] in
/-- The particular retained original lane contains the complete designated data of its
birth copy, including the actual fine guessed and supplied bits and the report lanes. -/
theorem retainedExpected_lane (z : BottomChoices slabs mult) (q : Routed (b := b) (s := s) owners)
    (j : J) (i : Fin (mult j)) (g : Fin (guessedSize N cell (cell (host j))) → Bool)
    (k : Fin (slabs j).stride) :
    let f := fields z q (cell (host j)) g j i
    retainedExpected N cell siteID edgeID portID state host slabs mult birthWidth owners supply fields other
      z q (cell (host j)) g ⟨host j,rfl⟩ (BottomLocation.lane N (placedSize N state)
        (retainedLocation N state host slabs mult birthWidth j) i k) =
      (slabs j).complete (z j i) f.1 f.2.1 f.2.2 k := by
  let c := cell (host j)
  let data := fields z q c g
  let v : {v : N.Site // cell v=c} := ⟨host j,rfl⟩
  let input := fun u : {v : N.Site // cell v=c} =>
    Placement.canonical N cell c edgeID portID u g (supply q c) ∘ Fin.cast (state u.val).size
  let work := fun u : {v : N.Site // cell v=c} => (state u.val).retention.complete (input u)
    (sourceWork N state host slabs mult birthWidth z data (other z q c g) u.val)
  let lane := Fin.cast (birthWidth j).symm (finProdFinEquiv (i,k))
  let here := state (host j)
  have native := Placement.read_install N cell c siteID edgeID portID (fun u => (state u).program)
    (fun u => (state u).size) g (supply q c) work v
  have atLane := congrFun native ((lane.castLE here.retention.work_le).castAdd here.program.incoming)
  have named : BottomLocation.lane N (placedSize N state) (retainedLocation N state host slabs mult birthWidth j) i k =
      (lane.castLE here.retention.work_le).castAdd here.program.incoming := by
    apply Fin.ext
    simp [BottomLocation.lane,retainedLocation,lane]
  change retainedExpected N cell siteID edgeID portID state host slabs mult birthWidth owners supply fields other
    z q c g v (BottomLocation.lane N (placedSize N state) (retainedLocation N state host slabs mult birthWidth j) i k) = _
  rw [named]
  refine atLane.trans ((Fin.append_left (work v) (input v) _).trans ?_)
  rw [show work v _ = _ from here.retention.complete_prefix (input v) _ lane]
  change sourceWork N state host slabs mult birthWidth z data (other z q c g) (host j) lane = _
  rw [sourceWork_at]
  simp only [originalWork,lane,Fin.cast_cast,Fin.cast_eq_self,Equiv.symm_apply_apply]
  rfl

omit [DecidableEq Cell] in
/-- The true installed expected banks have the precise bottom-copy images consumed by
the native wire decoder. -/
theorem retainedBottomImages :
    BottomImages N cell (placedSize N state) owners slabs mult
      (fun _ j => retainedLocation N state host slabs mult birthWidth j)
      (retainedExpected N cell siteID edgeID portID state host slabs mult birthWidth owners supply fields other) := by
  intro z q j i g
  let f := fields z q (cell (host j)) g j i
  exact ⟨f.1,f.2.1,f.2.2,retainedExpected_lane N cell siteID edgeID portID state host slabs mult birthWidth owners
    supply fields other z q j i g⟩

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedReplaySetup.lean
section

/-! # Instantiating the owned bytecode from its decoded common inputs

The private fiber can vary freely. The scalar layout and every shared word
read by the traversal depend only on the recovered declaration, the true
scheduler, and the two actual directed receiver buffers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows
open TeamRowSources Scatter Assignment Padding.Banks Tally

/-- Literal received lists, before splitting them into selector and crossing parts. -/
def Layout.RawViews (ar : Layout) {w : ℕ} (frame team axis : ℕ) (owner : Fin ar.header.d → ℕ)
    (raw : Symbols ar.header.d → List Bool) (m : Memory w) : Prop :=
  let l := ar.scanner frame team axis ar.rowSelectorBits
  ∀ (p : Symbols ar.header.d) (high : Bool), owner (oriented p high).1 = team →
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m (l.view (key (oriented p high))) (raw p)

/-- Numeric resource bounds of the concrete post-geometry arena. -/
structure Layout.ReplayRoom (ar : Layout) (w frame : ℕ) : Prop where
  axes : ar.header.a = ar.n+1
  alphabet : 0 < ar.header.d
  payload : 0 < ar.header.blocks*(ar.h*ar.b)
  positive : 0 < bankWidth ar.n ar.b ar.h ar.K ar.s
  primary : frame+112 ≤ ar.header.header
  stopFit : ar.stop < 2^w
  fixedFit : LocalRow.templateLimit ar.n ar.b ar.h ar.K ar.s < 2^w
  capFit : declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s < 2^w

variable {Team : Type*}
variable (ar : Layout)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Team)

/-- The actual shared emission of a routed assignment is the selector prefix and
the physical crossing words of its native packet and singleton data. -/
theorem shared_bankData (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) (p : Symbols ar.header.d) :
    let A := bankData q.2 ar.header.packetBase ar.singleBank
    sharedWords (Routed.trueDeclaration ar.b ar.s q.1) (Routed.physicalShared owners q) p =
      commonSelectors A.select A.axis p ++ commonCrossings ar.b A.axis p A.select A.supply (fun z => A.value z.1.val z.2) := by
  intro A
  have singles : (fun z : SingleSlot ar.n ar.header.d ar.header.blocks (ar.h*ar.b) => A.value z.1.val z.2) =
      (fun z => lookup q.2 (.inl z)) := by
    funext z
    exact SingleRowData.extendSlots_apply (fun v => lookup q.2 (.inl v)) z
  rw [singles,commonCrossings_eq_keys]
  rfl

/-- The receiver's original raw buffers, not a presumed private execution, suffice
to initialize the real roles for any assignment with that common emission. -/
theorem Layout.replaySetup {w : ℕ} (code : Team ↪ ℕ) (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners)
    (u : Team) (pub : Arg → Word w) (m : Memory w) (decl : LengthDeclaration ar.n ar.header.d)
    (raw : Symbols ar.header.d → List Bool)
    (shape : Routed.trueDeclaration ar.b ar.s q.1 = decl)
    (emits : sharedWords (Routed.trueDeclaration ar.b ar.s q.1) (Routed.physicalShared owners q) = raw)
    (room : ar.ReplayRoom w (readings pub 0))
    (words : ar.ScannerWords (readings pub 0) (code u) decl.1.val (code ∘ owners q.1) (readings pub) (readings m) decl.2)
    (received : ar.RawViews (readings pub 0) (code u) decl.1.val (code ∘ owners q.1) raw m) :
    let l := ar.scanner (readings pub 0) (code u) decl.1.val ar.rowSelectorBits
    let A := bankData q.2 ar.header.packetBase ar.singleBank
    PhysicalSetup (l := l) A (code ∘ owners q.1) ar.powerBase ar.vertexBase ar.publicBase
      (ar.header.header+13) (ar.header.header+13+ar.header.entries) decl.2 pub m := by
  subst decl
  intro l A
  apply ar.physicalSetup_of_words (readings pub 0) (code u) A (code ∘ owners q.1) pub m
    rfl rfl rfl room.axes room.alphabet room.payload room.positive room.primary room.stopFit room.fixedFit room.capFit words
  intro p high own
  let addr := l.view (key (oriented p high))
  let sel := commonSelectors A.select A.axis p
  let cut := commonCrossings ar.b A.axis p A.select A.supply (fun z => A.value z.1.val z.2)
  have read : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m addr (sel++cut) := by
    have spell : raw p = sel++cut := (congrFun emits p).symm.trans (shared_bankData ar owners q p)
    exact spell ▸ received p high own
  change Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m addr sel ∧
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m (addr+sel.length) cut
  exact ⟨by simpa only [List.length_nil,Nat.add_zero] using Resident.slice [] sel cut (by simpa only [List.nil_append] using read),
    Resident.slice sel cut [] (by simpa only [List.append_nil] using read)⟩

end RoutingISA.CubeArena

namespace Cube.TeamRows

open RoutingISA

/-- Every fetched instruction of a complete owned-group stage is native, including
the positive binary choices. Thus a common extension of two finite tapes forces
identical full runs from the same entry state. -/
theorem ownedGroups_native (n b h K s : ℕ) : ∀ pc, (ownedGroups n b h K s).program.tag pc = .native := by
  apply Code.program_tag_native
  have st := (LocalRow.strictChecked n b h K s).nativeOnly_of_unsigned (LocalRow.strictChecked_unsigned ..)
  have dt := (LocalRow.diagonalChecked n b h K s).nativeOnly_of_unsigned (LocalRow.diagonalChecked_unsigned ..)
  simp only [ownedGroups,scan,body,select,strictRole,diagonalRole,OwnedStages.diagonalSide,Code.block,Code.nativeOnly,
    OwnedStages.strictSide_nativeOnly,OwnedStages.singleStage_nativeOnly,st,dt,Bool.and_self]
  rfl

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedReturnedAssignment.lean
section

/-! # Recovering one routed assignment from all actual team returns

The shared words determine the public selectors and their common cut bits.
Extend each team's actual finite private tape by zeroes, read the expected
number of keys, and replay that assignment from the original machine states.
Native return uniqueness forces each complete actual tape, trace and memory
to equal its replay. In particular, the original tape lengths are recovered
from the runs and the final endpoint banks carry this one assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.NativeAssignments Scatter Scatter.Assignment Padding.Banks HostAddress
open RoutingISA RoutingISA.Owned DiagonalResidueRAM VPVNP.BurstRAM

/-- Complete native owned-group returns at all teams of a single execution. -/
structure Returns (Team : Type*) (ar : CubeArena.Layout) (w : ℕ) where
  /-- Physical public input registers of each team. -/
  pub : Team → Arg → Word w
  /-- Instruction-table macro environment of each original run. -/
  macros : Team → TeamOpcode.Macros w 8
  /-- Register bank after installation and before ownership scanning. -/
  initialRegs : Team → Bank w
  /-- Physical memory before each ownership traversal. -/
  input : Team → Memory w
  /-- Chronological native events emitted by the original machines. -/
  events : Team → List (TeamRAM.Event w)
  /-- Register banks returned by the original traversals. -/
  finalRegs : Team → Bank w
  /-- Returned physical memories containing vertex and endpoint banks. -/
  output : Team → Memory w
  path : ∀ t, Runs (pub t) (macros t) (ownedGroups ar.n ar.b ar.h ar.K ar.s)
    (initialRegs t) (input t) (events t) (finalRegs t) (output t)

variable {Team : Type*} [DecidableEq Team] {w : ℕ} (ar : CubeArena.Layout)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Team)
variable (code : Team ↪ ℕ) (F : Returns Team ar w)

/-- Chronological private bits of the original returning machine, including every local choice. -/
def Returns.tape (t : Team) : List Bool := (F.events t).flatMap TeamRAM.Event.choices

/-- The actual scanner at one team for the common declared coordinate. -/
def Returns.layout (decl : LengthDeclaration ar.n ar.header.d) (t : Team) : TeamRowPrepare.Layout :=
  ar.scanner (readings (F.pub t) 0) (code t) decl.1.val ar.rowSelectorBits

/-- A complete record of what all returned machines observed. -/
def Returns.observed (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool) :
    Routed.Words ar.n ar.header.d Team := ⟨decl,raw,F.tape ar⟩

/-- Real state and input-bank consequences for the one recovered assignment,
including actual vertex counts, protected inputs, and every owned vertex read. -/
structure Recovered (decl : LengthDeclaration ar.n ar.header.d) (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :
    Prop where
  traces : ∀ t, TraceOK (F.events t)
    (Routed.dispatchWord owners code (F.layout ar code decl) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) q t)
    (F.events t).length
  costs : ∀ t, traceCost (F.events t) ≤ 4+(ticks (F.layout ar code decl t) (wordOwner (code ∘ owners q.1))
    (physicalCostAt (F.layout ar code decl t) ar.header.blocks ar.b ar.h ar.K ar.s (chosen ar.b ar.s q.1))+11)
  completion : ∀ t, PhysicalCompletion (l := F.layout ar code decl t)
    (bankData q.2 ar.header.packetBase ar.singleBank) (code ∘ owners q.1) ar.powerBase ar.vertexBase
    (F.input t) (fun _ _ => True) (F.finalRegs t) (F.output t)
  endBanks : EndBanks (chosen ar.b ar.s q.1) (owners q.1) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank)
    (fun t => readings (F.output t)) (fun x => lookup q.2 (.inl x)) (demands q.2) ar.K ar.s

/-- From an actual decoded common payload and all returning programs recover
the exact physical private lengths and exactly one routed assignment with the
original machine memories as its endpoint and vertex banks. -/
theorem Returns.recover (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (shared : DeclaredShared ar.header.blocks ar.b ar.h ar.K ar.s decl) (emits : sharedWords decl shared = raw)
    (room : ∀ t, ar.ReplayRoom w (readings (F.pub t) 0)) (width : 0 < w)
    (words : ∀ t, ar.ScannerWords (readings (F.pub t) 0) (code t) decl.1.val (code ∘ owners shared.1.val)
      (readings (F.pub t)) (readings (F.input t)) decl.2)
    (received : ∀ t, ar.RawViews (readings (F.pub t) 0) (code t) decl.1.val (code ∘ owners shared.1.val) raw (F.input t)) :
    (∀ t, (F.tape ar t).length = (teamPrivateKeys ar.b ar.s shared.1.val decl.1 (owners shared.1.val) t).length) ∧
      ∃! q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners, q.1 = shared.1.val ∧
        Routed.Realizes owners code (F.layout ar code decl) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) q
          (F.observed ar decl raw) ∧ Recovered ar owners code F decl q := by
  let l := F.layout ar code decl
  let count t := (teamPrivateKeys ar.b ar.s shared.1.val decl.1 (owners shared.1.val) t).length
  let pad t := ChoiceTape.segment (ChoiceTape.extend (F.tape ar t)) 0 (count t)
  let candidate : Routed.Words ar.n ar.header.d Team := ⟨decl,raw,pad⟩
  have sizes (t : Team) : (pad t).length = count t := by simp [pad,ChoiceTape.segment]
  obtain ⟨q,⟨select,real⟩,unique⟩ := Routed.unique_dispatch_of_decoded owners code l (fun _ => ar.header.packetBase)
    (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) candidate shared emits sizes
  let A := bankData q.2 ar.header.packetBase ar.singleBank
  have prescribed (t : Team) : choices (l t) (wordOwner (code ∘ owners q.1)) (A.privateTapeAt (l t)) = pad t :=
    congrFun real.2.2 t
  have each (t : Team) :
      TraceOK (F.events t) (choices (l t) (wordOwner (code ∘ owners q.1)) (A.privateTapeAt (l t))) (F.events t).length ∧
      traceCost (F.events t) ≤ 4+(ticks (l t) (wordOwner (code ∘ owners q.1))
        (physicalCostAt (l t) ar.header.blocks ar.b ar.h ar.K ar.s A.axis)+11) ∧
      PhysicalCompletion (l := l t) A (code ∘ owners q.1) ar.powerBase ar.vertexBase
        (F.input t) (fun _ _ => True) (F.finalRegs t) (F.output t) := by
    have installed := ar.replaySetup owners code q t (F.pub t) (F.input t) decl raw real.1 real.2.1
      (room t) (select ▸ words t) (select ▸ received t)
    obtain ⟨fs,r,m,run,trace,budget,done⟩ := ownedGroups_physical_run installed (F.macros t) (F.initialRegs t)
    obtain ⟨suffix,other,compatible⟩ := ChoiceTape.compatible (F.tape ar t) (count t)
    have agreement := (congrArg (· ++ suffix) (trace.2.1.trans (prescribed t))).trans compatible
    obtain ⟨he,hr,hm⟩ := unique_returns (ownedGroups_native ar.n ar.b ar.h ar.K ar.s) run (F.path t) agreement
    rw [he] at trace budget
    rw [hr,hm] at done
    exact ⟨trace,budget,done⟩
  have tapes : pad = F.tape ar := funext fun t => (prescribed t).symm.trans (each t).1.2.1.symm
  have eqn : candidate = F.observed ar decl raw := Routed.Words.ext rfl rfl tapes
  have banks := A.endBanks_of_views width (owners q.1) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) F.output
    (fun t x own => (each t).2.2.views x (congrArg code own))
  have singles : (fun x : SingleSlot ar.n ar.header.d ar.header.blocks (ar.h*ar.b) => A.value x.1.val x.2) =
      (fun x => lookup q.2 (.inl x)) := by
    funext x
    exact SingleRowData.extendSlots_apply (fun v => lookup q.2 (.inl v)) x
  rw [singles] at banks
  refine ⟨fun t => (congrArg List.length (congrFun tapes t)).symm.trans (sizes t),
    q,⟨select,eqn ▸ real,⟨fun t => (each t).1,fun t => (each t).2.1,fun t => (each t).2.2,banks⟩⟩,?_⟩
  intro q' hq'
  exact unique q' ⟨hq'.1,eqn ▸ hq'.2.1⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterRawArenaDelivery.lean
section

/-! # Initializing the raw native traversal from the genuine delivered words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources
open DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}

/-- The whole delivered row survives the actual constant installation on either owner,
without requiring its prefix or declaration to have passed any check. -/
theorem SharedWriters.raw_arena_views (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (team : Fin (R+1)) (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride) :
    let hist := H team
    let frame := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id) hist.history.val.2.1 hist.history.val.2.2 es out mem →
        ar.RawViews (readings hist.pub 0) team.val decl.1.val (fun x => (group x).val) (f.receivedRows g group) mem := by
  intro hist frame idBase fit fields es out mem install p high owned
  let l := ar.scanner (readings hist.pub 0) team.val decl.1.val ar.rowSelectorBits
  have destination : (if high then group p.val.2 else group p.val.1) = team := by cases high <;> exact Fin.ext owned
  let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
  obtain ⟨_,_,_,lower,upper⟩ := writer.declaredRows symbols p
  have read : Resident (pairRegion g) hist.history.val.2.2 base (f.receivedRows g group p) := by
    change Resident _ (H team).history.val.2.2 _ _
    rw [←destination]
    cases high <;> first | exact lower | exact upper
  have arena : g.banks+g.stride*g.groups^2 ≤ frame.zeroAddr := by
    simpa only [banks,spacing,symbols.groups,frame,CubeConstants.inArena] using ar.orderedViews_before_tables
  have preserve x (hx : x ∈ pairRegion g) := TeamHistory.install_before hist frame idBase id fit fields install x (hx.2.trans_le arena)
  have region : Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)) = pairRegion g := by
    simp only [l,CubeArena.Layout.scanner,pairRegion,banks,spacing,symbols.groups,pow_two]
  have pointer : l.view (key (oriented p high)) = base := by
    have shared : l.view (key (oriented p high)) = (TeamRowPrepare.Layout.ofShared g team.val).view (key (oriented p high)) := by
      simp only [l,CubeArena.Layout.scanner,TeamRowPrepare.Layout.view,TeamRowPrepare.Layout.ofShared,banks,spacing]
    rw [shared,TeamRowPrepare.Layout.ofShared_view,symbols.groups,(key_digits (oriented p high)).1,(key_digits (oriented p high)).2]
    cases high <;> rfl
  change Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) mem (l.view (key (oriented p high))) _
  rw [region,pointer]; exact read.congr preserve

/-- The raw directed rows yield the exact selector slices read by the native candidate loop. -/
theorem SharedWriters.raw_arena_prefixes (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group) (team : Fin (R+1))
    (mem : Memory w)
    (views : ar.RawViews (readings (H team).pub 0) team.val decl.1.val (fun x => (group x).val) (f.receivedRows g group) mem) :
    ar.RawPrefixes (readings (H team).pub 0) team.val decl (fun x => (group x).val)
      (fun p => (f.receivedRows g group p).take (rowSelectorBits ar.n ar.header.d ar.header.blocks ar.K ar.h decl.1 (Sym2.mk p.val.1 p.val.2))) mem := by
  intro p high owned
  let u := if high then group p.val.2 else group p.val.1
  let width := rowSelectorBits ar.n ar.header.d ar.header.blocks ar.K ar.h decl.1 (Sym2.mk p.val.1 p.val.2)
  have count := (writer.raw_prefix symbols p high ar.powerBase (H u).history.val.2.2 (fun _ _ => rfl)).1
  have read := resident_views (power := ar.powerBase) (n := ar.n) (views p high owned)
  exact ⟨count,by simpa only [rawChunk,List.drop_zero,Nat.add_zero] using read.chunk 0 width (Nat.zero_le _)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
