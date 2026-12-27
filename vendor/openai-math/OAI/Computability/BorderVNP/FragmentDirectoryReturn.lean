-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.DiagonalDemandFreeOwner
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.TransmissionExteriorWire
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.DiagonalExternalFragmentLiveOrder
import OAI.Computability.BorderVNP.PackedRetainedFields
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
import OAI.Computability.BorderVNP.DiagonalSupportedReaderClock
import OAI.Computability.BorderVNP.PackedSparseArgumentControls
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch

-- OAI/Computability/BorderVNP/DiagonalPositiveExteriorPin.lean
section

/-! # Moving the single native substituted-index guess outside the exterior route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator CompactMachine
open CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (ib hb sb : Fin (R+1) → ℕ)
variable {axes b h K sym : ℕ} {id : TableEntry axes b h K sym → ℕ} {gen : Fragment IO}

/-- Interpret the same bits on a real positive team whose startup measured the
specified physical pin bank. The cast changes only the dependent index proof. -/
def teamGuessEquiv (u : Fin (R+1)) (T : PositiveTeam id gen n w)
    (width : T.guessWidth = (G.pinLayout u (ib u) (hb u) (sb u)).guessWidth) :
    TeamGuess G ib hb sb u ≃ (Fin T.guessWidth → Bool) :=
  Equiv.arrowCongr (finCongr width.symm) (Equiv.refl Bool)

/-- Native positive team preparations on all real pin guesses. The only free
guess among the teams is the one true raw substituted-index word at team zero. -/
noncomputable def positiveJointPrefixes (T : Fin (R+1) → PositiveTeam id gen n w)
    (width : ∀ u, (T u).guessWidth = (G.pinLayout u (ib u) (hb u) (sb u)).guessWidth) :
    let pin := fun (bits : Fin d → Bool) u => teamGuessEquiv G ib hb sb u (T u) (width u) ((G.jointGuess ib hb sb).symm bits u)
    (∀ u : Fin (R+1), (T u).Prefix) ≃
      Σ bits : Fin d → Bool, ∀ u, SignedPreps id (T u).pub (T u).routines gen n (T u).bank (T u).memory (T u).pins (pin bits u) := by
  intro pin
  let prep (u : Fin (R+1)) := SignedPreps id (T u).pub (T u).routines gen n (T u).bank (T u).memory (T u).pins
  let cast (u : Fin (R+1)) := teamGuessEquiv G ib hb sb u (T u) (width u)
  let adapted := Equiv.piCongrRight fun u => (Equiv.sigmaCongrLeft (β:=prep u) (cast u)).symm
  exact adapted.trans (G.jointPrefixes ib hb sb (fun u bits => prep u (cast u bits)))

variable {X : Type} (T : X → Fin (R+1) → PositiveTeam id gen n w)
    (width : ∀ x u, (T x u).guessWidth = (G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

/-- An exterior may alter every team's actual boot bank, pin return and
prepared memory. Its physical index width is fixed, so the independent raw pin
can nevertheless be chosen before that exterior, with no loss of paths. -/
noncomputable def exteriorPinPrefixes :
    let pin := fun (x : X) (bits : Fin d → Bool) u => teamGuessEquiv G ib hb sb u (T x u) (width x u)
      ((G.jointGuess ib hb sb).symm bits u)
    (Σ x : X, ∀ u, (T x u).Prefix) ≃
      Σ bits : Fin d → Bool, (x : X) × ∀ u, SignedPreps id (T x u).pub (T x u).routines gen n
        (T x u).bank (T x u).memory (T x u).pins (pin x bits u) := by
  intro pin
  let prepare x bits := ∀ u, SignedPreps id (T x u).pub (T x u).routines gen n
    (T x u).bank (T x u).memory (T x u).pins (pin x bits u)
  let swap : (Σ x : X, Σ bits : Fin d → Bool, prepare x bits) ≃ (Σ bits : Fin d → Bool, Σ x : X, prepare x bits) :=
    { toFun := fun ⟨x,bits,q⟩ => ⟨bits,x,q⟩
      invFun := fun ⟨bits,x,q⟩ => ⟨x,bits,q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sigmaCongrRight fun x => positiveJointPrefixes G ib hb sb (T x) (width x)).trans swap

/-- The original accepting cell, tally and private-bit fibers may be carried
unchanged through the pin/exterior reindexing by evaluating them on the recovered
original preparations. -/
noncomputable def exteriorPinAssignments (fiber : (x : X) → ((u : Fin (R+1)) → (T x u).Prefix) → Type*) :
    let E := exteriorPinPrefixes G ib hb sb T width
    (Σ x : X, (p : (u : Fin (R+1)) → (T x u).Prefix) × fiber x p) ≃
      Σ z, fiber (E.symm z).1 (E.symm z).2 := by
  intro E
  exact (Equiv.sigmaAssoc fiber).symm.trans (Equiv.sigmaCongrLeft' E)

/-- The literal passing private-cell and subtotal witnesses are retained under
the actual pin/exterior permutation. The codomain's first coordinate is the one
raw substituted pin and its exterior is the original complete shared assignment. -/
noncomputable def acceptedExteriorPinEquiv (joined : ∀ x (p : (u : Fin (R+1)) → (T x u).Prefix),
    JoinedCells (fun u => (T x u).pub) (fun u => (T x u).postMemory) (fun u => (T x u).generated) p) :
    let E := exteriorPinPrefixes G ib hb sb T width
    ProcessorSlots.AcceptedExterior T joined ≃ Σ z, let original := E.symm z
      {a : (joined original.1 original.2).Private // positivePass (T original.1) (joined original.1) ⟨original.2,a⟩} := by
  intro E
  let fiber (x : X) (p : (u : Fin (R+1)) → (T x u).Prefix) :=
    {a : (joined x p).Private // positivePass (T x) (joined x) ⟨p,a⟩}
  let grouped : ProcessorSlots.AcceptedExterior T joined ≃ Σ x : X, (p : (u : Fin (R+1)) → (T x u).Prefix) × fiber x p :=
    { toFun := fun z => ⟨z.1,z.2.val.1,⟨z.2.val.2,z.2.property⟩⟩
      invFun := fun z => ⟨z.1,⟨⟨z.2.1,z.2.2.val⟩,z.2.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact grouped.trans (exteriorPinAssignments G ib hb sb T width fiber)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExteriorPrefixBanks.lean
section

/-! # Reordering the actual exterior, joint preparations, cell banks and subtotal guesses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open TeamContraction TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist Claim : Type} {Route : Hist → Type} {Bank : Hist → Type}
    {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)

/-- A prefix ends before any local cell validator or subtotal check.
It includes the real exterior and all teams' pin, geometry and route returns. -/
abbrev JointBeforeCells := (x : X) × ((u : Fin (R+1)) → (S x u).Prefix)

/-- The substituted raw pin, public history, routed cube payload, subtotal
header and arbitrarily proposed local report digits of the prefix. -/
abbrev PreparedFields (Raw Hist Claim : Type) (Route : Hist → Type)
    (Report : (i : Raw) → (q : Hist) → Route q → Type) :=
  (i : Raw) × (q : Hist) × (v : Route q) × Claim × Report i q v

variable (prep : JointBeforeCells S ≃ PreparedFields Raw Hist Claim Route Report)
    (banks : ∀ f : PreparedFields Raw Hist Claim Route Report,
      (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)

/-- The original unfiltered native assignment on the physical wire and RAM
states corresponding to these transmitted fields and this guessed private bank. -/
noncomputable def sourceCandidate (i : Raw) (q : Hist) (v : Route q × Bank q) (r : Report i q v.1) (c : Claim) :
    let p := prep.symm ⟨i,q,v.1,c,r⟩
    PositiveAssignment (S p.1) (J p.1) :=
  ⟨(prep.symm ⟨i,q,v.1,c,r⟩).2,(banks ⟨i,q,v.1,c,r⟩).symm v.2⟩

/-- The return predicate on that same unaltered native assignment. -/
def sourcePass (i : Raw) (q : Hist) (v : Route q × Bank q) (r : Report i q v.1) (c : Claim) : Prop :=
  let p := prep.symm ⟨i,q,v.1,c,r⟩
  positivePass (S p.1) (J p.1) (sourceCandidate S J prep banks i q v r c)

/-- First decode the prefix alone, then move the local private vectors next
to their payloads. The report and claim fields stay free until the actual
positive predicate on their original native prefix has been applied. -/
noncomputable def acceptedPrefixBankEquiv :
    AcceptedExterior S J ≃
      ((i : Raw) × (q : Hist) × (v : Route q × Bank q) × (r : Report i q v.1) ×
        {c : Claim // sourcePass S J prep banks i q v r c}) := by
  let B := fun z : JointBeforeCells S => (J z.1 z.2).Private
  let whole : (Σ z : JointBeforeCells S, B z) ≃ Σ f : PreparedFields Raw Hist Claim Route Report, Bank f.2.1 :=
    (Equiv.sigmaCongrLeft' (β:=B) prep).trans (Equiv.sigmaCongrRight banks)
  let test (f : Σ f : PreparedFields Raw Hist Claim Route Report, Bank f.2.1) :=
    sourcePass S J prep banks f.1.1 f.1.2.1 (f.1.2.2.1,f.2) f.1.2.2.2.2 f.1.2.2.2.1
  let collect : AcceptedExterior S J ≃ {z : Σ z : JointBeforeCells S, B z // test (whole z)} :=
    { toFun a := by
        let z : Σ z : JointBeforeCells S, B z := ⟨⟨a.1,a.2.val.1⟩,a.2.val.2⟩
        refine ⟨z,?_⟩
        have eq := whole.symm_apply_apply z
        have same : positivePass (S (whole.symm (whole z)).1.1) (J (whole.symm (whole z)).1.1)
            ⟨(whole.symm (whole z)).1.2,(whole.symm (whole z)).2⟩ := by rw [eq]; exact a.2.property
        exact same
      invFun z := by
        refine ⟨z.val.1.1,⟨⟨z.val.1.2,z.val.2⟩,?_⟩⟩
        have same : positivePass (S (whole.symm (whole z.val)).1.1) (J (whole.symm (whole z.val)).1.1)
            ⟨(whole.symm (whole z.val)).1.2,(whole.symm (whole z.val)).2⟩ := z.property
        exact whole.symm_apply_apply z.val ▸ same
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let spell : {f // test f} ≃ ((i : Raw) × (q : Hist) × (v : Route q × Bank q) ×
      (r : Report i q v.1) × {c : Claim // sourcePass S J prep banks i q v r c}) :=
    { toFun a := ⟨a.val.1.1,a.val.1.2.1,(a.val.1.2.2.1,a.val.2),a.val.1.2.2.2.2,a.val.1.2.2.2.1,a.property⟩
      invFun a := ⟨⟨⟨a.1,a.2.1,a.2.2.1.1,a.2.2.2.2.val,a.2.2.2.1⟩,a.2.2.1.2⟩,a.2.2.2.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (collect.trans (Equiv.subtypeEquivOfSubtype (p:=test) whole)).trans spell

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPhysicalPinStart.lean
section

/-! # Physical post-boot pin states on every positive exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator BorderVNP.Cube

/-- The booted hardware and its actual pin substitution. These data precede
authentication of other teams' messages and therefore exist even on shared
exteriors that cannot complete their joint route. -/
structure PinStart (gen : Fragment IO) (n w : ℕ) where
  /-- Public argument words from the team’s processor header. -/
  pub : Arg → Word w
  /-- The routine table in which `install` places the cell generator. -/
  routines : TeamOpcode.Macros w 8
  /-- Post-boot register bank at entry to pin preparation. -/
  bank : Bank w
  /-- Post-boot memory at entry to pin preparation. -/
  memory : Memory w
  /-- Number of independent bits substituted at the team’s pins. -/
  guessWidth : ℕ
  /-- Bijection between pin bit vectors and native pin-preparation returns from this state. -/
  pins : (Fin guessWidth → Bool) ≃ Pins.Return pub (install gen n routines) bank memory

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}

/-- Forget the post-route certificates while retaining the genuine pin
banks and every preparation opcode. -/
def PositiveTeam.start (T : PositiveTeam id gen n w) : PinStart gen n w :=
  ⟨T.pub,T.routines,T.bank,T.memory,T.guessWidth,T.pins⟩

/-- An initially unchecked returning pre-call path. -/
abbrev PinStart.Prefix (T : PinStart gen n w) (id : TableEntry axes b h K s → ℕ) :=
  Σ x : Fin T.guessWidth → Bool, SignedPreps id T.pub T.routines gen n T.bank T.memory T.pins x

/-- Every team can reach its private call boundary on the same exterior.
This asks nothing about its eventual private checks or its residue value. -/
def PinStart.jointSupport (id : TableEntry axes b h K s → ℕ) (T : Fin (R+1) → PinStart gen n w) : Prop :=
  ∀ u, Nonempty ((T u).Prefix id)

/-- The full tuple of returning preparations already certifies joint support.
Thus restricting the stronger local post-route certificates to supported exteriors
retains every genuine pre-call path. -/
noncomputable def PinStart.supportedPrefixes {X : Type} (U : X → Fin (R+1) → PinStart gen n w)
    (S : {x : X // jointSupport id (U x)} → Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (S x u).start=U x.val u) :
    JointBeforeCells S ≃ ((x : X) × ((u : Fin (R+1)) → (U x u).Prefix id)) := by
  let transfer (x : {x : X // jointSupport id (U x)}) :=
    Equiv.piCongrRight (fun u => Equiv.cast (congrArg (fun z : PinStart gen n w => z.Prefix id) (same x u)))
  let forget : ((x : {x : X // jointSupport id (U x)}) × ((u : Fin (R+1)) → (U x.val u).Prefix id)) ≃
      ((x : X) × ((u : Fin (R+1)) → (U x u).Prefix id)) :=
    ⟨fun a => ⟨a.1.val,a.2⟩,fun a => ⟨⟨a.1,fun u => ⟨a.2 u⟩⟩,a.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Equiv.sigmaCongrRight transfer).trans forget

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSupportedPrefixDomain.lean
section

/-! # The public domain of jointly returning native preparations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped BigOperators Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X : Type} {positive : X → Prop} (U : {x // positive x} → Fin (R+1) → PinStart gen n w)

/-- A shared exterior has pre-call support if it agrees at startup and every
team can finish its preparation on the physical banks supplied by that startup. -/
def preCallSupport (id : TableEntry axes b h K s → ℕ) (x : X) : Prop :=
  ∃ hx : positive x, jointSupport id (U ⟨x,hx⟩)

/-- Extract the local returning prefixes on the supported part of the
ordinary exterior type used to index the evaluated column. -/
theorem preCallSupport_iff (x : X) (hx : positive x) :
    preCallSupport U id x ↔ jointSupport id (U ⟨x,hx⟩) :=
  ⟨fun ⟨_,r⟩ => r,fun r => ⟨hx,r⟩⟩

/-- On a shared exterior that passes startup and lacks joint support, the
native product vanishes as soon as each missing prefix excludes an accepting
run on its team. This criterion includes all prefixes with zero reader value. -/
theorem product_zero_off_support (x : X) (hx : positive x) (bad : ¬ preCallSupport U id x)
    (value : Fin (R+1) → ℤ)
    (missing : ∀ u, ¬ Nonempty ((U ⟨x,hx⟩ u).Prefix id) → value u = 0) : ∏ u, value u = 0 := by
  classical
  have empty : ¬ ∀ u, Nonempty ((U ⟨x,hx⟩ u).Prefix id) :=
    fun all => bad ((preCallSupport_iff U x hx).2 all)
  obtain ⟨u,none⟩ := not_forall.mp empty
  exact Finset.prod_eq_zero (Finset.mem_univ u) (missing u none)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativePositiveSupport.lean
section

/-! # Joint reachability of the complete pre-call stage on the signed exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube

variable {dim box lanes selectors symbols n w R : ℕ} {gen : Fragment IO}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
local notation "groups" => scheduleGroups dim (Tally.selectorWidth dim selectors lanes)
local notation "args" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)

/-- Every genuinely accepting evaluation has a complete returning pin and public
preparation. This extraction is independent of the evaluator clock or reader value. -/
noncomputable def prefixOfBody (U : PinStart gen n w)
    (body : Returns (signedBody id) U.pub (install gen n U.routines) U.bank U.memory) : U.Prefix id := by
  let mac := install gen n U.routines
  let parts := (evaluateReturnEquiv U.pub mac epochPlacement groups args signedOccurrences U.bank U.memory U.pins).symm body
  let pin := U.pins parts.1
  let rest := (expansionReturnEquiv U.pub mac pin.val.2.1 pin.val.2.2 epochPlacement groups args signedOccurrences).symm parts.2.1
  exact ⟨parts.1,rest.1⟩

/-- On the joint support any complete local preparation can be used in a full
tuple of genuine preparations at the same exterior. Its report need not agree
with the later private checker or the broadcast subtotal. -/
theorem jointSupport_extend (U : Fin (R+1) → PinStart gen n w) (supported : jointSupport id U)
    (u : Fin (R+1)) (localPrefix : (U u).Prefix id) :
    ∃ all : (v : Fin (R+1)) → (U v).Prefix id, all u=localPrefix := by
  classical
  exact ⟨Function.update (fun v => (supported v).some) u localPrefix,Function.update_self ..⟩

/-- The upper-bound hypothesis for the actual argument return can be established
by considering it in a full tuple on the same supported exterior. -/
theorem jointSupport_extend_arguments (U : Fin (R+1) → PinStart gen n w) (supported : jointSupport id U)
    (u : Fin (R+1)) (b : Fin (U u).guessWidth → Bool) :
    let T := U u
    let mac := install gen n T.routines
    ∀ pre : Returns (beforeRoute epochPlacement groups) T.pub mac (T.pins b).val.2.1 (T.pins b).val.2.2,
    ∀ routeRun : Returns route T.pub mac pre.val.2.1 pre.val.2.2,
    ∀ input : Returns args T.pub mac routeRun.val.2.1 routeRun.val.2.2,
      ∃ all : (v : Fin (R+1)) → (U v).Prefix id,
        (all u).2.val.1 = pre.val.1++(routeRun.val.1++input.val.1) ∧
        (all u).2.val.2=input.val.2 := by
  intro T mac pre routeRun input
  let tail := routeRun.property.seq input.property
  have full := (Runs.block_append_iff (a := [epochPlacement,Packing.Directory.ISA.program,groups]) (b := [route,args])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mpr (pre.property.seq tail)
  let joinedPrefix : T.Prefix id := ⟨b,⟨(pre.val.1++(routeRun.val.1++input.val.1),input.val.2),full⟩⟩
  obtain ⟨all,eqn⟩ := jointSupport_extend id U supported u joinedPrefix
  exact ⟨all,eqn ▸ rfl,eqn ▸ rfl⟩

end RoutingISA.Evaluator.PinStart

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator
open BorderVNP.Cube PackedHistoryCircuit

variable {dim box lanes selectors symbols R r t d link inner n w : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
local notation "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)

/-- A team with no complete pre-call prefix contributes zero to the positive signed
product for every cutoff. The proof extracts the prefix from any accepted machine path.
It does not require a cost bound on malformed received packet bytes. -/
theorem positiveMasked_zero_of_prefix_empty (u : Fin (R+1)) (ticks burst clock : ℕ)
    (U : PinStart gen n w) (trace : List (TeamRAM.Event w)) (z : Bank w) (saved : Memory w) :
    let ad := args u
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let f := G.transferFrame u ad.header ad.dst
    Runs (pub u) mac JointHeader.bootHeader (reg u) (processorMemory F w) trace z saved →
    f.Stable (readings z) → (saved f.dst).val ≠ 0 →
    U.pub=pub u → U.routines=mac → U.bank=Function.update z 10 (saved f.dst) → U.memory=saved →
    ¬ Nonempty (U.Prefix id) → positiveMaskedNativeValue G (signedBody id) mac pub reg args pin ticks burst clock ext u=0 := by
  intro ad F f boot stable positive publicEq routines start memory empty
  by_cases tag : modeTag (w := w) G args pin ext u=0
  · exact ite_eq_left tag
  rw [positiveMaskedNativeValue,ite_eq_right tag]
  let M := processorMachine (signedProgram id) (pub u) mac (reg u) F
  have impossible : IsEmpty (NativePath M ticks burst clock) := by
    constructor
    intro path
    obtain ⟨⟨v,mv,run⟩,_⟩ := (signedProgram_execute_iff id).mp path.property.1
    obtain ⟨z',mz,first,head,_,initial,copy⟩ := Runs.seq_iff.mp boot
    obtain ⟨bs,_,body⟩ := (evaluation_startup_iff f (signedBody id) initial copy stable positive).mp run
    apply empty
    apply Nonempty.intro ∘ U.prefixOfBody id
    refine ⟨(bs,v,mv),?_⟩
    rw [publicEq,routines,start,memory,←siteLibrary_installed gen n]
    exact body
  change nativeValue M ticks burst clock=0
  simp [nativeValue]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeBootPinStart.lean
section

/-! # The booted signed evaluator before authenticating its shared exterior

The header and each team's pin substitution are available immediately after
the physical copy. The records below can therefore be chosen on every
positive exterior before asking whether all teams reach their private calls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing
open scoped Classical

section Boot

variable {R r t d link inner n w : ℕ} {Edge : Type}
    (gen : Fragment IO) (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (u : Fin (R+1))

local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "ad" => args u
local notation3 (prettyPrint := false) "loc" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase

/-- Actual incoming RAM, header trace and complete pin-return dictionary of one team. -/
structure BootedPinStart where
  /-- Trace of the executed scalar and packet startup and the common-header copy. -/
  trace : List (TeamRAM.Event w)
  /-- Registers after the copy. -/
  out : Bank w
  /-- Memory after the copy. -/
  memory : Memory w
  /-- Execution begins at the actual tape and native initial registers. -/
  boot : Runs (pub u) mac bootHeader (reg u) (processorMemory F w) trace out memory
  /-- Copy registers identify the physical partner and source. -/
  stable : (f).Stable (readings out)
  /-- The first copied word selects evaluation. -/
  positive : (memory (f).dst).val ≠ 0
  /-- The physical mask selects the positive branch. -/
  tagged : modeTag (w := w) G args pin ext u ≠ 0
  /-- The native dispatch prefix's addresses fit the processor word. -/
  frameFit : (pub u 0).val+15 < 2^w
  /-- Pin choices and all native pin returns correspond in both directions. -/
  pins : (Fin (loc).guessWidth → Bool) ≃
    Pins.Return (pub u) (install gen n mac) (Function.update out 10 (memory (f).dst)) memory
  /-- Each pin's actual prepared memory, trace spelling and cost. -/
  outputs : PositivePinOutputs loc pins

variable {gen G pub reg args pin ext u}
variable (B : BootedPinStart gen G pub reg args pin ext u)

/-- The pre-call pin state on the original shared exterior. -/
noncomputable def BootedPinStart.start : PinStart gen n w :=
  ⟨pub u,mac,Function.update B.out 10 (B.memory (f).dst),B.memory,(loc).guessWidth,B.pins⟩

/-- Actual ticks spent at entry to the positive evaluation branch. -/
def BootedPinStart.used : ℕ := traceCost B.trace+2

variable {dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ)

/-- A missing complete pre-call preparation makes this team's native value zero at
every cutoff, including on corrupt exterior payloads. -/
theorem BootedPinStart.zero_of_empty (ticks burst clock : ℕ) (empty : ¬ Nonempty (B.start.Prefix id)) :
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin ticks burst clock ext u = 0 :=
  positiveMasked_zero_of_prefix_empty id gen G pub reg args pin ext u ticks burst clock B.start
    B.trace B.out B.memory B.boot B.stable B.positive rfl rfl rfl rfl empty

/-- On a jointly reachable exterior the same startup determines the bounded
value of the physically certified team. -/
theorem BootedPinStart.team_value (limit burst : ℕ) (small : B.used ≤ limit)
    (cap : TeamScales.width n (1/2) ≤ burst)
    (C : PositiveContinuation id gen n (pub u) mac B.start.bank B.memory B.pins B.used limit) :
    let team := C.team burst cap B.frameFit
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin limit burst (n^25) ext u =
      boundedValue (signedBody id) team.pub (install gen n team.routines) team.bank team.memory
        (team.limit-team.used) team.burst (n^25) :=
  positiveMasked_at_boot id gen G pub reg args pin ext u limit burst cap B.trace B.out B.memory
    B.boot B.stable B.positive B.tagged small B.frameFit B.pins C

variable (gen G pub reg args pin ext u)

/-- Construct the actual pre-call state from the executed packet boot. Reads
the mode bit from its copied word and preserves the same returned registers,
memory, and authentic pin guesses for subsequent history decoding. -/
theorem bootedPinStart_of_header {packet : ReferencePacket w d} {offset : ℕ} (tail : List Bool)
    (ready : (ad).Fitted G u packet (pub u) offset) (loops : LoopFits w loc)
    (tag : modeTag (w := w) G args pin ext u ≠ 0) (trace : List (TeamRAM.Event w))
    (out : Bank w) (mem : Memory w)
    (run : Runs (pub u) mac bootHeader (reg u) (processorMemory F w) trace out mem)
    (paid : traceCost trace ≤ jointBudget (ad).advice.count w+(f).readTicks)
    (header : BootHeaderState F f (ad).advice packet (pub u) (true::tail) out mem) :
    ∃ B : BootedPinStart gen G pub reg args pin ext u,
      B.used ≤ jointBudget (ad).advice.count w+(f).readTicks+2 ∧
      B.trace=trace ∧ B.out=out ∧ B.memory=mem := by
  have front := ready.physical.frame
  have endAddr := ready.physical.out
  change (pub u 0).val+31 ≤ (args u).dst at front
  change (args u).dst+(args u).header < 2^w at endAddr
  have regFit : readings (pub u) 0+24 < 2^w := by change (pub u 0).val+24 < 2^w; omega
  have one : 1 < 2^w := by change (pub u 0).val+24 < 2^w at regFit; omega
  have bit := header.header ⟨0,by simp⟩
  change mem ((f).dst+0) = DiagonalResidueRAM.word w 1 at bit
  have positive : (mem (f).dst).val ≠ 0 := by
    rw [Nat.add_zero] at bit
    rw [bit]
    change 1 % 2^w ≠ 0
    rw [Nat.mod_eq_of_lt one]
    decide
  obtain ⟨stride,count,width,_⟩ := ready.pinRoom
  obtain ⟨pins,outputs⟩ := preparePins_exact loc (pub u) (install gen n mac) mem (Function.update out 10 (mem (f).dst))
    header.frame.pins regFit (show 0 < (loc).teams by change 0 < R+1; omega) stride count width loops
  exact ⟨⟨trace,out,mem,run,header.registers,positive,tag,by change (pub u 0).val+24 < 2^w at regFit; omega,
    pins,outputs⟩,Nat.add_le_add_right paid 2,rfl,rfl,rfl⟩

end Boot

section Installed

variable {dim box lanes selectors symbols R r w d link n ec a : ℕ}

/-- Run the actual startup for a shared positive header on the complete
physical exterior. The remaining link bits are unrestricted. Both the
pre-call pin state and the typed packet refer to this same native trace. -/
theorem bootedPinStart_of_common (physical : UniversalMachine.Program)
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (data : SiteData R r 64 32 w a) (packet : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n ec) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (u : Fin (R+1))
    (tail : List Bool) (length : (true::tail).length=L.header)
    (common : ∀ b, (L.exteriorEquiv ext).broadcast b = headerBits (true::tail) length) :
    let P := (withStartup (signedBody id)).program
    let G := wiringWith physical P (data.withPacket packet) d link n ec fit
    let ad := args u
    let f := G.transferFrame u ad.header ad.dst
    let loc := G.pinLayout u ad.ibase ad.hbase ad.starbase
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let pub := data.publicWords
    ad.header=L.header → ad.Fitted G u (packet u) (pub u) (adviceOffsetWith physical r 32 64 w n) →
    LoopFits w loc → modeTag (w := w) G args pin ext u ≠ 0 →
    (pub u 0).val+112 ≤ ad.dst →
    (ad.advice.dst+(packet u).bits.length ≤ ad.dst ∨ ad.dst+ad.header ≤ ad.advice.dst) →
    ∃ B : BootedPinStart gen G pub data.registers args pin ext u,
      B.used ≤ jointBudget ad.advice.count w+f.readTicks+2 ∧
      BootHeaderState F f ad.advice (packet u) (pub u) (true::tail) B.out B.memory := by
  intro P G ad f loc F pub size ready loops tag frameBefore apart
  let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
  obtain ⟨es,z,mz,run,cost,_,post⟩ := packet_header_runCommonWith physical P data packet link n ec fit u pin
    L (true::tail) length ext common ad.ibase ad.hbase ad.starbase ad.dst (pub u) mac (data.registers u) ad.advice
    (size ▸ ready.operands) (size ▸ ready.physical) (size ▸ ready.gather) ready.extended ready.literalOffset
    ready.packet ready.reference frameBefore (size ▸ apart)
  rw [←size] at cost post
  obtain ⟨B,paid,_,hout,hmem⟩ := bootedPinStart_of_header gen G pub data.registers args pin ext u tail
    ready loops tag es z mz run cost post
  exact ⟨B,paid,hout ▸ hmem ▸ post⟩

end Installed

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointBootedSupport.lean
section

/-! # The signed processor on the actual jointly prepared exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))

/-- At every positive shared exterior the header observed on the fixed physical
block starts with the evaluation bit. Every other block supplies these same
digits, including on exteriors which later fail a route or directory check. -/
theorem positive_common_boot_header (hw : 0 < w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (ext : Exterior R r link → Bool) (positive : PositiveExterior G args pin w ext) :
    ∃ tail : List Bool, observed L ext fixed=true::tail ∧
      ∃ length : (true::tail).length=L.header,
        ∀ b, (L.exteriorEquiv ext).broadcast b = headerBits (true::tail) length := by
  obtain ⟨equal,tag,_⟩ := observed_positive G args pin ext L hw size base fit (fun u => (positive u).2) (positive 0).1 fixed
  cases shape : observed L ext fixed with
  | nil => simp [shape] at tag
  | cons v tail =>
    have on : v=true := Option.some.inj (show some v=some true by simpa only [shape,List.head?_cons] using tag)
    subst v
    have length := (congrArg List.length shape).symm.trans (observed_length ..)
    refine ⟨tail,rfl,length,fun b => (equal b).trans ?_⟩
    have digits := observed_bits L ext fixed
    let get := fun s : {l : List Bool // l.length=L.header} => headerBits s.val s.property
    exact digits.symm.trans (congrArg get (Subtype.ext shape : (⟨_,observed_length L ext fixed⟩ : {l : List Bool // l.length=L.header}) = ⟨_,length⟩))

section Installed

variable {dim box lanes selectors symbols a ec : ℕ}

/-- Execute and retain the true boot and pin dictionary on every startup-admitted
exterior, before deciding whether all teams can reach the private call. The stored
header is exactly the original block's observed bits, with no canonicality
requirement on any payload or unused link position. -/
theorem exists_joint_booted_starts (physical : UniversalMachine.Program)
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (data : SiteData R r 64 32 w a) (packet : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n ec) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1)) (hw : 0 < w) :
    let G := wiringWith physical (withStartup (signedBody id)).program (data.withPacket packet) d link n ec fit
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).header=L.header) →
    (∀ u, (args u).Fitted G u (packet u) (data.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, LoopFits w (loc u)) → (∀ u, (data.publicWords u 0).val+112 ≤ (args u).dst) →
    (∀ u, (args u).advice.dst+(packet u).bits.length ≤ (args u).dst ∨
      (args u).dst+(args u).header ≤ (args u).advice.dst) →
    ∃ B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
        BootedPinStart gen G data.publicWords data.registers args pin x.val u,
      ∀ x u, (B x u).used ≤ jointBudget (args u).advice.count w+(frame u).readTicks+2 ∧
        BootHeaderState (G.processorFields u pin x.val (args u).ibase (args u).hbase (args u).starbase)
          (frame u) (args u).advice (packet u) (data.publicWords u) (observed L x.val fixed) (B x u).out (B x u).memory := by
  intro G frame loc size ready loops front apart
  have result (x : {ext // PositiveExterior G args pin w ext}) (u : Fin (R+1)) :
      ∃ B : BootedPinStart gen G data.publicWords data.registers args pin x.val u,
        B.used ≤ jointBudget (args u).advice.count w+(frame u).readTicks+2 ∧
          BootHeaderState (G.processorFields u pin x.val (args u).ibase (args u).hbase (args u).starbase)
            (frame u) (args u).advice (packet u) (data.publicWords u) (observed L x.val fixed) B.out B.memory := by
    obtain ⟨tail,same,length,header⟩ := positive_common_boot_header G args pin L fixed hw size
      (fun u => (data.publicWords u 0).val) (fun u => (ready u).physical) x.val x.property
    rw [same]
    exact bootedPinStart_of_common physical id gen data packet fit args pin L x.val u tail length header
      (size u) (ready u) (loops u) (x.property u).1 (front u) (apart u)
  exact ⟨fun x u => (result x u).choose,fun x u => (result x u).choose_spec⟩

end Installed

namespace BootedPinStart

variable {dim box lanes selectors symbols : ℕ} {gen : Fragment IO}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
local notation "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)

/-- The real positive masked contribution of a shared input vanishes when
even one team cannot complete its pre-call preparation. -/
theorem product_zero (limit burst clock : ℕ) (ext : Exterior R r link → Bool)
    (agrees : PositiveExterior G args pin w ext)
    (outside : ¬ PinStart.preCallSupport (fun x u => (B x u).start) id ext) :
    (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args pin limit burst clock ext u)=0 := by
  apply PinStart.product_zero_off_support (fun x u => (B x u).start) ext agrees outside
  exact fun u h => (B ⟨ext,agrees⟩ u).zero_of_empty id limit burst clock h

local notation "active" => PinStart.preCallSupport (fun x u => BootedPinStart.start (B x u)) id
local notation "X" => {ext // PositiveExterior G args pin w ext ∧ active ext}

variable (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧
        PinStart.preCallSupport (fun z u => (B z u).start) id ext}) (u : Fin (R+1)),
      let boot := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n))
        boot.start.bank boot.memory boot.pins boot.used limit)

/-- Use the calibrated continuation only after the tuple of physical prefixes
establishes joint reachability. All earlier pin states and traces are retained. -/
noncomputable def supportedTeam (x : X) (u : Fin (R+1)) : PositiveTeam id gen n w :=
  (next x u).team burst cap (B ⟨x.val,x.property.1⟩ u).frameFit

/-- The supported team has the original booted registers, memory and pin dictionary. -/
theorem supportedTeam_start (x : X) (u : Fin (R+1)) :
    (supportedTeam id B limit burst cap next x u).start = (B ⟨x.val,x.property.1⟩ u).start := rfl

/-- The true signed positive branch, with its exact remaining clock after
bootstrap, on each shared exterior used by the private decoder. -/
theorem supportedTeam_value (paid : ∀ x u, (B x u).used ≤ limit) (x : X) (u : Fin (R+1)) :
    let T := supportedTeam id B limit burst cap next x u
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin limit burst (n^25) x.val u =
      boundedValue (signedBody id) T.pub (install gen n T.routines) T.bank T.memory
        (T.limit-T.used) T.burst (n^25) :=
  (B ⟨x.val,x.property.1⟩ u).team_value id limit burst (paid _ u) cap (next x u)

end BootedPinStart
end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenReturnInputs.lean
section

/-! # The retained input of a returned geometry computation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction

/-- Change proven-equal machine inputs without transporting the event list,
final bank or final memory. -/
def Returns.changeInputs {w : ℕ} {c : Code} {p q : Arg → Word w} {a b : TeamOpcode.Macros w 8}
    {s t : Bank w} {m n : Memory w} (ret : Returns c p a s m)
    (publicWords : p=q) (macros : a=b) (registers : s=t) (memory : m=n) :
    Returns c q b t n :=
  ⟨ret.val,by subst q b t n; exact ret.property⟩

/-- The observations used by every later call are the very original ones. -/
theorem Returns.changeInputs_val {w : ℕ} {c : Code} {p q : Arg → Word w} {a b : TeamOpcode.Macros w 8}
    {s t : Bank w} {m n : Memory w} (ret : Returns c p a s m)
    (pub : p=q) (mac : a=b) (bank : s=t) (ram : m=n) :
    (ret.changeInputs pub mac bank ram).val=ret.val := rfl

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM RoutingISA.Evaluator RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type}
    {G H : Wiring R r t d link inner n Edge} (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool)

/-- A team’s substituted pin width only uses its index and the fixed pin count. -/
theorem Wiring.pinLayout_guessWidth_at (i₀ h₀ s₀ i₁ h₁ s₁ : ℕ) :
    (G.pinLayout u i₀ h₀ s₀).guessWidth=(H.pinLayout u i₁ h₁ s₁).guessWidth := rfl

/-- The literal, exterior and supplied pin bits form the initial memory.
The three later scratch addresses may be chosen independently on both sides. -/
theorem Wiring.processorMemory_at (same : G=H) (i₀ h₀ s₀ i₁ h₁ s₁ : ℕ) :
    let fields := G.processorFields u pin ext i₀ h₀ s₀
    RAMMemory.initialMemory fields.header.length (TeamTapeInputEmit.headerWord w fields.header) =
      processorMemory (H.processorFields u pin ext i₁ h₁ s₁) w := by
  subst H
  rfl

end TeamContraction

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator

/-- The installed evaluator uses the same native routines at the raw startup
and at the pin continuation, independently of the chosen boot witness. -/
theorem BootedPinStart.installed_routines_at {R r t d link inner n w : ℕ} {Edge : Type}
    {gen : Fragment IO} {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {u : Fin (R+1)} (B : BootedPinStart gen G pub reg args pin ext u) :
    install gen n (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)) =
      install gen n B.start.routines := rfl

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootedPinLibrary.lean
section

/-! # The installed library of a returned native pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {u : Fin (R+1)} (B : BootedPinStart gen G pub reg args pin ext u)

/-- The installed instruction routines are fixed before any guesses are read. -/
theorem BootedPinStart.start_routines :
    B.start.routines = TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n) := rfl

/-- Identify the installed library by its routines without expanding the instructions. -/
theorem BootedPinStart.installed_routines :
    install gen n B.start.routines = install gen n (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)) :=
  B.installed_routines_at.symm

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootedRawPin.lean
section

/-! # The raw substituted row at all the booted signed pin returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open RoutingISA RoutingISA.Pins RoutingISA.Evaluator VPVNP.BurstRAM CellMacro.Generator ProcessorSlots
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (ib hb sb : Fin (R+1) → ℕ)

/-- A raw row is guessed by the lead team. The others have an empty local
guess and physically write zero on their entire inactive substitution array. -/
theorem Wiring.substitution_jointGuess (raw : Fin d → Bool) (u : Fin (R+1)) (m : Memory w) :
    let L := G.pinLayout u (ib u) (hb u) (sb u)
    SubstitutionAt L (extendGuess ((G.jointGuess ib hb sb).symm raw u)) m ↔
      SubstitutionAt L (extendGuess raw) m := by
  intro L
  by_cases lead : u=0
  · subst u
    rfl
  · have inactive (i : ℕ) : ¬ L.active i := fun h => lead (Fin.ext h.1)
    simp only [SubstitutionAt,ite_eq_right (inactive _)]

variable {gen : Fragment IO} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {col : Fin d → Bool} {ext : Exterior R r link → Bool}
    (B : ∀ u, BootedPinStart gen G pub reg args col ext u)

local notation3 (prettyPrint := false) "sub" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "live" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "ref" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "layout" => fun u => G.pinLayout u ((args u).ibase) ((args u).hbase) ((args u).starbase)
local notation3 (prettyPrint := false) "digits" => (G.jointGuess sub live ref).symm

/-- The original raw row of (11.2) is physically present at the exact pin
returns in the joint exterior prefix decomposition. The calling column is
independent of these substituted row bits. -/
theorem ProcessorSlots.BootedPinStart.raw_substitution (raw : Fin d → Bool) (u : Fin (R+1))
    (apart : Separated (layout u)) :
    SubstitutionAt (layout u) (extendGuess raw) ((B u).pins (digits raw u)).val.2.2 := by
  apply (G.substitution_jointGuess sub live ref raw u _).mp
  rw [((B u).outputs (digits raw u)).2.2.2.2]
  intro i hi
  exact preparedMemory_substitute (layout u) _ _ apart le_rfl hi

/-- The immutable raw row survives the actual geometry return at every booted
team when its scratch region starts after the two pin arrays. -/
theorem ProcessorSlots.BootedPinStart.raw_geometry (raw : Fin d → Bool) (u : Fin (R+1))
    (apart : Separated (layout u)) {fresh dest clock o : ℕ} {outputs : Fin o → ℕ}
    {trace : List (TeamRAM.Event w)} {last : Bank w} {mem : Memory w} :
    let chosen := (B u).pins (digits raw u)
    PackedHistoryCircuit.GeometryReturn (pub u) (RoutingISA.CompactMachine.install gen n (B u).start.routines)
      chosen.val.2.1 chosen.val.2.2 fresh dest clock outputs trace last mem →
    (layout u).ibase+(layout u).count ≤ fresh → SubstitutionAt (layout u) (extendGuess raw) mem := by
  intro chosen returned upper
  exact Diagonal.ExternalSew.substitution_geometry (BootedPinStart.raw_substitution G B raw u apart) returned upper

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalChosenBootPinStart.lean
section

/-! # The signed pin state on the chosen reader's physical site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins TeamScales
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open RoutingISA.CompactMachine CellMacro.Generator JointHeader
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
    {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {C : CommonField paid aux q k s ord}
    {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pinSize pc routines a link n ec : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pinSize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
    (L : Routing.WireLayout (R+1) r link)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinSize
local notation "off" => adviceOffsetWith physical r 32 64 w n
local notation "start" => freeStartWith physical r 32 64 w n
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2200000 in
/-- Choose the actual native-valued positive pin start on any exterior with the
common positive header. Its preserved source contains the installed boot,
geometry and private description bits, before joining any routed payloads. -/
theorem ChosenReader.booted_sitesCommon (gen : Fragment IO) (tail : List Bool) (length : (true::tail).length=L.header)
    (ext : Exterior R r link → Bool)
    (common : ∀ b, (L.exteriorEquiv ext).broadcast b = headerBits (true::tail) length)
    (u : Fin (R+1)) (pin : Fin indexWidth → Bool) (regions : JointRoom D start a boot geom)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^w) :
    let T := reader.startupSitesWith physical P S place fit D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth link n ec fit
    let args := fun v : Fin (R+1) => (arena).unitAddresses off (pack v)
    let ad := args u
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let f := G.transferFrame u ad.header ad.dst
    ad.Fitted G u (pack u) (T.publicWords u) off → modeTag (w := w) G args pin ext u ≠ 0 →
    ∃ B : BootedPinStart gen G T.publicWords T.registers args pin ext u,
      B.used ≤ jointBudget ad.advice.count w+f.readTicks+2 ∧
      BootHeaderState F f ad.advice (pack u) (T.publicWords u) (true::tail) B.out B.memory ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  intro T G args ad F f ready tag
  let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
  have hdr : 0 < L.header := by rw [←length]; simp
  have fields := reader.arena_fitsWith physical P S fit valuation entry totals extension L u hdr copies ceiling
  have operands := reader.siteOperands_arenaWith physical P S fit valuation entry totals extension L u
  rw [operands] at fields
  have loops : LoopFits w (G.pinLayout u ad.ibase ad.hbase ad.starbase) := fields.2.2.2.2.1
  obtain ⟨es,z,mz,run,cost,_,post,image⟩ := reader.arena_header_startupCommonWith physical P S fit
    valuation entry totals extension L D boot geom bootBits geomBits strings (true::tail) length ext common u pin
    mac (T.registers u) regions hdr copies ceiling
  rw [operands] at run cost post image
  have paid : traceCost es ≤ jointBudget ad.advice.count w+f.readTicks := by
    change traceCost es ≤ jointBudget reader.packetBitCount w+f.readTicks
    rw [reader.packetAt_length] at cost
    exact cost
  obtain ⟨B,small,_,out,mem⟩ := bootedPinStart_of_header gen G T.publicWords T.registers args pin ext u tail
    ready loops tag es z mz run paid post
  exact ⟨B,small,out ▸ mem ▸ post,image⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalChosenJointBoot.lean
section

/-! # Positive pre-call support on the chosen residue reader's installed tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins TeamScales
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open CellMacro.Generator JointHeader
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
    {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {C : CommonField paid aux q k s ord}
    {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pinSize pc routines a link n ec : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pinSize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
    (L : Routing.WireLayout (R+1) r link)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinSize
local notation "off" => adviceOffsetWith physical r 32 64 w n
local notation "start" => freeStartWith physical r 32 64 w n
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
/-- Select the signed pin states for all positive exteriors of the actual
reader in one family. Both the gathered reference packet and the copies of
the geometric and private source bits are read from this same physical
site table, including arbitrary payload and padding positions. -/
theorem ChosenReader.booted_positive_sites (gen : Fragment IO) (fixed : Routing.Block (R+1))
    (pin : Fin indexWidth → Bool) (regions : JointRoom D start a boot geom)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^w) (hw : 0 < w) :
    let T := reader.startupSitesWith physical P S place fit D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth link n ec fit
    let args := fun u : Fin (R+1) => (arena).unitAddresses off (pack u)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).Fitted G u (pack u) (T.publicWords u) off ∧
      packetUnitBudget (args u).advice.count w (frame u) (loc u) ≤ T.limit.val) →
    ∃ B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
        BootedPinStart gen G T.publicWords T.registers args pin x.val u,
      ∀ x u, let ad := args u
        let F := G.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
        (B x u).used ≤ T.limit.val ∧
        BootHeaderState F (frame u) ad.advice (pack u) (T.publicWords u)
          (observed L x.val fixed) (B x u).out (B x u).memory ∧
        JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  intro T G args frame loc ready
  have choose (x : {ext // PositiveExterior G args pin w ext}) (u : Fin (R+1)) :
      ∃ B : BootedPinStart gen G T.publicWords T.registers args pin x.val u,
      let ad := args u
      let F := G.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      B.used ≤ T.limit.val ∧
      BootHeaderState F (frame u) ad.advice (pack u) (T.publicWords u) (observed L x.val fixed) B.out B.memory ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
    obtain ⟨tail,same,length,header⟩ := positive_common_boot_header G args pin L fixed hw (fun _ => rfl)
      (fun u => (T.publicWords u 0).val) (fun u => (ready u).1.physical) x.val x.property
    obtain ⟨B,paid,read,source⟩ :=
      reader.booted_sitesCommon physical P S fit valuation entry totals extension L D boot geom bootBits geomBits strings
        gen tail length x.val header u pin regions copies ceiling (ready u).1 (x.property u).1
    change B.used ≤ jointBudget (args u).advice.count w+(frame u).readTicks+2 at paid
    have room := (ready u).2
    unfold packetUnitBudget at room
    refine ⟨B,paid.trans (by omega),?_,source⟩
    rw [same]
    exact read
  exact ⟨fun x u => (choose x u).choose,fun x u => (choose x u).choose_spec⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootedPinExecution.lean
section

/-! # Building a live column from the actual booted and jointly returning teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ChosenReader

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pin exp t link inner : ℕ} (reader : ChosenReader chart (R+1) r mult tally w pin)
    {Edge : Type} {dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)

local notation "h" => pairedTableParameters (k+1) s
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "codec" => boxPinCodec h reader.rankFits reader.boxFits
local notation "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock (k+1))

variable (G : Wiring R r t ((pairedTableParameters (k+1) s+2)*pin) link inner (k+1) Edge)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (limit burst : ℕ) (cap : TeamScales.width (k+1) (1/2) ≤ burst)
    (Path : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Type) [∀ raw, Fintype (Path raw)]
    (assigned : ∀ raw, Path raw → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (e.Entry ⊕ ι) exp)

set_option maxRecDepth 4500
set_option maxHeartbeats 1300000

variable (j : Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r))
    (B : (x : {ext // PositiveExterior G args ((boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j) w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args ((boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j) x.val u)

local notation3 (prettyPrint := false) "active" => PinStart.preCallSupport (fun x u => (B x u).start) id
local notation3 (prettyPrint := false) "X" => {ext // PositiveExterior G args ((boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j) w ext ∧ active ext}

variable (next : (x : {ext // PositiveExterior G args ((boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j) w ext ∧
        PinStart.preCallSupport (fun z u => (B z u).start) id ext}) → (u : Fin (R+1)) →
      let bt := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation id gen (k+1) (pub u) (TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock (k+1))) bt.start.bank bt.memory bt.pins bt.used limit)

local notation3 (prettyPrint := false) "teams" => BootedPinStart.supportedTeam id B limit burst cap next

/-- On the chosen reader pin the physical boot fixes the support, local
pin dictionaries, native program, rejection of every losing exterior and the
remaining clocks. The cell checks and the path bijection use the complete
tuple of jointly returning teams. -/
noncomputable def executionOfBoots (paid : ∀ x u, (B x u).used ≤ limit)
    (joined : (x : X) → (a : (u : Fin (R+1)) → (teams x u).Prefix) →
      JoinedCells (fun u => (teams x u).pub) (fun u => (teams x u).postMemory) (fun u => (teams x u).generated) a)
    (fiber : NativeColumnFiber reader teams joined Path assigned j) :
    reader.WiredPinExecution id gen G args mac pub reg limit burst Path assigned j :=
  ⟨active,BootedPinStart.product_zero id B limit burst ((k+1)^25),teams,joined,
    BootedPinStart.supportedTeam_value id B limit burst cap next paid,fiber⟩

end Diagonal.ChosenReader

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedBootedSites.lean
section

/-! # The installed signed task and cube fields on the reachable physical pin starts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamScales
open Branch Crossing TeamContraction TeamContraction.ProcessorSlots GeometryAdvice
open CellMacro.Generator JointHeader BorderVNP.Cube TeamSite
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
    {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {C : CommonField paid aux q k s ord}
    {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pinSize a link n ec cubeN box lanes copies symbols : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pinSize)
    (id : TableEntry cubeN box lanes copies symbols → ℕ)
    (S : SiteData R r 64 32 w a)
local notation3 (prettyPrint := false) "prog" => (withStartup (signedBody id)).program
local notation3 (prettyPrint := false) "physical" => TimedProcessor.machine prog (siteLibrary SparseExterior.driver) (fun _ => some false)
variable (fit : fitsWith (TimedProcessor.machine (withStartup (signedBody id)).program
      (siteLibrary SparseExterior.driver) (fun _ => some false)) 64 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ)
    (L : Routing.WireLayout (R+1) r link)
    (layout : Fin (R+1) → SignedTaskArena.Layout) (raw team subtotal : Fin (R+1) → ℕ)
    (old : Fin (R+1) → Fin 81 → Word w) (fresh profile gates outputCount outputWidth geomOff ell d blocks : ℕ)
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "overlay" => fun v => CubeHeaderInstall.jointFields v
  fresh profile gates outputCount outputWidth geomOff ell d cubeN blocks box lanes symbols
local notation3 (prettyPrint := false) "exts" => fun u : Fin (R+1) =>
  overlay ((layout u).extension (raw u) (team u) (subtotal u) (old u))
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (exts u)
local notation3 (prettyPrint := false) "packs" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinSize
local notation3 (prettyPrint := false) "off" => adviceOffsetWith physical r 32 64 w n
local notation3 (prettyPrint := false) "startAt" => freeStartWith physical r 32 64 w n
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6500 in
/-- The one timed signed program with its sparse private routine starts on the
actual reader packet with the complete cube, signed-task and geometry words.
Every positive exterior gives these same fields at the selected boot memory. -/
theorem ChosenReader.signed_booted_sites (fixed : Routing.Block (R+1)) (pin : Fin indexWidth → Bool)
    (regions : JointRoom D startAt a boot geom)
    (copyRoom : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^w) (hw : 0 < w) :
    let T := reader.startupSitesWith physical prog S place fit D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical prog T indexWidth link n ec fit
    let args := fun u : Fin (R+1) => (arena).unitAddresses off (packs u)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).Fitted G u (packs u) (T.publicWords u) off ∧
      packetUnitBudget (args u).advice.count w (frame u) (loc u) ≤ T.limit.val) →
    ∃ B : (x : {z // PositiveExterior G args pin w z}) → (u : Fin (R+1)) →
        BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin x.val u,
      ∀ x u, let ad := args u
        let F := G.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
        let hdr := observed L x.val fixed
        let pub := T.publicWords u
        let mem := (B x u).memory
        (B x u).used ≤ T.limit.val ∧
        BootHeaderState F (frame u) ad.advice (packs u) pub hdr (B x u).out mem ∧
        JointImage D startAt a boot geom (bootBits u) (geomBits u) strings u.val F ∧
        LocalRow.BootPins pub (frame u) (exts u) hdr mem ∧
        ∀ j : Fin 81, mem ((pub 0).val+31+j.val) =
          (layout u).extension (raw u) (team u) (subtotal u) (overlay (old u)) j := by
  intro T G args frame loc ready
  obtain ⟨B,kept⟩ := reader.booted_positive_sites physical prog S fit valuation entry totals exts L
    D boot geom bootBits geomBits strings SparseExterior.driver fixed pin regions copyRoom ceiling hw ready
  refine ⟨B,?_⟩
  intro x u ad F hdr pub mem
  obtain ⟨paid,packet,image⟩ := kept x u
  obtain ⟨pins,fields⟩ := reader.signedStartup_boot (layout u) arena (valuation u) (entry u) (totals u)
    (raw u) (team u) (subtotal u) (old u) fresh profile gates outputCount outputWidth geomOff ell d cubeN blocks box
    lanes symbols packet
  rw [(layout u).cube_extension_signed (raw u) (team u) (subtotal u) (old u)] at pins
  exact ⟨paid,packet,image,pins,fields⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootedSupportedReaderClock.lean
section

/-! # The charged lead reader on a booted positive prefix and returning private calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier Diagonal
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.JointHeader RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator
open BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local notation "par" => pairedTableParameters (k+1) s
local notation "J" => e.Entry ⊕ ι
local notation "bits" => (par+2)*pin
local notation "query" => Board.Physical par pin w J
local notation "guesses" => Guess (Fin par) reader.gridRank (Nat.clog 2 C.p+1) (Nat.clog 2 C.p)

variable {sites t link inner n : ℕ} {Edge : Type} {gen : Fragment IO}
    {W : Wiring R sites t ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool} {ext : Exterior R sites link → Bool}
    (B : BootedPinStart gen W pub reg args col ext 0)
local notation3 (prettyPrint := false) "ad" => args 0
local notation3 (prettyPrint := false) "fr" => W.transferFrame 0 (args 0).header (args 0).dst
local notation3 (prettyPrint := false) "loc" => W.pinLayout 0 (args 0).ibase (args 0).hbase (args 0).starbase
local notation3 (prettyPrint := false) "src" => W.processorFields 0 col ext (args 0).ibase (args 0).hbase (args 0).starbase
local notation3 (prettyPrint := false) "mac" => install gen n B.start.routines

/-- Starting before the local deadline is assigned, every returning team-zero
reader uses at most its seven guard instructions and the charged chosen
circuit. The loaded registers and the branch-updated pin registers are read
at their own physical stages. -/
theorem BootedPinStart.supported_lead_ticks {dim box lanes sels syms : ℕ} {id : TableEntry dim box lanes sels syms → ℕ}
    (p : B.start.Prefix id) (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=R+1)
    (subt : ℕ) (extension : Fin 81 → Word w) (hdr : List Bool)
    (iBase : (args 0).ibase=A.ibase) (hBase : (args 0).hbase=A.hbase) (dst : (args 0).advice.dst=A.dense)
    (frame : (pub 0 0).val=A.frame) (stride : (loc).stride<2^w)
    (total : sites*(W.program.length+t)<2^w) (width : bits ≤ sites*(W.program.length+t))
    (loop : Pins.LoopFits w loc) (sep : Pins.Separated loc)
    (geometry : A.next≤l.cube.header.header) (index : bits ≤ A.count)
    (call : Returns callOwnedCells (pub 0) mac p.2.val.2.1 p.2.val.2.2)
    (z : Returns (finishExpansion signedOccurrences) (pub 0) mac call.val.2.1 call.val.2.2)
    {claim : List (List Bool)} {rows : Fin (R+1) → Fin (par+Fintype.card J) → ℕ}
    (receipt : PositiveFields.FinishInput 0 rows subt (pub 0) mac call.val.2.1 call.val.2.2 claim)
    (placed : receipt.post=l.after)
    (protect : ∀ a<l.after.start, a≠(pub 0 0).val+35 → receipt.selected a=call.val.2.2 a) :
    let u := Fintype.card query
    let v := Fintype.card guesses
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    BootHeaderState src fr (ad).advice packet (pub 0) hdr B.out B.memory →
    pub 0 20=word w start → packet.entry.length*w ≤ A.copied → l.endAddress w u v reader.gates<2^w →
    ReaderKept A packet.entry.length bits B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
    ∀ ret : Returns leadEntry (pub 0) mac z.val.2.1 z.val.2.2, traceCost ret.val.1 ≤ 7+reader.charge := by
  intro u v start packet loaded op advice endFit before ret
  have same : (loc).guessWidth=bits := by simp [Pins.Layout.guessWidth,Wiring.pinLayout]
  let row : Fin bits → Bool := fun j => p.1 (Fin.cast same.symm j)
  have spell : (B.pins p.1).val.1.flatMap TeamRAM.Event.choices=List.ofFn row := by
    have castTape {a b : ℕ} (e : a=b) (g : Fin a → Bool) :
        List.ofFn g=List.ofFn (fun i : Fin b => g (Fin.cast e.symm i)) := by
      subst b
      rfl
    exact (B.outputs p.1).1.trans (castTape same p.1)
  have atCall := CellDispatch.memory_after_owned_calls call.property
  have carried : ReaderKept A packet.entry.length bits B.memory (B.pins p.1).val.2.2 call.val.2.2 := atCall.symm ▸ before
  rw [iBase,hBase] at loaded loop sep stride
  have adviceEq : (ad).advice=⟨(ad).advice.offset,(ad).advice.count,A.dense⟩ := by
    rcases h : (ad).advice with ⟨o,c,v⟩
    have eq := h ▸ dst
    exact congrArg (fun d => AdviceLayout.mk o c d) eq
  rw [adviceEq] at loaded
  exact reader.leadTicks_after_finish l A pdim gdim teams subt extension W (ad).starbase ext row col fr
    (ad).advice.offset (ad).advice.count (pub 0) mac hdr B.start.bank B.memory (B.pins p.1) spell claim rows receipt placed z
    loaded op frame stride total width loop sep geometry index advice endFit protect carried ret

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeProfilePrefix.lean
section

/-! # Every returning pre-call path has a genuine decoded geometry history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit CellMacro.Generator BorderVNP.Cube BorderVNP.Cube.Tally
open private before_iff from OAI.Computability.BorderVNP.PackedSparseArgumentControls

variable {dim box lanes selectors symbols n w k : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} {pub : Arg → Word w} {routines : TeamOpcode.Macros w 8}
    (f : BroadcastFrame) {bank : Bank w} {initial : Memory w} {trace z saved}
local notation "mac" => install gen n routines

/-- The public history check occurs before all private cells and before any
subtotal test. Extract its genuine returning execution from an arbitrary
returned pre-call path, even when that path's future contribution vanishes. -/
theorem profile_from_preparation (boot : Runs pub mac JointHeader.bootHeader bank initial trace z saved)
    (stable : f.Stable (readings z)) (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (bits : Fin k → Bool) (p : SignedPreps id pub routines gen n _ saved pins bits) :
    Nonempty (Returns (withStartup pinGeometry) pub mac bank initial) := by
  let stages := (SignedPrep.visitsEquiv id pub mac (pins bits).val.2.1 (pins bits).val.2.2).symm p
  obtain ⟨g,mg,ge,_,_,geo,_⟩ := Runs.seq_iff.mp ((before_iff dim (selectorWidth dim selectors lanes)).mp stages.profile.property)
  obtain ⟨_,_,pre,head,_,start,copy⟩ := Runs.seq_iff.mp boot
  exact ⟨⟨(dispatchPrefix f saved pre head++((pins bits).val.1++ge),g,mg),
    (evaluation_startup_iff f pinGeometry start copy stable positive).mpr ⟨_,rfl,(pins bits).property.seq geo⟩⟩⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalParsedProfileReturn.lean
section

/-! # Geometry returns forced by a jointly prepared exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r link : ℕ} {L : WireLayout (R+1) r link} {hdr : List Bool}

/-- All copied broadcast bits equal the parsed header on this exterior, for
arbitrary relay and payload wires. -/
theorem HeaderExterior.broadcast_eq (ext : HeaderExterior L hdr) (len : hdr.length = L.header) (b : Block (R+1)) :
    (L.exteriorEquiv ext.val).broadcast b = headerBits hdr len := by
  funext j
  have whole := ext.property b
  change List.ofFn ((L.exteriorEquiv ext.val).broadcast b) = hdr at whole
  have entry := List.getElem_of_eq (i := j.val) whole (by simp)
  simpa only [List.getElem_ofFn, headerBits] using entry

namespace ProcessorSlots
open RoutingISA.CompactMachine PackedHistoryCircuit

variable {t d inner n w axes box lanes selectors symbols : ℕ} {Edge : Type}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub reg args pin ext u)

/-- The genuine pin and preparation at this booted team contain a returning
execution of the installed guarded geometry, starting at its actual time-zero RAM. -/
theorem BootedPinStart.profileOfPrefix (p : B.start.Prefix id) :
    let ad := args u
    let fields := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let native := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
    Nonempty (Returns (withStartup pinGeometry) (pub u) native (reg u) (processorMemory fields w)) := by
  intro ad fields native
  have run : Runs (pub u) (install gen n native) bootHeader (reg u) (processorMemory fields w)
      B.trace B.out B.memory := by
    rw [←siteLibrary_installed gen n]
    exact B.boot
  have geometry := profile_from_preparation (G.transferFrame u ad.header ad.dst) run B.stable B.positive
    B.pins p.1 p.2
  rw [←siteLibrary_installed gen n] at geometry
  exact geometry

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentDirectoryReturn.lean
section

/-! # The real fragment emitter and stable bucket on every returning path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator.ScheduleClock

variable {w u v k ctl : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (a : SignedTaskArena.Layout)
local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => Layout.fromFrame head mem

/-- Recover the sparse emitter's actual intermediate image and the stable bucket
result at the final registers and memory of the given native return. -/
theorem emission_of_return (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (low : head+112 ≤ ctl) (below : ctl+37 ≤ a.fragments.quads)
    (cables : (f).host.count = a.cube.cables) (raw : mem (head+9) ≤ a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w)
    {es t mt} (run : Runs pub mac emitBucket s m es t mt) :
    ∃ e : SparseEmission a f m fit cellCount.symm, e.bank=t ∧ e.output=mt := by
  obtain ⟨_,_,_,rr,_,_,r,middle,_,image,_,result⟩ :=
    emitBucket_run pub mac s m a ctl u v k fit ptr words low below cables raw cellCount high
  obtain ⟨_,rfl,rfl⟩ := run.unique_of_deterministic (by decide) rr
  have quads : (f).quads=a.fragments.quads := by
    change mem (mem (head+92)+28)=_
    rw [ptr]
    exact words ⟨28,by decide⟩
  exact ⟨⟨.ofWords r middle,_,_,image,result,quads,cables,raw⟩,rfl,rfl⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
