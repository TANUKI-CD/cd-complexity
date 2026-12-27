-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellPacketEncodeRecord
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.PackedBankEmitBound
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import OAI.Computability.BorderVNP.CellPacketDispatch
import OAI.Computability.BorderVNP.PackedBankBoxOrdinal
import OAI.Computability.BorderVNP.ShortenPublicRelativeBatch
import OAI.Computability.BorderVNP.DiagonalPayloadBound
import OAI.Computability.BorderVNP.CoverLorentzSiteLoad
import OAI.Computability.BorderVNP.ShortenPublicRelative
import OAI.Computability.BorderVNP.PackedBankProfiles
import OAI.Computability.BorderVNP.ShortenEpochProfileRecords

-- OAI/Computability/BorderVNP/PackedBankSiteOperands.lean
section

/-! # The profile packet operands at their sewn cable addresses

The physical words in a seed packet are the matched count, histogram, site
staging offset and canonical cable bases in its owning cell. The geometry's
endpoint choices give the source spoke at the origin, and the destination
spoke and source feeder at every terminal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell CellSparse BankCircuit BankJoint
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S)

/-- The fine site of one inserted template node in the sewn layout. -/
def seedSite (v : TemplateSite e) : (G e p bin perm positive first q).Site := .inr ⟨a,v⟩

private noncomputable abbrev J := blocks p.layout bin perm m a
variable {C : Type} (cell : (G e p bin perm positive first q).Site → C)
variable (aux : (G e p bin perm positive first q).Site → ℕ)
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (boxID : TemplateSite e → ℕ)

/-- The actual raw operand vector at this seed, using its assigned merged box IDs. -/
noncomputable def physicalRaw : Raw e → ℕ
  | .inl i => i.elim (J p bin perm (m := m) a) (q a).val
  | .inr ⟨v,none⟩ =>
    let G := G e p bin perm positive first q
    let u : G.Site := .inr ⟨a,v⟩
    CellAddresses.siteBase G cell (cell u) siteID aux ⟨u,rfl⟩
  | .inr ⟨v,some none⟩ => boxID v
  | .inr ⟨v,some (some b)⟩ => (reference e v b).elim 0 fun z =>
    let G := G e p bin perm positive first q
    cableBase G cell aux edgeID portID (.inr (.inr ⟨a,z.1⟩)) z.2

variable (W : CellBanks (G e p bin perm positive first q) cell aux)

private noncomputable abbrev raw := physicalRaw e p bin perm positive first q a cell aux siteID edgeID portID boxID

/-- The address of a strided block lane in a packed cable is its contiguous physical offset. -/
theorem lane_add (base : ℕ) {c w : ℕ} (i : Fin c) (k : Fin w) :
    (⟨base,w,1⟩ : Port).atBit i k = base + (finProdFinEquiv (i,k)).val := by
  simp [Port.atBit,Nat.mul_comm,Nat.add_comm]
  omega

/-- The origin spoke read from the returned raw packet is the true physical selector of its sewn assignment. -/
theorem origin_spoke (t : Fin D × Bool) :
    let v := seedSite e p bin perm positive first q a (.inl ())
    let x := originWords e (raw e p bin perm positive first q a cell aux siteID edgeID portID boxID)
    selector (A := e.count) (j := J p bin perm (m := m) a) (W.read v) (BankPacket.physicalPort m x (.inl t)) =
      selectors e p bin perm positive first q a (W.wires edgeID portID v) t := by
  intro v x
  funext i k
  apply congrArg finTwoEquiv.symm
  let G := G e p bin perm positive first q
  let u : G.Edge := .inr (.inr ⟨a,.inl t⟩)
  change W.read v ((⟨cableBase G cell aux edgeID portID u true,Nat.clog 2 e.count,1⟩ : Port).atBit i k) = _
  rw [lane_add]
  exact cable_read G cell aux W edgeID portID u true (finProdFinEquiv (i,k))

/-- The selected destination end of a spoke carries the actual terminal's selector blocks. -/
theorem terminal_spoke (t : Fin D × Bool) :
    let v := seedSite e p bin perm positive first q a (.inr (.inl t))
    let x := terminalWords e (raw e p bin perm positive first q a cell aux siteID edgeID portID boxID) t
    selector (A := e.count) (j := J p bin perm (m := m) a) (W.read v)
        (BankPacket.physicalPort m x (.inr (.inl ()))) =
      selectors e p bin perm positive first q a (W.wires edgeID portID v) t := by
  intro v x
  funext i k
  apply congrArg finTwoEquiv.symm
  let G := G e p bin perm positive first q
  let u : G.Edge := .inr (.inr ⟨a,.inl t⟩)
  change W.read v ((⟨cableBase G cell aux edgeID portID u false,Nat.clog 2 e.count,1⟩ : Port).atBit i k) = _
  rw [lane_add]
  exact cable_read G cell aux W edgeID portID u false (finProdFinEquiv (i,k))

/-- The physical feeder starts at the terminal and has the source template's
copy order even when its count vanishes. -/
theorem terminal_feeders (t : Fin D × Bool) :
    let v := seedSite e p bin perm positive first q a (.inr (.inl t))
    let x := terminalWords e (raw e p bin perm positive first q a cell aux siteID edgeID portID boxID) t
    feeders (b := m) (q a).val (W.read v) (fun u => BankPacket.physicalPort m x (.inr (.inr (.inr u)))) =
      feederBlocks e p bin perm positive first q a (W.wires edgeID portID v) t := by
  intro v x
  funext f i k
  let G := G e p bin perm positive first q
  let u : G.Edge := .inr (.inr ⟨a,.inr (.inl (f,t))⟩)
  change W.read v ((⟨cableBase G cell aux edgeID portID u true,m,1⟩ : Port).atBit i k) = _
  rw [lane_add]
  exact cable_read G cell aux W edgeID portID u true (finProdFinEquiv (i,k))

end Packing.BankSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankInstall.lean
section

/-! # Selecting the true physical fields for every seed packet

The cell address pass produces canonical starts for source and destination
cable ends and the site staging areas. Each bank template reads a static
slot of that pass. Empty rectangle pins use one shared zero gate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening.StaticRows VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

/-- Cell address pass output order: cable/argument ends, site prefixes, then
the three ends of the internal, auxiliary, and supplied regions of each cell. -/
abbrev Views := CellAddressViews.View

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) {S : Type*} [Fintype S]
variable {n p C : ℕ} (seed : S ↪ Fin n) (oldSites oldEdges : ℕ)

private abbrev V := Views (siteCapacity e oldSites n) (edgeCapacity e oldEdges n) p C

private noncomputable def endPin (s : S) (u : TemplateEdge e) (source : Bool) :
    V (p := p) (C := C) e oldSites oldEdges (n := n) :=
  let k := edgeSlot e oldEdges (seed s) u
  if source then .inl (.inl (.inl k)) else .inl (.inl (.inr k))

variable {σ : Type*} [Fintype σ] {w : ℕ}
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (view : Frame σ (V (p := p) (C := C) e oldSites oldEdges (n := n) × Fin w))
variable (ids : Frame σ (Fin (siteCapacity e oldSites n) × Fin w))

/-- Numeric inputs of the bank circuit in terms of true site and cable address views. -/
noncomputable def rawWord (x : σ → Bool) (s : S) : Raw e → ℕ
  | .inl i => value (fun j => counts.eval x (s,i,j))
  | .inr ⟨v,none⟩ => value (fun j => view.eval x (.inr (.inl (siteSlot e oldSites (seed s) v)),j))
  | .inr ⟨v,some none⟩ => value (fun j => ids.eval x (siteSlot e oldSites (seed s) v,j))
  | .inr ⟨v,some (some r)⟩ =>
    match reference e v r with
    | none => 0
    | some (u,source) => value (fun j => view.eval x (endPin e seed oldSites oldEdges s u source,j))

private noncomputable def zero : Frame σ Unit :=
  (Frame.initial (Empty.elim : Empty → σ)).step (fun _ => .const false)

private theorem zero_size : (zero (σ := σ)).size ≤ 1 := by
  simpa [zero] using Frame.step_size_le (Frame.initial (Empty.elim : Empty → σ))
    (fun _ : Unit => .const false) 1 (fun _ => le_rfl)

private theorem false_word {w : ℕ} : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value,Bool.toNat_false,zero_mul,zero_add] using ih

/-- Concrete Boolean pin selection from the public profile, cell-layout, and box-ID frames.
All operands are read from the exact static geometry rows. -/
noncomputable def install : Frame σ (S × Raw e × Fin w) :=
  let all := Crossing.parallelFrame counts (Crossing.parallelFrame view (Crossing.parallelFrame ids zero))
  all.select fun (i : S × Raw e × Fin w) => match i.2.1 with
    | .inl h => .inl (i.1,h,i.2.2)
    | .inr ⟨v,none⟩ => .inr (.inl (.inr (.inl (siteSlot e oldSites (seed i.1) v)),i.2.2))
    | .inr ⟨v,some none⟩ => .inr (.inr (.inl (siteSlot e oldSites (seed i.1) v,i.2.2)))
    | .inr ⟨v,some (some r)⟩ =>
      match reference e v r with
      | none => .inr (.inr (.inr ()))
      | some (u,source) => .inr (.inl (endPin e seed oldSites oldEdges i.1 u source,i.2.2))

/-- The three source programs occur once, and absent rectangular pins share one zero. -/
theorem install_size :
    (install e seed oldSites oldEdges counts view ids).size ≤ counts.size + view.size + ids.size + 1 := by
  simp only [install,Frame.select_size,Crossing.parallelFrame_size]
  have h := zero_size (σ := σ)
  omega

/-- Every actual input word of the complete packet compiler agrees with its assigned
physical source, merged directory ID, or guessed histogram. -/
theorem install_value (x : σ → Bool) (s : S) (r : Raw e) :
    value (fun j => (install e seed oldSites oldEdges counts view ids).eval x (s,r,j)) =
      rawWord e seed oldSites oldEdges counts view ids x s r := by
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · simp [install,rawWord]
  · simp [install,rawWord]
  · simp [install,rawWord]
  · cases hr : reference e v b with
    | none => simp [install,hr,rawWord,zero,false_word,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
    | some u => rcases u with ⟨u,side⟩; simp [install,hr,rawWord]

/-- The installed circuit emits all tagged seed packet words from the real profile,
address and box ordinal passes, with their source gates shared across the entire batch. -/
theorem installed_packets (first : Fin D × Bool) :
    ∃ f : Frame σ (S × Output e first × Fin w),
      f.size ≤ counts.size + view.size + ids.size + 4 + Fintype.card S *
        ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      ∀ x s, let raw := rawWord e seed oldSites oldEdges counts view ids x s
        Fits e w raw → ∀ z : Output e first, (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) →
          value (fun j => f.eval x (s,z,j)) =
            (CellSparse.Packet.fieldList CellSparse.Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  obtain ⟨f,hf,he⟩ := exists_packetFrame e first w (install e seed oldSites oldEdges counts view ids)
  refine ⟨f,?_,?_⟩
  · have hs := install_size e seed oldSites oldEdges counts view ids
    omega
  · intro x s
    have h := he x s
    dsimp only at h ⊢
    rw [funext (install_value e seed oldSites oldEdges counts view ids x s)] at h
    exact h

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankInstalledAddresses.lean
section

/-! # Certified physical addresses in the installed packet program

The returned site offset and cable starts are the addresses actually read
by the private checker in the sewn pack's owning cell. The proof uses the
same shared/private or crossing/supplied selection as the concrete address
circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {n s k u C d h w : ℕ} (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
variable (seed : S ↪ Fin n) (portID : P ↪ Fin u)
variable (cell : (L e p bin perm positive first q).Site → Fin C)
variable (aux : (L e p bin perm positive first q).Site → ℕ)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (ids : Frame σ (Fin (siteCapacity e s n) × Fin w))
variable {x : σ → Bool}
variable (rep : Represents (L e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
  (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (fit : ∀ c, let N := L e p bin perm positive first q
  guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include rep fit in
/-- The geometry packet carries the absolute start of the owning site's auxiliary slab. -/
theorem installed_site_value (a : S) (v : TemplateSite e) :
    let N := L e p bin perm positive first q
    let t : N.Site := .inr ⟨a,v⟩
    value (fun j => (install e seed s k counts (CellAddressViews.frame F) ids).eval x (a,.inr ⟨v,none⟩,j)) =
      siteBase N cell (cell t) (siteRows e p oldSite seed) aux ⟨t,rfl⟩ := by
  rw [install_value]
  change value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl (siteSlot e s (seed a) v)),j)) = _
  rw [siteSlot_actual e p oldSite seed]
  exact CellAddressViews.site_value _ _ _ _ _ _ F rep fit _

include rep fit in
/-- The chosen source/destination reference gives the canonical word start inside its
own cell, both for shared internal cables and for nonlocal supplied cables. -/
theorem installed_endpoint_value (a : S) (v : TemplateSite e) (r : Bases e v) (edge : TemplateEdge e)
    (src : Bool) (hr : reference e v r = some (edge,src)) :
    let N := L e p bin perm positive first q
    let z : N.Edge := .inr (.inr ⟨a,edge⟩)
    let edgeID := outputRows e p bin perm positive first q oldEdge seed
    value (fun j => (install e seed s k counts (CellAddressViews.frame F) ids).eval x (a,.inr ⟨v,some (some r)⟩,j)) =
      if src then wireBase N cell (cell (N.src z)) edgeID portID aux ⟨N.src z,rfl⟩ ⟨z,.inl rfl⟩
      else wireBase N cell (cell (N.dst z)) edgeID portID aux ⟨N.dst z,rfl⟩ ⟨z,.inr rfl⟩ := by
  rw [install_value]
  cases src
  · simp only [rawWord,hr]
    change value (fun j => (CellAddressViews.frame F).eval x (.inl (.inl (.inr (edgeSlot e k (seed a) edge))),j)) = _
    rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
    exact CellAddressViews.dest_value _ _ _ _ _ _ F rep fit _
  · simp only [rawWord,hr]
    change value (fun j => (CellAddressViews.frame F).eval x (.inl (.inl (.inl (edgeSlot e k (seed a) edge))),j)) = _
    rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
    exact CellAddressViews.source_value _ _ _ _ _ _ F rep fit _

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPaidInstall.lean
section

/-! # The installed public directory supplies the actual paid-site fragment

The stable site row supplies the staging offset and merged box ID. For each
incident bundle the endpoint pass chooses an end belonging to the site,
including at a loop. Therefore the full serialized record list generated
by the public stage is the list verified by the private physical-site proof.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidPhysical

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint CellAddressPhysical CellAddressCircuit CellAddresses ParseBatchSort VPVNP.VerifierNetwork
open private paidReference from OAI.Computability.BorderVNP.PackedBankEmitBound
open scoped Classical

private theorem ownerBase {D edges ports : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (edgeID : N.Edge ↪ Fin edges) (portID : P ↪ Fin ports)
    (aux : N.Site → ℕ) (v : N.Site) (z : {z : N.Edge // N.src z = v ∨ N.dst z = v})
    (name : N.Edge) (hn : z.val = name) (side : Bool) (h : (if side then N.src name else N.dst name) = v) :
    (if side then wireBase N cell (cell (N.src name)) edgeID portID aux ⟨N.src name,rfl⟩ ⟨name,.inl rfl⟩
      else wireBase N cell (cell (N.dst name)) edgeID portID aux ⟨N.dst name,rfl⟩ ⟨name,.inr rfl⟩) =
        wireBase N cell (cell v) edgeID portID aux ⟨v,rfl⟩ z := by
  subst name
  rcases z with ⟨z,hz⟩
  cases side <;> dsimp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> subst v <;> rfl

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev N := (output e p bin perm positive first q).layout

variable {n s k u C d h w : ℕ} (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
    (seed : S ↪ Fin n) (portID : P ↪ Fin u) (cell : (N e p bin perm positive first q).Site → Fin C)
    (aux : (N e p bin perm positive first q).Site → ℕ)
    {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))
    (ids : Frame σ (Fin (siteCapacity e s n) × Fin w)) {x : σ → Bool}
    (rep : Represents (N e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
      (outputRows e p bin perm positive first q oldEdge seed) portID F x)
    (fit : ∀ c, let G := N e p bin perm positive first q
      guessedSize G cell c + siteSize G cell c aux + suppliedSize G cell c < 2^w)

include rep fit in
/-- Each actual operand of the canonical paid-site cable-base array is the
corresponding output of the installed geometry/address frame. -/
theorem installed_paidBase (t : S) (a : Fin e.count) (v : (e.net a).Site)
    (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) :
    rawWord e seed s k counts (CellAddressViews.frame F) ids x t
      (.inr ⟨.inr (.inr ⟨a,v⟩),some (some r)⟩) =
      bases e p bin perm positive first q t a v cell (outputRows e p bin perm positive first q oldEdge seed) portID aux r := by
  let V : TemplateSite e := .inr (.inr ⟨a,v⟩)
  let G := N e p bin perm positive first q
  let here : G.Site := .inr ⟨t,V⟩
  let B := PaidBox.Bundle (e.net a) v
  let code (z : B) : TemplateEdge e × Bool := match z with
    | .inl z => (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v))
    | .inr u => (.inr (.inl (a,u.val)),false)
  let z := (Fintype.equivFin B).symm r
  let E := cable e p bin perm positive first q t a v z
  have href : reference e V r = some (code z) := by
    change paidReference e a v z = some (code z)
    cases z <;> rfl
  have hz : E.val = .inr (.inr ⟨t,(code z).1⟩) := by change (cable _ _ _ _ _ _ _ _ _ _ z).val = _; cases z <;> rfl
  have hs := reference_site e p bin perm positive first q t V r (code z).1 (code z).2 href
  have he := installed_endpoint_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit t V r
    (code z).1 (code z).2 href
  rw [install_value] at he
  rw [he]
  change (if (code z).2 then wireBase G cell _ _ portID aux _ _ else wireBase G cell _ _ portID aux _ _) = _
  exact ownerBase G cell (outputRows e p bin perm positive first q oldEdge seed) portID aux here E
    (.inr (.inr ⟨t,(code z).1⟩)) hz (code z).2 hs

include rep fit in
/-- The frozen public packet generator produces exactly the private paid fragment at
the site offset, box-ID frame output, public count word, and shared cable bases. -/
theorem emitted_fragment (t : S) (a : Fin e.count) (v : (e.net a).Site)
    (hc : value (fun b => counts.eval x (t,some a,b)) = (q t).val a)
    (boxes : List (List CellSparse.Factor)) :
    let G := N e p bin perm positive first q
    let V : TemplateSite e := .inr (.inr ⟨a,v⟩)
    let here : G.Site := .inr ⟨t,V⟩
    let raw := rawWord e seed s k counts (CellAddressViews.frame F) ids x t
    let off := siteBase G cell (cell here) (siteRows e p oldSite seed) aux ⟨here,rfl⟩
    let id := value (fun b => ids.eval x (siteSlot e s (seed t) V,b))
    let physical := bases e p bin perm positive first q t a v cell (outputRows e p bin perm positive first q oldEdge seed) portID aux
    emitted e first raw V = (PaidBinding.fragment (PaidBox.widths (e.net a) v) ((q t).val a) off id physical boxes).records := by
  intro G V here raw off id physical
  have hs := installed_site_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit t V
  rw [install_value] at hs
  have fields : (fun i : Operands e V => word e raw (pin e V i)) =
      PaidBinding.fields (PaidBox.widths (e.net a) v) ((q t).val a) off id physical := by
    funext i
    rcases i with _ | _ | h | r
    · exact hs
    · rfl
    · exact congrArg (fun c => PaidBox.header (PaidBox.widths (e.net a) v) c h) hc
    · exact installed_paidBase e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit t a v r
  change (BankPacket.Paid.rows _).map (BankPacket.RecordCode.read (fun i : Operands e V => word e raw (pin e V i))) = _
  rw [fields]
  rfl

end Packing.PaidPhysical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPipeline.lean
section

/-! # End-to-end packet stage on the public geometry directory

The preceding public passes expose the checked count fields and successor
directory. This stage resolves the actual shared/supplied word starts, computes
merged box numbers from the per-site box counts, and emits every tagged sparse
seed-site packet. The earlier gates and the branch-validity wire are shared.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening.StaticRows CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) {S : Type*} [Fintype S]
variable {n u C d k w : ℕ} (seed : S ↪ Fin n) (oldSites oldEdges : ℕ)
variable {τ σ : Type*} [Fintype τ] [Fintype σ]
variable (F : Fields (siteCapacity e oldSites n) (edgeCapacity e oldEdges n) u C d k w τ)
variable (boxCount : Fin (siteCapacity e oldSites n) → Fin w → τ)

private def boxPins (i : BankBoxOrdinal.Input (siteCapacity e oldSites n) k w) : τ :=
  i.2.elim (F.owner i.1) (boxCount i.1)

/-- Exclusive owner-bucket box prefix on the actual successor directory, with the
same site cells as the physical wire/staging address pass. -/
noncomputable def directoryIDs : Frame τ (Fin (siteCapacity e oldSites n) × Fin w) :=
  (BankBoxOrdinal.frame _ _ _).subst (Frame.initial (boxPins e oldSites oldEdges F boxCount))

set_option maxHeartbeats 1000000 in
/-- The first box of a site is exactly the box selected by its merged directory ID.
This also covers inherited sites with several entries and sites contributing an empty list. -/
theorem directory_get {α : Type*} (x : τ → Bool) (boxes : Fin (siteCapacity e oldSites n) → List α)
    (hcount : ∀ v, value (x ∘ boxCount v) = (boxes v).length)
    (room : ∀ c, (BankBoxOrdinal.table (fun v => value (x ∘ F.owner v)) boxes c).length < 2^w)
    (v : Fin (siteCapacity e oldSites n)) (j : Fin (boxes v).length) (default : α) :
    (BankBoxOrdinal.table (fun v => value (x ∘ F.owner v)) boxes (value (x ∘ F.owner v))).getD
      (value (fun b => (directoryIDs e oldSites oldEdges F boxCount).eval x (v,b))+j.val) default =
      (boxes v).get j := by
  let z := (Frame.initial (boxPins e oldSites oldEdges F boxCount)).eval x
  have ho (v) : BankBoxOrdinal.ownerWord z v = value (x ∘ F.owner v) := by
    simp [BankBoxOrdinal.ownerWord,z,boxPins,Function.comp_def]
  have hc (v) : BankBoxOrdinal.countWord z v = (boxes v).length := by
    simpa [BankBoxOrdinal.countWord,z,boxPins,Function.comp_def] using hcount v
  have hv : (fun b => (directoryIDs e oldSites oldEdges F boxCount).eval x (v,b)) =
      (fun b => (BankBoxOrdinal.frame (siteCapacity e oldSites n) k w).eval z (v,b)) :=
    funext fun b => Frame.subst_eval _ _ x (v,b)
  rw [hv]
  exact BankBoxOrdinal.frame_getD z _ boxes ho hc room v j default

variable (countPin : S × Option (Fin e.count) × Fin w → τ)

/-- Actual raw word values at all installed locations on the successor's public bits. -/
noncomputable def directoryRaw (x : τ → Bool) (s : S) : Raw e → ℕ :=
  rawWord e seed oldSites oldEdges (Frame.initial countPin) (CellAddressViews.frame F)
    (directoryIDs e oldSites oldEdges F boxCount) x s

/-- Complete fixed seed-site packet stage, including the branch-validity return wire.
The polynomial bounds of the cell address, box scan and packet arithmetic phases are
charged once in addition to the previous public directory frame. -/
theorem pipeline (first : Fin D × Bool) (prior : Frame σ τ) (valid : τ) :
    ∃ f : Frame σ ((S × Output e first × Fin w) ⊕ Unit),
      f.size ≤ prior.size + (CellAddressViews.frame F).size +
        (2+2*(siteCapacity e oldSites n+1)*BankBoxOrdinal.laneCost (Nat.clog 2 (siteCapacity e oldSites n)) k w) +
        4 + Fintype.card S * ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      (∀ x, f.eval x (.inr ()) = prior.eval x valid) ∧
      ∀ x s, let raw := directoryRaw e seed oldSites oldEdges F boxCount countPin (prior.eval x) s
        Fits e w raw → ∀ z : Output e first, (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) →
          value (fun j => f.eval x (.inl (s,z,j))) =
          (CellSparse.Packet.fieldList CellSparse.Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  obtain ⟨pack,hsize,hpacket⟩ := installed_packets e seed oldSites oldEdges (Frame.initial countPin)
    (CellAddressViews.frame F) (directoryIDs e oldSites oldEdges F boxCount) first
  let flag : Frame τ Unit := Frame.initial (fun _ => valid)
  let full := (Crossing.parallelFrame pack flag).subst prior
  refine ⟨full,?_,fun x => by simp [full,flag],?_⟩
  · have hs := BankBoxOrdinal.frame_size (siteCapacity e oldSites n) k w
    simp only [Frame.initial_size,zero_add,directoryIDs,Frame.subst_size] at hsize
    simp only [full,flag,Frame.subst_size,Crossing.parallelFrame_size,Frame.initial_size,add_zero]
    omega
  · intro x s raw hfit z hword
    have h := hpacket (prior.eval x) s hfit z hword
    simp only [full,Frame.subst_eval,Crossing.parallelFrame_eval_inl]
    dsimp only [raw,directoryRaw]
    exact h

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicRelativePlacement.lean
section

/-!
# Exact site descriptors of every physical shortening profile

The packed input stores each copy motion and translation once, each retained
site's old catalog and tile at its existing row, and each seed's bin and tile
at its own address. The output at the existing static site number is proved
equal to the tile and catalog of the sewn placement for every public histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing CombiningStep Cover Cover.AddressCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} [NeZero D] {K : Type*} [Field K]

private noncomputable def atNamedRow {X Y : Type*} {n : ℕ} (name : X ↪ Fin n)
    (value : X → Y → Bool) (r : Fin n) (j : Y) : Bool :=
  if h : ∃ x, name x = r then value h.choose j else false

private theorem atNamedRow_eval {X Y : Type*} {n : ℕ} (name : X ↪ Fin n)
    (value : X → Y → Bool) (x : X) (j : Y) : atNamedRow name value (name x) j = value x j := by
  have h : ∃ u, name u = name x := ⟨x,rfl⟩
  simp only [atNamedRow,dite_eq_left h,name.injective h.choose_spec]

variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] (N : Pack D P bits K)
variable (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Packing the genuine geometric fields uses each actual row's stable name.
Unused input site and seed rows are zero-filled, including empty catalogs. -/
noncomputable def placementInput (enum : Fin q ≃ I) (p : Pattern I D) (S : Finset (HyperbolicHost I))
    (d lev : ℕ) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) {copies sites seeds : ℕ}
    (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds) (pick : Fin copies → Fin p.moves)
    (shift : Fin copies → I → gamma 1) : BatchPorts q p S d copies sites seeds → Bool :=
  Sum.elim (fun j => Sum.elim (fun n => decide (n=pick j.1))
    (productWires _ fun i => (shift j.1 (enum i) : Deck _)) j.2)
    (Sum.elim (fun j => atNamedRow old (fun v => Sum.elim
      (fun t => decide (t=(⟨normalize (a.oldLift v),a.oldType v⟩ : ↥S)))
      (tileWord enum _ (a.oldLift v))) j.1 j.2)
      (fun j => atNamedRow seed (fun s => Sum.elim (fun k => decide (k=a.code s))
        (productWires _ fun i => (a.deck s (enum i) : Deck _))) j.1 j.2))

/-- Wire encoding of the actual quotient site, with the output depth named
separately so that the positive quotient index can be written as a successor. -/
noncomputable def quotientRow (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l : ℕ}
    (lev : ℕ) (hl : lev+1=l) (x : SurfaceHost I (lev+1)) : ProductSlots q l ⊕ ↥S → Bool :=
  Sum.elim (productWires l (fun i => hl ▸ productAddress lev x (enum i)))
    (fun t => decide (t.val=relative lev x))

private theorem quotientRow_projection (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l : ℕ}
    (lev : ℕ) (hl : lev+1=l) (x : HyperbolicHost I) :
    quotientRow enum S lev hl (productProjection (lev+1) x) =
      Sum.elim (tileWord enum l x) (fun t => decide (t.val=normalize x)) := by
  subst l
  rfl

/-- The occupied old and seed rows of a physical placement. This contract
allows arbitrary bits at unused padded site names. -/
structure PlacementReads (enum : Fin q ≃ I) (p : Pattern I D) (S : Finset (HyperbolicHost I))
    {d copies sites seeds lev : ℕ} (home : Fin sites → Fin copies)
    (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) (oldSite : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds)
    (z : BatchPorts q p S d copies sites seeds → Bool) : Prop where
  /-- The site's own row and the shared choice bank of its copy. -/
  old : ∀ v, z ∘ oldPin q p S d home (oldSite v) = Sum.elim (fun n => decide (n=a.copyMotion v))
    (siteInput enum S _ _ (a.oldDeck v) (a.oldLift v) (a.oldType v))
  /-- The relative seed bin and the shared seed tile. -/
  bank : ∀ s i, z (.inr (.inr (seed s,i))) = Sum.elim (fun k => decide (k=a.code s))
    (productWires _ fun j => (a.deck s (enum j) : Deck _)) i

omit [Field K] [Fintype A] in
/-- The canonical zero-padded source is one realization of the occupied-row contract. -/
theorem placementInput_reads (enum : Fin q ≃ I) (p : Pattern I D) (S : Finset (HyperbolicHost I))
    (d lev : ℕ) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) {copies sites seeds : ℕ}
    (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds) (pick : Fin copies → Fin p.moves)
    (shift : Fin copies → I → gamma 1) (home : Fin sites → Fin copies)
    (hp : ∀ v, pick (home (old v)) = a.copyMotion v) (hs : ∀ v, shift (home (old v)) = a.oldDeck v) :
    PlacementReads N bin perm enum p S home g a old seed
      (placementInput N bin perm enum p S d lev g a old seed pick shift) := by
  constructor
  · intro v
    funext j
    rcases j with j | j | j | j <;>
      simp only [placementInput,oldPin,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,
        siteInput,rowInput,tileWord,hp,hs,atNamedRow_eval]
  · intro s i
    simp [placementInput,atNamedRow_eval]

set_option maxHeartbeats 1400000 in
/-- Every selected histogram has the same site-row circuit. Its answer at
each stable physical site number is the tile and relative position of that
specific retained site, terminal or bank site in the actual sewn placement. -/
theorem BatchRows.placement_rows_of_reads (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) {d copies sites seeds : ℕ} (home : Fin sites → Fin copies)
    {f : Frame (BatchPorts q p S d copies sites seeds) (Fin (StaticRows.siteCapacity e sites seeds) ×
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)))} (batch : BatchRows enum p e S d home f)
    (lev : ℕ) (hl : lev+1=d+2*p.depth) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds)
    (z : BatchPorts q p S d copies sites seeds → Bool)
    (reads : PlacementReads N bin perm enum p S home g a old seed z)
    (positive : N.layout.Edge → Bool) (counts : Counts e N bin perm)
    (v : (physical N bin perm e positive counts).Site) (j : ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)) :
    f.eval z
      (StaticRows.siteRows e N old seed v,j) =
      quotientRow enum (p.nextSites e S) lev hl (g.postSites N bin perm e positive counts v) j := by
  rcases v with v | ⟨s,v⟩
  · change N.layout.Site at v
    change f.eval z (siteOrdinal e sites seeds (.inl (old v)),j) =
      quotientRow enum (p.nextSites e S) lev hl (g.old v) j
    rw [batch.old z _ _ _ _ _ (reads.old v) j,a.moved v,quotientRow_projection]
    rcases j with j | j
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff,movedIndex,moved]
  · change BankSite e at v
    change f.eval z (siteOrdinal e sites seeds (.inr (seed s,(v : BankSite e))),j) =
      quotientRow enum (p.nextSites e S) lev hl (g.project s ((g.chart s).atSite
        ((e.profile (SeedIntervals.blocks N.layout bin perm m s) (counts s).val).position v))) j
    rw [batch.bank z (seed s) v (a.code s) (a.deck s) (reads.bank s) j,a.projects,quotientRow_projection,a.chartEq,
      profile_position e _ _ v]
    rcases j with j | j
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff,bankIndex,bankPoint,normalize_translate]

set_option maxHeartbeats 1400000 in
/-- Every selected histogram has the same site-row circuit. Its answer at
each stable physical site number is the tile and relative position of that
specific retained site, terminal or bank site in the actual sewn placement. -/
theorem BatchRows.placement_rows (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) {d copies sites seeds : ℕ} (home : Fin sites → Fin copies)
    {f : Frame (BatchPorts q p S d copies sites seeds) (Fin (StaticRows.siteCapacity e sites seeds) ×
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)))} (batch : BatchRows enum p e S d home f)
    (lev : ℕ) (hl : lev+1=d+2*p.depth) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds)
    (pick : Fin copies → Fin p.moves) (shift : Fin copies → I → gamma 1)
    (hp : ∀ v, pick (home (old v)) = a.copyMotion v) (hs : ∀ v, shift (home (old v)) = a.oldDeck v)
    (positive : N.layout.Edge → Bool) (counts : Counts e N bin perm)
    (v : (physical N bin perm e positive counts).Site) (j : ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)) :
    f.eval (placementInput N bin perm enum p S d lev g a old seed pick shift)
      (StaticRows.siteRows e N old seed v,j) =
      quotientRow enum (p.nextSites e S) lev hl (g.postSites N bin perm e positive counts v) j := by
  apply batch.placement_rows_of_reads N bin perm enum p e S home lev hl g a old seed _
  exact placementInput_reads N bin perm enum p S d lev g a old seed pick shift home hp hs


end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicRelativeSerializer.lean
section

/-!
# Wiring the physical site batch into the next endpoint table

The serializer sees the tile and successor catalog wires produced by the
placement circuit. Its other inputs are the interval directory and the public
histogram. All cable rows share this one site batch, including the repeated
requests for the reserved site of an unused cable row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}

/-- The two raw cable-field arrays forwarded alongside the generated site payload. -/
abbrev CableFields (e : PaidIdentity K D m) (A : Type*) (edges w : ℕ) :=
  (Serializer.Row edges D × Serializer.DirectoryInput w) ⊕ (A × Option (Fin e.count) × Fin w)

variable {X B : Type*} [Fintype X] [Fintype B] {A : Type} [Fintype A] {sites edges seeds w : ℕ}

/-- Run the geometric circuit once. All directory and histogram columns
are forwarded by wires to the shared successor serializer. -/
noncomputable def preparedSource (e : PaidIdentity K D m)
    (sf : Frame X (Fin (siteCapacity e sites seeds) × B)) :
    Frame (X ⊕ CableFields e A edges w) (Source e B A sites edges seeds w) :=
  parallelFrame (sf.subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr)

/-- The source preparation costs exactly the number of gates in the site batch. -/
theorem preparedSource_size (e : PaidIdentity K D m) (sf : Frame X (Fin (siteCapacity e sites seeds) × B)) :
    (preparedSource (A := A) (edges := edges) (w := w) e sf).size = sf.size := by simp [preparedSource]

/-- Directory and histogram words keep their exact values; the site field
bank contains the outputs of the single geometry circuit. -/
theorem preparedSource_eval (e : PaidIdentity K D m) (sf : Frame X (Fin (siteCapacity e sites seeds) × B))
    (geo : X → Bool) (c : CableFields e A edges w → Bool) :
    (preparedSource e sf).eval (Sum.elim geo c) = Sum.elim (sf.eval geo) c := by
  have h : (Frame.initial (Sum.inl : X → X ⊕ CableFields e A edges w)).eval (Sum.elim geo c) = geo :=
    funext fun _ => by simp
  funext j
  cases j <;> simp [preparedSource,Frame.subst_eval,h]

variable {q : ℕ} {I : Type*} [Fintype I] [NeZero D]

/-- Both circuits at the prescribed static dimensions. For every genuine
directory and histogram the combined circuit gives the sewn network's exact
stable endpoint/width table, occupancy bits, and computed site payloads. -/
theorem serializer_frames (enum : Fin q ≃ I) (pat : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ) (home : Fin sites → Fin copies)
      (seed : A ≃ Fin seeds), siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Next B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w)),
        BatchRows enum pat e S d home sf ∧
        f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k + cost e edges seeds w ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (positive : N.layout.Edge → Bool) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (first : Fin D × Bool) (hist : Counts e N bin perm) geo c,
          SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            Result e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c)
              (f.eval (Sum.elim geo c)) := by
  obtain ⟨C,k,frames⟩ := batchRow_frames enum pat e S
  refine ⟨C,k,?_⟩
  intro d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,hgeo,hsize⟩ := frames d hd copies sites seeds home
  obtain ⟨wire,hw,hout⟩ := Successor.exists_frame e B sites edges w seed hs he
  refine ⟨sf,wire.subst (preparedSource e sf),hgeo,?_,?_⟩
  · rw [Frame.subst_size,preparedSource_size]
    exact Nat.add_le_add hsize hw
  · intro N bin perm positive old rows dummy first hist geo c src
    have hv : (wire.subst (preparedSource e sf)).eval (Sum.elim geo c) = wire.eval (Sum.elim (sf.eval geo) c) := by
      funext j; rw [Frame.subst_eval,preparedSource_eval]
    rw [hv]
    exact hout N bin perm positive old rows dummy first hist _ src

/-- Reindex the row's product-address wires to the factor order used by the
oriented segment reader. The finite successor tag is already the same type. -/
def segmentField (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l lev : ℕ} (hl : lev+1=l) :
    FieldBit (↥S) I (lev+1) → ProductSlots q l ⊕ ↥S :=
  Sum.elim Sum.inr (fun s => .inl (enum.symm s.1,hl ▸ s.2))

omit [NeZero D] in
/-- The actual quotient encoding from the site serializer agrees bit by bit
with the canonical payload expected by the sparse endpoint type join. -/
theorem quotientRow_siteBits (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))
    {l lev : ℕ} (hl : lev+1=l) (x : SurfaceHost (Cube D) (lev+1)) (hx : relative lev x ∈ S) :
    quotientRow enum S lev hl x ∘ segmentField enum S hl = siteBits x hx := by
  subst l
  funext j
  rcases j with t | ⟨i,j⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,segmentField,Sum.elim_inl,quotientRow,siteBits,
      Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff]
  · simp only [Function.comp_apply,segmentField,Sum.elim_inr,quotientRow,Sum.elim_inl,
      productWires,Equiv.apply_symm_apply,siteBits]

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicRelativeJoined.lean
section

/-!
# Physical meaning of the sparse endpoint join on the successor table

The emitted geometry fields name the actual sewn quotient sites. Consequently
the single sparse join retrieves a canonical pair for each occupied cable and
two copies of the reserved site for each hole. The charge bit remains a
separate input, since the two endpoint lookups do not depend on it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D lev V E w : ℕ} {P : Type*} {bits : P → ℕ} {B : Type*} [Fintype B]

/-- Correspondence to the sparse type reader's exact site payload, padded
cable directory and occupancy bit on every stable row. -/
structure GeometryTable (S : Finset (HyperbolicHost (Cube D))) (N : Network D P bits)
    (sites : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
    (pos : N.Site → SurfaceHost (Cube D) (lev+1)) (field : FieldBit (↥S) (Cube D) (lev+1) → B)
    (y : Next B V E w → Bool) : Prop where
  /-- Every quotient site is in the fixed successor catalog. -/
  valid : ∀ v, relative lev (pos v) ∈ S
  /-- Addresses and widths of all rows, occupied and padded. -/
  names : PublicEndpoints.Represents N sites rows dummy (y ∘ Sum.inl)
  /-- Cable row occupancy is independent of its width or charge. -/
  occupied : ∀ r, y (.inr r) = true ↔ r ∈ Set.range rows
  /-- Actual site fields in the next-stage reader's wire order. -/
  payload : ∀ v j, y (.inl (.inl (sites v,field j))) = siteBits (pos v) (valid v) j

/-- Physical occupied and padded endpoint pairs read by the sparse join.
The same joined payload works for any choice of downstream charge wires. -/
theorem GeometryTable.join_rows {S : Finset (HyperbolicHost (Cube D))} {N : Network D P bits}
    {sites : N.Site ↪ Fin V} {rows : N.Edge ↪ Fin E} {dummy : Fin E → N.Site}
    {pos : N.Site → SurfaceHost (Cube D) (lev+1)} {field : FieldBit (↥S) (Cube D) (lev+1) → B}
    {y : Next B V E w → Bool} (g : GeometryTable S N sites rows dummy pos field y)
    (charge : Fin E → Bool) (fit : V ≤ 2^w) :
    let input : Raw B V E w w → Bool := Sum.elim charge (y ∘ Sum.inl)
    let output := (expand B w fit).eval input
    (∀ e, output ∘ pairAt field (rows e) =
      endpointBits (pos (N.src e)) (pos (N.dst e)) (g.valid _) (g.valid _)) ∧
    ∀ i, i ∉ Set.range rows → let v := dummy (Packing.Names.rowSlot i)
      output ∘ pairAt field i = endpointBits (pos v) (pos v) (g.valid v) (g.valid v) := by
  intro input out
  exact ⟨expanded_occupied N sites rows dummy pos g.valid field input fit g.names g.payload,
    expanded_unused N sites rows dummy pos g.valid field input fit g.names g.payload⟩

variable {q m : ℕ} [NeZero D] {K : Type*} [Field K] {A : Type} [Fintype A]
variable (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- The source circuit and serializer give exactly the representation consumed
by the sparse geometric join in the next round, for every histogram branch. -/
theorem placement_geometry_of_reads (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) {d copies sites edges seeds w : ℕ}
    (home : Fin sites → Fin copies) {sf : Frame (BatchPorts q pat S d copies sites seeds)
      (Fin (siteCapacity e sites seeds) × (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)))}
    (batch : BatchRows enum pat e S d home sf) (lev : ℕ) (hl : lev+1=d+2*pat.depth)
    (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites)
    (rows : N.layout.Edge ↪ Fin edges) (seed : A ≃ Fin seeds)
    (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
    (geo : BatchPorts q pat S d copies sites seeds → Bool)
    (reads : PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo)
    (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (counts : Counts e N bin perm)
    (c : CableFields e A edges w → Bool)
    (y : Next (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)) (siteCapacity e sites seeds)
      (edgeCapacity e edges seeds) w → Bool)
    (result : Result e N bin perm positive old rows seed dummy first counts
      (Sum.elim (sf.eval geo) c) y) :
    GeometryTable (pat.nextSites e S) (output e N bin perm positive first counts).layout
      (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first counts rows seed.toEmbedding)
      dummy (g.postSites N bin perm e positive counts) (segmentField enum (pat.nextSites e S) hl) y := by
  have valid := actual_sites e N bin perm positive lev pat S g counts a.copyMotion a.oldLift a.oldDeck
    a.oldType a.moved a.code a.chartEq a.deck a.projects
  refine ⟨valid,result.rows,result.occupied,?_⟩
  intro v j
  let field := segmentField enum (pat.nextSites e S) hl
  have h := batch.placement_rows_of_reads N bin perm enum pat e S home lev hl g a old seed.toEmbedding geo reads
    positive counts v (field j)
  exact (result.sites (_,field j)).trans (h.trans (congrFun
    (quotientRow_siteBits enum (pat.nextSites e S) hl _ (valid v)) j))

/-- The source circuit and serializer give exactly the representation consumed
by the sparse geometric join in the next round, for every histogram branch. -/
theorem placement_geometry (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) {d copies sites edges seeds w : ℕ}
    (home : Fin sites → Fin copies) {sf : Frame (BatchPorts q pat S d copies sites seeds)
      (Fin (siteCapacity e sites seeds) × (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)))}
    (batch : BatchRows enum pat e S d home sf) (lev : ℕ) (hl : lev+1=d+2*pat.depth)
    (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites)
    (rows : N.layout.Edge ↪ Fin edges) (seed : A ≃ Fin seeds)
    (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
    (pick : Fin copies → Fin pat.moves) (shift : Fin copies → Cube D → gamma 1)
    (hp : ∀ v, pick (home (old v)) = a.copyMotion v) (hs : ∀ v, shift (home (old v)) = a.oldDeck v)
    (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (counts : Counts e N bin perm)
    (c : CableFields e A edges w → Bool)
    (y : Next (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)) (siteCapacity e sites seeds)
      (edgeCapacity e edges seeds) w → Bool)
    (result : Result e N bin perm positive old rows seed dummy first counts
      (Sum.elim (sf.eval (placementInput N bin perm enum pat S d lev g a old seed.toEmbedding pick shift)) c) y) :
    GeometryTable (pat.nextSites e S) (output e N bin perm positive first counts).layout
      (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first counts rows seed.toEmbedding)
      dummy (g.postSites N bin perm e positive counts) (segmentField enum (pat.nextSites e S) hl) y := by
  exact placement_geometry_of_reads N bin perm enum pat e S home batch lev hl g a old rows seed dummy _
    (placementInput_reads N bin perm enum pat S d lev g a old seed.toEmbedding pick shift home hp hs)
    positive first counts c y result

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicRelativeCharged.lean
section

/-! # The physical site, pointer and charge banks on the next classifier's input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m q lev V E w : ℕ} {P : Type*} {bits : P → ℕ} {B : Type*} [Fintype B]

/-- Exact row contract for the next geometric classifier. Holes have false
charge, width zero, and a duplicate endpoint pointing at their reserved site. -/
structure SegmentReady (S : Finset (HyperbolicHost (Cube D))) (N : Network D P bits)
    (sites : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
    (pos : N.Site → SurfaceHost (Cube D) (lev+1)) (field : FieldBit (↥S) (Cube D) (lev+1) → B)
    (mask : N.Edge → Bool) (x : Raw B V E w w → Bool) : Prop where
  /-- Every site belongs to the successor catalog. -/
  valid : ∀ v, relative lev (pos v) ∈ S
  /-- The real stable pointer and width fields, including padding. -/
  names : PublicEndpoints.Represents N sites rows dummy (x ∘ Sum.inr)
  /-- The queried site payload is in the classifier's exact factor order. -/
  payload : ∀ v j, x (.inr (.inl (sites v,field j))) = siteBits (pos v) (valid v) j
  /-- The real post-mask is forwarded on every occupied cable. -/
  charge : ∀ z, x (.inl (rows z)) = mask z
  /-- Empty reserved cable numbers have a false charge. -/
  hole : ∀ i, i ∉ Set.range rows → x (.inl i) = false

/-- The actual charge-bearing frame yields both physical endpoints for a
live cable and the same reserved endpoint twice for a hole. -/
theorem SegmentReady.join_rows {S : Finset (HyperbolicHost (Cube D))} {N : Network D P bits}
    {sites : N.Site ↪ Fin V} {rows : N.Edge ↪ Fin E} {dummy : Fin E → N.Site}
    {pos : N.Site → SurfaceHost (Cube D) (lev+1)} {field : FieldBit (↥S) (Cube D) (lev+1) → B}
    {mask : N.Edge → Bool} {x : Raw B V E w w → Bool}
    (g : SegmentReady S N sites rows dummy pos field mask x) (fit : V ≤ 2^w) :
    let joined := (expand B w fit).eval x
    (∀ e, joined ∘ pairAt field (rows e) =
      endpointBits (pos (N.src e)) (pos (N.dst e)) (g.valid _) (g.valid _)) ∧
    ∀ i, i ∉ Set.range rows → let v := dummy (Packing.Names.rowSlot i)
      joined ∘ pairAt field i = endpointBits (pos v) (pos v) (g.valid v) (g.valid v) := by
  intro out
  exact ⟨expanded_occupied N sites rows dummy pos g.valid field x fit g.names g.payload,
    expanded_unused N sites rows dummy pos g.valid field x fit g.names g.payload⟩

variable {K : Type*} [Field K] [NeZero D] {A : Type} [Fintype A]

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem uniformOccupiedGeometry_frames (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ {A : Type} [Fintype A] {P : Type*} {bits : P → ℕ} (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Fin (edgeCapacity e edges seeds) ⊕ Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (geo : BatchPorts q pat S d copies sites seeds → Bool),
          PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) ((f.eval (Sum.elim geo c)) ∘ Sum.inr) ∧
            ∀ i, f.eval (Sum.elim geo c) (.inl i) = true ↔
              i ∈ Set.range (outputRows e N bin perm positive first hist rows seed.toEmbedding) := by
  obtain ⟨C,k,frames⟩ := batchRow_frames enum pat e S
  refine ⟨C,k,?_⟩
  intro A instA P bits d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,hbatch,hsize⟩ := frames d hd copies sites seeds home
  obtain ⟨wire,hw,hout⟩ := Successor.exists_frame e B sites edges w seed hs he
  let read := occupiedSegmentInput e B sites edges w seed wire
  let f := read.subst (preparedSource e sf)
  refine ⟨sf,f,hbatch,?_,?_⟩
  · rw [show f.size = sf.size + read.size by simp [f,preparedSource_size]]
    rw [show read.size = (segmentInput e B sites edges w seed wire).size from occupiedSegmentInput_size ..]
    exact Nat.add_le_add hsize ((segmentInput_size e B sites edges w seed wire).trans (Nat.add_le_add_right hw _))
  intro N bin perm lev hl g a old rows dummy geo reads positive first hist c src
  let z := Sum.elim (sf.eval geo) c
  have result := hout N bin perm positive old rows dummy first hist z src
  have geom := placement_geometry_of_reads N bin perm enum pat e S home hbatch lev hl g a old rows seed dummy geo reads
    positive first hist c (wire.eval z) result
  have heval : f.eval (Sum.elim geo c) = read.eval z := by
    funext j
    simp only [f,Frame.subst_eval,preparedSource_eval,z]
  rw [heval]
  refine ⟨?_,occupiedSegmentInput_occupied e B sites edges w seed wire z N bin perm positive old rows dummy first hist result⟩
  rw [show read.eval z ∘ Sum.inr = (segmentInput e B sites edges w seed wire).eval z from occupiedSegmentInput_raw ..]
  refine ⟨geom.valid,segmentInput_rows e B sites edges w seed wire z N bin perm positive old rows dummy first hist result,
    ?_,segmentInput_charge e B sites edges w seed wire z N bin perm positive old rows dummy first hist src result,
    segmentInput_hole e B sites edges w seed wire z N bin perm positive old rows dummy first hist result⟩
  intro v j
  exact (segmentInput_table e B sites edges w seed wire z _).trans (geom.payload v j)

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem occupiedGeometry_frames_of_reads (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Fin (edgeCapacity e edges seeds) ⊕ Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (geo : BatchPorts q pat S d copies sites seeds → Bool),
          PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) ((f.eval (Sum.elim geo c)) ∘ Sum.inr) ∧
            ∀ i, f.eval (Sum.elim geo c) (.inl i) = true ↔
              i ∈ Set.range (outputRows e N bin perm positive first hist rows seed.toEmbedding) := by
  obtain ⟨C,k,make⟩ := uniformOccupiedGeometry_frames enum pat e S
  exact ⟨C,k,make (A := A) (P := P) (bits := bits)⟩

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem chargedGeometry_frames_of_reads (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (geo : BatchPorts q pat S d copies sites seeds → Bool),
          PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) (f.eval (Sum.elim geo c)) := by
  obtain ⟨C,k,frames⟩ := occupiedGeometry_frames_of_reads (P := P) (bits := bits) (A := A) enum pat e S
  refine ⟨C,k,?_⟩
  intro d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,f,hbatch,hsize,hr⟩ := frames d hd copies sites edges seeds w home seed hs he
  refine ⟨sf,f.select Sum.inr,hbatch,hsize,?_⟩
  intro N bin perm lev hl g a old rows dummy geo reads positive first hist c src
  have out := (hr N bin perm lev hl g a old rows dummy geo reads positive first hist c src).1
  have eq : (f.select Sum.inr).eval (Sum.elim geo c) = f.eval (Sum.elim geo c) ∘ Sum.inr :=
    funext fun _ => Frame.select_eval ..
  rwa [eq]

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem chargedGeometry_frames (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (pick : Fin copies → Fin pat.moves) (shift : Fin copies → Cube D → gamma 1),
          (∀ v, pick (home (old v)) = a.copyMotion v) → (∀ v, shift (home (old v)) = a.oldDeck v) →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            let geo := placementInput N bin perm enum pat S d lev g a old seed.toEmbedding pick shift
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) (f.eval (Sum.elim geo c)) := by
  obtain ⟨C,k,frames⟩ := chargedGeometry_frames_of_reads (P := P) (bits := bits) (A := A) enum pat e S
  refine ⟨C,k,?_⟩
  intro d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,f,hbatch,hsize,hr⟩ := frames d hd copies sites edges seeds w home seed hs he
  refine ⟨sf,f,hbatch,hsize,?_⟩
  intro N bin perm lev hl g a old rows dummy pick shift hp hshift positive first hist c geo src
  exact hr N bin perm lev hl g a old rows dummy geo
    (placementInput_reads N bin perm enum pat S d lev g a old seed.toEmbedding pick shift home hp hshift)
    positive first hist c src

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicParallelFrame.lean
section

/-!
# Merging public tables from a fixed group of successor packs

Child site and cable rows occupy disjoint rectangles. Site payloads, charge
bits and width words are copied by wires. Each endpoint pointer is increased
by the start of its child's site rectangle with one binary addition. No scan
of possible sites or private payloads is required.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments PublicEndpoints Crossing Packing.Word ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {B : Type*} [Fintype B] {copies V E w : ℕ}

/-- Uniform numbering of one rectangular row block per child. -/
def flat (i : Fin copies) (r : Fin V) : Fin (copies*V) := finProdFinEquiv (i,r)

/-- Row offset in the actual increasing integer order. -/
theorem flat_val (i : Fin copies) (r : Fin V) : (flat i r).val = r.val + V*i.val := rfl

/-- Inverting the stable name recovers the child and the original row. -/
theorem unflat_flat (i : Fin copies) (r : Fin V) : finProdFinEquiv.symm (flat i r) = (i,r) :=
  finProdFinEquiv.symm_apply_apply _

/-- All columns read by a parallel merge. The pointer statement applies to
every well-sized address, including those on reserved hole records. -/
structure MergeRows (f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) : Prop where
  /-- Every public bit at every site is passed through, including any auxiliary payload columns. -/
  site : ∀ x i r j, f.eval x (.inr (.inl (flat i r,j))) = x (i,.inr (.inl (r,j)))
  /-- The child charge bits pass through at the corresponding global cable names. -/
  mask : ∀ x i r, f.eval x (.inl (flat i r)) = x (i,.inl r)
  /-- The complete width words pass through bit by bit. -/
  width : ∀ x i r j, f.eval x (.inr (.inr (flat i r,.inl j))) = x (i,.inr (.inr (r,.inl j)))
  /-- A well-sized endpoint address is translated to its child's site rectangle. -/
  address : ∀ x i r side,
    let ptr := PublicEndpoints.address (fun j => x (i,.inr j)) r side
    ptr + V*i.val < 2^w →
      PublicEndpoints.address ((f.eval x) ∘ Sum.inr) (flat i r) side = ptr + V*i.val

private def plus (a : ℕ) : WidthExpr Unit := .binary .add (.field ()) (.const a)

/-- One shared word-adder per source or destination pointer. The bound is
linear in the number of child cable records and quadratic in word width,
independently of the number of other site or cable bits. -/
theorem merge_frames (B : Type*) [Fintype B] (copies V E w : ℕ) :
    ∃ f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w),
      f.size ≤ 1 + copies*E*600*(w+1)^2 ∧ MergeRows f := by
  let Lane := Fin copies × Fin E × Bool
  let get (z : Lane) (j : Unit × Fin w) : Fin copies × Raw B V E w w :=
    (z.1,.inr (.inr (z.2.1,.inr (z.2.2,j.2))))
  let add (z : Lane) := ((plus (V*z.1.val)).frame w).subst (Frame.initial (get z))
  obtain ⟨bank,hs,he⟩ := exists_parallelFrames add
  let read (p : Raw B (copies*V) (copies*E) w w) : (Fin copies × Raw B V E w w) ⊕ (Σ _ : Lane, Fin w) :=
    match p with
    | .inl u => let r := finProdFinEquiv.symm u; .inl (r.1,.inl r.2)
    | .inr (.inl (u,j)) => let r := finProdFinEquiv.symm u; .inl (r.1,.inr (.inl (r.2,j)))
    | .inr (.inr (u,.inl j)) => let r := finProdFinEquiv.symm u; .inl (r.1,.inr (.inr (r.2,.inl j)))
    | .inr (.inr (u,.inr (side,j))) => let r := finProdFinEquiv.symm u; .inr ⟨(r.1,r.2,side),j⟩
  let f := bank.withInput.select read
  refine ⟨f,?_,⟨?_,?_,?_,?_⟩⟩
  · have bound (z : Lane) : (add z).size ≤ 3*(100*(w+1)^2) := by
      simpa only [add,Frame.subst_size,Frame.initial_size,zero_add,plus,WidthExpr.nodes] using (plus (V*z.1.val)).frame_size w
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => bound i)
    simp only [Finset.sum_const,Finset.card_univ,Lane,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_id] at h
    apply (show f.size = bank.size by simp [f]).le.trans
    apply hs.trans (Nat.add_le_add_left (h.trans_eq ?_) 1)
    ring
  · intro x i r j
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r j
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r side ptr fits
    let z : Unit × Fin w → Bool := fun j => x (i,.inr (.inr (r,.inr (side,j.2))))
    have readWord : (fun j => f.eval x (.inr (.inr (flat i r,.inr (side,j))))) =
        ((plus (V*i.val)).frame w).eval z := by
      funext j
      simp only [f,read,Frame.select_eval,unflat_flat,Frame.withInput_eval_inr,he,add,Frame.subst_eval]
      exact congrArg (fun y => ((plus (V*i.val)).frame w).eval y j) (funext fun k => Frame.initial_eval _ _ _)
    change value (fun j => f.eval x (.inr (.inr (flat i r,.inr (side,j))))) = _
    rw [readWord]
    have hfit : (plus (V*i.val)).Fits w (fun t => value (fun j => z (t,j))) := by
      change ptr < 2^w ∧ V*i.val < 2^w ∧ ptr + V*i.val < 2^w
      omega
    exact (plus (V*i.val)).frame_value w z hfit

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicParallelNames.lean
section

/-!
# Stable geometry and cable names across the disjoint union of packs

The public rectangles use the product ordering of copy and row. A hole in
the union belongs to exactly one child's rectangle and points at the very
same child dummy site. This remains true when the allocator internally
permutes its padded slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open Cover PublicSegments PublicEndpoints PublicRelative Crossing Packing Packing.Names Epoch Catalog ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {copies V E w D lev : ℕ} {B : Type*} [Fintype B] {P : Type} {bits : P → ℕ} {R : Type*}

/-- Stable names for a sigma family of site or cable records. -/
def parallelName {X : Fin copies → Type*} (names : ∀ i, X i ↪ Fin V) :
    (Σ i, X i) ↪ Fin (copies*V) where
  toFun z := flat z.1 (names z.1 z.2)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have h := finProdFinEquiv.injective eq
    obtain rfl : i=j := congrArg Prod.fst h
    obtain rfl : x=y := (names i).injective (congrArg Prod.snd h)
    rfl

/-- Occupancy of a global rectangle entry is exactly occupancy of the local row. -/
theorem parallelName_mem {X : Fin copies → Type*} (names : ∀ i, X i ↪ Fin V)
    (i : Fin copies) (r : Fin V) :
    flat i r ∈ Set.range (parallelName names) ↔ r ∈ Set.range (names i) := by
  constructor
  · rintro ⟨⟨j,v⟩,h⟩
    have hh := finProdFinEquiv.injective h
    obtain rfl : j=i := congrArg Prod.fst hh
    exact ⟨v,congrArg Prod.snd hh⟩
  · rintro ⟨v,rfl⟩
    exact ⟨⟨i,v⟩,rfl⟩

private noncomputable def slotNumber (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

/-- Reserved site of the global padded slot. Undo the global slot permutation
before reading the child, then apply the local slot permutation. -/
noncomputable def parallelDummy {X : Fin copies → Type*} (dummy : ∀ i, Fin E → X i)
    (r : Fin (copies*E)) : Σ i, X i :=
  let z := finProdFinEquiv.symm (slotNumber _ r)
  ⟨z.1,dummy z.1 (rowSlot z.2)⟩

/-- The site behind a global hole is precisely the reserved site in its child. -/
theorem parallelDummy_slot {X : Fin copies → Type*} (dummy : ∀ i, Fin E → X i)
    (i : Fin copies) (r : Fin E) :
    parallelDummy dummy (rowSlot (flat i r)) = ⟨i,dummy i (rowSlot r)⟩ := by
  have h : slotNumber _ (rowSlot (flat i r)) = flat i r := (slotNumber _).apply_symm_apply _
  exact congrArg (fun z : Fin copies × Fin E => (⟨z.1,dummy z.1 (rowSlot z.2)⟩ : Σ i, X i))
    ((congrArg finProdFinEquiv.symm h).trans (unflat_flat i r))

variable (input : Fin copies → Pack D P bits R)
variable (sites : ∀ i, (input i).layout.Site ↪ Fin V) (rows : ∀ i, (input i).layout.Edge ↪ Fin E)
variable (dummy : ∀ i, Fin E → (input i).layout.Site)

private theorem stored_occupied {P' : Type*} {b' : P' → ℕ} (N : Network D P' b')
    (s : N.Site ↪ Fin V) (r : N.Edge ↪ Fin E) (pad : Fin E → N.Site)
    (e : N.Edge) (side : Bool) : storedSite N s r pad (r e) side = s (if side then N.src e else N.dst e) := by
  cases side
  · exact congrArg s (dst_slot N r pad e)
  · exact congrArg s (src_slot N r pad e)

private theorem stored_unused {P' : Type*} {b' : P' → ℕ} (N : Network D P' b')
    (s : N.Site ↪ Fin V) (r : N.Edge ↪ Fin E) (pad : Fin E → N.Site)
    (i : Fin E) (hi : i ∉ Set.range r) (side : Bool) : storedSite N s r pad i side = s (pad (rowSlot i)) := by
  cases side
  · exact congrArg s (unused_row N r pad i hi).2.1
  · exact congrArg s (unused_row N r pad i hi).1

/-- The parallel padded source or destination site is the child padded site at the exact global offset. -/
theorem storedSite_parallel (i : Fin copies) (r : Fin E) (side : Bool) :
    storedSite (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy) (flat i r) side =
      flat i (storedSite (input i).layout (sites i) (rows i) (dummy i) r side) := by
  by_cases h : r ∈ Set.range (rows i)
  · obtain ⟨u,rfl⟩ := h
    change storedSite _ _ _ _ (parallelName rows ⟨i,u⟩) side = _
    refine (stored_occupied (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy) ⟨i,u⟩ side).trans ?_
    refine Eq.trans ?_ (congrArg (flat i) (stored_occupied (input i).layout (sites i) (rows i) (dummy i) u side)).symm
    cases side <;> rfl
  · rw [stored_unused (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (flat i r) (fun hh => h ((parallelName_mem rows i r).mp hh)) side,
      stored_unused (input i).layout (sites i) (rows i) (dummy i) r h side,
      parallelDummy_slot]
    rfl

/-- Width at every global row, including a hole, is exactly the child row's width. -/
theorem storedWidth_parallel (i : Fin copies) (r : Fin E) :
    storedWidth (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) (flat i r) =
      storedWidth (input i).layout (rows i) (dummy i) r := by
  by_cases h : r ∈ Set.range (rows i)
  · obtain ⟨u,rfl⟩ := h
    exact (width_slot (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) ⟨i,u⟩).trans
      (width_slot (input i).layout (rows i) (dummy i) u).symm
  · exact (unused_row (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) (flat i r)
      (fun hh => h ((parallelName_mem rows i r).mp hh))).2.2.trans ((unused_row (input i).layout (rows i) (dummy i) r h).2.2.symm)

/-- The global public arrays preserve the complete actual parallel layout,
all opaque payload fields, live masks, false hole masks and local geometric
catalogs. The only width condition concerns the size of the combined site IDs. -/
theorem merge_ready {S : Finset (HyperbolicHost (Cube D))}
    (pos : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (lev+1))
    (field : FieldBit (↥S) (Cube D) (lev+1) → B) (mask : ∀ i, (input i).layout.Edge → Bool)
    (x : Fin copies → Raw B V E w w → Bool)
    (hchild : ∀ i, SegmentReady S (input i).layout (sites i) (rows i) (dummy i) (pos i) field (mask i) (x i))
    (fit : copies*V ≤ 2^w) {f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)}
    (merge : MergeRows f) :
    SegmentReady S (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (fun v => pos v.1 v.2) field (fun c => mask c.1 c.2) (f.eval fun z => x z.1 z.2) := by
  let z : Fin copies × Raw B V E w w → Bool := fun t => x t.1 t.2
  refine ⟨fun v => (hchild v.1).valid v.2,⟨?_,?_⟩,?_,?_,?_⟩
  · intro j side
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    change address ((f.eval z) ∘ Sum.inr) (flat i r) side = _
    let v := storedSite (input i).layout (sites i) (rows i) (dummy i) r side
    have hloc : address (fun b => z (i,.inr b)) r side = v.val := (hchild i).names.addresses r side
    have hbound : v.val + V*i.val < 2^w := (flat i v).isLt.trans_le fit
    refine (merge.address z i r side (hloc ▸ hbound)).trans ?_
    rw [hloc]
    exact (congrArg Fin.val (storedSite_parallel input sites rows dummy i r side)).symm
  · intro j
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    change value (fun b => f.eval z (.inr (.inr (flat i r,.inl b)))) = _
    simp only [merge.width,z]
    exact ((hchild i).names.widths r).trans (storedWidth_parallel input rows dummy i r).symm
  · rintro ⟨i,v⟩ j
    exact (merge.site z i (sites i v) (field j)).trans ((hchild i).payload v j)
  · rintro ⟨i,e⟩
    exact (merge.mask z i (rows i e)).trans ((hchild i).charge e)
  · intro j hj
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact (merge.mask z i r).trans ((hchild i).hole r (fun hh => hj ((parallelName_mem rows i r).mpr hh)))

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end
