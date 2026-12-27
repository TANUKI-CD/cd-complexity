-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.ShortenPublicParallelNames
import OAI.Computability.BorderVNP.ShortenPublicEndpointIndex
import OAI.Computability.BorderVNP.CoverDeckChildFrames
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import OAI.Computability.BorderVNP.ShortenPreparedMean
import OAI.Computability.BorderVNP.ShortenPublicRelative
import OAI.Computability.BorderVNP.DiagonalPayloadBound
import OAI.Computability.BorderVNP.PackedSewnFragmentPairGate

-- OAI/Computability/BorderVNP/PackedBankSitePhysicalHooks.lean
section

/-! # Terminal hook tests on the canonical sewn assignment

The terminal-side equality descriptors use the true hook cable starts in the
owning cell. Their destination staging area is the terminal bank's original
input row. Thus the tested word is the concatenation in the sewn table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell CellSparse BankCircuit BankJoint
open scoped Classical

private theorem stage_direct (d : CutDescriptor) (off base stride wire : ℕ) (boxes : List (List Factor))
    (bank : ℕ → Bool) :
    (d.hookRow false 1 ⟨off+base,0,1⟩ ⟨wire,0,1⟩).Valid boxes bank ↔
      (directHook d ⟨wire,0,1⟩ ((⟨base,stride,1⟩ : Port).shift off)).Valid boxes bank := by
  constructor <;> intro h i hi k hk <;> obtain rfl : i = 0 := by omega
  all_goals
    simpa [Port.atBit,CutDescriptor.terminalPort,CutDescriptor.slice,Port.shift] using (h 0 Nat.zero_lt_one k hk).symm

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S)
private noncomputable abbrev J := blocks p.layout bin perm m a
variable {C : Type} (cell : (G e p bin perm positive first q).Site → C)
variable (aux : (G e p bin perm positive first q).Site → ℕ)
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (boxID : TemplateSite e → ℕ)
variable (W : CellBanks (G e p bin perm positive first q) cell aux)
private noncomputable abbrev raw := physicalRaw e p bin perm positive first q a cell aux siteID edgeID portID boxID

variable (binName : S → ℕ) (siteName : p.layout.Site → ℕ)
private abbrev Old (d : Fin D) := {z : p.layout.Edge // bin z = some (perm d a)}
private noncomputable abbrev tSite (t : Fin D × Bool) := seedSite e p bin perm positive first q a (.inr (.inl t))
private noncomputable abbrev loc := (terminalLayout (J p bin perm (m := m) a) m (q a).val).port (.inr (.inl ()))

/-- The actual incident equality row of the physical hook at its terminal end. -/
noncomputable def terminalHook (d : Fin D) (z : Old p bin perm a d) (src : Bool) : Record :=
  let G := G e p bin perm positive first q
  let u := seedHook e p bin perm a d z src
  let v := incidentSite G u false
  let row := descriptor p.layout bin perm m binName z (some (d,true))
  stagedHookRecord G cell (cell v) edgeID portID siteID aux ⟨v,rfl⟩ (incidentWire G u false) row false
    (loc e p bin perm q a).base

/-- A terminal's own physical hook equalities fill every gathered lane from its
actual network assignment, for arbitrary internal, staged, and supplied bits. -/
theorem terminal_hook_reads (t : Fin D × Bool) (boxes : List (List Factor)) :
    let v := tSite e p bin perm positive first q a t
    let y := W.wires edgeID portID v
    let x := raw e p bin perm positive first q a cell aux siteID edgeID portID boxID
    (∀ d z src, let r := endpointRecord p.layout bin perm m binName siteName positive a d z src
      (d,r.side) = t → (terminalHook e p bin perm positive first q a cell aux siteID edgeID portID binName d z src).Valid
        boxes (W.read v)) ↔
      ∀ k, W.read v ((gatheredPort e x (J p bin perm (m := m) a) (q a).val t).atBit 0 k.val) =
        (bundle p.layout bin perm m positive a).gather (cuts e p bin perm positive first q a y) t k := by
  intro v y x
  let G := G e p bin perm positive first q
  let h (d : Fin D) (z : Old p bin perm a d) (src : Bool) : Port :=
    ⟨cableBase G cell aux edgeID portID (seedHook e p bin perm a d z src) false,0,1⟩
  let atTerm := gatheredPort e x (J p bin perm (m := m) a) (q a).val
  let b := cuts e p bin perm positive first q a y
  have owner (d : Fin D) (z : Old p bin perm a d) (src : Bool) :
      let r := endpointRecord p.layout bin perm m binName siteName positive a d z src
      (d,r.side) = t → incidentSite G (seedHook e p bin perm a d z src) false = v := by
    intro r ht
    exact (hook_fields e p bin perm positive first q binName a d z src).2.1.trans
      (congrArg (tSite e p bin perm positive first q a) ht)
  have hr (d : Fin D) (z : Old p bin perm a d) (src : Bool) :
      let r := endpointRecord p.layout bin perm m binName siteName positive a d z src
      (d,r.side) = t → ∀ k, W.read v ((h d z src).atBit 0 k.val) = hookBit p.layout bin perm m a b d z src k := by
    intro r ht k
    let u := seedHook e p bin perm a d z src
    have hw : G.width u = (layout p.layout bin perm m).width (z.val,some (d,true)) := by cases src <;> rfl
    have read := cable_read G cell aux W edgeID portID u false (Fin.cast hw.symm k)
    rw [owner d z src ht] at read
    change W.read v ((⟨cableBase G cell aux edgeID portID u false,0,1⟩ : Port).atBit 0 k.val) = _
    simp only [Port.atBit,zero_mul,add_zero,mul_one]
    apply read.trans
    cases src <;> rfl
  rw [← directHooksOne_iff p.layout bin perm m binName siteName positive a b h atTerm t boxes (W.read v) hr]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro z
  apply forall_congr'
  intro src
  apply imp_congr_right
  intro ht
  let u := seedHook e p bin perm a d z src
  let r := descriptor p.layout bin perm m binName z (some (d,true))
  let slot := (loc e p bin perm q a).base
  let w := cableBase G cell aux edgeID portID u false
  let pos (s : G.Site) := CellAddresses.siteBase G cell (cell s) siteID aux ⟨s,rfl⟩
  change (r.hookRow false 1 ⟨pos (incidentSite G u false)+slot,0,1⟩ ⟨w,0,1⟩).Valid boxes (W.read v) ↔
    (directHook r ⟨w,0,1⟩ ((⟨slot,m,1⟩ : Port).shift (pos v))).Valid boxes (W.read v)
  rw [owner d z src ht]
  exact stage_direct r (pos v) slot m w boxes (W.read v)

end Packing.BankSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankLocationBounds.lean
section

/-! # Bounds on every installed physical address

A local wire start never exceeds the cell's complete canonical, auxiliary
and supplied slab length, including zero-width wires. A merged box prefix
never exceeds the total number of box entries in that cell. These bounds
apply to every location pin consumed by the public packet program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses
open scoped Classical

private theorem start_le {A : Type*} [Fintype A] (row : A ↪ ℕ) (width : A → ℕ) (a : A) :
    CellSlabs.start row width a ≤ ∑ t, width t :=
  (Nat.le_add_right _ _).trans (CellSlabs.end_le_capacity row width a)

/-- Upper bound on a site's local start of a physical cable, even when the cable is empty. -/
theorem wireBase_le {D k p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin k) (portID : P ↪ Fin p)
    (aux : N.Site → ℕ) (v : {v : N.Site // cell v = c})
    (z : {z : N.Edge // N.src z = v.val ∨ N.dst z = v.val}) :
    wireBase N cell c edgeID portID aux v z ≤ guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c := by
  unfold wireBase
  split
  · apply (start_le _ _ _).trans
    change guessedSize N cell c ≤ _
    omega
  · exact Nat.add_le_add_left (start_le _ _ _) _

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev N := (output e p bin perm positive first q).layout

variable {n s k u C d h w : ℕ} (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
variable (seed : S ↪ Fin n) (portID : P ↪ Fin u)
variable (cell : (N e p bin perm positive first q).Site → Fin C)
variable (aux : (N e p bin perm positive first q).Site → ℕ)
variable {τ : Type*} [Fintype τ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w τ)
variable (boxCount : Fin (siteCapacity e s n) → Fin w → τ)
variable (countPin : S × Option (Fin e.count) × Fin w → τ)
variable {x : τ → Bool} (rep : Represents (N e p bin perm positive first q) cell aux
  (siteRows e p oldSite seed) (outputRows e p bin perm positive first q oldEdge seed) portID F x)

include rep in
set_option maxHeartbeats 600000 in
/-- All non-count packet pins are bounded by the maximum of the actual local bit
capacity and the actual number of merged boxes. No positivity of an individual
site or wire width is needed. -/
theorem raw_location_le (U : ℕ) (hw : U < 2^w)
    (cells : ∀ c, let L := N e p bin perm positive first q
      guessedSize L cell c + siteSize L cell c aux + suppliedSize L cell c ≤ U)
    (boxes : ∀ owner, (∑ i : Fin (siteCapacity e s n),
      if value (x ∘ F.owner i) = owner then value (x ∘ boxCount i) else 0) ≤ U)
    (a : S) (z : Σ v : TemplateSite e, Location e v) :
    directoryRaw e seed s k F boxCount countPin x a (.inr z) ≤ U := by
  let L := N e p bin perm positive first q
  let ids := directoryIDs e s k F boxCount
  let counts := Frame.initial countPin
  have fit c := (cells c).trans_lt hw
  have he (r : Raw e) :
      directoryRaw e seed s k F boxCount countPin x a r =
      value (fun j => (install e seed s k counts (CellAddressViews.frame F) ids).eval x (a,r,j)) :=
    (install_value e seed s k counts _ ids x a r).symm
  rcases z with ⟨v,(_ | _ | r)⟩
  · rw [he,installed_site_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit]
    let t : L.Site := .inr ⟨a,v⟩
    have hs := siteBase_fits L cell (cell t) (siteRows e p oldSite seed) aux ⟨t,rfl⟩
    have hc := cells (cell t)
    dsimp only at hc
    exact ((Nat.le_add_right _ _).trans hs).trans ((Nat.le_add_right _ _).trans hc)
  · let i := siteSlot e s (seed a) v
    let raw (b : BankBoxOrdinal.Input (siteCapacity e s n) h w) : Bool :=
      b.2.elim (x ∘ F.owner b.1) (x ∘ boxCount b.1)
    have ho (j) : BankBoxOrdinal.ownerWord raw j = value (x ∘ F.owner j) := rfl
    have hc (j) : BankBoxOrdinal.countWord raw j = value (x ∘ boxCount j) := rfl
    have hroom c : (∑ j, if BankBoxOrdinal.ownerWord raw j = c then BankBoxOrdinal.countWord raw j else 0) < 2^w := (boxes c).trans_lt hw
    have hi : value (fun b => ids.eval x (i,b)) = value (fun b => (BankBoxOrdinal.frame _ _ _).eval raw (i,b)) := by
      apply congrArg value
      funext b
      rw [show ids.eval x (i,b) = _ from Frame.subst_eval _ _ _ _]
      congr 1
      funext j
      cases j with
      | mk j tag => cases tag <;> simp [raw,Function.comp_def] <;> rfl
    change value (fun b => ids.eval x (i,b)) ≤ U
    rw [hi,BankBoxOrdinal.frame_value raw hroom]
    refine (Finset.sum_le_sum (s := Finset.univ) (f := fun j =>
      if BankBoxOrdinal.ownerWord raw j = BankBoxOrdinal.ownerWord raw i ∧ j < i then BankBoxOrdinal.countWord raw j else 0)
      (g := fun j => if BankBoxOrdinal.ownerWord raw j = BankBoxOrdinal.ownerWord raw i then BankBoxOrdinal.countWord raw j else 0)
      (fun j _ => by split_ifs <;> omega)).trans (boxes _)
  · cases hr : reference e v r with
    | none =>
      change rawWord e seed s k counts (CellAddressViews.frame F) ids x a (.inr ⟨v,some (some r)⟩) ≤ U
      simp [rawWord,hr]
    | some z =>
      rcases z with ⟨u,side⟩
      rw [he,installed_endpoint_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit a v r u side hr]
      cases side <;> exact (wireBase_le L cell _ _ _ aux _ _).trans (cells _)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankVerified.lean
section

/-! # Verified physical seed-bank packet stage

The Boolean circuit is chosen before the current pack, the input bits, the
histogram branch, or the local table contents. Every represented branch of
the real combining step produces the expected tagged words under a common
tile bound. All address arithmetic is discharged by a single binary-width
inequality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals
open CellAddressCircuit CellAddressPhysical CellAddresses ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- One explicit binary width covering both table-addressing and expression evaluation. -/
noncomputable def packetWidth (M U : ℕ) : ℕ :=
  Nat.clog 2 (addressCoefficient e first * (max (BankCharges.bound e * M) U + 1) + 1)

/-- The chosen width includes the carry bit even at exact powers of two. -/
theorem packetWidth_room (M U : ℕ) :
    addressCoefficient e first * (max (BankCharges.bound e * M) U + 1) < 2^(packetWidth e first M U) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide : 1 < 2) _)

/-- The same program verifies all physical inputs, emitting the exact flat records at
every origin, terminal, and repeated paid-table site. A cell layout includes only
the represented internal wires, supplied ports, and actual staged site slots.
The box lists may contain private one-copy tables. Only their counts enter the
public prefix scan. -/
theorem physical_pipeline [NeZero D] (hm : 0 < m) {S : Type} [Fintype S]
    {n s k u C d h w : ℕ} (seed : S ↪ Fin n) {τ σ : Type*} [Fintype τ] [Fintype σ]
    (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w τ)
    (boxCount : Fin (siteCapacity e s n) → Fin w → τ) (countPin : S × Option (Fin e.count) × Fin w → τ)
    (prior : Frame σ τ) (valid : τ) :
    ∃ f : Frame σ ((S × Output e first × Fin w) ⊕ Unit),
      f.size ≤ prior.size + (CellAddressViews.frame F).size +
        (2+2*(siteCapacity e s n+1)*BankBoxOrdinal.laneCost (Nat.clog 2 (siteCapacity e s n)) h w) +
        4 + Fintype.card S * ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      (∀ x, f.eval x (.inr ()) = prior.eval x valid) ∧
      ∀ {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
        (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
        (q : Counts e p bin perm) (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
        (portID : P ↪ Fin u) (x : σ → Bool),
        let L := (output e p bin perm positive first q).layout
        let publicBits := prior.eval x
        ∀ (cell : L.Site → Fin C) (aux : L.Site → ℕ) (oldHist oldPayload : p.layout.Site → ℕ)
          (M U : ℕ) {α : Type*} (boxes : Fin (siteCapacity e s n) → List α),
          Represents L cell aux (siteRows e p oldSite seed) (outputRows e p bin perm positive first q oldEdge seed)
            portID F publicBits →
          (∀ a i, value (fun j => publicBits (countPin (a,i,j))) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          (∀ v, value (publicBits ∘ boxCount v) = (boxes v).length) →
          (∀ c, (BankBoxOrdinal.table (fun v => value (publicBits ∘ F.owner v)) boxes c).length ≤ U) →
          (∀ c, guessedSize L cell c + siteSize L cell c aux + suppliedSize L cell c ≤ U) →
          (∀ c, localRecords L true (Sum.elim oldHist (fun _ => 0))
            (Sum.elim oldPayload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (max (BankCharges.bound e * M) U + 1) < 2^w →
          ∀ a (z : Output e first),
            value (fun j => f.eval x (.inl (a,z,j))) =
              (CellSparse.Packet.fieldList CellSparse.Packet.record (emitted e first
                (directoryRaw e seed s k F boxCount countPin publicBits a) z.1))[z.2.val]?.getD 0 := by
  obtain ⟨f,hsize,hvalid,hwords⟩ := pipeline e seed s k F boxCount countPin first prior valid
  refine ⟨f,hsize,hvalid,?_⟩
  intro P _ bits p bin perm positive q oldSite oldEdge portID x L publicBits cell aux oldHist oldPayload
    M U α boxes hrep hcount hbox htotal hcell hcap hroom a z
  let raw := directoryRaw e seed s k F boxCount countPin publicBits a
  have hpos : 0 < addressCoefficient e first := by unfold addressCoefficient; omega
  have hU : U < 2^w := (le_max_right (BankCharges.bound e*M) U).trans_lt
    ((Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ hpos) |>.trans hroom)
  have hboxsum c : (∑ v, if value (publicBits ∘ F.owner v) = c then value (publicBits ∘ boxCount v) else 0) ≤ U := by
    simpa only [hbox,BankBoxOrdinal.table_length] using htotal c
  have hloc := raw_location_le e p bin perm positive first q oldSite oldEdge seed portID cell aux F boxCount countPin
    hrep U hU hcell hboxsum a
  have counts (i : Option (Fin e.count)) : raw (.inl i) = i.elim (blocks p.layout bin perm m a) (q a).val := by
    simpa [raw,directoryRaw,rawWord] using hcount a i
  obtain ⟨hf,hz⟩ := fits_physical e first p bin perm positive q hm cell oldHist oldPayload M hcap a raw counts hloc hroom
  exact hwords x a hf z (hz z)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicPopulationKeys.lean
section

/-! # Numeric bin addresses from moved product-tile wires

A marker combines the canonical quaternion wires with the finite relative-bin
ordinal. The same key is obtained on a moved row by rewiring its tile and bin
fields. The population network therefore needs one marker per geometric address,
independently of the gaps in its numerical key space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchCounts ParseBatchSort ParseBatchLookup PackedHistogram
open VPVNP.VerifierNetwork (Frame)

variable {q l r w D : ℕ} {U σ : Type*} {B : Type}

/-- Fixed numerical encoding for the finite relative-bin alphabet, including an empty alphabet. -/
noncomputable def binCode (B : Type) [Fintype B] :
    B ↪ Fin (2^(Nat.clog 2 (Fintype.card B))) :=
  (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb (Nat.le_pow_clog (by decide) _))

/-- Key of a legal pair consisting of a moved tile and a relative bin. -/
noncomputable def tileBinCode (q l : ℕ) (b : B ↪ Fin (2^r)) :
    ((Fin q → Deck l) × B) ↪ Fin (2^(r+keyWidth q l)) where
  toFun a := numberWords _ (prepend (keyWord q l a.1) ((numberWords r).symm (b a.2)))
  inj' := by
    intro a c h
    have he := (numberWords _).injective h
    apply Prod.ext
    · apply (productKey q l).injective
      apply congrArg (numberWords _)
      funext j
      simpa only [prepend_high] using congrFun he (highPin r j)
    · apply b.injective
      apply (numberWords r).symm.injective
      funext j
      simpa only [prepend_low] using congrFun he (lowPin (keyWidth q l) j)

/-- Join the moved tile's actual physical slots and the relative-bin wires without gates. -/
def tilePins (active : U → σ) (tile : U → ProductSlots q l → σ) (rel : U → Fin r → σ)
    (width : U → Fin w → σ) : Pins U σ (r+keyWidth q l) w where
  active := active
  key u := prepend (tile u ∘ (keySlots q l).symm) (rel u)
  width := width

/-- Rewiring a valid tile and relative field yields its numeric bin key. -/
theorem tilePins_address (active : U → σ) (tile : U → ProductSlots q l → σ)
    (rel : U → Fin r → σ) (width : U → Fin w → σ) (x : σ → Bool)
    (b : B ↪ Fin (2^r)) (u : U) (a : (Fin q → Deck l) × B)
    (ht : x ∘ tile u = productWires l a.1) (hb : x ∘ rel u = (numberWords r).symm (b a.2)) :
    value (x ∘ (tilePins active tile rel width).key u) = (tileBinCode q l b a).val := by
  have hp : x ∘ (tile u ∘ (keySlots q l).symm) = keyWord q l a.1 := by
    funext j
    exact congrFun ht ((keySlots q l).symm j)
  change value (x ∘ prepend _ _) = value (prepend _ _)
  rw [prepend_map,hp,hb]

variable [Fintype U] [Fintype B] [Fintype σ]
variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)
    (active : U → σ) (tile : U → ProductSlots q l → σ) (rel : U → Fin r → σ)
    (width : U → Fin w → σ) (code : B ↪ Fin (2^r))

/-- Exact bin populations on all legal product-tile addresses of a sparse moved table. -/
theorem tileFrame_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → x ∘ tile (slot e) = productWires l a.1)
    (binWord : ∀ e a, bin e = some a → x ∘ rel (slot e) = (numberWords r).symm (code a.2))
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (frame (tilePins active tile rel width) (tileBinCode q l code)).eval x (a,j)) =
      SeedIntervals.count N bin a :=
  frame_count _ _ _ _ _ _ ⟨enabled, empty, fun e a he =>
    tilePins_address _ _ _ _ _ _ _ _ (tileWord e a he) (binWord e a he), widthWord⟩ fits a

/-- Size on the actual cover: one marker per legal tile/bin pair. The key has
ninety bits per cover level per factor, plus the relative-bin ordinal. -/
theorem tileFrame_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (frame (tilePins active tile rel width) (tileBinCode q l code)).size ≤
      2*(n+1)*laneCost (Nat.clog 2 n) (r+q*(30*(l+1)*3)) w := by
  simpa only [Fintype.card_prod] using frame_size (tilePins active tile rel width) (tileBinCode q l code)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicPopulationRows.lean
section

/-! # Counting a batch of moved rows with one-hot relative-bin tags

The geometric move classifier emits a product tile and one flag per relative
bin. Each occupied row's flags select its binary bin ordinal once. The
following population circuit reuses the existing moved-row frame and its
unchanged active and width fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchCounts ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

variable {U σ : Type*} {B : Type} [Fintype U] [Fintype B] [Fintype σ] {q l r w D : ℕ}
    (flag : U → B → σ) (code : B ↪ Fin (2^r))

private noncomputable def digit (u : U) (j : Fin r) : Expr σ :=
  Expr.disjoin (Finset.univ.toList.map fun b =>
    if (numberWords r).symm (code b) j then .input (flag u b) else .const false)

omit [Fintype U] [Fintype σ] in
private theorem digit_size (u : U) (j : Fin r) : (digit flag code u j).size ≤ 2*Fintype.card B+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Nat.mul_comm]
  · intro e he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp he
    split <;> rfl

omit [Fintype U] [Fintype σ] in
private theorem digit_eval (x : σ → Bool) (u : U) (b : B)
    (h : ∀ c, x (flag u c) = true ↔ c = b) (j : Fin r) :
    (digit flag code u j).eval x = (numberWords r).symm (code b) j := by
  have single (c : B) :
      ((if (numberWords r).symm (code c) j then Expr.input (flag u c) else .const false).eval x = true) ↔
        (numberWords r).symm (code c) j = true ∧ c = b := by
    cases (numberWords r).symm (code c) j <;> simp [Expr.eval,h]
  apply Bool.eq_iff_iff.mpr
  simp [digit,Expr.eval_disjoin_true,single]

/-- Encode one-hot relative-bin tags independently for each named public row. -/
noncomputable def ordinals : Frame σ (U × Fin r) :=
  (Frame.initial id).step fun uj => digit flag code uj.1 uj.2

/-- The binary representation of a valid tag is the chosen numerical bin code. -/
theorem ordinals_eval (x : σ → Bool) (u : U) (b : B)
    (h : ∀ c, x (flag u c) = true ↔ c = b) (j : Fin r) :
    (ordinals flag code).eval x (u,j) = (numberWords r).symm (code b) j := by
  have hid : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  rw [ordinals, Frame.step_eval, hid]
  exact digit_eval flag code x u b h j

/-- Binary tag computation is linear in row count, with a fixed finite-bin factor. -/
theorem ordinals_size : (ordinals flag code).size ≤ Fintype.card U*r*(2*Fintype.card B+1) := by
  simpa only [ordinals,Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_fin] using
    Frame.step_size_le (Frame.initial (id : σ → σ))
      (fun uj : U × Fin r => digit flag code uj.1 uj.2) _ (fun uj => digit_size flag code uj.1 uj.2)

variable (active : U → σ) (tile : U → ProductSlots q l → σ) (width : U → Fin w → σ)

private def codedPins : Pins U (σ ⊕ (U × Fin r)) (r+keyWidth q l) w :=
  tilePins (Sum.inl ∘ active) (fun u => Sum.inl ∘ tile u) (fun u j => .inr (u,j))
    (fun u => Sum.inl ∘ width u)

/-- Complete histogram from the moved tile and one-hot relative classifier. -/
noncomputable def fromRows : Frame σ (((Fin q → Deck l) × B) × Fin w) :=
  (frame (codedPins (r := r) active tile width) (tileBinCode q l code)).subst
    (ordinals flag code).withInput

/-- Work is linear in public rows and legal tile-bin pairs times a polynomial
in sort depth and binary widths. The tag lookup never scans the tiles. -/
theorem fromRows_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (fromRows flag code active tile width).size ≤ Fintype.card U*r*(2*Fintype.card B+1) +
      2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w := by
  intro n
  rw [fromRows,Frame.subst_size,Frame.withInput_size]
  exact Nat.add_le_add (ordinals_size flag code) (tileFrame_size _ _ _ _ _)

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)

/-- The one-hot batch computes the population used by every direction pool. It
requires no tag, geometric or width field to be meaningful on inactive rows. -/
theorem fromRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → x ∘ tile (slot e) = productWires l a.1)
    (tag : ∀ e a, bin e = some a → ∀ c, x (flag (slot e) c) = true ↔ c = a.2)
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (fromRows flag code active tile width).eval x (a,j)) = SeedIntervals.count N bin a := by
  simp only [fromRows,Frame.subst_eval]
  refine tileFrame_count N bin slot (Sum.inl ∘ active) (fun u => Sum.inl ∘ tile u)
    (fun u j => Sum.inr (u,j)) (fun u => Sum.inl ∘ width u) code
    ((ordinals flag code).withInput.eval x) ?_ ?_ ?_ ?_ ?_ fits a
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using enabled
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using empty
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using tileWord
  · intro e b hb
    funext j
    rw [Function.comp_apply, Frame.withInput_eval_inr, ordinals_eval flag code x (slot e) b.2 (tag e b hb)]
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using widthWord

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicPopulationBatch.lean
section

/-! # Stable-name batch of the actual moved segment classifiers

Each occupied cable's motion and tag computation is run once. Rows can
share the pack's translation or any earlier public computations. The following
stage reads all tiles and tags simultaneously while retaining the original
charge and width wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchSort ParseBatchCounts
open VPVNP.VerifierNetwork (Frame)
open scoped BigOperators

variable {U σ : Type*} {B : Type} [Fintype U] [Fintype B] [Fintype σ] {q l r w D : ℕ}
    (row : U → Frame σ (ProductSlots q l ⊕ B))

private noncomputable def classifiers : Frame σ (U × (ProductSlots q l ⊕ B)) :=
  (Crossing.exists_parallelFrames (out := fun _ : U => ProductSlots q l ⊕ B) row).choose.select
    (fun uj => ⟨uj.1,uj.2⟩)

private theorem classifiers_size : (classifiers row).size ≤ 1 + ∑ u, (row u).size := by
  simpa only [classifiers,Frame.select_size] using
    (Crossing.exists_parallelFrames (out := fun _ : U => ProductSlots q l ⊕ B) row).choose_spec.1

private theorem classifiers_eval (x : σ → Bool) (u : U) (j : ProductSlots q l ⊕ B) :
    (classifiers row).eval x (u,j) = (row u).eval x j := by
  simpa only [classifiers, Frame.select_eval] using
    (Crossing.exists_parallelFrames (out := fun _ : U => ProductSlots q l ⊕ B) row).choose_spec.2 x u j

variable (code : B ↪ Fin (2^r)) (active : U → σ) (width : U → Fin w → σ)

/-- Run each row frame and form all true bin counts with a single shared sparse scan. -/
noncomputable def movedRows : Frame σ (((Fin q → Deck l) × B) × Fin w) :=
  (fromRows (fun u b => .inr (u,.inr b)) code (Sum.inl ∘ active) (fun u j => .inr (u,.inl j))
    (fun u => Sum.inl ∘ width u)).subst (classifiers row).withInput

/-- Each row program's gate charge is counted once. There is no product
of row count with the number of absolute tiles. -/
theorem movedRows_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (movedRows row code active width).size ≤ 1 + (∑ u, (row u).size) +
      (Fintype.card U*r*(2*Fintype.card B+1) + 2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w) := by
  intro n
  rw [movedRows,Frame.subst_size,Frame.withInput_size]
  exact Nat.add_le_add (classifiers_size row) (fromRows_size _ _ _ _ _)

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)

/-- The wired batch returns the exact population of the network's moved
bin, using the one-row classifier equality only at live cable names. -/
theorem movedRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → ∀ j, (row (slot e)).eval x (.inl j) = productWires l a.1 j)
    (tag : ∀ e a, bin e = some a → ∀ c, (row (slot e)).eval x (.inr c) = true ↔ c = a.2)
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (movedRows row code active width).eval x (a,j)) = SeedIntervals.count N bin a := by
  simp only [movedRows, Frame.subst_eval]
  refine fromRows_count (fun u b => Sum.inr (u,Sum.inr b)) code (Sum.inl ∘ active)
    (fun u j => Sum.inr (u,Sum.inl j)) (fun u => Sum.inl ∘ width u) N bin slot
    ((classifiers row).withInput.eval x) ?_ ?_ ?_ ?_ ?_ fits a
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using enabled
  · simpa only [Function.comp_apply,Frame.withInput_eval_inl] using empty
  · intro e b hb
    funext j
    rw [Function.comp_apply,Frame.withInput_eval_inr,classifiers_eval,tileWord e b hb]
  · intro e b hb c
    rw [Frame.withInput_eval_inr,classifiers_eval,tag e b hb]
  · simpa only [Function.comp_def,Frame.withInput_eval_inl] using widthWord

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicPopulationNamed.lean
section

/-! # Histogram at the geometric pack's original factor names

A product-cover row circuit numbers factors by `Fin q`, while the shortening
layout uses factors indexed by the cube. Reading the batch through this
enumeration returns the original allocator count at each seed, with the
same gate budget.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped BigOperators Classical

variable {I A B C : Type} {U σ : Type*} {q l r w D : ℕ}

/-- Packing the ordered tuple of tile factors does not identify distinct addresses. -/
def indexBins (enum : Fin q ≃ I) : ((I → Deck l) × B) ≃ ((Fin q → Deck l) × B) where
  toFun a := (a.1 ∘ enum, a.2)
  invFun a := (a.1 ∘ enum.symm, a.2)
  left_inv a := by ext j <;> simp [Function.comp_def]
  right_inv a := by ext j <;> simp [Function.comp_def]

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)

/-- Injective recoding of an optional bin leaves its bit population unchanged. -/
theorem count_map (bin : N.Edge → Option A) (f : A ↪ C) (a : A) :
    SeedIntervals.count N (fun e => (bin e).map f) (f a) = SeedIntervals.count N bin a := by
  rw [SeedIntervals.count_eq_sum,SeedIntervals.count_eq_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases he : bin e <;> simp [f.injective.eq_iff]

variable [Fintype U] [Fintype σ] [Fintype B] [Fintype I] [DecidableEq I]
    (enum : Fin q ≃ I) (row : U → Frame σ (ProductSlots q l ⊕ B))
    (code : B ↪ Fin (2^r)) (active : U → σ) (width : U → Fin w → σ)

/-- Return the complete moved histogram in the geometric layout's own factor order. -/
noncomputable def namedRows : Frame σ (((I → Deck l) × B) × Fin w) :=
  (movedRows row code active width).select fun aj => (indexBins enum aj.1, aj.2)

/-- The size bound counts the occupied or reserved rows plus all actual legal geometric bins. -/
theorem namedRows_size :
    let n := Fintype.card U + Fintype.card (I → Deck l)*Fintype.card B
    (namedRows enum row code active width).size ≤ 1 + (∑ u, (row u).size) +
      (Fintype.card U*r*(2*Fintype.card B+1) + 2*(n+1)*laneCost (Nat.clog 2 n) (r+keyWidth q l) w) := by
  have card : Fintype.card (Fin q → Deck l) = Fintype.card (I → Deck l) := by
    simp only [Fintype.card_fun, Fintype.card_congr enum]
  simpa only [namedRows,Frame.select_size,card] using movedRows_size row code active width

variable (bin : N.Edge → Option ((I → Deck l) × B)) (slot : N.Edge ↪ U)

/-- Use the one-hot classifier's full output equality at each active old edge.
The result is the literal `count` at the original geometric seed. -/
theorem namedRows_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (classifies : ∀ e a, bin e = some a → (row (slot e)).eval x =
      Sum.elim (productWires l (a.1 ∘ enum)) (fun b => decide (b = a.2)))
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (I → Deck l) × B) :
    value (fun j => (namedRows enum row code active width).eval x (a,j)) = SeedIntervals.count N bin a := by
  let f := (indexBins (l := l) (B := B) enum).toEmbedding
  let tags (e : N.Edge) := (bin e).map f
  have unmap (e : N.Edge) (b) (h : tags e = some b) : ∃ c, bin e = some c ∧ f c = b := by
    cases hc : bin e <;> simp_all [tags]
  have hcount (c) : SeedIntervals.count N tags (f c) = SeedIntervals.count N bin c := count_map N bin f c
  rw [← hcount]
  simp only [namedRows,Frame.select_eval]
  apply movedRows_count row code active width N tags slot x _ empty _ _ _ _ (f a)
  · intro e
    simpa only [tags,Option.isSome_map] using enabled e
  · intro e b he j
    obtain ⟨c,hc,rfl⟩ := unmap e b he
    rw [classifies e c hc]
    rfl
  · intro e b he c
    obtain ⟨b,hb,rfl⟩ := unmap e b he
    rw [classifies e b hb]
    simp [f,indexBins]
  · intro e b he
    obtain ⟨c,hc,_⟩ := unmap e b he
    exact widthWord e c hc
  · intro b
    obtain ⟨c,rfl⟩ := (indexBins enum).surjective b
    exact (hcount c).trans_lt (fits c)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicPopulationBudget.lean
section

/-! # Descriptor-linear population work in the paper's size parameters

The stable cover index grows exponentially with depth. Thus reading the
whole canonical quaternion key costs logarithmically many bits in the tile
count, even when the numerical key space contains many unused words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit
open scoped Classical

/-- The sort, segmented additions and row masking take at most cubic work per padded lane. -/
theorem laneCost_le (b k w : ℕ) : laneCost b k w ≤ 200*(b+k+w+1)^3 := by
  unfold laneCost
  ring_nf
  omega

/-- The standard width for an expanded-size bound accommodates every bin's
actual width, including a bin containing all active bits. -/
theorem count_fits_expanded {D S w : ℕ} {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    {A : Type} (bin : N.Edge → Option A) (total : (∑ e, N.width e) ≤ S)
    (words : Nat.clog 2 (S+1) ≤ w) (a : A) : SeedIntervals.count N bin a < 2^w := by
  rw [SeedIntervals.count_eq_sum]
  have hc : (∑ e, if bin e = some a then N.width e else 0) ≤ ∑ e, N.width e :=
    Finset.sum_le_sum fun _ _ => by split <;> omega
  exact (Nat.lt_succ_of_le (hc.trans total)).trans_le ((Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) words))

/-- Cover depth is bounded by the binary logarithm of the actual product tile count. -/
theorem depth_le_clog_tiles (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (l : ℕ) :
    l ≤ Nat.clog 2 (Fintype.card (I → Deck l)) + 2 := by
  cases l with
  | zero => omega
  | succ l =>
    cases l with
    | zero => omega
    | succ l =>
      have hp : 2^l ≤ Fintype.card (Deck (l+2)) := by
        rw [← Nat.card_eq_fintype_card,deck_card,tileCount_eq]
        exact (Nat.pow_le_pow_left (by decide : 2 ≤ 7^3) _).trans
          (Nat.le_mul_of_pos_right _ tileCount_two_bounds.1)
      have hs : Fintype.card (Deck (l+2)) ≤ Fintype.card (I → Deck (l+2)) :=
        Fintype.card_le_of_injective (Function.const I) Function.const_injective
      have h := Nat.clog_mono_right 2 (hp.trans hs)
      rw [Nat.clog_pow _ _ (by decide)] at h
      exact Nat.add_le_add_right h 2

/-- For fixed motion costs, number of factors and relative bins, the exact batch cost is
linear in reserved descriptors plus tiles, times a polynomial in the logarithm of the
expanded bound and tile count. The expanded bound covers all rows and their word values. -/
theorem jointCost_polylog (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (q bins C e : ℕ) :
    ∃ A p : ℕ, ∀ (d l w rows S : ℕ), d ≤ l → rows ≤ S → w ≤ Nat.clog 2 (S+1) →
      let V := Fintype.card (I → Deck l)
      let v := rows + V*bins
      let r := Nat.clog 2 bins
      1 + rows*(C*(d+1)^e) + (rows*r*(2*bins+1) + 2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q l) w) ≤
        (rows+V+1)*A*(Nat.clog 2 (S+V+2)+1)^p := by
  let r := Nat.clog 2 bins
  let K := Nat.clog 2 (bins+1) + r + 270*q + 4
  let A := 1 + C*3^e + r*(2*bins+1) + 400*(bins+1)*K^3
  refine ⟨A,max 3 e,?_⟩
  intro d l w rows S hd hrows hw V v
  let L := Nat.clog 2 (S+V+2)+1
  let N := rows+V+1
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have depth := depth_le_clog_tiles I l
  have hvol := Nat.clog_mono_right 2 (show V ≤ S+V+2 by omega)
  have hdep : l+1 ≤ 3*L := by change l ≤ Nat.clog 2 V + 2 at depth; dsimp [L]; omega
  have hword : w ≤ L := by
    exact hw.trans ((Nat.clog_mono_right 2 (by omega : S+1 ≤ S+V+2)).trans (Nat.le_succ _))
  have count : v ≤ (bins+1)*(S+V+2) := by dsimp [v]; nlinarith only [hrows]
  have sort : Nat.clog 2 v ≤ Nat.clog 2 (bins+1) + Nat.clog 2 (S+V+2) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact count.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  have hkey : keyWidth q l ≤ 270*q*L := by
    change q*(30*(l+1)*3) ≤ _
    calc
      _ = 90*q*(l+1) := by ring
      _ ≤ 90*q*(3*L) := Nat.mul_le_mul_left _ hdep
      _ = _ := by ring
  have words : Nat.clog 2 v+(r+keyWidth q l)+w+1 ≤ K*L := by
    have hs := Nat.le_mul_of_pos_right (Nat.clog 2 (bins+1)) hL
    have hr := Nat.le_mul_of_pos_right r hL
    have hx : Nat.clog 2 (S+V+2) ≤ L := Nat.le_succ _
    simp only [K,Nat.add_mul]
    omega
  have hc : laneCost (Nat.clog 2 v) (r+keyWidth q l) w ≤ 200*(K*L)^3 :=
    (laneCost_le ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left words _))
  have hpad : v+1 ≤ N*(bins+1) := by dsimp [N,v]; nlinarith
  have hrow : rows ≤ N := by dsimp [N]; omega
  have hn : 1 ≤ N := Nat.le_add_left _ _
  have hbase : d+1 ≤ 3*L := (Nat.add_le_add_right hd 1).trans hdep
  have hE : L^e ≤ L^(max 3 e) := Nat.pow_le_pow_right hL (le_max_right ..)
  have h3 : L^3 ≤ L^(max 3 e) := Nat.pow_le_pow_right hL (le_max_left ..)
  have h1 : 1 ≤ L^(max 3 e) := Nat.one_le_pow _ _ hL
  have hrun : rows*(C*(d+1)^e) ≤ N*(C*3^e)*L^(max 3 e) := by
    calc
      _ ≤ N*(C*(3*L)^e) := Nat.mul_le_mul hrow (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _))
      _ = N*(C*3^e)*L^e := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hE
  have htag : rows*r*(2*bins+1) ≤ N*(r*(2*bins+1))*L^(max 3 e) := by
    calc
      _ ≤ N*r*(2*bins+1) := by gcongr
      _ = N*(r*(2*bins+1))*1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have hsort : 2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q l) w ≤
      N*(400*(bins+1)*K^3)*L^(max 3 e) := by
    calc
      _ ≤ 2*(N*(bins+1))*(200*(K*L)^3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hpad) hc
      _ = N*(400*(bins+1)*K^3)*L^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  have hone : 1 ≤ N*L^(max 3 e) := by simpa only [one_mul] using Nat.mul_le_mul hn h1
  change 1 + rows*(C*(d+1)^e) + (rows*r*(2*bins+1) + _) ≤ N*A*L^(max 3 e)
  calc
    _ ≤ N*L^(max 3 e) + N*(C*3^e)*L^(max 3 e) +
        (N*(r*(2*bins+1))*L^(max 3 e) + N*(400*(bins+1)*K^3)*L^(max 3 e)) :=
      Nat.add_le_add (Nat.add_le_add hone hrun) (Nat.add_le_add htag hsort)
    _ = N*A*L^(max 3 e) := by dsimp only [A]; ring

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicPopulationAddresses.lean
section

/-! # Numeric moved-bin words at stable old cable names

The original input is retained, so active, occupied, sign, endpoint and width
fields can be read by the prefix allocator. The finite relative tag is encoded
once per row and appended to its canonical tile wires by pure reindexing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchCounts ParseBatchLookup ParseBatchSort PackedHistogram
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {U σ : Type*} {I B : Type} {q l r w D : ℕ}
    (enum : Fin q ≃ I) (code : B ↪ Fin (2^r))

/-- The canonical sparse numerical address of an allocator bin in the original factor order. -/
noncomputable def addressCode : ((I → Deck l) × B) ↪ Fin (2^(r+keyWidth q l)) :=
  (indexBins enum).toEmbedding.trans (tileBinCode q l code)

variable [Fintype U] [Fintype B] [Fintype σ] (rows : Frame σ (U × (ProductSlots q l ⊕ B)))

private noncomputable def encodeRows : Frame σ ((σ ⊕ (U × (ProductSlots q l ⊕ B))) ⊕ U × Fin r) :=
  ((ordinals (fun u b => Sum.inr (u,Sum.inr b)) code).withInput).subst rows.withInput

/-- Append the relative ordinal to the moved tile key and retain all original inputs. -/
noncomputable def addressFrame : Frame σ (σ ⊕ U × Fin (r+keyWidth q l)) :=
  (encodeRows code rows).select (Sum.elim (Sum.inl ∘ Sum.inl) (fun uj =>
    prepend (fun b => Sum.inl (Sum.inr (uj.1,Sum.inl ((keySlots q l).symm b))))
      (fun j => Sum.inr (uj.1,j)) uj.2))

/-- The only additional gates encode the finite relative-bin alphabet. -/
theorem addressFrame_size : (addressFrame code rows).size ≤ rows.size + Fintype.card U*r*(2*Fintype.card B+1) := by
  simp only [addressFrame,Frame.select_size,encodeRows,Frame.subst_size,Frame.withInput_size]
  exact Nat.add_le_add_left (ordinals_size _ _) _

/-- Original input fields retain their wire values. -/
theorem addressFrame_input (x : σ → Bool) (i : σ) : (addressFrame code rows).eval x (.inl i) = x i := by
  simp [addressFrame,encodeRows]

/-- The numerical key emitted at a valid cable's stable name is the canonical
encoding of its geometric bin. Other rows may contain arbitrary metadata. -/
theorem addressFrame_key (x : σ → Bool) (u : U) (a : (I → Deck l) × B)
    (ht : ∀ j, rows.eval x (u,Sum.inl j) = productWires l (a.1 ∘ enum) j)
    (hb : ∀ b, rows.eval x (u,Sum.inr b) = true ↔ b = a.2) :
    value (fun j => (addressFrame code rows).eval x (.inr (u,j))) = (addressCode enum code a).val := by
  let E := (encodeRows code rows).eval x
  have hrel (j : Fin r) : E (.inr (u,j)) = (numberWords r).symm (code a.2) j := by
    dsimp only [E,encodeRows]
    rw [Frame.subst_eval,Frame.withInput_eval_inr]
    apply ordinals_eval
    simpa only [Frame.withInput_eval_inr] using hb
  have htile (j : Fin (keyWidth q l)) : E (.inl (.inr (u,.inl ((keySlots q l).symm j)))) =
      keyWord q l (a.1 ∘ enum) j := by
    simp only [E,encodeRows,Frame.subst_eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr]
    exact ht _
  change value _ = value (prepend _ _)
  apply congrArg value
  funext j
  simp only [addressFrame,Frame.select_eval,Sum.elim_inr]
  let Mid := (σ ⊕ U × (ProductSlots q l ⊕ B)) ⊕ U × Fin r
  let high : Fin (keyWidth q l) → Mid := fun t => Sum.inl (Sum.inr (u,Sum.inl ((keySlots q l).symm t)))
  let low : Fin r → Mid := fun t => Sum.inr (u,t)
  change E (prepend high low j) = _
  exact (congrFun (prepend_map E high low) j).trans (by
    rw [show E ∘ high = keyWord q l (a.1 ∘ enum) from funext htile,
      show E ∘ low = (numberWords r).symm (code a.2) from funext hrel]
    rfl)

/-- Active, numeric address and width pins directly consumable by the sparse prefix directory. -/
def addressedPins {k : ℕ} (active : U → σ) (width : U → Fin w → σ) : Pins U (σ ⊕ U × Fin k) k w where
  active := Sum.inl ∘ active
  key u j := .inr (u,j)
  width u := Sum.inl ∘ width u

variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((I → Deck l) × B)) (slot : N.Edge ↪ U)
    (active : U → σ) (width : U → Fin w → σ) (x : σ → Bool)

/-- The old interval directory's full representation relation, including
absence of unoccupied rows and true old widths on every charged cable. -/
theorem addressFrame_represents
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (classifies : ∀ e a, bin e = some a →
      (∀ j, rows.eval x (slot e,Sum.inl j) = productWires l (a.1 ∘ enum) j) ∧
        ∀ b, rows.eval x (slot e,Sum.inr b) = true ↔ b = a.2)
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e) :
    Represents (addressedPins active width) N bin slot (addressCode enum code) ((addressFrame code rows).eval x) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [addressedPins,Function.comp_apply,addressFrame_input] using enabled
  · simpa only [addressedPins,Function.comp_apply,addressFrame_input] using empty
  · intro e a he
    exact addressFrame_key enum code rows x (slot e) a (classifies e a he).1 (classifies e a he).2
  · simpa only [addressedPins,Function.comp_def,addressFrame_input] using widthWord

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckInverseFrame.lean
section

/-! # Inverting a dynamically selected product-deck key

The score uses pullback translation. Actual geometric posttranslation
therefore uses the inverse of the selected group element. For the norm-one
quaternion deck group, inversion conjugates the four coordinates, so its
gate cost is polynomial in the depth even before sharing it across rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

private abbrev Input := {m : ℕ // 0 < m} × BinaryCoords

private def complement (m v : ℕ) := ((m : ℤ)-(v : ℤ)).natAbs % m

private def conjugateCoords (p : Input) : BinaryCoords :=
  let x := p.2
  (x.1,complement p.1 x.2.1,complement p.1 x.2.2.1,complement p.1 x.2.2.2)

private theorem conjugate_poly : Poly conjugateCoords := by
  have neg {f : Input → ℕ} (hf : Poly f) : Poly (fun p => complement p.1 (f p)) := by
    have h := Poly.natDifferenceAbs.comp ((Poly.subtypeVal _ |>.comp Poly.fst).pair hf)
    exact modularRemainder_poly.comp (h.pair Poly.fst)
  exact Poly.pair (by fun_prop) ((neg (by fun_prop)).pair
    ((neg (by fun_prop)).pair (neg (by fun_prop))))

private theorem complement_val {m : ℕ} [NeZero m] (v : ZMod m) :
    complement m v.val = (-v).val := by
  have hv := (ZMod.val_lt v).le
  have hd : (((m : ℤ) - (v.val : ℤ)).natAbs) = m-v.val := by
    rw [← Nat.cast_sub hv,Int.natAbs_natCast]
  rw [complement,hd,← ZMod.val_natCast,Nat.cast_sub hv,ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val]

private theorem conjugate_correct (l : ℕ) (x : Deck l) :
    conjugateCoords (⟨7^l,by positivity⟩,binaryCoords l (deckAddress l x).val) =
      binaryCoords l (deckAddress l x⁻¹).val := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) x
  change conjugateCoords (_,binaryCoords l (reduce l v.val.val)) =
    binaryCoords l (reduce l (v.val⁻¹ : Orderˣ).val)
  rw [inverse_star v.val v.2.1]
  rcases v.val.val with ⟨s,i,j,k⟩
  simp [conjugateCoords,binaryCoords,reduce,QuaternionAlgebra.star_mk,complement_val]

/-- Modular conjugation computes the inverse deck address on the physical
coordinate bits with a polynomial number of gates in the cover depth. -/
theorem deckInverse_frames :
    ∃ C e : ℕ, ∀ l, ∃ f : Frame (Slots (width l)) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x : Deck l, f.eval (deckWires l x) = deckWires l x⁻¹ := by
  obtain ⟨p⟩ := conjugate_poly
  let wt : TimeBound := 40*TimeBound.variable
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let bound : TimeBound := 3*wt + .const C*TimeBound.variable^e
  obtain ⟨D,z,_,_,hb⟩ := bound.growth
  refine ⟨D,z,?_⟩
  intro l
  let W := 40*(l+1)
  let pre := codeWord (7^l).bits
  let prep := prependFrame (width l) W pre
  let run := programFrame p.program p.input p.output W (p.bound.eval W)
  have hw : width l ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width l)) : Slots W := (j.1.castLE hw,j.2)
  refine ⟨(run.subst prep).select pick, ?_, ?_⟩
  · have hs : run.size ≤ C*(l+1)^e := hce l
    have hh := hb (l+1) (by omega)
    simp only [bound,wt,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at hh
    simpa only [Frame.select_size,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size (width l) W pre) hs).trans hh
  · intro x
    let X := (deckAddress l x).val
    let src : Input := (⟨7^l,by positivity⟩,binaryCoords l X)
    obtain ⟨t,ht,he⟩ := p.correct src
    have hs : (code src).length+1 ≤ W := by
      change (pre ++ word l X).length+1 ≤ W
      have hx := word_length l X
      have hm := modulus_length l
      simp only [pre,List.length_append,codeWord_length,W,width] at hx ⊢
      omega
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega)
      (ht.trans (p.bound.monotone hs))
    have hpre := prependFrame_correct (width l) W pre (word l X) (word_length ..)
    funext i
    change ((run.subst prep).select pick).eval (padded (width l) (word l X)) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpre]
    have heval := congrFun hv (pick i)
    change _ = padded W (code (conjugateCoords src)) (pick i) at heval
    rw [show conjugateCoords src = binaryCoords l (deckAddress l x⁻¹).val from conjugate_correct l x] at heval
    exact heval

/-- Inverting the key output by the score circuit and exposing all physical
posttranslation wires takes one modular conjugation per surface factor. -/
theorem inverseKey_frames :
    ∃ C e : ℕ, ∀ q l, ∃ f : Frame (Fin (keyWidth q l)) (ProductSlots q l),
      f.size ≤ 1+q*C*(l+1)^e ∧ ∀ h : Fin q → Deck l, f.eval (keyWord q l h) = productWires l h⁻¹ := by
  obtain ⟨C,e,hC⟩ := deckInverse_frames
  refine ⟨C,e,?_⟩
  intro q l
  obtain ⟨inv,hs,he⟩ := hC l
  let input (i : Fin q) := Frame.initial (fun b => keySlots q l (i,b))
  let each (i : Fin q) := inv.subst (input i)
  obtain ⟨all,ha,hev⟩ := Crossing.exists_parallelFrames each
  refine ⟨all.select (fun j : ProductSlots q l => ⟨j.1,j.2⟩), ?_, ?_⟩
  · have hsize : all.size ≤ 1 + q*inv.size := by simpa [each,input] using ha
    exact hsize.trans (Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left q hs) 1)
  · intro h
    funext ⟨i,b⟩
    have hi : (input i).eval (keyWord q l h) = deckWires l (h i) := funext fun _ => by simp [input]
    rw [Frame.select_eval,hev,Frame.subst_eval,hi,he]
    rfl

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedAddress.lean
section

/-! # Executable site-local incidence address columns

Run the cell address circuit with the public site row as its own cell and with
zero staging widths. This reuses the actual endpoint pointers and width
registers and assigns only two additional constant gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open CellAddressCircuit CellAddressPhysical CellAddressViews
open private zero_value from OAI.Computability.BorderVNP.ShortenPublicRelative
open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private noncomputable def literals : Frame σ (σ ⊕ Bool) :=
  ((Frame.initial id).step fun b : Bool => .const b).withInput

/-- Reuse the true physical width and pointer fields, setting each virtual cell to its public site. -/
noncomputable def fields : Fields s m n s d d w (σ ⊕ Bool) where
  sites := F.sites
  cells := F.sites
  owner r j := .inr ((numberWords d).symm (F.sites r) j)
  ptr e j := .inl (F.ptr e j)
  edgeWidth e j := .inl (F.edgeWidth e j)
  auxWidth _ _ := .inr false
  portWidth p j := .inl (F.portWidth p j)

/-- Fixed circuit returning both wire ends, all ports and incoming totals in site-local coordinates. -/
noncomputable def frame : Frame σ (View s m n s × Fin w) :=
  (CellAddressViews.frame (fields F)).subst literals

/-- Two shared constant wires suffice in addition to the one-site-per-cell address pass. -/
theorem frame_size : (frame F).size ≤ 2 + gateBound s m n s d d w + labelBound s m n d d +
    Fintype.card (View s m n s)*w*(60*d+16) := by
  have hl := Frame.step_size_le (Frame.initial (id : σ → σ)) (fun b : Bool => .const b) 1 (fun _ => le_rfl)
  simp only [Frame.initial_size,Fintype.card_bool,zero_add,mul_one] at hl
  have hs := CellAddressViews.frame_size (fields F)
  simp only [frame,Frame.subst_size,literals,Frame.withInput_size]
  omega

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ v, incoming N v < 2^w)

private theorem eval_literals (x : σ → Bool) (i : σ ⊕ Bool) :
    literals.eval x i = i.elim x id := by
  rcases i with a | b <;> simp [literals,StatementCircuit.Expr.eval]

include h in
omit [Fintype P] in
private theorem represents :
    Represents N siteID (fun _ => 0) siteID edgeID portID (fields F) (literals.eval x) := by
  constructor
  · intro v
    simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using value_encode (F.sites (siteID v))
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.src e
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.dst e
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.attach p
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edge e
  · intro v; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using zero_value w
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.port p
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edgeHole i hi
  · intro i _; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using zero_value w
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.portHole i hi

include fit in
private theorem capacity (c : Fin s) :
    guessedSize N siteID c + siteSize N siteID c (fun _ => 0) + suppliedSize N siteID c < 2^w := by
  simp only [siteSize,Finset.sum_const_zero,Nat.add_zero]
  by_cases hc : c ∈ Set.range siteID
  · rcases hc with ⟨v,rfl⟩
    rw [guessed_relabel,supplied_relabel]
    exact fit v
  · have hsite (v : N.Site) : siteID v ≠ c := fun h => hc ⟨v,h⟩
    let : IsEmpty (N.InsideEdge siteID c) := ⟨fun e => hsite _ e.property.1⟩
    let : IsEmpty (Supplied N siteID c) := ⟨fun u => by
      rcases u with e | p
      · exact e.property.elim (hsite _) (hsite _)
      · exact hsite _ p.property⟩
    simp [guessedSize,suppliedSize]

include h fit

/-- A source column reads the actual beginning of its incident word in the site's own slab. -/
theorem source_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e))),j)) =
    wireStart N edgeID portID (N.src e) ⟨e,.inl rfl⟩ := by
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.source_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) e).trans
    (wire_relabel N siteID edgeID portID _ _)

/-- A destination column uses the same slot as the source on a self-loop. -/
theorem dest_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e))),j)) =
    wireStart N edgeID portID (N.dst e) ⟨e,.inr rfl⟩ := by
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.dest_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) e).trans
    (wire_relabel N siteID edgeID portID _ _)

/-- Each exterior port has the stable start in its site's one-copy incidence array. -/
theorem port_value (p : P) :
    value (fun j => (frame F).eval x (.inl (.inr (portID p)),j)) =
    portStart N edgeID portID (N.attach p) ⟨p,rfl⟩ := by
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.port_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) p).trans
    (port_relabel N siteID edgeID portID _ _)

/-- Region two is the exact incident storage for a real site, including its attached ports. -/
theorem incoming_value (v : N.Site) :
    value (fun j => (frame F).eval x (.inr (.inr (2,siteID v)),j)) = incoming N v := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) (siteID v) 2
  simpa [frame,incoming,siteSize,guessed_relabel,supplied_relabel] using hv

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicMovedBin.lean
section

/-!
# Reading the actual sampled bin from a cable's source tile

A prepared segment type fixes its midpoint tangent frame relative to the
tile of its source endpoint. Its dynamic source tile and the common pack
translation suffice to recover the canonical moved midpoint tile and the
bin of the prepared chart. The emitted frame uses finite tables and deck
arithmetic, with the matrices and the factor permutation fixed by the pack
motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicMovedBin

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Crossing PackMotions Framed
open scoped Classical

variable {q D n : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)

/-- Integral representative of the source endpoint's tile, using the joint
lift of the relative segment in each factor. -/
noncomputable def sourceTile (t : B.types) (b : Cube D → gamma 1) (i : Cube D) : gamma 1 :=
  b i * (Catalog.toTile t.val.ends.1 i)⁻¹

/-- At every positive cover depth the source tile is the canonical address
of the projected source point, including tie-resolved boundaries. -/
theorem sourceTile_address (t : B.types) (b : Cube D → gamma 1)
    (l : ℕ) (hl : 0 < l) (i : Cube D) :
    addressAt l hl ((productProjection l (translatePoint b t.val.ends.1)) i) =
      (sourceTile B t b i : Deck l) := by
  cases l with
  | zero => omega
  | succ l =>
    change ((toBaseTile (gammaSL 1 (b i) • t.val.ends.1 i))⁻¹ : Deck (l+1)) = _
    rw [toBaseTile_smul, QuotientGroup.mk_mul, _root_.mul_inv_rev, QuotientGroup.mk_inv, inv_inv]
    rfl

private noncomputable def anchoredFrame (t : B.types) (j : Cube D) : SL :=
  gammaSL 1 (Catalog.toTile t.val.ends.1 j) * frameOfTangent (t.val.center j) (t.val.direction j)

private theorem source_frame (t : B.types) (b : Cube D → gamma 1) (p : Equiv.Perm (Cube D))
    (i : Cube D) :
    gammaSL 1 (sourceTile B t b (p i)) * anchoredFrame B t (p i) = sourceFrame t.val b p i := by
  simp [sourceTile, anchoredFrame, sourceFrame, mul_assoc]

/-- The deck name and relative bin of the exact whole-pack sample for this
oriented segment, prior to serialization into bits. -/
noncomputable def sampleBin {l : ℕ} (t : B.types) (b : Cube D → gamma 1)
    (p : Equiv.Perm (Cube D)) (word : ProductSample (lattice 1) elliptic (Cube D) n)
    (shift : Cube D → Deck l) : (Cube D → Deck l) × B.Bin :=
  (shiftedAddress shift (movedCarry t.val b p word), ⟨t, (B.chart t).code (configuration t.val b p word)⟩)

/-- Canonical tile bits and the one-hot relative bin of a sampled active edge. -/
noncomputable def binWires {l : ℕ} (a : (Cube D → Deck l) × B.Bin) :
    ProductSlots q l ⊕ B.Bin → Bool :=
  Sum.elim (productWires l (a.1 ∘ enum)) (fun u => decide (u=a.2))

private noncomputable def relativeBin (t : B.types) (p : Equiv.Perm (Cube D))
    (u : Fin q → SL) : B.Bin :=
  let z (i : Cube D) := frameCoordinates (u (enum.symm i))
  ⟨t, (B.chart t).code (WithLp.toLp 2 (fun i => (z i).1),
    fromAngles (speed t.val) p (fun i => (z i).2 ^ 2))⟩

/-- One circuit computes the exact moved midpoint tile and relative chart
bin for all segment types, source lifts, and common posttranslations. -/
theorem movedBin_frames (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d →
      ∃ f : VPVNP.VerifierNetwork.Frame
        (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n)))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ (t : B.types) (b : Cube D → gamma 1) (shift : Cube D → Deck (d+2*n)),
          f.eval (rowInput t (shift ∘ enum)
            (fun j => (sourceTile B t b (enum j) : Deck (d+2*n+2*n)))) =
          binWires B enum (sampleBin B t b p word shift) := by
  let g (j : Fin q) := wordMatrix word (enum j)
  let perm := (enum.trans p).trans enum.symm
  let rel (t : B.types) (j : Fin q) := anchoredFrame B t (enum j)
  let code (t : B.types) (u : Fin q → SL) (i : B.Bin) := decide (i = relativeBin B enum t p u)
  obtain ⟨C,k,all⟩ := geometricPackRow_frames (T := ↥B.types) (I := B.Bin) (g := g)
    (fun j => wordMatrix_clears word (enum j))
  refine ⟨C,k,fun d hd => ?_⟩
  obtain ⟨f,hs,he⟩ := all d hd perm rel code
  refine ⟨f, hs, fun t b shift => ?_⟩
  let move (j : Fin q) := gammaSL 1 (shift (enum j)).out *
    (g j * (gammaSL 1 (sourceTile B t b (enum (perm j))) * rel t (perm j)))
  have motion (j) : move j = gammaSL 1 (shift (enum j)).out *
      (wordMatrix word (enum j) * sourceFrame t.val b p (enum j)) := by
    simp only [move, rel, perm, Equiv.trans_apply, Equiv.apply_symm_apply, source_frame, g]
  have tiles (j) : (frameCarry (move j) : Deck (d+2*n)) = (sampleBin B t b p word shift).1 (enum j) := by
    rw [motion, frameCarry_translate, QuotientGroup.mk_mul, QuotientGroup.out_eq']
    rfl
  have frames (i : Cube D) : relativeFrame (move (enum.symm i)) =
      relativeFrame (wordMatrix word i * sourceFrame t.val b p i) := by
    rw [motion, relativeFrame_translate, Equiv.apply_symm_apply]
  have bin : relativeBin B enum t p (fun i => relativeFrame (move i)) = (sampleBin B t b p word shift).2 := by
    dsimp only [relativeBin, sampleBin]
    simp only [frames]
    rfl
  have hactual := he t (fun j => (shift (enum j)).out) (fun j => sourceTile B t b (enum j))
  simp only [QuotientGroup.out_eq'] at hactual
  rw [show shift ∘ enum = (fun j => shift (enum j)) from rfl, hactual]
  funext o
  cases o with
  | inl j =>
    change deckWires _ (frameCarry (move j.1) : Deck _) j.2 = _
    rw [tiles]
    rfl
  | inr i =>
    change decide (i = relativeBin B enum t p (fun j => relativeFrame (move j))) =
      decide (i = (sampleBin B t b p word shift).2)
    rw [bin]

/-- For an active physical cable the chart bin and midpoint tile computed
from its prepared type and lift are exactly the geometric sample tag. -/
theorem sampleBin_eq_tag {copies depth : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)
    (w : Active input active) (s : PackSample (lattice 1) elliptic (Cube D) depth n) :
    B.tag (d := depth) input active kind lift w.1 s w.2.val =
      some (sampleBin B (kind w) (lift w) s.1 s.2.1 s.2.2) := by
  simp only [PreparedBins.tag, sampledBin, dite_eq_left w.2.property]
  rfl

/-- The public tile address of an actual source site is the deck reduction
of the prepared segment's source lift. -/
theorem label_source_address {copies l : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l)
    (L : PreparedBins.Labels B input active sites) (w : Active input active) (hl : 0 < l) :
    (fun j => addressAt l hl ((sites w.1 ((input w.1).layout.src w.2.val)) (enum j))) =
      (fun j => (sourceTile B (L.kind w) (L.lift w) (enum j) : Deck l)) := by
  rw [← L.src w]
  exact funext (fun j => sourceTile_address B (L.kind w) (L.lift w) l hl (enum j))

/-- At a physical old cable row, the source address comes directly from
the placed source site. The resulting output bits encode precisely the
actual sampled tag for that edge. -/
theorem activeMovedBin_frames (p : Equiv.Perm (Cube D))
    (word : ProductSample (lattice 1) elliptic (Cube D) n) :
    ∃ C k : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d),
      ∃ f : VPVNP.VerifierNetwork.Frame
        (↥B.types ⊕ (ProductSlots q (d+2*n) ⊕ ProductSlots q (d+2*n+2*n)))
        (ProductSlots q (d+2*n) ⊕ B.Bin), f.size ≤ C*(d+1)^k ∧
        ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
          (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
          (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
          (L : PreparedBins.Labels B input active sites) (w : Active input active)
          (shift : Cube D → Deck (d+2*n)),
          ∃ a : (Cube D → Deck (d+2*n)) × B.Bin,
            B.tag (d := d+2*n) input active L.kind L.lift w.1 (p,word,shift) w.2.val = some a ∧
            f.eval (rowInput (L.kind w) (shift ∘ enum) (fun j => addressAt _ (by omega)
              ((sites w.1 ((input w.1).layout.src w.2.val)) (enum j)))) = binWires B enum a := by
  obtain ⟨C,k,H⟩ := movedBin_frames B enum p word
  refine ⟨C,k,fun d hd => ?_⟩
  obtain ⟨f,hs,he⟩ := H d hd
  refine ⟨f,hs,fun input active sites L w shift => ?_⟩
  refine ⟨sampleBin B (L.kind w) (L.lift w) p word shift,
    sampleBin_eq_tag B input active L.kind L.lift w (p,word,shift), ?_⟩
  rw [label_source_address B enum input active sites L w]
  exact he _ _ _

end Shortening.PublicMovedBin

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentPairSize.lean
section

/-! # Size of a two-fragment coalescing frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord_size from OAI.Computability.BorderVNP.GeometryFrameEncoding

namespace PairGate

private theorem load_size {w : ℕ} (p : Mid w) :
    (loadBit p).size ≤ 16*w+22 := by
  rcases p with p | ⟨k,j⟩
  · change 1 ≤ _; omega
  · exact sumWord_size_le false (inputWord false k.succ) (inputWord (decide (k = 1)) 2) 1
      (fun _ => le_rfl) (fun _ => le_rfl) j

private theorem merge_size (w : ℕ) : (merge (w := w)).size ≤ 90*w+25 := by
  have site := eqWord_size (rawWord (w := w) false 0) (rawWord true 0) (fun _ => le_rfl) (fun _ => le_rfl)
  have old := eqWord_size (sumWord (w := w) 0) (rawWord true 1) (fun _ => le_rfl) (fun _ => le_rfl)
  have source := eqWord_size (sumWord (w := w) 2) (rawWord true 3) (fun _ => le_rfl) (fun _ => le_rfl)
  simp only [merge,sameSource,flag,StatementCircuit.Expr.size]
  omega

private theorem output_size {w : ℕ} (p : Raw w) : (outputBit p).size ≤ 180*w+56 := by
  have hm := merge_size w
  rcases p with ⟨b,t | ⟨k,j⟩⟩
  · cases b <;> cases t <;> simp only [outputBit,flag,StatementCircuit.Expr.size] <;> omega
  · cases b
    · by_cases hk : k = 2 <;> simp [outputBit,hk,mux,rawWord,sumWord,StatementCircuit.Expr.size]
      omega
    · change 1 ≤ _; omega

end PairGate

/-- Gate count of both batches, including all the address adders and every output bit. -/
theorem pair_size_quadratic (w : ℕ) : (pair w).size ≤ 2000*(w+1)^2 := by
  open PairGate in
  have h := Frame.step_size_le (Frame.initial (id : Raw w → _)) loadBit _ load_size
  open PairGate in
  have hout := Frame.step_size_le (loaded w) outputBit _ output_size
  simp only [PairGate.Mid,PairGate.Raw,Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool,Frame.initial_size,zero_add] at h hout
  change (PairGate.loaded w).size ≤ _ at h
  change (pair w).size ≤ _ at hout
  exact hout.trans ((Nat.add_le_add_right h _).trans (by nlinarith))

/-- The per-pair bound used for the sparse multi-row folding network. -/
theorem pair_size (w : ℕ) : (pair w).size ≤ 20000*(w+1)^3 := by
  exact (pair_size_quadratic w).trans (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (Nat.succ_pos w) (by decide)))

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end
