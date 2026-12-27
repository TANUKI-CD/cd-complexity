-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedHistorySubdivisionSites
import OAI.Computability.BorderVNP.PackedHistoryRectangleRange
import OAI.Computability.BorderVNP.PackedSelectedRecordRanges
import OAI.Computability.BorderVNP.ShortenPublicEndpoint
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.ShortenEnrichedNamedProgram

-- OAI/Computability/BorderVNP/PackedHistorySubdivisionFrame.lean
section

/-! # A complete public Boolean subdivision of the actual site-routed input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

private def arrange {Y : Type*} {V E w : ℕ} :
    Fin E ⊕ Raw Y V E w w → (Fin V × Y) ⊕ (Fin E × CableBit w)
  | .inl i => .inr (i,.inl true)
  | .inr (.inl i) => .inr (i,.inl false)
  | .inr (.inr (.inl v)) => .inl v
  | .inr (.inr (.inr (i,b))) => .inr (i,.inr b)

/-- Chart and coordinate pins at the initial subdivision level. -/
noncomputable abbrev SiteFields (D q d : ℕ) (L h : ℝ) :=
  ProductSlots q (d+1) ⊕ ↥(SiteRoutes.startingSites (Cube D) L h)

variable {D q : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ}

set_option maxHeartbeats 1400000 in
/-- The first physical frame of a shortening epoch reconstructs the true equality
subdivision, including every live and padded endpoint, every cable width, the charge
mask, all finite relative chart labels and the modular coordinates of each site. -/
theorem subdivision_frame (hh : 0 < h) :
    ∃ C e : ℕ, ∀ (d : ℕ) (s : Shape) (w : ℕ), (s.subdivide ⌈L/h⌉₊).sites ≤ 2^w →
      ∃ f : Frame (Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w)
          (Fin (s.subdivide ⌈L/h⌉₊).edges ⊕ Raw (SiteFields D q d L h) (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges w w),
        f.size ≤ 300*(s.sites+2*s.edges+1)*(Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 +
          1 + (s.subdivide ⌈L/h⌉₊).sites*C*(d+2)^e + (s.subdivide ⌈L/h⌉₊).edges*(2+3*w)*8 ∧
        ∀ {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ} (p : Pack D P bits K)
          (r : SiteRoutes p (Cube D) d L) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) (x : Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w → Bool),
          Ready enum p r row dummy x →
          let init := r.initialPlacedPack hh
          let placed := row.siteRoutes r h
          SegmentReady (SiteRoutes.startingSites (Cube D) L h) init.pack.layout placed.site placed.edge (stripeDummy p r row dummy) init.site
            (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (lev := d) rfl) init.charged (f.eval x ∘ Sum.inr) ∧
          ∀ i, f.eval x (.inl i) = true ↔ i ∈ Set.range placed.edge := by
  let S := SiteRoutes.startingSites (Cube D) L h
  let extra := ⌈L/h⌉₊
  obtain ⟨C,e,sites⟩ := subdivision_sites (L := L) enum hh
  refine ⟨C,e,?_⟩
  intro d s w fit
  let next := s.subdivide extra
  let B := SiteFields D q d L h
  let move := allowedMoves (Cube D) L
  have hf : s.sites ≤ 2^w := (Nat.le_add_right s.sites (extra*s.edges)).trans fit
  obtain ⟨sf,hs,ev⟩ := sites d s w hf
  let cf := cableFrame move q (d+1) s.sites s.edges w extra
  let f := (parallelFrame sf cf).select (arrange (Y := B))
  refine ⟨f,?_,?_⟩
  · have hj := endpoints_size q (d+1) s.sites s.edges w move hf
    have hc := cableFrame_size move q (d+1) s.sites s.edges w extra
    have sz : f.size = sf.size + cf.size := by simp [f]
    exact sz.le.trans (Nat.add_le_add (hs.trans (Nat.add_le_add_right (Nat.add_le_add_right hj 1) _)) hc)
  · intro P K _ bits p r row dummy x ready init placed
    have flag (i : Fin next.edges) (side : Bool) :
        f.eval x (if side then .inl i else .inr (.inl i)) = cf.eval x (i,.inl side) := by
      cases side <;> simp [f,arrange]
    have col (i : Fin next.edges) (b : Fin w ⊕ Bool × Fin w) :
        f.eval x (.inr (.inr (.inr (i,b)))) = cf.eval x (i,.inr b) := by simp [f,arrange]
    have addr (i : Fin next.edges) (side : Bool) :
        address ((f.eval x ∘ Sum.inr) ∘ Sum.inr) i side =
          ParseBatchSort.value (fun b => cf.eval x (i,.inr (.inr (side,b)))) :=
      congrArg ParseBatchSort.value (funext fun b => col i (.inr (side,b)))
    have wt (i : Fin next.edges) :
        ParseBatchSort.value (fun b => f.eval x (.inr (.inr (.inr (i,.inl b))))) =
          ParseBatchSort.value (fun b => cf.eval x (i,.inr (.inl b))) :=
      congrArg ParseBatchSort.value (funext fun b => col i (.inl b))
    have site (i : Fin next.sites) (b : B) : f.eval x (.inr (.inr (.inl (i,b)))) = sf.eval x (i,b) := by
      simp [f,arrange]
    constructor
    · refine ⟨r.initial_site_catalog hh,?_,?_,?_,?_⟩
      · apply represents_of_rows
        · rintro ⟨a,j⟩
          let t := j.castLE (Nat.succ_le_succ (Rows.route_interior_le r h a))
          have hi : placed.edge ⟨a,j⟩ = edgeIndex s.edges extra (row.edge a,t) := live_edgeIndex p r row a j
          constructor
          · intro side
            apply (addr (placed.edge ⟨a,j⟩) side).trans
            have hcol := cableFrame_pointer x (row.edge a) t side
            rw [ready.active a] at hcol
            exact (congrArg (fun i => ParseBatchSort.value (fun b => cf.eval x (i,.inr (.inr (side,b))))) hi).trans
              (hcol.trans (physical_pointer enum p r row dummy ready fit a j side))
          · exact (wt (placed.edge ⟨a,j⟩)).trans (live_width enum p r row dummy ready a j)
        · intro i missing
          obtain ⟨⟨u,j⟩,rfl⟩ := (edgeIndex s.edges extra).surjective i
          have hempty := empty_stripe enum p r row dummy ready u j missing
          exact ⟨fun side => (addr _ side).trans (hempty.1 side),(wt _).trans hempty.2.1⟩
      · intro v j
        apply (site (placed.site v) (segmentField enum S rfl j)).trans
        exact (congrFun (ev p r row dummy x ready v) _).trans
          (congrFun (quotientRow_siteBits enum S rfl (init.site v) (r.initial_site_catalog hh v)) j)
      · rintro ⟨a,j⟩
        have hg := cableFrame_charge x (row.edge a) (j.castLE (Nat.succ_le_succ (Rows.route_interior_le r h a)))
        exact (flag (placed.edge ⟨a,j⟩) false).trans
          ((congrArg (fun z => cf.eval x (z,.inl false)) (live_edgeIndex p r row a j)).trans (hg.trans (ready.active a)))
      · intro i missing
        obtain ⟨⟨u,j⟩,rfl⟩ := (edgeIndex s.edges extra).surjective i
        exact (flag _ false).trans (empty_stripe enum p r row dummy ready u j missing).2.2
    · intro i
      obtain ⟨⟨u,j⟩,rfl⟩ := (edgeIndex s.edges extra).surjective i
      exact (Iff.of_eq (congrArg (· = true) (flag (edgeIndex s.edges extra (u,j)) true))).trans
        (stripe_present enum p r row dummy ready u j)

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistorySubdivisionBatch.lean
section

/-! # Subdivided child directories at the input of a normalized epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing Normalized
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ}

/-- The actual directory which the first checked stage reads at an epoch boundary. -/
noncomputable def initialDirectory {d : ℕ} {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) (hh : 0<h) :
    Directory (r.initialPlacedPack hh) (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges :=
  ⟨(row.siteRoutes r h).site,(row.siteRoutes r h).edge,stripeDummy p r row dummy⟩

/-- A static epoch input runs one copy of the concrete site-route subdivision for each child.
Every measured physical child supplies the exact charged/present directory expected by the
normalized shortening kernel. -/
theorem subdivision_batch (hh : 0<h) :
    ∃ C e : ℕ, ∀ (d copies : ℕ) (s : Shape) (w : ℕ), (s.subdivide ⌈L/h⌉₊).sites ≤ 2^w →
      ∃ f : Frame (Fin copies × Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w)
          (Fin copies × (Fin (s.subdivide ⌈L/h⌉₊).edges ⊕
            Raw (SiteFields D q d L h) (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges w w)),
        f.size ≤ 1 + copies*(300*(s.sites+2*s.edges+1)*
          (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 +
          1 + (s.subdivide ⌈L/h⌉₊).sites*C*(d+2)^e + (s.subdivide ⌈L/h⌉₊).edges*(2+3*w)*8) ∧
        ∀ {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ} (i : Fin copies) (p : Pack D P bits K)
          (r : SiteRoutes p (Cube D) d L) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) x,
          Ready enum p r row dummy (fun j => x (i,j)) →
          (initialDirectory p r row dummy hh).Reads (SiteRoutes.startingSites (Cube D) L h)
            (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (lev := d) rfl) (fun j => f.eval x (i,j)) := by
  obtain ⟨C,e,rows⟩ := subdivision_frame (L := L) enum hh
  refine ⟨C,e,?_⟩
  intro d copies s w fit
  obtain ⟨one,hs,he⟩ := rows d s w fit
  let next := s.subdivide ⌈L/h⌉₊
  let X := Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w
  let Y := Fin next.edges ⊕ Raw (SiteFields D q d L h) next.sites next.edges w w
  let cell (i : Fin copies) := one.subst (Frame.initial (fun j : X => (i,j)))
  obtain ⟨all,ha,ea⟩ := exists_parallelFrames (out := fun _ : Fin copies => Y) cell
  let f := all.select (fun j : Fin copies × Y => ⟨j.1,j.2⟩)
  refine ⟨f,?_,?_⟩
  · have hv := ha.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun (i : Fin copies) _ =>
        show (cell i).size ≤ _ by simpa [cell] using hs)) 1)
    simpa [f] using hv
  · intro P K _ bits i p r row dummy x ready
    have hx : (Frame.initial (fun j : X => (i,j))).eval x = fun j => x (i,j) := funext fun _ => by simp
    have ev : (fun j => f.eval x (i,j)) = one.eval (fun j => x (i,j)) := by
      funext j
      simp [f,ea,cell,hx]
    rw [ev]
    obtain ⟨geometry,present⟩ := he p r row dummy _ ready
    exact ⟨geometry,present⟩

/-- The routed input used by a normalized execution is the same original network and the
same integral move data passed to the public subdivision. Only its depth index is transported. -/
theorem actual_initial {D d j : ℕ} {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    (hh : 0<h) (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hh)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (level : j=d)
    (pack : init.pack=p) (routes : HEq init.routes r) : HEq z (r.initialPlacedPack hh) := by
  subst d
  subst p
  have eq := eq_of_heq routes
  subst r
  exact heq_of_eq init.realizes

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistorySubdivisionCost.lean
section

/-! # Sparse public cost of a whole physical epoch input boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening.PublicCapacity Cover.AddressCircuit StackFrame

/-- The complete gate bound for all geodesic subdivisions is linear in the number
of reserved site and cable rows, with polynomial dependence on level and public
word length. Both the catalog and subdivision length are fixed before the inputs. -/
theorem subdivision_work_le (q extra A a copies : ℕ) :
    ∃ C e : ℕ, ∀ (d w : ℕ) (s : Shape),
      1+copies*(300*(s.sites+2*s.edges+1)*
        (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 +
        1+(s.subdivide extra).sites*A*(d+2)^a+(s.subdivide extra).edges*(2+3*w)*8) ≤
      C*(s.sites+s.edges+1)*(d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3)^e := by
  let coeff := 600*(3+90*q)^3 + 1 + (2*extra+1)*A + (2*extra+1)*5*8
  let e := max 3 a
  refine ⟨1+copies*coeff,e,?_⟩
  intro d w s
  let N := s.sites+s.edges+1
  let W := d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3
  have hW : 1≤W := by dsimp [W]; omega
  have hd : d+2 ≤ W := by dsimp [W]; omega
  have hw : w ≤ W := by dsimp [W]; omega
  have hcl : Nat.clog 2 (s.sites+2*s.edges) ≤ W :=
    (Nat.clog_mono_right 2 (Nat.le_succ _)).trans (by dsimp [W]; omega)
  have hfield : Fintype.card (ProductSlots q (d+1)) = 90*q*(d+2) := by simp [ProductSlots,Slots,width]; ring
  have hwires : Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1 ≤ (3+90*q)*W := by
    rw [hfield,Nat.add_mul]
    have h := Nat.mul_le_mul_left (90*q) hd
    omega
  have vol := s.subdivide_volume extra 0
  have hvol : (s.subdivide extra).sites+(s.subdivide extra).edges+1 ≤ (2*extra+1)*N := by
    simpa only [Shape.volume,N,Nat.add_zero] using vol
  have hn : 1 ≤ N := by dsimp [N]; omega
  have hsites : (s.subdivide extra).sites ≤ (2*extra+1)*N := by omega
  have hedges : (s.subdivide extra).edges ≤ (2*extra+1)*N := by omega
  have haddr : s.sites+2*s.edges+1 ≤ 2*N := by dsimp [N]; omega
  have hpow : W^3 ≤ W^e := Nat.pow_le_pow_right hW (le_max_left ..)
  have hpowa : (d+2)^a ≤ W^e := (Nat.pow_le_pow_left hd a).trans (Nat.pow_le_pow_right hW (le_max_right ..))
  have hlinear : W ≤ W^e := (Nat.le_self_pow (by dsimp [e]; omega) W)
  have hcost : 2+3*w ≤ 5*W^e := by omega
  have hrow : 1 ≤ N*W^e := Nat.mul_pos hn (Nat.pow_pos hW)
  have hjoin : 300*(s.sites+2*s.edges+1)*(Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 ≤
      600*(3+90*q)^3*N*W^e := by
    calc
      _ ≤ 300*(2*N)*(((3+90*q)*W)^3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ haddr) (Nat.pow_le_pow_left hwires 3)
      _ = 600*(3+90*q)^3*N*W^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hpow
  have hsites' := Nat.mul_le_mul (Nat.mul_le_mul_right A hsites) hpowa
  have hedges' := Nat.mul_le_mul_right 8 (Nat.mul_le_mul hedges hcost)
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hjoin hrow) hsites') hedges'
  calc
    _ ≤ N*W^e+copies*(600*(3+90*q)^3*N*W^e + N*W^e + ((2*extra+1)*N)*A*W^e + ((2*extra+1)*N)*(5*W^e)*8) :=
      Nat.add_le_add hrow (Nat.mul_le_mul_left copies hsum)
    _ = _ := by change _ = (1+copies*coeff)*N*W^e; dsimp [coeff]; ring

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistorySubdivisionReceipt.lean
section

/-! # Installing the computed initial rows in the enriched physical history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing Normalized
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q d j : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ} {P : Type} {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- Transport the computed subdivision directory to the exact leaf state of the geometric
execution. The underlying sparse row numbering, dummy sites, and bit assignment agree. -/
theorem initial_reads (hh : 0<h) (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hh)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (level : j=d)
    (hp : init.pack=p) (hr : HEq init.routes r) {s : Shape} (row : Rows s p.layout)
    (dummy : Fin s.edges → p.layout.Site) {w : ℕ}
    (x : Fin (s.subdivide ⌈L/h⌉₊).edges ⊕ Raw (SiteFields D q d L h) (s.subdivide ⌈L/h⌉₊).sites
      (s.subdivide ⌈L/h⌉₊).edges w w → Bool)
    (read : (initialDirectory p r row dummy hh).Reads (SiteRoutes.startingSites (Cube D) L h)
      (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (lev := d) rfl) x) :
    ∃ a : Directory z (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges,
      HEq a (initialDirectory p r row dummy hh) ∧ a.Reads (SiteRoutes.startingSites (Cube D) L h)
        (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (congrArg (·+1) level)) x := by
  subst d
  have h := eq_of_heq (actual_initial hh z init p r rfl hp hr)
  subst z
  exact ⟨_,HEq.rfl,read⟩

end PackedHistoryCircuit.RouteRows

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m q d : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (enum : Fin q ≃ Cube D) (levels : S.FitsLevels d) (leaves : S.HasLeaves d)
    {P : Type} {bits : P → ℕ} (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget) {s : Shape}
    (rows : ∀ i, Rows s (input i).layout) (dummy : ∀ i, Fin s.edges → (input i).layout.Site)
    {w : ℕ} {Aux : Type*} (aux : Fin (S.fanIn^S.rounds) → Aux)

include leaves in
/-- The initial named states of the genuine enriched traversal hold exactly the computed
Boolean row vectors, their actual physical directories, and the supplied retained metadata.
The original input tensor, integral route, and potential witnesses are the ones used
by the uniform site calibration. -/
theorem named_leaves
    (words : Fin (S.fanIn^S.rounds) → Fin (s.subdivide ⌈S.budget/S.radius⌉₊).edges ⊕
      Raw (RouteRows.SiteFields D q (S.high d) S.budget S.radius) (s.subdivide ⌈S.budget/S.radius⌉₊).sites
        (s.subdivide ⌈S.budget/S.radius⌉₊).edges w w → Bool)
    (reads : ∀ i, (RouteRows.initialDirectory (input i) (route i) (rows i) (dummy i) S.radius_pos).Reads
      (SiteRoutes.startingSites (Cube D) S.budget S.radius)
      (segmentField enum (SiteRoutes.startingSites (Cube D) S.budget S.radius) (lev := S.high d) rfl) (words i)) :
    let sites := s.subdivide ⌈S.budget/S.radius⌉₊
    let data := RouteRows.SiteFields D q (S.high d) S.budget S.radius
    ∃ flat : Fin (S.fanIn^S.rounds) → NamedState D P bits K (S.level d 0) sites.sites sites.edges
        (Fin sites.edges ⊕ Raw data sites.sites sites.edges w w) Aux,
    ∃ init : ∀ i, InitialSites (flat i).placed S.budget S.radius_pos,
      ∀ i, (init i).pack=input i ∧ (init i).routes.potential S.weight=(route i).potential S.weight ∧
        HEq (init i).routes (route i) ∧ (flat i).words = words i ∧ (flat i).payload = aux i ∧
        Catalog.PlacedAt (S.source.catalog 0) S.radius (flat i).placed ∧
        HEq (flat i).names (RouteRows.initialDirectory (input i) (route i) (rows i) (dummy i) S.radius_pos) ∧
        (flat i).names.Reads (SiteRoutes.startingSites (Cube D) S.budget S.radius)
          (segmentField enum (SiteRoutes.startingSites (Cube D) S.budget S.radius)
            (congrArg (·+1) levels.1)) (words i) := by
  intro sites data
  obtain ⟨states,init,hp,hcost,hr⟩ := leaves input route
  choose dirs he hrds using fun i => RouteRows.initial_reads enum S.radius_pos (states i).val (init i)
    (input i) (route i) levels.1 (hp i) (hr i) (rows i) (dummy i) (words i) (reads i)
  let flat (i : Fin (S.fanIn^S.rounds)) : NamedState D P bits K (S.level d 0) sites.sites sites.edges
      (Fin sites.edges ⊕ Raw data sites.sites sites.edges w w) Aux :=
    ⟨(states i).val,dirs i,words i,aux i⟩
  exact ⟨flat,init,fun i => ⟨hp i,hcost i,hr i,rfl,rfl,(states i).property,he i,hrds i⟩⟩

end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryBoundaryBudget.lean
section

/-! # Public costs at the actual input and output rectangles of a site epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.PublicCapacity Crossing Cover Packing TeamScales
open scoped Classical

/-- The logarithmic factors in both boundary compilers are bounded in the same
processor range. The constant includes the fixed multiplier of the machine word. -/
theorem boundary_rowWork (I : Type*) [Fintype I] [Nonempty I] {n r z d w : ℕ}
    (s : Shape) (factor C e : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (volume : s.volume (Fintype.card (I → Deck z)) ≤ r*n) (depth : d≤z)
    (word : w≤factor*logWidth r n) :
    C*(s.sites+s.edges+1)*(d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3)^e ≤
      rowWork (C*(factor+7)^e) (Fintype.card (I → Deck z)) (logWidth r n) e s := by
  have h := boundary_width I (r:=r) (n:=n) (z:=z) (d:=d) (w:=w) s 0 factor hr hn volume (by simpa using depth) word
  have h' : d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3 ≤ (factor+7)*logWidth r n := by simpa using h
  have hx : s.sites+s.edges+1 ≤ s.volume (Fintype.card (I → Deck z)) := by dsimp [Shape.volume]; omega
  calc
    _ ≤ C*s.volume (Fintype.card (I → Deck z))*((factor+7)*logWidth r n)^e :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C hx) (Nat.pow_le_pow_left h' e)
    _ = _ := by unfold rowWork; rw [mul_pow]; ring

/-- Upper bounds on the costs emitted by the two boundary compiler theorems.
These numeric functions refer to the incoming and outgoing site/cable shapes,
so the size proof applies to the same gate lists used for semantic execution. -/
def startCost (q interiors A a copies depth w : ℕ) (s : Shape) : ℕ :=
  1+copies*(300*(s.sites+2*s.edges+1)*
    (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (Cover.AddressCircuit.ProductSlots q (depth+1))+1)^3 +
    1+(s.subdivide interiors).sites*A*(depth+2)^a+(s.subdivide interiors).edges*(2+3*w)*8)

/-- Cost of the finite minimizing motion circuit and its output route rows. -/
def finishCost (B b depth w : ℕ) (s : Shape) : ℕ :=
  (s.sites+s.edges+1)*B*(depth+w+Nat.clog 2 (s.sites+2*s.edges+1)+3)^b

/-- Uniform rate for the exact bounds of the two compiled boundary gate lists. -/
theorem boundary_costs (I : Type*) [Fintype I] [Nonempty I] (factor q interiors A a B b copies : ℕ) :
    ∃ C e, ∀ {n r z d w : ℕ} (s : Shape), 1 ≤ r → 1 ≤ n →
      s.volume (Fintype.card (I → Deck z)) ≤ r*n → d≤z → w≤factor*logWidth r n →
      startCost q interiors A a copies d w s ≤ rowWork C (Fintype.card (I → Deck z)) (logWidth r n) e s ∧
      finishCost B b d w s ≤ rowWork C (Fintype.card (I → Deck z)) (logWidth r n) e s := by
  obtain ⟨J,j,pre⟩ := RouteRows.subdivision_work_le q interiors A a copies
  refine ⟨J*(factor+7)^j+B*(factor+7)^b,max j b,?_⟩
  intro n r z d w s hr hn vol hd hw
  have hL : 1 ≤ logWidth r n := by
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2 ≤ 2*n*r)).trans' (by decide)
  have lift {u U C' C : ℕ} (hu : u≤U) (hC : C'≤C) : rowWork C' (Fintype.card (I → Deck z)) (logWidth r n) u s ≤
      rowWork C (Fintype.card (I → Deck z)) (logWidth r n) U s :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (Nat.pow_le_pow_right hL hu)
  refine ⟨(pre d w s).trans ?_,?_⟩
  · exact (boundary_rowWork I s factor J j hr hn vol hd hw).trans (lift (le_max_left ..) (Nat.le_add_right ..))
  · unfold finishCost
    rw [Nat.mul_comm (s.sites+s.edges+1) B]
    exact (boundary_rowWork I s factor B b hr hn vol hd hw).trans (lift (le_max_right ..) (Nat.le_add_left ..))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedSubdivision.lean
section

/-! # The actual subdivision frame at an outer epoch boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Cover.AddressCircuit Shortening Packing Catalog Adaptive
open Shortening.PublicCapacity Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape}

/-- A named leaf of the physical shortening program installed above the given outer children. -/
noncomputable abbrev Inner (S : SiteSchedule e) (start t : ℕ) (V E cap : ℕ → ℕ) (w : ℕ)
    (P : Type) [Fintype P] (bits : P → ℕ) (j : ℕ) :=
  NamedState.Admissible (S.source.NamedGood (P := Port (fan S) P t) (bits := width bits (fan S) t)
    (k := S.fanIn) (Extra := fun _ => Unit) S.last (S.high (offset S start t)) V E w cap (fun _ _ => True)) j

/-- The native leaves, their actual input routes, and every word written by the shared frame. -/
structure Inputs (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (budget V E cap : ℕ → ℕ) (w : ℕ)
    (pre : Frame (Fin (fan S) × Pins S start shape w t)
      (Fin (fan S) × S.source.StatePins S.last (S.high (offset S start t)) V E w 0))
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t) where
  siteWidth : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites
  edgeWidth : E 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).edges
  /-- The admissible round-zero states produced by subdividing the outer children. -/
  flat : Fin (fan S) → Inner S start t V E cap w P bits 0
  /-- The original packs and routes whose subdivisions give the placed round-zero states. -/
  initialSites : ∀ i, InitialSites (flat i).val.placed S.budget S.radius_pos
  originalPack : ∀ i, (initialSites i).pack = (c i).val.pack
  originalRoutes : ∀ i, HEq (initialSites i).routes (routes deep ht c i)
  originalPotential : ∀ i, (initialSites i).routes.potential S.weight = (routes deep ht c i).potential S.weight
  names : ∀ i, HEq (flat i).val.names (RouteRows.initialDirectory (c i).val.pack (routes deep ht c i)
    (c i).val.rows (c i).val.dummy S.radius_pos)
  initialWords : ∀ i, (fun j => pre.eval (childWords c) (i,j)) = (flat i).val.words

private theorem attachRow_heq {D V E V' E' a b : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {p : PlacedPack D P bits K (Cube D) a} {p' : PlacedPack D P bits K (Cube D) b}
    {dir : Directory p V E} {dir' : Directory p' V' E'}
    (hl : a=b) (hv : V=V') (he : E=E') (hp : HEq p p') (hd : HEq dir dir') (z : P) :
    (dir.sites (p.pack.layout.attach z)).val = (dir'.sites (p'.pack.layout.attach z)).val := by
  cases hl; cases hv; cases he
  cases eq_of_heq hp
  cases eq_of_heq hd
  rfl

/-- An attached port keeps the exact public site number of its original outer child. -/
theorem Inputs.originalSiteRow {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {w : ℕ} {pre} {c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits)
      (shape := shape) (w := w) budget) t} (input : Inputs deep ht budget V E cap w pre c)
    (i : Fin (fan S)) (p : Port (fan S) P t) :
    ((input.flat i).val.names.sites ((input.flat i).val.placed.pack.layout.attach p)).val =
      ((c i).val.rows.site ((c i).val.pack.layout.attach p)).val := by
  let lev := S.start_level (offset S start t)
  have original := RouteRows.actual_initial S.radius_pos (input.flat i).val.placed (input.initialSites i)
    (c i).val.pack (routes deep ht c i) lev (input.originalPack i) (input.originalRoutes i)
  exact attachRow_heq lev input.siteWidth input.edgeWidth original (input.names i) p

private def routePin {M : Type} {q V E w a b : ℕ} (h : a=b) :
    RouteRows.Pins M q (b+1) V E w → RouteRows.Pins M q (a+1) V E w := by cases h; exact id

private theorem readyAt {D a b q w : ℕ} {P : Type} {K : Type*} {bits : P → ℕ}
    {L : ℝ} {enum : Fin q ≃ Cube D} {p : Pack D P bits K} {r : SiteRoutes p (Cube D) a L}
    {s : Shape} {rows : Rows s p.layout} {dummy : Fin s.edges → p.layout.Site} {x}
    (h : a=b) (ready : RouteRows.Ready enum p r rows dummy (w := w) x) :
    RouteRows.Ready enum p (reindexRoutes h r) rows dummy (x ∘ routePin h) := by
  cases h
  exact ready

private theorem directoryAt_heq {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {p : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory p V E) :
    HEq (directoryAt hv he dir) dir := by cases hv; cases he; rfl

private theorem directoryAt_reads_initial {D V E V' E' lev l w : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {S S' : Finset (HyperbolicHost (Cube D))} {p : PlacedPack D P bits K (Cube D) lev}
    (hl : lev+1=l) (hs : S'=S) (hv : V'=V) (he : E'=E) (dir : Directory p V E)
    (y : NamedKernel.Pins S l V E w → Bool) (reads : dir.Reads S (segmentField (factorEnum D) S hl) y) :
    (directoryAt hv he dir).Reads S' (segmentField (factorEnum D) S' rfl) (y ∘ outputPin hl hs hv he) := by
  cases hl; cases hs; cases hv; cases he
  exact reads

set_option maxHeartbeats 2400000 in
/-- One pair of subdivision constants works at all outer levels. The frame transports its
inputs and outputs along the prescribed depth and rectangle equalities. At every admissible
child tuple the computed row assignment is stored verbatim on the geometric subdivision. -/
theorem subdivision_inputs (S : SiteSchedule e) :
    ∃ C exponent : ℕ, ∀ {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T),
      let d := offset S start t
      ∀ (_level : S.FitsLevels d) (_leaves : S.HasLeaves d) (shape : ℕ → Shape)
        (budget V E cap : ℕ → ℕ) (w : ℕ),
      let s := shape t
      let next := s.subdivide ⌈S.budget/S.radius⌉₊
      V 0 = next.sites → E 0 = next.edges → next.sites ≤ 2^w →
      (1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*
        (1+budget t) ≤ cap 0 →
      ∃ pre : Frame (Fin (fan S) × Pins S start shape w t)
        (Fin (fan S) × S.source.StatePins S.last (S.high d) V E w 0),
      pre.size ≤ 1 + fan S*(300*(s.sites+2*s.edges+1)*
        (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots (Fintype.card (Cube D)) (S.high d+1))+1)^3 +
        1 + next.sites*C*(S.high d+2)^exponent + next.edges*(2+3*w)*8) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ}
        (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t),
        Nonempty (Inputs deep ht budget V E cap w pre c) := by
  obtain ⟨C,exponent,batch⟩ := RouteRows.subdivision_batch (L := S.budget) (factorEnum D) S.radius_pos
  refine ⟨C,exponent,?_⟩
  intro start T t deep ht d level leaves shape budget V E cap w s next hv he fit initialCap
  obtain ⟨batchFrame,gateBound,read⟩ := batch (S.high d) (fan S) s w fit
  let ha : depth S start t = S.high d := (levels S deep ht).2.2.symm
  let hl := congrArg (·+1) level.1
  let incoming := Prod.map (id : Fin (fan S) → _) (routePin (M := allowedMoves (Cube D) S.budget)
    (q := Fintype.card (Cube D)) (V := s.sites) (E := s.edges) (w := w) ha)
  let out := outputPin (D := D) (w := w) hl S.initial_catalog hv he
  let pre := (batchFrame.subst (Frame.initial incoming)).select (Prod.map (id : Fin (fan S) → _) out)
  have size : pre.size = batchFrame.size := (Frame.select_size _ _).trans
    ((Frame.subst_size _ _).trans (Nat.zero_add _))
  refine ⟨pre,size.le.trans gateBound,?_⟩
  intro P inst bits c
  let words := childWords (S := S) (start := start) (W := Pins S start shape w) (t := t) c
  let x := words ∘ incoming
  have assigned : (Frame.initial incoming).eval words = x := funext fun j => Frame.initial_eval incoming words j
  let y (i : Fin (fan S)) := fun j => batchFrame.eval x (i,j)
  have reads := fun i => read i (c i).val.pack (routes deep ht c i) (c i).val.rows (c i).val.dummy x
    (readyAt ha (c i).property.ready)
  obtain ⟨named,init,original⟩ := S.named_leaves (factorEnum D) level leaves (fun i => (c i).val.pack)
    (routes deep ht c) (fun i => (c i).val.rows) (fun i => (c i).val.dummy) (fun _ => ()) y reads
  let namedAt (i : Fin (fan S)) : S.source.NamedAt S.last (S.high d) V E w (Port (fan S) P t)
      (width bits (fan S) t) S.fanIn (fun _ => Unit) 0 :=
    ⟨(named i).placed,directoryAt hv he (named i).names,y i ∘ out,()⟩
  obtain ⟨fields,within⟩ := inputFields deep ht c
  have good (i : Fin (fan S)) : S.source.NamedGood S.last (S.high d) V E w cap (fun _ _ => True) 0 (namedAt i) := by
    obtain ⟨hp,_,hr,_,_,placed,_,hreads⟩ := original i
    refine ⟨placed,directoryAt_reads_initial hl S.initial_catalog hv he (named i).names (y i) hreads,?_,trivial⟩
    let data := cast (congrArg (fun z : Pack D (Port (fan S) P t) (width bits (fan S) t) K => RecordData z.layout)
      hp.symm) (fields i)
    have transported := RecordData.transfer_site_cap level.1 hp hr (fields i) true (budget t) (within i)
    have installed := (init i).installedData_within data true (budget t) transported
    refine ⟨(init i).installedData data,fun tile => ?_⟩
    have hi : (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0) : Fintype (Port (fan S) P t)) =
        portFintype (P := P) (k := fan S) (b := t) := Subsingleton.elim _ _
    change 1 + @localRecords D _ (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) _
      (named i).placed.pack.layout true _ _ _ ≤ _
    rw [hi]
    exact (installed tile).trans initialCap
  refine ⟨⟨hv,he,fun i => ⟨namedAt i,good i⟩,init,fun i => (original i).1,fun i => (original i).2.2.1,
    fun i => (original i).2.1,fun i => (directoryAt_heq hv he (named i).names).trans
      (original i).2.2.2.2.2.2.1,?_⟩⟩
  intro i
  funext j
  exact (Frame.select_eval (batchFrame.subst (Frame.initial incoming))
    (Prod.map (id : Fin (fan S) → _) out) words (i,j)).trans
    ((Frame.subst_eval batchFrame (Frame.initial incoming) words (i,out j)).trans
      (congrArg (fun z => batchFrame.eval z (i,out j)) assigned))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end
