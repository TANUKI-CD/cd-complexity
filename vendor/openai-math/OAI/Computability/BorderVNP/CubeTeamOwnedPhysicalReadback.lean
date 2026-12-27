-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.BranchChartIndependent
import OAI.Computability.BorderVNP.CubeScatterPaddingSetup
import OAI.Computability.BorderVNP.CubeScatterSharedStreams
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import OAI.Computability.BorderVNP.CubeISAOwnedVertexReadout
import Mathlib.Data.List.NodupEquivFin
import OAI.Computability.BorderVNP.CubeTeamRowCoverage
import OAI.Computability.BorderVNP.DiagonalRecordedApplicationTerm
import OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan
import OAI.Computability.BorderVNP.CubeScatterPaddingBanksOutside
import OAI.Computability.BorderVNP.CubeScatterRawCopy

-- OAI/Computability/BorderVNP/CubeScatterAssignment.lean
section

/-! # Assigning each physical packet bit to exactly one common list or private owner

Shared positions are indexed by the unordered pair of coordinate symbols, including
when both symbols have the same team owner. Local positions are indexed by the
owning team, retaining the complete physical identity of each bit within that team.
Unused slots of the rectangular packet banks have no bit index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment

open Crossing Physical VPVNP.MotifBase
open scoped Classical

variable {n d blocks b h K s D : ℕ} {Team : Type*}

/-- One actual payload bit after fixing the selector tuple. Supply lanes use the
selector-dependent width, so unoccupied slots of the physical bank add no choices. -/
abbrev BitIndex (b s : ℕ) (u : Packet n d blocks → Selector n K h) :=
  SingleSlot n d blocks (h*b) ⊕ (Packet n d blocks × Ends n × Fin (h*b)) ⊕
    (Σ p : Packet n d blocks, Σ e : Edge (n+1), Fin (payload (onEdge s) (u p).2 e))

/-- A shared unordered symbol row or an executing private team. -/
abbrev Region (d : ℕ) (Team : Type*) := Sym2 (Fin d) ⊕ Team

/-- Select the abstract vertex at the appropriate end of an antipodal demand wire. -/
def endVertex (e : Ends n) : Vertex (n+1) := if e.2 then stop e.1 else start e.1

/-- Each bit has one routing destination. A crossing supply or singleton uses one common
list even if both endpoint groups belong to the same team. -/
def route {u : Packet n d blocks → Selector n K h} (i : Fin (n+1)) (owner : Fin d → Team) :
    BitIndex b s u → Region d Team
  | .inl z => if z.1.val.1 i = z.1.val.2 i then .inr (owner (z.1.val.1 i))
    else .inl (itemRow i (.inr z))
  | .inr (.inl (p,e,_)) => .inr (owner (vertexLabel p (endVertex e) i))
  | .inr (.inr ⟨p,e,_⟩) => if e.2 = i then .inl (itemRow i (.inl p : Item n d blocks (h*b)))
    else .inr (owner (vertexLabel p e.1 i))

/-- Payload supplied by each common row and private owner, with its exact finite physical indices. -/
abbrev Choices (b s : ℕ) (u : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (owner : Fin d → Team) :=
  (r : Region d Team) → {k : BitIndex b s u // route i owner k = r} → Bool

/-- The payload lookup always uses the unique owner of this physical bit. -/
def lookup {u : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {owner : Fin d → Team}
    (choices : Choices b s u i owner) (k : BitIndex b s u) : Bool :=
  choices (route i owner k) ⟨k,rfl⟩

/-- Distribute and recombine the finite bits without duplicating an assignment, also
when distinct group symbols or different packets have the same owner. -/
def bitEquiv (u : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (owner : Fin d → Team) :
    (BitIndex b s u → Bool) ≃ Choices b s u i owner where
  toFun f _ k := f k.val
  invFun := lookup
  left_inv _ := rfl
  right_inv f := by
    funext r ⟨k,hk⟩
    subst r
    rfl

/-- At a fixed selector tuple, flatten the singleton, demand and supply assignments
of a physical path into the disjoint sum of their true indices. -/
def payloadEquiv (u : Packet n d blocks → Selector n K h) :
    ((SingleSlot n d blocks (h*b) → Bool) × (Packet n d blocks → Ports (fun _ : Ends n => h*b)) ×
      (∀ p, (packetNetwork D b s (u p)).Assignment)) ≃ (BitIndex b s u → Bool) where
  toFun bits k := match k with
    | .inl z => bits.1 z
    | .inr (.inl (p,e,j)) => bits.2.1 p e j
    | .inr (.inr ⟨p,e,j⟩) => bits.2.2 p e j
  invFun f := (fun z => f (.inl z),fun p e j => f (.inr (.inl (p,e,j))),fun p e j => f (.inr (.inr ⟨p,e,j⟩)))
  left_inv _ := rfl
  right_inv f := by
    funext k
    rcases k with z | (⟨p,e,j⟩|⟨p,e,j⟩) <;> rfl

variable {P : Type*} {bits : P → ℕ} {Cell : Type} [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- The same choices as an entire physical path, with one selector per packet and one
payload bit at its routed common list or private team. The chosen coordinate depends
on the selectors, and the internal cell assignments are carried through unchanged. -/
abbrev DistributedPath (n d blocks b h K s : ℕ) (owner : Fin d → Team) :=
  (∀ c, N.InsideAssignment cell c) ×
    ((u : Packet n d blocks → Selector n K h) × Choices b s u (chosen b s u) owner)

/-- The same physical choices when the declaration and greedy group owners are
recomputed separately for each selector tuple. -/
abbrev AdaptiveDistributedPath (n d blocks b h K s : ℕ)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team) :=
  (∀ c, N.InsideAssignment cell c) ×
    ((u : Packet n d blocks → Selector n K h) × Choices b s u (chosen b s u) (owners u))

/-- Bijection used in the global sum over passing computations. There is one choice of
all routed and local payloads for each selector tuple and physical path, and conversely. -/
def adaptivePathEquiv (n d blocks b h K s : ℕ)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team) :
    Path N cell n d blocks b h K s ≃ AdaptiveDistributedPath N cell n d blocks b h K s owners where
  toFun a :=
    let u := a.2.2.2.1
    let f := (payloadEquiv (D := D) (b := b) (s := s) u) (a.2.1,a.2.2.1,a.2.2.2.2)
    (a.1,⟨u,bitEquiv u (chosen b s u) (owners u) f⟩)
  invFun a :=
    let u := a.2.1
    let z := (payloadEquiv (D := D) u).symm (lookup a.2.2)
    (a.1,z.1,z.2.1,⟨u,z.2.2⟩)
  left_inv a := rfl
  right_inv a := by
    rcases a with ⟨inside,u,bits⟩
    let W := payloadEquiv (D := D) (b := b) (s := s) u
    let R := bitEquiv (b := b) (s := s) u (chosen b s u) (owners u)
    change ((inside,⟨u,R (W (W.symm (R.symm bits)))⟩) : AdaptiveDistributedPath N cell n d blocks b h K s owners) = _
    rw [W.apply_symm_apply,R.apply_symm_apply]

/-- Specialization to a fixed grouping of symbols into physical teams. -/
def pathEquiv (n d blocks b h K s : ℕ) (owner : Fin d → Team) :
    Path N cell n d blocks b h K s ≃ DistributedPath N cell n d blocks b h K s owner :=
  adaptivePathEquiv N cell n d blocks b h K s (fun _ => owner)

end Cube.Scatter.Assignment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterAssignmentViews.lean
section

/-! # Reading routed choices in the native singleton and packet banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment

open Physical Physical.VertexIndex Tally VPVNP.BurstRAM VPVNP.MotifBase
open private vertex_iff from OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder

variable {n d blocks b h K s : ℕ} {Team : Type*} {u : Packet n d blocks → Selector n K h}
variable {i : Fin (n+1)} {owner : Fin d → Team}

/-- The owner-side demand lookup reads the unique private bit assigned to that end. -/
def demands (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Ends n) (j : Fin (h*b)) : Bool :=
  lookup bits (.inr (.inl (p,e,j)))

/-- The supply lookup reads the single common bit for a cut edge and the unique
private bit of its tail's team for each other edge. -/
def supplies (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Edge (n+1))
    (j : Fin (payload (onEdge s) (u p).2 e)) : Bool := lookup bits (.inr (.inr ⟨p,e,j⟩))

/-- The actual word on a locally selected side is a complete input to the vertex-table lookup. -/
theorem owned_vertexAt {w : ℕ} (hw : 0 < w) (base : ℕ) (m : Memory w)
    (bits : Choices b s u i owner) (p : Packet n d blocks) (high : Bool) (v : Vertex (n+1))
    (owned : vertexLabel p v i = groupSymbol p i high) :
    let sel := image (selectorPositions (u p)) base m
    let out := image (bodyPositions (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p))
      (base + selectorWidth n K h) sel
    VertexAt out base (u p) v (demands bits p) (supplies bits p) :=
  image_vertexAt hw base m (u p) i _ v ((vertex_iff ..).mp owned) _ _

/-- The singletons of a diagonal group consume private choices. Every strict row consumes
one shared bit, including when the two groups are assigned to the same executing team. -/
theorem singleton_view (bits : Choices b s u i owner) (k : SingleSlot n d blocks (h*b)) :
    let same := decide (k.1.val.1 i = k.1.val.2 i)
    let bit := lookup bits (.inl k)
    (singlePositions same [bit]).map Position.digit =
      [if same then Digit.privateBit bit else Digit.crossing] ∧
    route (b := b) (s := s) (u := u) i owner (.inl k) =
      if same then Sum.inr (owner (k.1.val.1 i)) else Sum.inl (itemRow i (.inr k)) := by
  by_cases eq : k.1.val.1 i = k.1.val.2 i <;> simp [singlePositions,route,eq,Position.digit]

/-- Two copies of the chosen-axis supply access the very same bit on their two physical sides. -/
theorem crossing_views (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Edge (n+1))
    (cut : e.2 = i) (j : Fin (payload (onEdge s) (u p).2 e)) (high : Bool) :
    let lane : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (u p) e s)⟩
    ownedPosition (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p) (.inr (e,lane)) =
        Position.crossing (supplies bits p e j) ∧
      route (b := b) (s := s) (u := u) i owner (.inr (.inr ⟨p,e,j⟩)) =
        Sum.inl (itemRow (width := h*b) i (.inl p)) := by
  simp only [ownedPosition,route,dite_eq_left j.isLt,cut,ite_true, and_self]

/-- A demand lane occurs on the group symbol of its physical end. -/
theorem demand_view (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Ends n)
    (j : Fin (h*b)) (high : Bool) (owned : vertexLabel p (endVertex e) i = groupSymbol p i high) :
    ownedPosition (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p) (.inl (e,j)) =
        Position.localBit (demands bits p e j) ∧
      route (b := b) (s := s) (u := u) i owner (.inr (.inl (p,e,j))) =
        Sum.inr (owner (groupSymbol p i high)) := by
  have eq := (vertex_iff ..).mp owned
  simp only [ownedPosition,← show endVertex e = (if e.2 then stop e.1 else start e.1) from rfl,
    eq,ite_true,route,owned,and_self]

/-- An internal supply lane occurs on the group symbol of its tail. -/
theorem internal_view (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Edge (n+1))
    (internal : e.2 ≠ i) (j : Fin (payload (onEdge s) (u p).2 e)) (high : Bool)
    (owned : vertexLabel p e.1 i = groupSymbol p i high) :
    let lane : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (u p) e s)⟩
    ownedPosition (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p) (.inr (e,lane)) =
        Position.localBit (supplies bits p e j) ∧
      route (b := b) (s := s) (u := u) i owner (.inr (.inr ⟨p,e,j⟩)) =
        Sum.inr (owner (groupSymbol p i high)) := by
  have eq := (vertex_iff ..).mp owned
  simp only [ownedPosition,route,dite_eq_left j.isLt,ite_eq_right internal,eq,ite_true,owned,and_self]

end Cube.Scatter.Assignment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamPrivateKeysView.lean
section

/-! # Directed group views owning the private bits of a selected packet row

The two views of an increasing pair have distinct first symbols. A private
demand end or a non-cut supply belongs to the view at its own vertex. A
same-symbol singleton belongs to the repeated-symbol view. These addresses
are defined before mapping symbols to teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.VertexIndex

variable {n d blocks b h K s : ℕ} {select : Packet n d blocks → Selector n K h}

/-- Directed endpoint view of a strict unordered symbol pair. -/
def symbolView (pair : Symbols d) (high : Bool) : Fin d × Fin d :=
  if high then (pair.val.2,pair.val.1) else pair.val

/-- The packet and side of a genuine private packet bit. A cut bit is carried
on the common stream and therefore has no private packet view. -/
def packetBitView (i : Fin (n+1)) : Assignment.BitIndex b s select → Option (Packet n d blocks × Bool)
  | .inl _ => none
  | .inr (.inl (p,e,_)) => some (p,cornerBits p (Assignment.endVertex e) i)
  | .inr (.inr ⟨p,e,_⟩) => if e.2 = i then none else some (p,cornerBits p e.1 i)

/-- Directed scan address of any private key, including diagonal singleton slots. -/
def privateView (i : Fin (n+1)) (k : Assignment.BitIndex b s select) : Option (Fin d × Fin d) :=
  match k with
  | .inl z => if z.1.val.1 i = z.1.val.2 i then some (z.1.val.1 i,z.1.val.2 i) else none
  | .inr _ => (packetBitView i k).map (fun ph => symbolView (ph.1.1.1 i) ph.2)

private theorem symbolView_first (pair : Symbols d) (high : Bool) :
    (symbolView pair high).1 = (if high then pair.val.2 else pair.val.1) := by cases high <;> rfl

private theorem symbolView_ne (pair : Symbols d) (high : Bool) :
    (symbolView pair high).1 ≠ (symbolView pair high).2 := by
  cases high <;> first | exact pair.property.ne | exact pair.property.ne'

/-- The numerical order of the two symbols determines both the strict pair and its side. -/
theorem symbolView_inj {a c : Symbols d} {x y : Bool} (eq : symbolView a x = symbolView c y) :
    a = c ∧ x = y := by
  have hf := congrArg Prod.fst eq
  have hs := congrArg Prod.snd eq
  have ha := a.property
  have hc := c.property
  cases x <;> cases y <;> simp only [symbolView,Bool.false_eq_true,ite_false,ite_true] at hf hs ⊢
  · exact ⟨Subtype.ext (Prod.ext hf hs),trivial⟩
  · rw [hf,hs] at ha; exact (hc.not_gt ha).elim
  · rw [hf,hs] at ha; exact (hc.not_gt ha).elim
  · exact ⟨Subtype.ext (Prod.ext hs hf),trivial⟩

/-- The first symbol of the unique directed view has exactly the team prescribed
by the physical assignment. Shared keys satisfy neither side of this equivalence. -/
theorem route_private_iff_view {T : Type*} (i : Fin (n+1)) (owner : Fin d → T)
    (k : Assignment.BitIndex b s select) (team : T) :
    Assignment.route i owner k = .inr team ↔ ∃ v, privateView i k = some v ∧ owner v.1 = team := by
  rcases k with z | (⟨p,e,j⟩|⟨p,e,j⟩)
  · by_cases hz : z.1.val.1 i = z.1.val.2 i <;> simp [Assignment.route,privateView,hz]
  · simp [Assignment.route,privateView,packetBitView,symbolView_first,vertexLabel]
  · by_cases cut : e.2 = i <;> simp [Assignment.route,privateView,packetBitView,cut,symbolView_first,vertexLabel]

/-- Exactly the diagonal singletons can occur in the view of a repeated symbol. -/
theorem privateView_diagonal (i : Fin (n+1)) (k : Assignment.BitIndex b s select) (a : Fin d) :
    privateView i k = some (a,a) ↔
      ∃ z : SingleSlot n d blocks (h*b), k = .inl z ∧ z.1.val.1 i = a ∧ z.1.val.2 i = a := by
  cases k with
  | inl z =>
    by_cases eq : z.1.val.1 i = z.1.val.2 i
    · simp [privateView,eq]
    · simp [privateView,eq]
      intro ha hb
      exact eq (ha.trans hb.symm)
  | inr other =>
    simp only [privateView,Sum.inr_ne_inl,false_and,exists_false,iff_false]
    cases he : packetBitView i (.inr other) with
    | none => simp
    | some ph =>
      simp only [Option.map_some,Option.some.injEq]
      intro e
      exact symbolView_ne (ph.1.1.1 i) ph.2 ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)

/-- A key of a strict view has that row's packet and the advertised endpoint side. -/
theorem privateView_strict (i : Fin (n+1)) (k : Assignment.BitIndex b s select) (pair : Symbols d) (high : Bool) :
    privateView i k = some (symbolView pair high) ↔
      ∃ p : Packet n d blocks, p.1.1 i = pair ∧ packetBitView i k = some (p,high) := by
  cases k with
  | inl z =>
    simp [privateView,packetBitView]
    intro equal he
    have left := congrArg Prod.fst he
    have right := congrArg Prod.snd he
    exact symbolView_ne pair high (left.symm.trans (equal.trans right))
  | inr other =>
    simp only [privateView]
    cases e : packetBitView i (.inr other) with
    | none => simp
    | some ph =>
      simp only [Option.map_some,Option.some.injEq]
      constructor
      · intro eq
        obtain ⟨hp,hh⟩ := symbolView_inj eq
        exact ⟨ph.1,hp,Prod.ext rfl hh⟩
      · rintro ⟨p,hrow,hp⟩
        rw [hp]
        exact congrArg (fun sym => symbolView sym high) hrow

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamPrivateKeysPacket.lean
section

/-! # The private keys of an owned packet in native body order

Each owned antipodal endpoint supplies its demand lanes. An active supply
lane belongs to the tail side only when its edge avoids the chosen cut.
The slot order is the order of the finite native demand and supply rectangles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.VertexIndex Tally VPVNP.MotifBase

open scoped Classical

variable {n d blocks h K : ℕ}

/-- Decode the private key of a physical body slot, skipping unused lanes,
crossing supplies and slots assigned to the opposite symbol group. -/
def packetPrivateKey (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
    (p : Packet n d blocks) (high : Bool) : BodySlot n b h s → Option (Assignment.BitIndex b s select)
  | .inl (e,j) =>
    if cornerBits p (Assignment.endVertex e) i = high then some (.inr (.inl (p,e,j))) else none
  | .inr (e,j) =>
    if hj : j.val < payload (onEdge s) (select p).2 e then
      if e.2 ≠ i ∧ cornerBits p e.1 i = high then some (.inr (.inr ⟨p,e,⟨j.val,hj⟩⟩)) else none
    else none

/-- Ordered keys for one high or low packet view in the actual physical body traversal. -/
def packetPrivateKeys (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
    (p : Packet n d blocks) (high : Bool) : List (Assignment.BitIndex b s select) :=
  (List.finRange (bodyWidth n b h s)).filterMap fun j =>
    packetPrivateKey b s select i p high ((bodyOrder n b h s).symm j)

private def keySlot {b s : ℕ} {select : Packet n d blocks → Selector n K h} :
    Assignment.BitIndex b s select → Option (BodySlot n b h s)
  | .inl _ => none
  | .inr (.inl (_,e,j)) => some (.inl (e,j))
  | .inr (.inr ⟨p,e,j⟩) => some (.inr (e,⟨j.val,j.isLt.trans_le (supplyWidth_le (select p) e s)⟩))

private theorem successful {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {p : Packet n d blocks} {high : Bool} {x : BodySlot n b h s} {k : Assignment.BitIndex b s select}
    (hk : packetPrivateKey b s select i p high x = some k) :
    packetBitView i k = some (p,high) ∧ keySlot k = some x := by
  rcases x with ⟨e,j⟩ | ⟨e,j⟩
  · simp only [packetPrivateKey] at hk
    split_ifs at hk with side
    · obtain rfl := Option.some.inj hk
      exact ⟨by simp [packetBitView,side],rfl⟩
  · simp only [packetPrivateKey] at hk
    split_ifs at hk with live side
    · obtain rfl := Option.some.inj hk
      exact ⟨by simp [packetBitView,side.1,side.2],rfl⟩

/-- The private list contains precisely the active packet bits assigned to this oriented view. -/
theorem packetPrivateKeys_mem (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) (k : Assignment.BitIndex b s select) :
    k ∈ packetPrivateKeys b s select i p high ↔ packetBitView i k = some (p,high) := by
  constructor
  · intro hk
    obtain ⟨j,_,eq⟩ := List.mem_filterMap.mp hk
    exact (successful eq).1
  · intro hv
    have emit (x : BodySlot n b h s) (hx : packetPrivateKey b s select i p high x = some k) :
        k ∈ packetPrivateKeys b s select i p high := by
      exact List.mem_filterMap.mpr ⟨bodyOrder n b h s x,List.mem_finRange _,by rw [Equiv.symm_apply_apply,hx]⟩
    rcases k with z | (⟨p',e,j⟩ | ⟨p',e,j⟩)
    · cases hv
    · obtain ⟨rfl,side⟩ := Prod.mk.inj (Option.some.inj hv)
      apply emit (.inl (e,j))
      simp only [packetPrivateKey,ite_eq_left side]
    · by_cases cut : e.2 = i
      · simp [packetBitView,cut] at hv
      · rw [packetBitView,ite_eq_right cut] at hv
        obtain ⟨rfl,side⟩ := Prod.mk.inj (Option.some.inj hv)
        let lane : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (select p') e s)⟩
        apply emit (.inr (e,lane))
        simp only [packetPrivateKey,lane,dite_eq_left j.isLt,ite_eq_left (And.intro cut side)]

/-- Every private key occurs once, since it recovers its own physical body address. -/
theorem packetPrivateKeys_nodup (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) :
    (packetPrivateKeys b s select i p high).Nodup := by
  apply (List.pairwise_lt_finRange _).filterMap
  intro j l lt k hk k' hk' eq
  subst k'
  exact lt.ne ((bodyOrder n b h s).symm.injective
    (Option.some.inj ((successful hk).2.symm.trans (successful hk').2)))

/-- Positions in the native private tape are in bijection with the bits of this packet and side. -/
noncomputable def packetPrivateKeysEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) :
    Fin (packetPrivateKeys b s select i p high).length ≃
      {k : Assignment.BitIndex b s select // packetBitView i k = some (p,high)} :=
  (List.Nodup.getEquiv _ (packetPrivateKeys_nodup ..)).trans
    (Equiv.subtypeEquivProp (funext fun k => propext (packetPrivateKeys_mem b s select i p high k)))

/-- The actual private tape length counts exactly its assigned physical bits. -/
theorem packetPrivateKeys_length (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) :
    (packetPrivateKeys b s select i p high).length =
      Fintype.card {k : Assignment.BitIndex b s select // packetBitView i k = some (p,high)} := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (packetPrivateKeysEquiv b s select i p high)

private theorem corner_eq (p : Packet n d blocks) (v : Vertex (n+1)) (i : Fin (n+1)) (high : Bool) :
    finTwoEquiv (v i) = ownerBit i p.1.2 high ↔ cornerBits p v i = high := by
  by_cases zero : i = 0
  · subst i
    cases hor : p.1.2 <;> cases hbit : finTwoEquiv (v 0) <;> cases high <;> simp [cornerBits,ownerBit,hor,hbit]
  · simp [cornerBits,ownerBit,zero]

/-- The native body consumes exactly the prescribed bits looked up in private key order. -/
theorem packetPrivateKeys_choices {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) {owner : Fin d → Team}
    (bits : Assignment.Choices b s select i owner) :
    ((bodyPositions (select p) i (ownerBit i p.1.2 high) (Assignment.demands bits p)
      (Assignment.supplies bits p)).map Position.digit).flatMap Digit.choices =
      (packetPrivateKeys b s select i p high).map (Assignment.lookup bits) := by
  rw [bodyPositions,List.ofFn_eq_map,List.map_map,List.flatMap_map,packetPrivateKeys,
    List.map_filterMap,List.filterMap_eq_flatMap_toList]
  apply List.flatMap_congr
  intro l _
  dsimp only [Function.comp_apply]
  cases hx : (bodyOrder n b h s).symm l with
  | inl z =>
    rcases z with ⟨e,j⟩
    simp only [ownedPosition,← show Assignment.endVertex e = (if e.2 then stop e.1 else start e.1) from rfl,
      corner_eq,packetPrivateKey]
    split_ifs <;> rfl
  | inr z =>
    rcases z with ⟨e,j⟩
    simp only [ownedPosition,packetPrivateKey,corner_eq]
    split_ifs <;> simp_all [Position.digit,Digit.choices,Assignment.supplies]

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamPrivateKeysRows.lean
section

/-! # Ordered private keys of each actual grouping-symbol view -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks b h K s : ℕ} (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))

/-- The local private part of a strict row follows the mixed-radix packet
counter and the native body order within each selected packet. -/
def strictPrivateKeys (b s : ℕ) (pair : Symbols d) (high : Bool) : List (Assignment.BitIndex b s select) :=
  (packetVisits blocks i pair).flatMap fun p => packetPrivateKeys b s select i p high

/-- The endpoint's packet scan contains exactly its own physical private bits. -/
theorem strictPrivateKeys_mem (b s : ℕ) (pair : Symbols d) (high : Bool) (k : Assignment.BitIndex b s select) :
    k ∈ strictPrivateKeys select i b s pair high ↔ privateView i k = some (symbolView pair high) := by
  simp only [strictPrivateKeys,List.mem_flatMap,mem_packetVisits,packetPrivateKeys_mem,privateView_strict]

/-- No two packets in a directed row share a private bit identity. -/
theorem strictPrivateKeys_nodup (b s : ℕ) (pair : Symbols d) (high : Bool) :
    (strictPrivateKeys select i b s pair high).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun p _ => packetPrivateKeys_nodup b s select i p high,(packetVisits_nodup blocks i pair).imp ?_⟩
  intro p q ne
  exact List.disjoint_left.mpr fun k hp hq => ne (congrArg Prod.fst (Option.some.inj
    (((packetPrivateKeys_mem ..).mp hp).symm.trans ((packetPrivateKeys_mem ..).mp hq))))

/-- On the diagonal the private loop emits one guess for each selected
singleton slot. In a strict row only the packet body has private positions. -/
def rowPrivateKeys (b s : ℕ) (v : Fin d × Fin d) : List (Assignment.BitIndex b s select) :=
  if lo : v.1 < v.2 then strictPrivateKeys select i b s ⟨v,lo⟩ false
  else if hi : v.2 < v.1 then strictPrivateKeys select i b s ⟨v.swap,hi⟩ true
  else (singleVisits blocks (h*b) i v.1 v.2).map Sum.inl

/-- A private physical bit appears in precisely its directed row. -/
theorem rowPrivateKeys_mem (b s : ℕ) (v : Fin d × Fin d) (k : Assignment.BitIndex b s select) :
    k ∈ rowPrivateKeys select i b s v ↔ privateView i k = some v := by
  obtain ⟨a,c⟩ := v
  rcases lt_trichotomy a c with lo | rfl | hi
  · exact (show rowPrivateKeys select i b s (a,c) = strictPrivateKeys select i b s ⟨(a,c),lo⟩ false by
      simp [rowPrivateKeys,lo]) ▸ strictPrivateKeys_mem select i b s ⟨(a,c),lo⟩ false k
  · rw [privateView_diagonal]
    simp only [rowPrivateKeys,lt_self_iff_false,dite_false,List.mem_map,mem_singleVisits]
    constructor
    · rintro ⟨z,⟨hs,ht⟩,rfl⟩
      exact ⟨z,rfl,hs,ht⟩
    · rintro ⟨z,rfl,hs,ht⟩
      exact ⟨z,⟨hs,ht⟩,rfl⟩
  · have eq : rowPrivateKeys select i b s (a,c) = strictPrivateKeys select i b s ⟨(c,a),hi⟩ true := by
      simp [rowPrivateKeys,hi,hi.not_gt]
    rw [eq]
    exact strictPrivateKeys_mem select i b s ⟨(c,a),hi⟩ true k

/-- Native trials visit each private position of a directed row at most once. -/
theorem rowPrivateKeys_nodup (b s : ℕ) (v : Fin d × Fin d) : (rowPrivateKeys select i b s v).Nodup := by
  unfold rowPrivateKeys
  split
  · exact strictPrivateKeys_nodup ..
  · split
    · exact strictPrivateKeys_nodup ..
    · exact (singleVisits_nodup ..).map Sum.inl_injective

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterGlobalCrossKeys.lean
section

/-! # Reassembling every strict row into one global shared-cut assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned VPVNP.MotifBase

variable {n d blocks h K : ℕ}

/-- The active bits crossing one grouping cut: selected-axis supply lanes
and singleton slots with different endpoint symbols on this axis. -/
abbrev GlobalCrossBit (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :=
  (Σ p : Packet n d blocks, CrossLane (select p) i s) ⊕
    {z : SingleSlot n d blocks (h*b) // z.1.val.1 i ≠ z.1.val.2 i}

private def sortedSymbols (a b : Fin d) (ne : a ≠ b) : Symbols d :=
  if lt : a < b then ⟨(a,b),lt⟩ else ⟨(b,a),lt_of_le_of_ne (le_of_not_gt lt) ne.symm⟩

private theorem sortedSymbols_row (a b : Fin d) (ne : a ≠ b) :
    Sym2.mk a b = Sym2.mk (sortedSymbols a b ne).val.1 (sortedSymbols a b ne).val.2 := by
  unfold sortedSymbols
  split <;> first | rfl | exact Sym2.eq_swap

private theorem symbols_inj {x y : Symbols d} (h : Sym2.mk x.val.1 x.val.2 = Sym2.mk y.val.1 y.val.2) : x = y := by
  rcases Sym2.eq_iff.mp h with h | ⟨h₁,h₂⟩
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have lt := x.property
    rw [h₁,h₂] at lt
    exact (y.property.not_gt lt).elim

private theorem singleton_ne {b : ℕ} {i : Fin (n+1)} {sym : Symbols d} {z : SingleSlot n d blocks (h*b)}
    (row : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk sym.val.1 sym.val.2) : z.1.val.1 i ≠ z.1.val.2 i := by
  intro eq
  have hr : (itemRow i (.inr z : Item n d blocks (h*b))).IsDiag := Sym2.mk_isDiag_iff.mpr eq
  exact sym.property.ne (Sym2.mk_isDiag_iff.mp (row ▸ hr))

/-- Forget the row tag while retaining the complete physical bit identity. -/
def globalOfRow {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d} :
    RowCrossBit b s select i sym → GlobalCrossBit b s select i
  | .inl ⟨p,k⟩ => .inl ⟨p.val,k⟩
  | .inr z => .inr ⟨z.val,singleton_ne z.property⟩

private theorem same_single_row {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {x y : Symbols d} (eq : x = y) (z : SingleSlot n d blocks (h*b))
    (hx : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk x.val.1 x.val.2)
    (hy : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk y.val.1 y.val.2) :
    (⟨x,.inr ⟨z,hx⟩⟩ : Σ t, RowCrossBit b s select i t) = ⟨y,.inr ⟨z,hy⟩⟩ := by
  subst y; rfl

/-- A shared singleton chooses the increasing representative of its two symbols;
a cut supply uses the increasing symbol pair of its physical packet. -/
def globalCrossBitEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :
    (Σ sym : Symbols d, RowCrossBit b s select i sym) ≃ GlobalCrossBit b s select i where
  toFun x := globalOfRow x.2
  invFun
    | .inl ⟨p,k⟩ => ⟨p.1.1 i,.inl ⟨⟨p,rfl⟩,k⟩⟩
    | .inr ⟨z,ne⟩ => ⟨sortedSymbols _ _ ne,.inr ⟨z,sortedSymbols_row _ _ ne⟩⟩
  left_inv := by
    rintro ⟨sym,⟨⟨p,hp⟩,k⟩ | ⟨z,hz⟩⟩
    · subst sym; rfl
    · let ne := singleton_ne hz
      have he : sortedSymbols _ _ ne = sym := symbols_inj ((sortedSymbols_row _ _ ne).symm.trans hz)
      exact same_single_row he z _ _
  right_inv := by rintro (⟨p,k⟩|⟨z,hz⟩) <;> rfl

/-- Product of the actual raw suffix types over all strict symbol rows. -/
abbrev StrictCrossWords (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :=
  (sym : Symbols d) → {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i}

/-- A single assignment on the physical shared cut is equivalent to arbitrary
raw suffix words of the declared lengths on all strict rows simultaneously. -/
noncomputable def globalCrossEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :
    (GlobalCrossBit b s select i → Bool) ≃ StrictCrossWords b s select i :=
  ((globalCrossBitEquiv b s select i).symm.arrowCongr (Equiv.refl Bool)).trans <|
    (Equiv.piCurry (fun (_ : Symbols d) _ => Bool)).trans (Equiv.piCongrRight (rowCrossEquiv b s select i))

/-- Each component of the global equivalence emits the native row keys in order. -/
theorem globalCrossEquiv_apply (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
    (f : GlobalCrossBit b s select i → Bool) (sym : Symbols d) :
    ((globalCrossEquiv b s select i) f sym).val = (rowCrossKeys b s select i sym).map (fun k => f (globalOfRow k)) := rfl

/-- Native payload identity of an active cut bit. -/
def globalBitIndex {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} :
    GlobalCrossBit b s select i → Assignment.BitIndex b s select
  | .inl ⟨p,k⟩ => .inr (.inr ⟨p,(k.1,i),k.2⟩)
  | .inr z => .inl z.val

private theorem globalBitIndex_injective {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} :
    Function.Injective (globalBitIndex (b := b) (s := s) (select := select) (i := i)) := by
  rintro (⟨p,v,j⟩|⟨z,ne⟩) (⟨p',v',j'⟩|⟨z',ne'⟩) he <;> cases he <;> rfl

/-- The region chosen by the paper's physical routing for every shared row key. -/
theorem route_rowBit {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {sym : Symbols d} (owner : Fin d → Team) (x : RowCrossBit b s select i sym) :
    Assignment.route i owner (globalBitIndex (globalOfRow x)) = .inl (Sym2.mk sym.val.1 sym.val.2) := by
  rcases x with ⟨p,k⟩ | z
  · simp only [globalOfRow,globalBitIndex,Assignment.route,ite_true]
    exact congrArg Sum.inl ((packet_itemRow_eq_iff (width := h*b) i sym p.val).mpr p.property)
  · simp only [globalOfRow,globalBitIndex,Assignment.route,ite_eq_right (singleton_ne z.property)]
    exact congrArg Sum.inl z.property

private theorem global_of_shared {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {owner : Fin d → Team} {r : Sym2 (Fin d)} (k : Assignment.BitIndex b s select) (hr : Assignment.route i owner k = .inl r) :
    ∃ x : GlobalCrossBit b s select i, globalBitIndex x = k := by
  rcases k with z | (a | ⟨p,⟨v,j⟩,a⟩)
  · by_cases eq : z.1.val.1 i = z.1.val.2 i
    · simp [Assignment.route,eq] at hr
    · exact ⟨.inr ⟨z,eq⟩,rfl⟩
  · simp [Assignment.route] at hr
  · by_cases eq : j = i
    · subst j; exact ⟨.inl ⟨p,v,a⟩,rfl⟩
    · simp [Assignment.route,eq] at hr

/-- The key type of a strict raw row is exactly the corresponding shared fiber
of `Assignment.Choices`, including when both groups belong to one team. -/
noncomputable def rowChoiceEquiv {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) (sym : Symbols d) :
    RowCrossBit b s select i sym ≃ {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl (Sym2.mk sym.val.1 sym.val.2)} := by
  refine Equiv.ofBijective (fun x => ⟨globalBitIndex (globalOfRow x),route_rowBit owner x⟩) ⟨?_,?_⟩
  · intro x y he
    have eq := globalBitIndex_injective (congrArg Subtype.val he)
    have eq' : (⟨sym,x⟩ : Σ t, RowCrossBit b s select i t) = ⟨sym,y⟩ := (globalCrossBitEquiv b s select i).injective eq
    cases eq'; rfl
  · rintro ⟨k,hk⟩
    obtain ⟨x,rfl⟩ := global_of_shared k hk
    obtain ⟨⟨row,key⟩,rfl⟩ := (globalCrossBitEquiv b s select i).surjective x
    have same : row = sym := symbols_inj (Sum.inl.inj ((route_rowBit owner key).symm.trans hk))
    subst row
    exact ⟨key,rfl⟩

/-- The unordered routing row of a shared bit, with its unique increasing representative. -/
def globalRow {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    (x : GlobalCrossBit b s select i) : Symbols d := ((globalCrossBitEquiv b s select i).symm x).1

/-- Every shared bit actually routes to its reconstructed row. -/
theorem route_global {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    (owner : Fin d → Team) (x : GlobalCrossBit b s select i) :
    Assignment.route i owner (globalBitIndex x) = .inl (Sym2.mk (globalRow x).val.1 (globalRow x).val.2) := by
  obtain ⟨⟨sym,k⟩,rfl⟩ := (globalCrossBitEquiv b s select i).surjective x
  simp only [globalRow,Equiv.symm_apply_apply]
  exact route_rowBit owner k

/-- The raw common-bit domain accounts for the entire shared half of the
existing physical assignment. Diagonal unordered rows have empty shared fibers. -/
noncomputable def globalSharedIndex {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) : GlobalCrossBit b s select i ≃
      (Σ r : Sym2 (Fin d), {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl r}) := by
  let g (x : GlobalCrossBit b s select i) : Σ r : Sym2 (Fin d), {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl r} :=
    ⟨Sym2.mk (globalRow x).val.1 (globalRow x).val.2,globalBitIndex x,route_global owner x⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y hxy
    exact globalBitIndex_injective (congrArg (fun q => q.2.val) hxy)
  · rintro ⟨r,k,hr⟩
    obtain ⟨x,rfl⟩ := global_of_shared k hr
    have same : r = Sym2.mk (globalRow x).val.1 (globalRow x).val.2 := Sum.inl.inj (hr.symm.trans (route_global owner x))
    subst r
    exact ⟨x,rfl⟩

/-- The private half of the physical choices, retaining the actual owning team. -/
abbrev PrivateBitChoices {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) :=
  (t : Team) → {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inr t} → Bool

/-- Physical distributed choices are exactly the raw suffixes for every strict
row and the original private team bits. This includes same-owner strict rows. -/
noncomputable def choiceWordsEquiv {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) : Assignment.Choices b s select i owner ≃
      StrictCrossWords b s select i × PrivateBitChoices b s select i owner := by
  let Shared := (r : Sym2 (Fin d)) → {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl r} → Bool
  let split : Assignment.Choices b s select i owner ≃ Shared × PrivateBitChoices b s select i owner :=
    ⟨fun f => (fun r => f (.inl r),fun t => f (.inr t)),fun fg r => match r with
      | .inl r => fg.1 r | .inr t => fg.2 t,
      fun f => by funext r; cases r <;> rfl,fun _ => rfl⟩
  let shared : Shared ≃ (GlobalCrossBit b s select i → Bool) :=
    (Equiv.piCurry (fun (_ : Sym2 (Fin d)) _ => Bool)).symm.trans ((globalSharedIndex b s select i owner).symm.arrowCongr (Equiv.refl Bool))
  exact split.trans ((shared.trans (globalCrossEquiv b s select i)).prodCongr (Equiv.refl _))

private theorem lookup_at_region {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h}
    {i : Fin (n+1)} {owner : Fin d → Team} (f : Assignment.Choices b s select i owner) (k : Assignment.BitIndex b s select)
    {r : Assignment.Region d Team} (eq : Assignment.route i owner k = r) : f r ⟨k,eq⟩ = Assignment.lookup f k := by
  subst r; rfl

/-- The common suffix emitted by `choiceWordsEquiv` is exactly the physical
crossing stream formed by lookup in the existing distributed assignment. -/
theorem choiceWordsEquiv_shared {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) (f : Assignment.Choices b s select i owner) (sym : Symbols d) :
    (((choiceWordsEquiv b s select i owner) f).1 sym).val = commonCrossings b i sym select
      (fun p e j => Assignment.lookup f (.inr (.inr ⟨p,e,j⟩))) (fun z => Assignment.lookup f (.inl z)) := by
  rw [commonCrossings_eq_keys]
  apply List.map_congr_left
  intro x _
  let k := globalOfRow x
  change f (.inl (Sym2.mk (globalRow k).val.1 (globalRow k).val.2)) ⟨globalBitIndex k,route_global owner k⟩ = _
  rw [lookup_at_region f (globalBitIndex k) (route_global owner k)]
  cases x <;> rfl

/-- The team component of the equivalence is the original private routing fiber. -/
theorem choiceWordsEquiv_private {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) (f : Assignment.Choices b s select i owner) (t : Team) :
    ((choiceWordsEquiv b s select i owner) f).2 t = f (.inr t) := rfl

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamPrivateKeys.lean
section

/-! # Bijection from physical private bits to the actual ordered team words

The team visits each directed symbol pair in ascending square-array order
and enters the local row program exactly when it owns the first symbol.
Two groups on the same team contribute their separate endpoint views.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks h K : ℕ} {Team : Type*} [DecidableEq Team]
variable (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
variable (owner : Fin d → Team) (team : Team)

/-- Actual finite row block read by the selected team at the given square ordinal. -/
def teamBlock (q : Fin (d*d)) : List (Assignment.BitIndex b s select) :=
  let v := finProdFinEquiv.symm q
  if owner v.1 = team then rowPrivateKeys select i b s v else []

/-- Chronological private-key list of one team's outer symbol scan. -/
def teamPrivateKeys : List (Assignment.BitIndex b s select) :=
  (List.finRange (d*d)).flatMap (teamBlock b s select i owner team)

private theorem teamBlock_mem (q : Fin (d*d)) (k : Assignment.BitIndex b s select) :
    k ∈ teamBlock b s select i owner team q ↔
      privateView i k = some (finProdFinEquiv.symm q) ∧ owner (finProdFinEquiv.symm q).1 = team := by
  simp [teamBlock,rowPrivateKeys_mem,and_comm]

/-- The team's list is exhaustive exactly on its physical private routing fiber. -/
theorem teamPrivateKeys_mem (k : Assignment.BitIndex b s select) :
    k ∈ teamPrivateKeys b s select i owner team ↔ Assignment.route i owner k = .inr team := by
  simp only [teamPrivateKeys,List.mem_flatMap,List.mem_finRange,true_and,teamBlock_mem,route_private_iff_view]
  constructor
  · rintro ⟨q,hq⟩; exact ⟨_,hq⟩
  · rintro ⟨v,hv⟩; exact ⟨finProdFinEquiv v,by simpa only [Equiv.symm_apply_apply] using hv⟩

/-- Distinct directed endpoint views have disjoint private keys, including
when the same physical team enters both endpoint programs. -/
theorem teamPrivateKeys_nodup : (teamPrivateKeys b s select i owner team).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun q _ => ?_,(List.nodup_finRange (d*d)).imp ?_⟩
  · dsimp only [teamBlock]
    split <;> first | exact rowPrivateKeys_nodup .. | exact List.nodup_nil
  · intro q r ne
    exact List.disjoint_left.mpr fun k hq hr => ne (finProdFinEquiv.symm.injective (Option.some.inj
      (((teamBlock_mem ..).mp hq).1.symm.trans ((teamBlock_mem ..).mp hr).1)))

/-- Fixed-length arbitrary private tapes at every physical team. Lengths are
those of the actual local loops after the packet selectors are fixed. -/
abbrev TeamPrivateWords :=
  (t : Team) → {xs : List Bool // xs.length = (teamPrivateKeys b s select i owner t).length}

private def fiberKeys := (teamPrivateKeys b s select i owner team).attachWith
  (fun k => Assignment.route i owner k = .inr team) (fun _ hk => (teamPrivateKeys_mem ..).mp hk)

/-- A fixed private team word has exactly one labeling of its entire routed
fiber. The inverse reads the chronological index of each physical bit. -/
noncomputable def teamPrivateEquiv :
    ({k : Assignment.BitIndex b s select // Assignment.route i owner k = .inr team} → Bool) ≃
      {xs : List Bool // xs.length = (teamPrivateKeys b s select i owner team).length} := by
  classical
  let ks := fiberKeys b s select i owner team
  have cover (x : {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inr team}) : x ∈ ks :=
    (List.mem_attachWith _ x).mpr ((teamPrivateKeys_mem ..).mpr x.property)
  have nd : ks.Nodup := List.Nodup.of_map Subtype.val
    (by simpa only [ks,fiberKeys,List.attachWith_map_subtype_val] using teamPrivateKeys_nodup b s select i owner team)
  let ord := List.Nodup.getEquivOfForallMemList ks nd cover
  have len : ks.length = (teamPrivateKeys b s select i owner team).length := List.length_attachWith ..
  refine ⟨fun f => ⟨ks.map f,by simp only [List.length_map,len]⟩,
    fun xs k => xs.val[(ord.symm k).val]'(by rw [xs.property,← len]; exact (ord.symm k).isLt),?_,?_⟩
  · intro f
    funext k
    simp only [List.getElem_map]
    exact congrArg f (ord.apply_symm_apply k)
  · intro xs
    apply Subtype.ext
    apply List.ext_getElem (by simpa only [List.length_map] using len.trans xs.property.symm)
    intro j hj _
    have hj' : j < ks.length := by simpa using hj
    have eq : ord.symm (ks[j]) = ⟨j,hj'⟩ := ord.symm_apply_apply ⟨j,hj'⟩
    simp [eq]

/-- One independent native team tape per private physical routing fiber. -/
noncomputable def privateWordsEquiv :
    PrivateBitChoices b s select i owner ≃ TeamPrivateWords b s select i owner :=
  Equiv.piCongrRight (fun t => teamPrivateEquiv b s select i owner t)

/-- Shared suffixes and actual private team words together represent every
physical choice, with a unique inverse even when strict rows are co-owned. -/
noncomputable def nativeWordsEquiv :
    Assignment.Choices b s select i owner ≃ StrictCrossWords b s select i × TeamPrivateWords b s select i owner :=
  (choiceWordsEquiv b s select i owner).trans ((Equiv.refl _).prodCongr (privateWordsEquiv b s select i owner))

/-- Reading the encoded team's private word amounts to looking up its ordered
list in the original distributed assignment. -/
theorem nativeWordsEquiv_private (f : Assignment.Choices b s select i owner) :
    (((nativeWordsEquiv b s select i owner) f).2 team).val =
      (teamPrivateKeys b s select i owner team).map (Assignment.lookup f) := by
  change (fiberKeys b s select i owner team).map (f (.inr team)) = _
  rw [← List.attachWith_map_subtype_val (fun k hk => (teamPrivateKeys_mem b s select i owner team k).mp hk),
    List.map_map]
  apply List.map_congr_left
  rintro ⟨k,hk⟩ _
  change f (.inr team) ⟨k,hk⟩ = Assignment.lookup f k
  have read (r : Assignment.Region d Team) (h : Assignment.route i owner k = r) :
      f r ⟨k,h⟩ = Assignment.lookup f k := by subst r; rfl
  exact read _ hk

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamPrivateKeysNative.lean
section

/-! # Equality with the private tape of the actual symbol-row dispatcher

Each strict side consumes the packet row's private choices. Both singleton
orientations of a strict pair use the shared stream. The diagonal program
consumes the selected singleton digits. The outer dispatcher concatenates
these words exactly in the public square-counter order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Physical Physical.Owned Scatter RoutingISA.Owned

variable {n d blocks b h K s : ℕ} {Team : Type*} {select : Packet n d blocks → Selector n K h}
variable {i : Fin (n+1)} {owner : Fin d → Team}

/-- The ordinary row-data constructors receive the payload lookup of the actual
distributed assignment. The two physical bank addresses are supplied at entry. -/
def Scatter.Assignment.bankData (f : Assignment.Choices b s select i owner) (packetBase singleBase : ℕ) :
    Padding.Banks.Data n d blocks b h K s :=
  ⟨i,packetBase,singleBase,select,Assignment.demands f,Assignment.supplies f,
    SingleRowData.extendSlots (fun z => Assignment.lookup f (.inl z))⟩

/-- Private bits of the native role executed on this directed view, at its real
selector and crossing addresses. -/
def Padding.Banks.Data.privateRowBits (A : Padding.Banks.Data n d blocks b h K s)
    (v : Fin d × Fin d) (sel cross : ℕ) : List Bool :=
  if lo : v.1 < v.2 then rowChoices packetTrialValid (A.packet ⟨v,lo⟩ false sel cross).choices
  else if hi : v.2 < v.1 then rowChoices packetTrialValid (A.packet ⟨v.swap,hi⟩ true sel cross).choices
  else
    let D := A.single v.1 v.2 sel cross
    rowChoices D.selected D.localBits

/-- The strict packet stage consumes exactly its ordered key values. -/
theorem Scatter.Assignment.strictRow_bits (f : Assignment.Choices b s select i owner)
    (packetBase singleBase : ℕ) (pair : Symbols d) (high : Bool) (sel cross : ℕ) :
    rowChoices packetTrialValid ((Assignment.bankData f packetBase singleBase).packet pair high sel cross).choices =
      (strictPrivateKeys select i b s pair high).map (Assignment.lookup f) := by
  rw [PacketRowData.rowChoices_eq_visits,strictPrivateKeys,List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  exact packetPrivateKeys_choices b s select i p high f

/-- Raw private bits on any directed view are obtained by reading its genuine
physical keys. All invalid packet and singleton trials contribute zero bits. -/
theorem Scatter.Assignment.privateRowBits_eq (f : Assignment.Choices b s select i owner)
    (packetBase singleBase : ℕ) (v : Fin d × Fin d) (sel cross : ℕ) :
    (Assignment.bankData f packetBase singleBase).privateRowBits v sel cross =
      (rowPrivateKeys select i b s v).map (Assignment.lookup f) := by
  unfold Padding.Banks.Data.privateRowBits rowPrivateKeys
  by_cases lo : v.1 < v.2
  · rw [dite_eq_left lo,dite_eq_left lo]
    exact Assignment.strictRow_bits f _ _ _ _ _ _
  rw [dite_eq_right lo,dite_eq_right lo]
  by_cases hi : v.2 < v.1
  · rw [dite_eq_left hi,dite_eq_left hi]
    exact Assignment.strictRow_bits f _ _ _ _ _ _
  rw [dite_eq_right hi,dite_eq_right hi,SingleRowData.rowChoices_eq_visits]
  have same : v.1 = v.2 := (le_of_not_gt hi).antisymm (le_of_not_gt lo)
  simp only [Padding.Banks.Data.single,Scatter.Assignment.bankData,same,ite_true,List.map_map]
  apply List.map_congr_left
  intro z _
  exact SingleRowData.extendSlots_apply (fun key => Assignment.lookup f (.inl key)) z

/-- The bit callback indexed by the native outer counter. Out-of-range values
are immaterial to the finite scan. -/
def Padding.Banks.Data.privateTapeAt (A : Padding.Banks.Data n d blocks b h K s)
    (l : TeamRowPrepare.Layout) (q : ℕ) : List Bool :=
  if hq : q < d*d then A.privateRowBits (TeamRows.pairAt d ⟨q,hq⟩) (l.view q) (l.crossing q) else []

private theorem range_val (m : ℕ) : List.range m = (List.finRange m).map Fin.val := by
  apply List.ext_getElem <;> simp

/-- The bijection's raw word for each actual team equals the precise trace-bit
sequence used by the ordinary dispatcher and its native packet/singleton roles. -/
theorem Scatter.nativeWordsEquiv_teamRows [DecidableEq Team] (code : Team ↪ ℕ)
    (f : Assignment.Choices b s select i owner) (team : Team) (l : TeamRowPrepare.Layout)
    (dimension : l.d = d) (id : l.teamID = code team) (packetBase singleBase : ℕ) :
    (((nativeWordsEquiv b s select i owner) f).2 team).val =
      TeamRows.choices l (TeamRows.wordOwner (code ∘ owner))
        ((Assignment.bankData f packetBase singleBase).privateTapeAt l) := by
  rw [nativeWordsEquiv_private,teamPrivateKeys,List.map_flatMap,TeamRows.choices,dimension,range_val,List.flatMap_map]
  apply List.flatMap_congr
  intro q _
  let v := finProdFinEquiv.symm q
  have hw : TeamRows.wordOwner (code ∘ owner) (q.val/d) = code (owner v.1) := by
    have h : q.val/d < d := v.1.isLt
    rw [TeamRows.wordOwner,dite_eq_left h]
    rfl
  have ht : (Assignment.bankData f packetBase singleBase).privateTapeAt l q.val =
      (rowPrivateKeys select i b s v).map (Assignment.lookup f) := by
    rw [Padding.Banks.Data.privateTapeAt,dite_eq_left q.isLt]
    exact Assignment.privateRowBits_eq f ..
  change (teamBlock b s select i owner team q).map (Assignment.lookup f) =
    if TeamRows.wordOwner (code ∘ owner) (q.val/d) = l.teamID then _ else []
  simp only [hw,id,code.injective.eq_iff]
  by_cases ho : owner v.1 = team
  · rw [ite_eq_left ho,ht]
    exact congrArg (List.map (Assignment.lookup f)) (ite_eq_left ho)
  · rw [ite_eq_right ho]
    change (if owner v.1 = team then _ else []).map _ = []
    rw [ite_eq_right ho,List.map_nil]

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamPrivateKeysPath.lean
section

/-! # Recovering the distributed cube assignment from all native team tapes

For fixed selectors, an arbitrary strict crossing suffix and arbitrary private
team tapes of their exact lengths have one joint physical realization. Repeating
this fiber equivalence over selectors yields a bijection on entire cube paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Crossing Physical
open scoped Classical

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {owner : Fin d → Team}

/-- The common half of the complete native encoding uses exactly the actual
shared crossing streams of every strict unordered row. -/
theorem nativeWordsEquiv_shared (f : Assignment.Choices b s select i owner) (pair : Symbols d) :
    (((nativeWordsEquiv b s select i owner) f).1 pair).val =
      commonCrossings b i pair select (Assignment.supplies f) (fun z => Assignment.lookup f (.inl z)) :=
  choiceWordsEquiv_shared b s select i owner f pair

/-- Every choice of shared row words and chronological native team tapes of
the proper lengths has exactly one physical assignment on the routing fibers. -/
theorem existsUnique_dispatch_assignment (code : Team ↪ ℕ) (layouts : Team → TeamRowPrepare.Layout)
    (dimensions : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (packetBase singleBase : Team → ℕ) (common : StrictCrossWords b s select i)
    (localWords : TeamPrivateWords b s select i owner) :
    ∃! f : Assignment.Choices b s select i owner,
      (∀ pair, commonCrossings b i pair select (Assignment.supplies f) (fun z => Assignment.lookup f (.inl z)) =
        (common pair).val) ∧ ∀ t, TeamRows.choices (layouts t) (TeamRows.wordOwner (code ∘ owner))
          ((Assignment.bankData f (packetBase t) (singleBase t)).privateTapeAt (layouts t)) = (localWords t).val := by
  let e := nativeWordsEquiv b s select i owner
  have equiv (f : Assignment.Choices b s select i owner) :
      ((∀ pair, commonCrossings b i pair select (Assignment.supplies f) (fun z => Assignment.lookup f (.inl z)) =
        (common pair).val) ∧ ∀ t, TeamRows.choices (layouts t) (TeamRows.wordOwner (code ∘ owner))
        ((Assignment.bankData f (packetBase t) (singleBase t)).privateTapeAt (layouts t)) = (localWords t).val) ↔
      e f = (common,localWords) := by
    constructor
    · rintro ⟨shared,localEq⟩
      apply Prod.ext
      · funext pair
        exact Subtype.ext ((nativeWordsEquiv_shared f pair).trans (shared pair))
      · funext t
        exact Subtype.ext ((nativeWordsEquiv_teamRows code f t (layouts t) (dimensions t) (ids t)
          (packetBase t) (singleBase t)).trans (localEq t))
    · intro eq
      constructor
      · intro pair
        exact (nativeWordsEquiv_shared f pair).symm.trans (congrArg (fun x => (x.1 pair).val) eq)
      · intro t
        exact (nativeWordsEquiv_teamRows code f t (layouts t) (dimensions t) (ids t)
          (packetBase t) (singleBase t)).symm.trans (congrArg (fun x => (x.2 t).val) eq)
  exact ⟨e.symm (common,localWords),(equiv _).mpr (e.apply_symm_apply _),
    fun f hf => e.injective (((equiv f).mp hf).trans (e.apply_symm_apply _).symm)⟩

/-- Reindex the entire path: carry private host bits and selectors, then use the
actual common-row suffixes and arbitrary chronological words of the greedy
team owners for that selector tuple. -/
noncomputable def pathWordsEquiv {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    (N : Network D P bits) (cell : N.Site → Cell) (n d blocks b h K s : ℕ)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team) :
    Path N cell n d blocks b h K s ≃
      (∀ c, N.InsideAssignment cell c) ×
        ((u : Packet n d blocks → Selector n K h) ×
          StrictCrossWords b s u (chosen b s u) × TeamPrivateWords b s u (chosen b s u) (owners u)) :=
  (Assignment.adaptivePathEquiv N cell n d blocks b h K s owners).trans
    ((Equiv.refl _).prodCongr (Equiv.sigmaCongrRight fun u => nativeWordsEquiv b s u (chosen b s u) (owners u)))

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedDiagonalDispatch.lean
section

/-! # The prepared equal-symbol callback in the real outer team scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Crossing Physical Physical.Owned Scatter Padding.Banks Tally TeamRowSources
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n d blocks b h K s power vertexBase stop actual claimed : ℕ}
variable {A : Data n d blocks b h K s} {l : TeamRowPrepare.Layout}
variable {pub : Arg → Word w} {original m : Memory w} {rows : Sym2 (Fin d) → Fin (n+1) → ℕ}

/-- The returned native row prepare is sufficient to execute the entire diagonal
callback. Its private word is exactly the ordinary outer dispatcher's row tape,
and its cursor and loop bounds refer to that very iteration. -/
theorem diagonalRole_dispatch_framed (mac : TeamOpcode.Macros w 8) (seed : Seed A l power pub original)
    (alloc : Allocation A l power vertexBase stop w) (g : Fin d) (r : Bank w) (room : vertexBase ≤ stop)
    (same : ∀ j ∈ source l power n, m j = original j)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m))
    (input : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows original)
    (auth : passesLengths b s A.select (A.axis,rows))
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (capFit : declarationCap n d blocks b h s < 2^w)
    (afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase)
    (sourceSafe : ∀ x ∈ source l power n, LocalRow.Protected n h actual (LocalRow.head (rowLayout A l power) n b h K s) x) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    let scatter := A.rowMem g g (l.view q) (l.crossing q) m
    TraceRun pub mac (diagonalRole n b h K s) r m (A.privateTapeAt l q)
      (singleStageCost D + LocalRow.diagonalTicks n b h K s blocks A.axis g) (fun t mt =>
        (readings t 7 = readings r 7 ∧ readings t 22 = q ∧ readings t 23 = l.d*l.d ∧
        (∀ j : Fin (n+1), readings mt (actual+j.val) = rows (Sym2.mk g g) j) ∧
        (∀ x, A.BankWord x → mt x = scatter x) ∧ ∀ x ∈ source l power n, mt x = m x) ∧
        LocalRow.Return h actual (LocalRow.head (rowLayout A l power) n b h K s) (readings r) (readings scatter)
          (subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g)) (.ofWords t mt)) := by
  intro q D scatter
  have ready := diagonal_ready seed alloc g r room same prep
  have protect : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n) := by
    change OwnedStages.Protected _ _ (readings pub 0) _
    rw [seed.frame]
    exact frame_protected
  have run := diagonalRole_run A pub mac (source l power n) r m g (l.view q) (l.crossing q) power l.header
    actual claimed rows ready.entry ready.selector ready.crossing ready.loaded protect ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room (fun t _ j hj => alloc.singleDest room (D.pair t).1 (D.pair t).2 hj)
    (input.transfer same) auth space labelsFit capFit afterScratch sourceSafe
  have klt : q < d*d := (finProdFinEquiv (g,g)).isLt
  have pair : pairAt d ⟨q,klt⟩ = (g,g) := finProdFinEquiv.symm_apply_apply (g,g)
  have tape : A.privateTapeAt l q = rowChoices D.selected D.localBits := by
    rw [Data.privateTapeAt,dite_eq_left klt,pair,Data.privateRowBits,dite_eq_right (lt_irrefl g),
      dite_eq_right (lt_irrefl g)]
  rw [tape]
  apply run.mono le_rfl
  rintro t mt ⟨checked,verified,banks,src⟩
  exact ⟨⟨checked.vertex,checked.cursor.trans prep.cursor,checked.bound.trans prep.bound,verified,banks,src⟩,checked⟩

/-- The private tape, loop cursors, checked row, bank update and retained immutable inputs of the actual diagonal callback. -/
theorem diagonalRole_dispatch (mac : TeamOpcode.Macros w 8) (seed : Seed A l power pub original)
    (alloc : Allocation A l power vertexBase stop w) (g : Fin d) (r : Bank w) (room : vertexBase ≤ stop)
    (same : ∀ j ∈ source l power n, m j = original j)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m))
    (input : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows original)
    (auth : passesLengths b s A.select (A.axis,rows))
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (capFit : declarationCap n d blocks b h s < 2^w)
    (afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase)
    (sourceSafe : ∀ x ∈ source l power n, LocalRow.Protected n h actual (LocalRow.head (rowLayout A l power) n b h K s) x) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    let scatter := A.rowMem g g (l.view q) (l.crossing q) m
    TraceRun pub mac (diagonalRole n b h K s) r m (A.privateTapeAt l q)
      (singleStageCost D + LocalRow.diagonalTicks n b h K s blocks A.axis g) (fun t mt =>
        readings t 7 = readings r 7 ∧ readings t 22 = q ∧ readings t 23 = l.d*l.d ∧
        (∀ j : Fin (n+1), readings mt (actual+j.val) = rows (Sym2.mk g g) j) ∧
        (∀ x, A.BankWord x → mt x = scatter x) ∧ ∀ x ∈ source l power n, mt x = m x) := by
  exact (diagonalRole_dispatch_framed mac seed alloc g r room same prep input auth space labelsFit capFit
    afterScratch sourceSafe).mono le_rfl (fun _ _ out => out.1)

/-- The row checker and singleton scatter preserve every old directory word
above the singleton reservation, including words outside the immutable input set. -/
theorem diagonalRole_directory {u t : Bank w} {mt : Memory w} (g : Fin d) (sel cross : ℕ)
    (alloc : Allocation A l power vertexBase stop w)
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase)
    (ret : LocalRow.Return h actual (LocalRow.head (rowLayout A l power) n b h K s) (readings u)
      (readings (A.rowMem g g sel cross m)) (subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g))
      (.ofWords t mt)) {x : ℕ} (addr : vertexBase ≤ x) : mt x = m x := by
  let D := A.single g g sel cross
  have bank : actual+(n+1) ≤ (rowLayout A l power).bank :=
    space.beforeClaim.trans ((Nat.le_add_right ..).trans space.beforeBank)
  have desc := LocalRow.bank_le_head (rowLayout A l power) n b h K s
  have beyond := alloc.orderSingles.trans addr
  have base : A.singleBase ≤ x := (Nat.le_add_right ..).trans beyond
  have keep := ret.outside x ⟨.inr (by omega),.inr (afterScratch.trans base)⟩
  have changeMem : A.rowMem g g sel cross m x = m x := by
    rw [Data.rowMem,dite_eq_right (lt_irrefl g),dite_eq_right (lt_irrefl g)]
    exact D.final_outside m _ x (.inr beyond)
  exact (Fin.ext keep).trans changeMem

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedPhysicalSetup.lean
section

/-! # Physical input of the complete owned-group traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.Owned Scatter Padding.Banks TeamRowSources Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}

/-- The decoded inputs, address bounds and delivered buffers at the entrance of
the evaluator. The resident buffers are needed only for strict views owned by the team. -/
structure PhysicalSetup (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ)
    (power base stop actual claimed : ℕ) (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (pub : Arg → Word w) (m : Memory w) : Prop where
  seed : Seed A l power pub m
  allocation : Allocation A l power base stop w
  fits : l.Fits w
  fields : l.Fields (readings m)
  directory : readings m (l.frame+78) = base
  owners : ∀ g : Fin l.d, readings m (l.ownerBase+g.val) = owner g
  capacity : base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) ≤ stop
  image : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows m
  authentic : passesLengths b s A.select (A.axis,rows)
  checker : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed
  labelsFit : l.d^(n+1) ≤ 2^w
  packetFit : packetTrials n l.d blocks*(h*s) < 2^w
  capFit : declarationCap n l.d blocks b h s < 2^w
  afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase
  checkSafe : ∀ x ∈ source l power n, LocalRow.Protected n h actual (LocalRow.head (rowLayout A l power) n b h K s) x
  selectorWords : ∀ p : Symbols l.d, ∀ high : Bool, owner (oriented p high).1 = l.teamID →
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m
      (l.view (key (oriented p high))) (commonSelectors A.select A.axis p)
  crossingWords : ∀ p : Symbols l.d, ∀ high : Bool, owner (oriented p high).1 = l.teamID →
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m
      (l.view (key (oriented p high))+(commonSelectors A.select A.axis p).length)
      (commonCrossings b A.axis p A.select A.supply (fun z => A.value z.1.val z.2))

variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {m mu : Memory w}

private theorem secondary {j : ℕ} (hj : j < 13) : l.header+j ∈ source l power n :=
  Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))

/-- Each preparation reads the same physical inventory even after earlier scatter and checker stores. -/
theorem source_inventory (fields : l.Fields (readings m)) (directory : readings m (l.frame+78) = base)
    (owners : ∀ g : Fin l.d, readings m (l.ownerBase+g.val) = owner g)
    (same : ∀ a ∈ source l power n, mu a = m a) :
    l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = wordOwner owner g := by
  have fr (j : ℕ) (hj : j < 112) : readings mu (l.frame+j) = readings m (l.frame+j) :=
    congrArg Fin.val (same _ (primary hj))
  have hd (j : ℕ) (hj : j < 13) : readings mu (l.header+j) = readings m (l.header+j) :=
    congrArg Fin.val (same _ (secondary hj))
  refine ⟨⟨(fr _ (by decide)).trans fields.team,(fr _ (by decide)).trans fields.symbols,
    (fr _ (by decide)).trans fields.declaration,(fr _ (by decide)).trans fields.owners,
    (fr _ (by decide)).trans fields.views,(fr _ (by decide)).trans fields.spacing,
    (hd _ (by decide)).trans fields.axis,(hd _ (by decide)).trans fields.selectors⟩,
    (fr _ (by decide)).trans directory,?_⟩
  intro g hg
  have mem : l.ownerBase+g ∈ source l power n := Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hg _⟩)
  rw [wordOwner,dite_eq_left hg]
  exact (show readings mu (l.ownerBase+g) = readings m (l.ownerBase+g) from congrArg Fin.val (same _ mem)).trans
    (owners ⟨g,hg⟩)

/-- Inventory for the evaluator after the shared payload has been decoded. -/
theorem PhysicalSetup.inventory (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (same : ∀ a ∈ source l power n, mu a = m a) :
    l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = wordOwner owner g :=
  source_inventory P.fields P.directory P.owners same

/-- No prefix of the chronological traversal requires more vertex records than its completed run. -/
theorem vertexPrefix_mono (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ) (n blocks : ℕ) :
    Monotone (vertexPrefix l owner n blocks) := by
  apply monotone_nat_of_le_succ
  intro q
  simp only [vertexPrefix,Finset.sum_range_succ]
  exact Nat.le_add_right ..

/-- The directory has room for the entire current strict view, including its last triple. -/
theorem strict_prefix_room (capacity : base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) ≤ stop)
    (p : Symbols l.d) (high : Bool) (owned : owner (oriented p high).1 = l.teamID) :
    let q := key (oriented p high)
    base+3*vertexPrefix l (wordOwner owner) n blocks q+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ stop := by
  intro q
  have hq : q < l.d*l.d := (finProdFinEquiv (oriented p high)).isLt
  have digits := key_digits (oriented p high)
  have ine : (oriented p high).1.val ≠ (oriented p high).2.val := by
    cases high <;> simp only [oriented,Bool.false_eq_true,ite_false,ite_true,Prod.fst_swap,Prod.snd_swap]
    · exact fun h => p.property.ne (Fin.ext h)
    · exact fun h => p.property.ne' (Fin.ext h)
  have ok : wordOwner owner (q/l.d) = l.teamID := by
    rw [digits.1]
    simpa only [wordOwner,dite_eq_left (oriented p high).1.isLt] using owned
  have distinct : q/l.d ≠ q%l.d := by rw [digits.1,digits.2]; exact ine
  have bound := Nat.add_le_add_left (Nat.mul_le_mul_left 3
    (vertexPrefix_mono l (wordOwner owner) n blocks hq)) base
  have leq := bound.trans capacity
  rw [show vertexPrefix l (wordOwner owner) n blocks (q+1) =
    vertexPrefix l (wordOwner owner) n blocks q+strictVertices n l.d blocks by
      simp [vertexPrefix,Finset.sum_range_succ,ok,distinct]] at leq
  simpa only [strictVertices,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc,Nat.mul_comm,Nat.mul_left_comm] using leq

/-- Directory room at a strict row of an authentic physical assignment. -/
theorem PhysicalSetup.strictRoom (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (p : Symbols l.d) (high : Bool) (owned : owner (oriented p high).1 = l.teamID) :
    let q := key (oriented p high)
    base+3*vertexPrefix l (wordOwner owner) n blocks q+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ stop :=
  strict_prefix_room P.capacity p high owned

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedPhysicalReadback.lean
section

/-! # Owned input banks after publishing the vertex directory

The team traversal establishes each incident input in the memory returned
by its row program. The final store to frame field 46 is below both scatter
banks, so the published memory retains the established inputs and all other
public source words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Padding.Banks TeamRowSources RoutingISA VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ}
variable {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {m pre mt : Memory w}

/-- A physical row return extends the bank invariant at its actual ordinal.
The allocation separates the two banks and the frame bound supplies a nonzero
machine word width. -/
theorem PhysicalSetup.past_step (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (q : Fin (l.d*l.d)) (old : A.Past (l := l) owner q.val pre)
    (words : ∀ a, A.BankWord a →
      mt a = A.rowMem (pairAt l.d q).1 (pairAt l.d q).2 (l.view q.val) (l.crossing q.val) pre a) :
    A.Past (l := l) owner (q.val+1) mt := by
  have positive : 0 < w := by
    by_contra! zero
    have hz := Nat.eq_zero_of_le_zero zero
    have bound := P.fits.frameFit
    rw [hz] at bound
    simp at bound
  exact old.step q (l.view q.val) (l.crossing q.val)
    (A.separate_of_allocated P.allocation.orderPackets) positive words

private theorem afterFrame (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (a : ℕ) (word : A.BankWord a) : l.frame+112 ≤ a := by
  rcases word with ⟨z,rfl⟩ | ⟨p,j,rfl⟩
  · have lo : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
    exact (P.allocation.frame.trans lo).trans
      (show A.singleBase ≤ A.singleAddr z from (Nat.le_add_right ..).trans (Nat.le_add_right ..))
  · have lo : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
    exact (P.allocation.frame.trans lo).trans (Nat.le_add_right ..)

/-- Publishing the count preserves every reserved packet or singleton word. -/
theorem PhysicalSetup.publish_bankWord (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (count a : ℕ) (word : A.BankWord a) :
    publishVertexCount pre l.frame count a = pre a := by
  apply publishVertexCount_other
  have lower := afterFrame P a word
  omega

/-- The actual count store preserves the established bank words at every prefix. -/
theorem PhysicalSetup.publish_past (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    {q : ℕ} (count : ℕ) (past : A.Past (l := l) owner q pre) :
    A.Past (l := l) owner q (publishVertexCount pre l.frame count) :=
  fun x owned passed => A.holds_of_words (P.publish_bankWord count) x (past x owned passed)

/-- After the last row and the count store, every physically owned endpoint
word or packet vertex can be read in the published memory. -/
theorem PhysicalSetup.publish_holds (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (count : ℕ) (past : A.Past (l := l) owner (l.d*l.d) pre)
    (x : View n l.d blocks (h*b)) (owned : owner (x.row A.axis).1 = l.teamID) :
    A.Holds (publishVertexCount pre l.frame count) x :=
  P.publish_past count past x owned (finProdFinEquiv (x.row A.axis)).isLt

/-- Read back all owned physical inputs and the complete vertex count from
the actual returned memory. The other immutable words agree with entry memory. -/
theorem PhysicalSetup.publish_readback (P : PhysicalSetup A owner power base stop actual claimed rows pub m)
    (past : A.Past (l := l) owner (l.d*l.d) pre) (same : ∀ a ∈ source l power n, pre a = m a)
    (published : mt = publishVertexCount pre l.frame (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d))) :
    (∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1 = l.teamID → A.Holds mt x) ∧
    readings mt (l.frame+46) = vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) ∧
    (∀ a ∈ source l power n, a ≠ l.frame+46 → mt a = m a) := by
  subst mt
  have countFit : vertexPrefix l (wordOwner owner) n blocks (l.d*l.d) < 2^w := by
    have cap := P.capacity
    have room := P.allocation.endFit
    omega
  exact ⟨P.publish_holds _ past,publishVertexCount_here pre l.frame _ countFit,
    fun a inside other => (publishVertexCount_other pre l.frame _ a other).trans (same a inside)⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end
