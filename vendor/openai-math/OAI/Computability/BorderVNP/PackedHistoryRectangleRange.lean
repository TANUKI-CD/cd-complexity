-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
import OAI.Computability.BorderVNP.ShortenPublicParallelNames
import OAI.Computability.BorderVNP.DiagonalPayloadBound
import OAI.Computability.BorderVNP.PackedHistogram
import OAI.Computability.BorderVNP.ShortenPublicEndpointDense
import OAI.Computability.BorderVNP.CoverDeckChildFrames
import OAI.Computability.BorderVNP.PackedChoiceMux
import OAI.Computability.BorderVNP.PackedDeckMean
import OAI.Computability.BorderVNP.PackedCutCircuit
import OAI.Computability.BorderVNP.PackedGridRepeat
import OAI.Computability.BorderVNP.PackedGridWidthBudget

-- OAI/Computability/BorderVNP/ShortenPublicSubdivisionRows.lean
section

/-!
# Physical row embeddings at epoch boundaries

The sparse rectangles from the capacity recurrence contain the actual sites
and cables. Subdivision preserves all original site IDs and reserves a fixed
range of equality-site and hop numbers for each prior cable, including holes.
Rounding and flattening the external port list leave the same ID maps available.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Epoch Cover Crossing CombiningStep PublicEndpoints PublicParallel Adaptive Packing
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ}

/-- Concrete embeddings of the physical layout into a pair of reserved row arrays. -/
structure Rows (s : Shape) (N : Network D P bits) where
  /-- Stable site row. -/
  site : N.Site ↪ Fin s.sites
  /-- Stable cable row, including space for unused IDs. -/
  edge : N.Edge ↪ Fin s.edges

/-- An ordered run of at most `limit` pieces of each physical edge is stored
in the rectangle for that edge's public ID. -/
private def stripe {E : Type*} {n limit : ℕ} (row : E ↪ Fin n)
    (length : E → ℕ) (fits : ∀ e, length e ≤ limit) :
    (Σ e, Fin (length e)) ↪ Fin (limit*n) where
  toFun z := Fin.cast (Nat.mul_comm n limit) (flat (row z.1) (Fin.castLE (fits z.1) z.2))
  inj' := by
    rintro ⟨e,i⟩ ⟨f,j⟩ he
    have h := finProdFinEquiv.injective (Fin.cast_injective _ he)
    obtain rfl : e=f := row.injective (congrArg Prod.fst h)
    obtain rfl : i=j := Fin.ext (congrArg (fun v => v.2.val) h)
    rfl

namespace Rows

variable {s : Shape} {N : Network D P bits}

/-- Embed an actual wire subdivision at the precise capacities of the public
recurrence. Source and destination sides of an old cable use the same stripe. -/
def subdivide (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) : Rows (s.subdivide extra) (N.subdivide r) where
  site := (old.site.sumMap (stripe old.edge r.interior fits)).trans finSumFinEquiv.toEmbedding
  edge := stripe old.edge (fun e => r.interior e+1) (fun e => Nat.succ_le_succ (fits e))

/-- Retained sites keep their exact integer ID under subdivision. -/
theorem subdivide_old (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (v : N.Site) :
    ((old.subdivide r extra fits).site (.inl v)).val = (old.site v).val := rfl

/-- The `j`th equality site of a real cable is in its fixed reserved stripe. -/
theorem subdivide_inner (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (e : N.Edge) (j : Fin (r.interior e)) :
    ((old.subdivide r extra fits).site (.inr ⟨e,j⟩)).val =
      s.sites + (j.val + extra*(old.edge e).val) := rfl

/-- Hop zero is reserved even for an inactive cable with no inserted sites. -/
theorem subdivide_hop (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (e : N.Edge) (j : Fin (r.interior e+1)) :
    ((old.subdivide r extra fits).edge ⟨e,j⟩).val =
      j.val + (extra+1)*(old.edge e).val := rfl

/-- The route compiler needs at most the fixed number of equality sites from
the move catalog. This includes inactive and zero-width cables. -/
theorem route_interior_le {I : Type*} [Fintype I] {K : Type*} {d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (s : SiteRoutes p I d L) (h : ℝ) (e : p.layout.Edge) :
    (s.routes h).interior e ≤ ⌈L/h⌉₊ := by
  simp [SiteRoutes.routes]
  split <;> omega

/-- Actual equality-subdivided input pack of the new epoch, on these same
reserved site and cable rectangles. -/
noncomputable def siteRoutes {I : Type*} [Fintype I] {K : Type*} [CommSemiring K] {d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (old : Rows s p.layout) (r : SiteRoutes p I d L) (h : ℝ) :
    Rows (s.subdivide ⌈L/h⌉₊) (r.subdivided h).layout :=
  old.subdivide (r.routes h) _ (route_interior_le r h)

/-- Port flattening at a rounded epoch boundary preserves the exact layout
numbers, including the physical row of every original private box. -/
def flatten {k b : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    {p : Pack D (Port k P b) (width bits k b) K} (old : Rows s p.layout) :
    Rows s (flattenPack b p).layout := ⟨old.site,old.edge⟩

/-- Dense physical ranking changes the allocator order but keeps its sparse
query IDs and its entire site table. -/
noncomputable def dense (old : Rows s N) : Rows s (Names.denseLayout N old.edge) :=
  ⟨old.site,densePublicRows N old.edge⟩

/-- Each child has an entire reserved rectangle in the genuine parallel pack. -/
def parallel {fan : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {p : Fin fan → Pack D P bits K}
    (child : ∀ i, Rows s (p i).layout) : Rows (s.parallel fan) (parallelPacks p).layout :=
  ⟨parallelName (fun i => (child i).site),parallelName (fun i => (child i).edge)⟩

/-- Complete sparse output row embedding at an actual shortening histogram. -/
noncomputable def sew [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (hist : Counts e p bin perm) (first : Fin D × Bool) (old : Rows s p.layout)
    {seeds : ℕ} (seed : A ↪ Fin seeds) :
    Rows (s.sew e seeds) (output e p bin perm positive first hist).layout :=
  ⟨StaticRows.siteRows e p old.site seed,StaticRows.outputRows e p bin perm positive first hist old.edge seed⟩

/-- Counts of physical rows never exceed either reserved rectangle. -/
theorem cards (r : Rows s N) : Fintype.card N.Site ≤ s.sites ∧ Fintype.card N.Edge ≤ s.edges := by
  exact ⟨(Fintype.card_le_of_injective _ r.site.injective).trans_eq (Fintype.card_fin _),
    (Fintype.card_le_of_injective _ r.edge.injective).trans_eq (Fintype.card_fin _)⟩

end Rows
end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryRouteRows.lean
section

/-! # Public site-route rows passed between physical epochs

The move field is a finite relative table index. Addresses use actual deck
coordinates at the current level. Each physical cable, including a frozen
or zero-width one, keeps its own public occupancy bit and endpoint pointers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open Shortening.PublicEndpoints Shortening.PublicSegments VPVNP.VerifierNetwork
open scoped Classical

/-- Per-cable occupancy and one-hot moves, followed by the charge mask, site
address bank, and stable endpoint and width columns. -/
abbrev Pins (Move : Type*) (q l V E w : ℕ) :=
  (Fin E × (Unit ⊕ Move)) ⊕ Raw (ProductSlots q l) V E w w

variable {D q d w : ℕ} {P : Type*} {K : Type*} {bits : P → ℕ} {I : Type*} [Fintype I] {L : ℝ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)

/-- A public physical boundary represents the chosen integral motion of each
nonlocal cable and all stable names and pointers of the routed pack. -/
structure Ready (x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool) : Prop where
  /-- Dynamic source, target and width values for all rows, including holes. -/
  names : PublicEndpoints.Represents p.layout row.site row.edge dummy (fun j => x (.inr (.inr j)))
  /-- The old site position supplies the reduced integral origin, in the specified factor order. -/
  origins : ∀ v j, x (.inr (.inr (.inl (row.site v,j)))) =
    productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1))) j
  /-- Every original cable has its public row, including a real wire of width zero. -/
  present : ∀ i, x (.inl (i,.inl ())) = true ↔ i ∈ Set.range row.edge
  /-- The subdivision decision for each real cable is exactly the chosen site routing. -/
  active : ∀ e, x (.inr (.inl (row.edge e))) = r.active e
  /-- A vacant stripe receives no subdivisions. -/
  hole : ∀ i, i ∉ Set.range row.edge → x (.inr (.inl i)) = false
  /-- The finite move selector identifies the exact integral motion on each active cable. -/
  move : ∀ e (he : r.active e) t, x (.inl (row.edge e,.inr t)) = decide (t = r.step e he)

/-- A shared endpoint lookup, together with the original route row inputs. -/
noncomputable def endpoints (q d V E w : ℕ) (Move : Type*) [Fintype Move] (fit : V ≤ 2^w) :
    Frame (Pins Move q d V E w) (Pins Move q d V E w ⊕ ((Fin E × Bool) × ProductSlots q d)) :=
  (((PublicEndpoints.join (ProductSlots q d) w fit).select Sum.inr).subst
    (Frame.initial fun j => .inr (.inr j))).withInput

/-- The product address joined from the source (or target) of a physical cable. -/
theorem endpoints_origin {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (ready : Ready enum p r row dummy x) (fit : s.sites ≤ 2^w) (e : p.layout.Edge) (side : Bool) (j : ProductSlots q (d+1)) :
    (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x (.inr ((row.edge e,side),j)) =
      productWires (d+1) (fun i => (r.origin (if side then p.layout.src e else p.layout.dst e) (enum i) : Deck (d+1))) j := by
  let vals := fun v : PublicEndpoints.Inputs (ProductSlots q (d+1)) s.sites s.edges w w => x (.inr (.inr v))
  have hx : (Frame.initial fun v : PublicEndpoints.Inputs (ProductSlots q (d+1)) s.sites s.edges w w =>
      (.inr (.inr v) : Pins (allowedMoves I L) q (d+1) s.sites s.edges w)).eval x = vals := funext fun _ => by simp [vals]
  have he := PublicEndpoints.join_occupied p.layout row.site row.edge dummy fit ready.names e
  simp only [endpoints,Frame.withInput_eval_inr,Frame.subst_eval,Frame.select_eval,hx]
  cases side
  · exact (he.2.1 j).trans (ready.origins _ j)
  · exact (he.1 j).trans (ready.origins _ j)

/-- Only the single sparse batched join is charged for the dynamic endpoint addresses. -/
theorem endpoints_size (q d V E w : ℕ) (Move : Type*) [Fintype Move] (fit : V ≤ 2^w) :
    (endpoints q d V E w Move fit).size ≤
      300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+Fintype.card (ProductSlots q d)+1)^3 := by
  simpa [endpoints] using PublicEndpoints.join_size (cables := E) (ProductSlots q d) w fit

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryBoundaryPoints.lean
section

/-! # Translating a fixed finite geodesic catalog on public deck coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.Catalog Shortening.PublicRelative Crossing Cover Cover.AddressCircuit Epoch
open StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

private theorem productMul_frames :
    ∃ C e : ℕ, ∀ q l, ∃ f : Frame (ProductSlots q l ⊕ ProductSlots q l) (ProductSlots q l),
      f.size ≤ 1 + q*C*(l+1)^e ∧ ∀ a b : Fin q → Deck l,
        f.eval (Sum.elim (productWires l a) (productWires l b)) = productWires l (a*b) := by
  obtain ⟨C,e,hm⟩ := deckMul_frames
  refine ⟨C,e,?_⟩
  intro q l
  obtain ⟨f,hf,ev⟩ := hm l
  let wires (i : Fin q) : Slots (width l) ⊕ Slots (width l) → ProductSlots q l ⊕ ProductSlots q l :=
    Sum.elim (fun j => .inl (i,j)) (fun j => .inr (i,j))
  let row (i : Fin q) := f.subst (Frame.initial (wires i))
  obtain ⟨out,hs,he⟩ := exists_parallelFrames (out := fun _ : Fin q => Slots (width l)) row
  refine ⟨out.select (fun j : ProductSlots q l => ⟨j.1,j.2⟩),?_,?_⟩
  · simpa [row,Nat.mul_assoc] using hs.trans (Nat.add_le_add_left (Finset.sum_le_sum
      (fun (i : Fin q) _ => show (row i).size ≤ C*(l+1)^e by simpa [row] using hf)) 1)
  · intro a b
    let x := Sum.elim (productWires l a) (productWires l b)
    have hw (i : Fin q) : (Frame.initial (wires i)).eval x = Sum.elim (deckWires l (a i)) (deckWires l (b i)) := by
      funext j
      cases j <;> simp [wires,x,productWires]
    funext j
    rw [Frame.select_eval]
    change out.eval x ⟨j.1,j.2⟩ = _
    rw [he]
    exact (Frame.subst_eval f (Frame.initial (wires j.1)) x j.2).trans
      (by rw [hw,ev]; rfl)

variable {I M : Type*} [Fintype I] [Fintype M] {q : ℕ} (enum : Fin q ≃ I)

/-- A single lookup of a relative template provides its canonical chart index and its
tile carry. Right multiplication by that carry gives the true tile of the translated
point, including boundary points. The polynomial bound is uniform over the point table. -/
theorem translatedPoint_frames (S : Finset (HyperbolicHost I)) :
    ∃ C e : ℕ, ∀ (d : ℕ) (point : M → HyperbolicHost I),
      ∃ f : Frame (M ⊕ ProductSlots q (d+1)) (ProductSlots q (d+1) ⊕ ↥S),
        f.size ≤ C*(d+2)^e ∧ ∀ m (a : I → gamma 1),
          f.eval (Sum.elim (fun s => decide (s=m)) (productWires _ (fun i => (a (enum i) : Deck (d+1))))) =
            quotientRow enum S d rfl (productProjection (d+1) (translatePoint a (point m))) := by
  obtain ⟨U,u,hm⟩ := productMul_frames
  let B : TimeBound := 1 + .const (q*U)*TimeBound.variable^u +
    .const (Fintype.card M*(3*Fintype.card M+2)) +
    (.const (90*q)*TimeBound.variable + .const (Fintype.card ↥S)) * .const (2*Fintype.card M+1)
  obtain ⟨C,e,_,_,hb⟩ := B.growth
  refine ⟨C,e,?_⟩
  intro d point
  let l := d+1
  let one (m : M) := fun t => decide (t=m)
  have hinj : Function.Injective one := by
    intro a b h
    have h' := congrFun h a
    simpa [one] using h'
  let tab (m : M) : ProductSlots q l ⊕ ↥S → Bool := Sum.elim
    (productWires l (fun i => productAddress d (productProjection (d+1) (point m)) (enum i)))
    (fun t => decide (t.val=normalize (point m)))
  obtain ⟨table,ht,et⟩ := lookupFrame one hinj tab
  obtain ⟨mul,hs,em⟩ := hm q l
  let source := (table.subst (Frame.initial (Sum.inl : M → M ⊕ ProductSlots q l))).withInput
  let pair : ProductSlots q l ⊕ ProductSlots q l → (M ⊕ ProductSlots q l) ⊕ (ProductSlots q l ⊕ ↥S) :=
    Sum.elim (fun i => .inl (.inr i)) (fun i => .inr (.inl i))
  let suffix := parallelFrame (mul.subst (Frame.initial pair)) (Frame.initial (fun i : ↥S => .inr (.inr i)))
  refine ⟨suffix.subst source,?_,?_⟩
  · have hc : Fintype.card (ProductSlots q l ⊕ ↥S) = 90*q*(d+2)+Fintype.card ↥S := by
      simp [ProductSlots,Slots,Cover.AddressCircuit.width,l]; ring
    rw [hc] at ht
    have hsize : (suffix.subst source).size = table.size + mul.size := by simp [suffix,source]
    rw [hsize]
    have h := hb (d+2) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_variable,
      TimeBound.eval_const,TimeBound.eval_numeral] at h
    change mul.size ≤ 1 + q*U*(d+2)^u at hs
    omega
  · intro m a
    let x := Sum.elim (one m) (productWires l (fun i => (a (enum i) : Deck l)))
    have ht : (table.subst (Frame.initial (Sum.inl : M → M ⊕ ProductSlots q l))).eval x = tab m := by
      have hi : (Frame.initial (Sum.inl : M → M ⊕ ProductSlots q l)).eval x = one m := funext fun _ => by simp [x]
      funext j
      rw [Frame.subst_eval,hi,et]
    have hp : (Frame.initial pair).eval (source.eval x) = Sum.elim
        (productWires l (fun i => (a (enum i) : Deck l)))
        (productWires l (fun i => productAddress d (productProjection (d+1) (point m)) (enum i))) := by
      funext j
      cases j with
      | inl j => simp [pair,source,x]
      | inr j => simp only [pair,Frame.initial_eval,Sum.elim_inr,source,Frame.withInput_eval_inr,ht,tab,Sum.elim_inl]
    funext j
    cases j with
    | inl j =>
      change (suffix.subst source).eval x (.inl j) = _
      simp only [Frame.subst_eval,suffix,parallelFrame_eval_inl,hp,em,quotientRow,Sum.elim_inl,
        productAddress_translate]
      rfl
    | inr j =>
      change (suffix.subst source).eval x (.inr j) = _
      rw [Frame.subst_eval]
      simp only [suffix,parallelFrame_eval_inr,Frame.initial_eval,source,Frame.withInput_eval_inr,ht,
        tab,Sum.elim_inr,quotientRow,relative_projection,normalize_translate]

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistorySubdivisionSiteInput.lean
section

/-! # The input of each geodesic subdivision site in the sparse rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Row-major numbering of the old sites and the reserved equality sites. -/
def siteIndex (V E extra : ℕ) : Fin V ⊕ (Fin E × Fin extra) ≃ Fin (V+extra*E) :=
  ((Equiv.refl (Fin V)).sumCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm E extra)))).trans finSumFinEquiv

/-- Input pins after the single endpoint lookup has been shared. -/
abbrev Joined (Move : Type*) (q l V E w : ℕ) :=
  Pins Move q l V E w ⊕ ((Fin E × Bool) × ProductSlots q l)

variable {I : Type*} [Fintype I] {L h : ℝ} {q V E d w : ℕ}

/-- Select the source origin and the fixed hop slot from a row's finite move
field. Retained vertices use the origin template and their own site address. -/
private noncomputable def originBit (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    Option (Hop I L h) ⊕ ProductSlots q (d+1) → Expr (Joined (allowedMoves I L) q (d+1) V E w) :=
  match site with
  | .inl v => Sum.elim (fun t => .const (decide (t=none))) (fun j => .input (.inl (.inr (.inr (.inl (v,j))))))
  | .inr (e,j) => Sum.elim (fun t => match t with
      | none => .const false
      | some (m,i) => if i.val=j.val then .input (.inl (.inl (e,.inr m))) else .const false)
    (fun bit => .input (.inr ((e,true),bit)))

/-- Public input selection for one reserved row of the next site's catalog table. -/
noncomputable def originFrame (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    Frame (Joined (allowedMoves I L) q (d+1) V E w) (Option (Hop I L h) ⊕ ProductSlots q (d+1)) :=
  (Frame.initial id).step (originBit site)

theorem originFrame_size (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    (originFrame (I := I) (q := q) (d := d) (w := w) site).size ≤
      Fintype.card (Option (Hop I L h) ⊕ ProductSlots q (d+1)) := by
  apply (Frame.step_size_le _ _ 1 ?_).trans (by simp)
  intro i
  rcases site with v | ⟨e,j⟩ <;> cases i with
  | inr i => rfl
  | inl t =>
    cases t with
    | none => rfl
    | some z =>
      cases z with
      | mk m i =>
        simp only [originBit,Sum.elim_inl]
        first | rfl | split <;> rfl

variable {D : ℕ} {P : Type*} {K : Type*} {bits : P → ℕ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (ready : Ready enum p r row dummy x) (fit : s.sites ≤ 2^w)

include ready

/-- Every retained site reads its own original integral tile, even if its name has holes before it. -/
theorem originFrame_old (v : p.layout.Site) :
    let z := (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x
    (originFrame (h := h) (.inl (row.site v))).eval z = Sum.elim (fun t => @decide (t=none) (Classical.propDecidable _))
      (productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1)))) := by
  intro z
  funext j
  cases j with
  | inl j => simp [originFrame,originBit,Expr.eval]
  | inr j => simpa [originFrame,originBit,Expr.eval,z,endpoints] using ready.origins v j

/-- An inserted equality site reads the precise preceding hop and the common source origin
of that physical wire. No representative or deck rank is searched for. -/
theorem originFrame_inner {e : p.layout.Edge} (he : r.active e) (j : Fin ⌈L/h⌉₊) :
    let z := (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x
    let t : Hop I L h := (r.step e he,⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    (originFrame (.inr (row.edge e,j))).eval z = Sum.elim (fun u => @decide (u=some t) (Classical.propDecidable _))
      (productWires (d+1) (fun i => (r.origin (p.layout.src e) (enum i) : Deck (d+1)))) := by
  intro z t
  funext u
  cases u with
  | inr bit =>
    simpa [originFrame,originBit,Expr.eval,z] using endpoints_origin enum p r row dummy ready fit e true bit
  | inl v =>
    cases v with
    | none => simp [originFrame,originBit,Expr.eval]
    | some v =>
      rcases v with ⟨m,i⟩
      by_cases hi : i.val=j.val
      · have hj : i=t.2 := Fin.ext hi
        simpa [originFrame,originBit,Expr.eval,hi,z,endpoints,t,hj] using ready.move e he m
      · have hj : i≠t.2 := fun eq => hi (congrArg Fin.val eq)
        simp [originFrame,originBit,Expr.eval,hi,t,Prod.ext_iff,hj]

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistorySubdivisionPointers.lean
section

/-! # Stable cable, width, and pointer words for a subdivided public row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open ParseBatchSort BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Row-major hop ID in the stripe reserved for each old edge. -/
def edgeIndex (E extra : ℕ) : Fin E × Fin (extra+1) ≃ Fin ((extra+1)*E) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm E (extra+1)))

/-- Public fields of one reserved subdivision cable. The two flag bits are
occupancy (true) and the geodesic charge (false). -/
abbrev CableBit (w : ℕ) := Bool ⊕ (Fin w ⊕ Bool × Fin w)

/-- A cable endpoint is an old dynamic pointer or a new static equality-site ID. -/
inductive Pointer
  | old (source : Bool)
  | equality (id : ℕ)

/-- The ordered endpoints of a charged hop, retained frozen wire, or unused stripe.
Unused slots point at the original source at both ends. -/
def pointer (V extra e j : ℕ) (active source : Bool) : Pointer :=
  if active then
    if source then
      if j=0 then .old true else .equality (V+extra*e+(j-1))
    else
      if j=extra then .old false else .equality (V+extra*e+j)
  else .old (if j=0 then source else true)

variable {M : Type*} [Fintype M] {q l V E w extra : ℕ}
private abbrev X := Pins M q l V E w

private def ptrExpr (e : Fin E) (j : Fin w) : Pointer → Expr (X (M := M) (q := q) (l := l) (V := V) (E := E) (w := w))
  | .old side => .input (.inr (.inr (.inr (e,.inr (side,j)))))
  | .equality n => .const (n.testBit (w-1-j.val))

private def bitExpr (e : Fin E) (j : Fin (extra+1)) :
    CableBit w → Expr (Pins M q l V E w) :=
  let active : Expr _ := .input (.inr (.inl e))
  let width (bit : Fin w) : Expr _ := .input (.inr (.inr (.inr (e,.inl bit))))
  fun field => match field with
    | .inl true => if j.val=0 then .input (.inl (e,.inl ())) else active
    | .inl false => active
    | .inr (.inl bit) => if j.val=0 then width bit else .and active (width bit)
    | .inr (.inr (side,bit)) => mux active (ptrExpr e bit (pointer V extra e.val j.val true side))
      (ptrExpr e bit (pointer V extra e.val j.val false side))

/-- Parallel Boolean writer for all cable fields of the next sparse layout. -/
noncomputable def cableFrame (M : Type*) [Fintype M] (q l V E w extra : ℕ) :
    Frame (Pins M q l V E w) (Fin ((extra+1)*E) × CableBit w) :=
  (Frame.initial id).step (fun a => bitExpr ((edgeIndex E extra).symm a.1).1 ((edgeIndex E extra).symm a.1).2 a.2)

omit [Fintype M] in
private theorem ptr_size (e : Fin E) (j : Fin w) (p : Pointer) :
    (ptrExpr (M := M) (q := q) (l := l) (V := V) e j p).size = 1 := by cases p <;> rfl

/-- Constant gates per bit suffice: the equality-site ID is a static literal. -/
theorem cableFrame_size (M : Type*) [Fintype M] (q l V E w extra : ℕ) :
    (cableFrame M q l V E w extra).size ≤ (extra+1)*E*(2+3*w)*8 := by
  have h (e : Fin E) (j : Fin (extra+1)) (b : CableBit w) :
      (bitExpr (M := M) (q := q) (l := l) (V := V) e j b).size ≤ 8 := by
    rcases b with (b | b | ⟨side,bit⟩)
    · cases b <;> simp [bitExpr,Expr.size]
      split <;> simp [Expr.size]
    · simp only [bitExpr]; split <;> simp [Expr.size]
    · simp [bitExpr,mux,Expr.size,ptr_size]
  have b := Frame.step_size_le (Frame.initial (id : Pins M q l V E w → _))
    (fun a : Fin ((extra+1)*E) × CableBit w => bitExpr ((edgeIndex E extra).symm a.1).1 ((edgeIndex E extra).symm a.1).2 a.2)
    8 (fun a => h _ _ _)
  simpa [cableFrame,CableBit,Nat.mul_comm 8,show w + 2*w=3*w by omega] using b

/-- Evaluate one pointer from the stored old address or its fixed new ID. -/
def Pointer.value (x : Pins M q l V E w → Bool) (e : Fin E) : Pointer → ℕ
  | .old side => Shortening.PublicEndpoints.address (fun j => x (.inr (.inr j))) e side
  | .equality n => n % (2^w)

private theorem bit_eval (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) (b : CableBit w) :
    (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),b) = (bitExpr e j b).eval x := by
  have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  simp [cableFrame,hx]

theorem cableFrame_present (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) :
    (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inl true) =
      if j.val=0 then x (.inl (e,.inl ())) else x (.inr (.inl e)) := by rw [bit_eval]; simp [bitExpr]; split <;> rfl

theorem cableFrame_charge (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) :
    (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inl false) = x (.inr (.inl e)) := by
  rw [bit_eval]; rfl

theorem cableFrame_width (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) :
    value (fun b => (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inr (.inl b))) =
      if j.val=0 ∨ x (.inr (.inl e))=true then value (fun b => x (.inr (.inr (.inr (e,.inl b))))) else 0 := by
  simp_rw [bit_eval]
  by_cases hj : j.val=0
  · simp [bitExpr,hj,Expr.eval]
  · have hz : value (fun _ : Fin w => false) = 0 := by
      induction w with
      | zero => rfl
      | succ k ih => simpa [value] using ih
    cases he : x (.inr (.inl e)) <;> simp [bitExpr,hj,he,Expr.eval,hz]

theorem cableFrame_pointer (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) (side : Bool) :
    value (fun b => (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inr (.inr (side,b)))) =
      (pointer V extra e.val j.val (x (.inr (.inl e))) side).value x e := by
  have hp (p : Pointer) : value (fun b => (ptrExpr e b p).eval x) = p.value x e := by
    cases p with
    | old side => rfl
    | equality n => exact ParseRecords.bigValue_testBit w n
  simp_rw [bit_eval,bitExpr,mux_eval,Expr.eval]
  by_cases he : x (.inr (.inl e)) = true
  · simp [he,hp]
  · have hf := Bool.eq_false_iff.mpr he
    simp [hf,hp]

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistorySubdivisionLive.lean
section

/-! # Correct pointer, width and charge at every real subdivision cable -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open ParseBatchSort
open scoped Classical

variable {D q d w : ℕ} {P : Type*} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    {I : Type*} [Fintype I] {L h : ℝ} (enum : Fin q ≃ I) (p : Pack D P bits K)
    (r : SiteRoutes p I d L) {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool} (ready : Ready enum p r row dummy x)

/-- Every true hop has its prescribed stripe number even when the old row is frozen. -/
theorem live_edgeIndex (e : p.layout.Edge) (j : Fin ((r.routes h).interior e+1)) :
    (row.siteRoutes r h).edge ⟨e,j⟩ =
      edgeIndex s.edges ⌈L/h⌉₊ (row.edge e,j.castLE (Nat.succ_le_succ (Rows.route_interior_le r h e))) := Fin.ext rfl

omit [CommSemiring K] in
include ready in
theorem original_pointer (e : p.layout.Edge) (side : Bool) :
    (Pointer.old side).value x (row.edge e) = (row.site (if side then p.layout.src e else p.layout.dst e)).val := by
  cases side
  · exact (ready.names.addresses (row.edge e) false).trans
      (congrArg (fun v => (row.site v).val) (dst_slot p.layout row.edge dummy e))
  · exact (ready.names.addresses (row.edge e) true).trans
      (congrArg (fun v => (row.site v).val) (src_slot p.layout row.edge dummy e))

include ready in
/-- The static equality-site offsets and dynamic original endpoints reproduce the
source and destination of the actual equality-subdivided network. -/
theorem physical_pointer (fit : (s.subdivide ⌈L/h⌉₊).sites ≤ 2^w) (e : p.layout.Edge)
    (j : Fin ((r.routes h).interior e+1)) (side : Bool) :
    (pointer s.sites ⌈L/h⌉₊ (row.edge e).val j.val (r.active e) side).value x (row.edge e) =
      ((row.siteRoutes r h).site (if side then (r.subdivided h).layout.src ⟨e,j⟩ else (r.subdivided h).layout.dst ⟨e,j⟩)).val := by
  let extra := ⌈L/h⌉₊
  have interior (he : r.active e) : (r.routes h).interior e = extra := by simp [SiteRoutes.routes,he,extra]
  let site := (row.siteRoutes r h).site
  have old (side : Bool) : (Pointer.old side).value x (row.edge e) =
      (site (.inl (if side then p.layout.src e else p.layout.dst e))).val :=
    original_pointer enum p r row dummy ready e side
  have eqsite (i : Fin ((r.routes h).interior e)) :
      (Pointer.equality (s.sites+extra*(row.edge e).val+i.val)).value x (row.edge e) = (site (.inr ⟨e,i⟩)).val := by
    have hv : (site (.inr ⟨e,i⟩)).val = s.sites+extra*(row.edge e).val+i.val := by
      change s.sites+(i.val+extra*(row.edge e).val) = _
      omega
    change _ % 2^w = _
    rw [← hv]
    exact Nat.mod_eq_of_lt ((site (.inr ⟨e,i⟩)).isLt.trans_le fit)
  have srcFirst : (r.subdivided h).layout.src ⟨e,0⟩ = Sum.inl (p.layout.src e) := by
    simp [SiteRoutes.subdivided,Network.subdivide]
  have dstLast : (r.subdivided h).layout.dst ⟨e,Fin.last ((r.routes h).interior e)⟩ = Sum.inl (p.layout.dst e) := by
    simp [SiteRoutes.subdivided,Network.subdivide]
  have srcInner (i : Fin ((r.routes h).interior e)) :
      (r.subdivided h).layout.src ⟨e,i.succ⟩ = Sum.inr ⟨e,i⟩ := by simp [SiteRoutes.subdivided,Network.subdivide]
  have dstInner (i : Fin ((r.routes h).interior e)) :
      (r.subdivided h).layout.dst ⟨e,i.castSucc⟩ = Sum.inr ⟨e,i⟩ := by simp [SiteRoutes.subdivided,Network.subdivide]
  by_cases he : r.active e
  · cases side with
    | true =>
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [pointer,he,ite_true,Fin.val_zero]
        exact (old true).trans (congrArg (fun v => (site v).val) srcFirst.symm)
      · simp only [pointer,he,ite_true,Fin.val_succ,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]
        exact (eqsite i).trans (congrArg (fun v => (site v).val) (srcInner i).symm)
    | false =>
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [pointer,he,ite_true,Bool.false_eq_true,ite_false,Fin.val_last,interior he,extra]
        exact (old false).trans (congrArg (fun v => (site v).val) dstLast.symm)
      · have hi : i.val ≠ ⌈L/h⌉₊ := ne_of_lt (i.isLt.trans_eq (interior he))
        simp only [pointer,he,ite_true,Bool.false_eq_true,ite_false,Fin.val_castSucc,hi]
        exact (eqsite i).trans (congrArg (fun v => (site v).val) (dstInner i).symm)
  · have hz : (r.routes h).interior e = 0 := by simp [SiteRoutes.routes,he]
    have hj : j.val=0 := by have := j.isLt; omega
    cases side with
    | true =>
      rw [show j = 0 from Fin.ext hj]
      simp only [pointer,he,Fin.val_zero,ite_true]
      exact (old true).trans (congrArg (fun v => (site v).val) srcFirst.symm)
    | false =>
      rw [show j = Fin.last _ from Fin.ext (hj.trans hz.symm)]
      simp only [pointer,he,Fin.val_last,hz,ite_true]
      exact (old false).trans (congrArg (fun v => (site v).val) dstLast.symm)

include ready in
/-- Every real wire survives with its full width, independent of its new subdivision length. -/
theorem live_width (e : p.layout.Edge) (j : Fin ((r.routes h).interior e+1)) :
    let f := cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊
    value (fun b => f.eval x ((row.siteRoutes r h).edge ⟨e,j⟩,.inr (.inl b))) = p.layout.width e := by
  intro f
  rw [live_edgeIndex,cableFrame_width,ready.active]
  have hd : j.val=0 ∨ r.active e=true := by
    by_cases he : r.active e
    · exact Or.inr he
    · have hj := j.isLt
      simp [SiteRoutes.routes,he] at hj
      exact Or.inl (congrArg Fin.val hj)
  simp only [Fin.val_castLE,ite_eq_left hd]
  exact (ready.names.widths (row.edge e)).trans (width_slot p.layout row.edge dummy e)

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistorySubdivisionHoles.lean
section

/-! # Vacant stripe rows of the geometric subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open ParseBatchSort
open scoped Classical

variable {D q d w : ℕ} {P : Type*} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    {I : Type*} [Fintype I] {L h : ℝ} (enum : Fin q ≃ I) (p : Pack D P bits K)
    (r : SiteRoutes p I d L) {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool} (ready : Ready enum p r row dummy x)

include ready in
/-- A stripe slot is occupied exactly when the original wire exists and the slot
is its first hop or it carries an active site motion. -/
theorem stripe_range (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∈ Set.range (row.siteRoutes r h).edge ↔
      i ∈ Set.range row.edge ∧ (j.val=0 ∨ x (.inr (.inl i))=true) := by
  constructor
  · rintro ⟨⟨e,t⟩,ht⟩
    have he := (edgeIndex s.edges ⌈L/h⌉₊).injective ((live_edgeIndex p r row e t).symm.trans ht)
    obtain rfl : row.edge e = i := congrArg Prod.fst he
    refine ⟨⟨e,rfl⟩,?_⟩
    rw [ready.active e]
    by_cases ha : r.active e
    · exact Or.inr ha
    · have hv : t.val = j.val := congrArg (fun z => z.2.val) he
      have hi : (r.routes h).interior e = 0 := by simp [SiteRoutes.routes,ha]
      have hlt := t.isLt
      exact Or.inl (by omega)
  · rintro ⟨⟨e,rfl⟩,hj⟩
    rw [ready.active e] at hj
    have fits : j.val < (r.routes h).interior e+1 := by
      rcases hj with hz | ha
      · omega
      · simpa [SiteRoutes.routes,ha] using j.isLt
    let t : Fin ((r.routes h).interior e+1) := ⟨j.val,fits⟩
    exact ⟨⟨e,t⟩,(live_edgeIndex p r row e t).trans (congrArg (edgeIndex _ _) (Prod.ext rfl (Fin.ext rfl)))⟩

private noncomputable def publicName (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

/-- A vacant hop refers to the old padded cable's source site. The input
and output padded layouts may use different finite naming permutations. -/
noncomputable def stripeDummy (i : Fin ((⌈L/h⌉₊+1)*s.edges)) : (r.subdivided h).layout.Site :=
  .inl ((layout p.layout row.edge dummy).src (rowSlot (((edgeIndex s.edges ⌈L/h⌉₊).symm (publicName _ i)).1)))

private theorem dummy_site (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    ((row.siteRoutes r h).site (stripeDummy p r row dummy (rowSlot (edgeIndex s.edges ⌈L/h⌉₊ (i,j))))).val =
      (storedSite p.layout row.site row.edge dummy i true).val := by
  have hi : publicName _ (rowSlot (edgeIndex s.edges ⌈L/h⌉₊ (i,j))) = edgeIndex _ _ (i,j) :=
    (publicName _).apply_symm_apply _
  simp only [stripeDummy,hi,Equiv.symm_apply_apply]
  rfl

include ready in
/-- On unused slots both endpoint pointers name the specified dummy site,
and the width and the charge are zero. -/
theorem empty_stripe (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1))
    (vacant : edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∉ Set.range (row.siteRoutes r h).edge) :
    let key := edgeIndex s.edges ⌈L/h⌉₊ (i,j)
    let f := cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊
    (∀ side, value (fun b => f.eval x (key,.inr (.inr (side,b)))) =
      ((row.siteRoutes r h).site (stripeDummy p r row dummy (rowSlot key))).val) ∧
    value (fun b => f.eval x (key,.inr (.inl b))) = 0 ∧ f.eval x (key,.inl false) = false := by
  intro key f
  have miss := mt (stripe_range enum p r row dummy ready i j).mpr vacant
  have inactive : x (.inr (.inl i)) = false := by
    by_cases hi : i ∈ Set.range row.edge
    · exact Bool.eq_false_iff.mpr (fun h => miss ⟨hi,Or.inr h⟩)
    · exact ready.hole _ hi
  have zeroMiss : j.val=0 → i ∉ Set.range row.edge := fun hz hi => miss ⟨hi,Or.inl hz⟩
  constructor
  · intro side
    rw [cableFrame_pointer,inactive,dummy_site]
    by_cases hz : j.val=0
    · have unused := unused_row p.layout row.edge dummy i (zeroMiss hz)
      simp only [pointer,Bool.false_eq_true,ite_false,hz,ite_true,Pointer.value]
      rw [ready.names.addresses i side]
      cases side with
      | true => rfl
      | false => exact congrArg (fun a => (row.site a).val) (unused.2.1.trans unused.1.symm)
    · simpa [pointer,hz,Pointer.value] using ready.names.addresses i true
  · constructor
    · rw [cableFrame_width,inactive]
      by_cases hz : j.val=0
      · simpa [hz] using (ready.names.widths i).trans (unused_row p.layout row.edge dummy i (zeroMiss hz)).2.2
      · simp [hz]
    · exact (cableFrame_charge x i j).trans inactive

include ready in
/-- The Boolean occupancy flag identifies the exact range of the subdivision row embedding. -/
theorem stripe_present (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    (cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊).eval x
        (edgeIndex s.edges ⌈L/h⌉₊ (i,j),.inl true) = true ↔
      edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∈ Set.range (row.siteRoutes r h).edge := by
  rw [cableFrame_present,stripe_range enum p r row dummy ready]
  by_cases hj : j.val=0
  · simpa [hj] using ready.present i
  · simp only [hj,ite_false,false_or]
    exact ⟨fun ha => ⟨by by_contra hn; simp [ready.hole i hn] at ha,ha⟩,And.right⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalArgmin.lean
section

/-! # Selecting a terminal rounding by its actual active cable width

Each candidate has a complete physical route directory. Masking the width of
each cable by its charge bit gives the rounded nonlocal width, even when a
live cable has width zero. The padded binary sum is exact on every input.
One first-minimum selector chooses all fields of the winning directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalArgmin

open RouteRows PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {Move : Type*} {q d V E w m : ℕ}

/-- Total width of the cables marked active in a candidate route directory. -/
def score (x : Pins Move q d V E w → Bool) : ℕ :=
  ∑ i : Fin E, if x (.inr (.inl i)) then
    value (fun j => x (.inr (.inr (.inr (i,.inl j))))) else 0

private def masked (ij : Fin E × Fin w) : Expr (Pins Move q d V E w) :=
  .and (.input (.inr (.inl ij.1))) (.input (.inr (.inr (.inr (ij.1,.inl ij.2)))))

/-- Compute the full-width score from the active bit and the width bits of each row. -/
noncomputable def scoreFrame (Move : Type*) [Fintype Move] (q d V E w : ℕ) :
    Frame (Pins Move q d V E w) (Fin (sumBits (Fin E) w)) :=
  (sumFrame (Fin E) w).subst ((Frame.initial id).step masked)

open private zeros from OAI.Computability.BorderVNP.PackedDeckMean

/-- Masking and summation count each active width once, including for an empty directory. -/
theorem scoreFrame_value [Fintype Move] (x : Pins Move q d V E w → Bool) :
    value ((scoreFrame Move q d V E w).eval x) = score x := by
  let mask := (Frame.initial id).step (masked : Fin E × Fin w → Expr (Pins Move q d V E w))
  have he : (scoreFrame Move q d V E w).eval x = (sumFrame (Fin E) w).eval (mask.eval x) :=
    funext fun i => Frame.subst_eval _ _ _ _
  rw [he,sumFrame_value,score]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x (.inr (.inl i)) <;>
    simp [mask,masked,StatementCircuit.Expr.eval,h,zeros]

/-- Per-candidate cost for masking and summing all cable widths. -/
def scoreCost (E w : ℕ) : ℕ :=
  E*w*3 + 300*(E+1)*(2*Nat.clog 2 (E+1)+w+1)^3

theorem scoreFrame_size (Move : Type*) [Fintype Move] (q d V E w : ℕ) :
    (scoreFrame Move q d V E w).size ≤ scoreCost E w := by
  let b := Nat.clog 2 (E+1)
  have mask := Frame.step_size_le (Frame.initial id) (masked : Fin E × Fin w → Expr (Pins Move q d V E w))
    3 (fun _ => le_rfl)
  have pad : 2^b ≤ 2*(E+1) := (TeamSorting.padding_lt_twice (by omega : 0 < E+1)).le
  have hs := (sumFrame_size (Fin E) w).trans (queryCost_le ..)
  simp only [batchBits,sumBits,Fintype.card_fin,Fintype.card_unit,Nat.add_zero] at hs
  change (sumFrame (Fin E) w).size ≤ 2^b * (150*(b+(w+b)+1)^3) at hs
  have hs' : (sumFrame (Fin E) w).size ≤ 300*(E+1)*(2*b+w+1)^3 := by
    apply (hs.trans (Nat.mul_le_mul_right _ pad)).trans_eq
    ring
  simpa only [scoreFrame,Frame.subst_size,scoreCost,Frame.initial_size,zero_add,
    Fintype.card_prod,Fintype.card_fin,b] using Nat.add_le_add mask hs'

/-- All output bits, including vacant rows and stable endpoint pointers, are dispatched. -/
theorem pins_card (Move : Type*) [Fintype Move] (q d V E w : ℕ) :
    Fintype.card (Pins Move q d V E w) =
      E*(1+Fintype.card Move) + E + V*q*(90*(d+1)) + E*(3*w) := by
  simp [RouteRows.Pins,Shortening.PublicSegments.Raw,Shortening.PublicEndpoints.Inputs,
    Cover.AddressCircuit.ProductSlots,Cover.AddressCircuit.width,StackFrame.Slots]
  ring

/-- Selection cost on already generated candidate directories. It is linear
in the site and cable counts up to powers of the address and word widths. -/
def cost (Move : Type*) [Fintype Move] (m q d V E w : ℕ) : ℕ :=
  1 + m*scoreCost E w + m*((15*sumBits (Fin E) w+3)*m+1) +
    (m + Fintype.card (Pins Move q d V E w))*(4*m+1)

/-- The selector flags are exactly the first minimizing ordinal. The returned
directory is that same candidate on every wire. -/
theorem exists_frame (Move : Type*) [Fintype Move] (m q d V E w : ℕ) :
    ∃ f : Frame (Fin m × Pins Move q d V E w) (Fin m ⊕ Pins Move q d V E w),
      f.size ≤ cost Move m q d V E w ∧
      ∀ (x : Fin m × Pins Move q d V E w → Bool),
        let best := (List.finRange m).argmin (fun i => score (fun j => x (i,j)))
        (∀ i, f.eval x (.inl i) = true ↔ best = some i) ∧
        ∀ i, best = some i → ∀ j, f.eval x (.inr j) = x (i,j) := by
  let R := Pins Move q d V E w
  let W := sumBits (Fin E) w
  let lane (i : Fin m) : Frame (Fin m × R) (Fin W) :=
    (scoreFrame Move q d V E w).subst (Frame.initial (fun j => (i,j)))
  obtain ⟨p,hsize,heval⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin m => Fin W) lane
  let scores := p.select (fun ij : Fin m × Fin W => ⟨ij.1,ij.2⟩)
  let chosen := (PackedDeckChoice.firstMin m W).subst scores
  let emit : Fin m ⊕ R → Expr ((Fin m × R) ⊕ Fin m) := Sum.elim
    (fun i => .input (.inr i)) (fun j => PackedChoiceMux.read Sum.inr (fun i => .inl (i,j)))
  refine ⟨chosen.withInput.step emit,?_,?_⟩
  · have hl (i : Fin m) : (lane i).size ≤ scoreCost E w := by
      simpa [lane] using scoreFrame_size Move q d V E w
    have hp : p.size ≤ 1 + m*scoreCost E w := hsize.trans (Nat.add_le_add_left
      (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)) _)
    have hc := Nat.add_le_add hp (PackedDeckChoice.firstMin_size m W)
    have hout := Frame.step_size_le chosen.withInput emit (4*m+1) (fun j => by
      cases j with
      | inl i => simp [emit,StatementCircuit.Expr.size]
      | inr j => exact PackedChoiceMux.read_size ..)
    simp only [Frame.withInput_size,chosen,Frame.subst_size,scores,Frame.select_size,
      Fintype.card_sum,Fintype.card_fin] at hout
    exact hout.trans (Nat.add_le_add_right hc _)
  · intro x best
    have hscore (i : Fin m) : value (fun j => scores.eval x (i,j)) = score (fun j => x (i,j)) := by
      have h := scoreFrame_value (fun j => x (i,j))
      apply Eq.trans _ h
      apply congrArg value
      funext j
      simp only [scores,Frame.select_eval,heval,lane,Frame.subst_eval]
      congr 1
      funext k
      exact Frame.initial_eval _ _ _
    have hchoice (i : Fin m) : chosen.eval x i = true ↔ best = some i := by
      simp only [chosen,Frame.subst_eval,PackedDeckChoice.firstMin_eval,funext hscore,best]
    refine ⟨fun i => by simpa [emit,StatementCircuit.Expr.eval] using hchoice i,?_⟩
    intro i hi j
    have unique (a : Fin m) : chosen.withInput.eval x (.inr a) = true ↔ a=i := by
      simp only [Frame.withInput_eval_inr,hchoice,hi,Option.some.injEq,eq_comm]
    simpa [emit] using PackedChoiceMux.read_eval Sum.inr (fun a : Fin m => Sum.inl (a,j))
      (chosen.withInput.eval x) i unique

/-- A positive candidate count always supplies a minimizing candidate and its
score is bounded by that of each competing directory. -/
theorem exists_minimum (hm : 0 < m) (x : Fin m × Pins Move q d V E w → Bool) :
    ∃ i : Fin m, (List.finRange m).argmin (fun a => score (fun j => x (a,j))) = some i ∧
      ∀ a, score (fun j => x (i,j)) ≤ score (fun j => x (a,j)) := by
  cases h : (List.finRange m).argmin (fun a => score (fun j => x (a,j))) with
  | none =>
    have z := congrArg List.length (List.argmin_eq_none.mp h)
    simp at z
    omega
  | some i =>
    exact ⟨i,rfl,fun a => (List.argmin_eq_some_iff.mp h).2.1 a (List.mem_finRange a)⟩

/-- Including the generation of every candidate's site, endpoint and move
rows, terminal rounding has linear gate count in the physical rows times a
fixed polynomial in the cover level, word width and row address width. -/
theorem whole_cost_le (Move : Type*) [Fintype Move] (N q Cs ks Cm km : ℕ) :
    ∃ G k : ℕ, ∀ d V E w : ℕ,
      1 + N*(1+V*Cs*(d+3)^ks +
        300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
        (1+E*Cm*(d+3)^km)) + cost Move N q (d+2) V E w ≤
      (V+E+1)*G*(d+w+Nat.clog 2 (V+2*E+1)+3)^k := by
  let A := 2+Cs+600*(90*q+1)^3+Cm
  let H := 1+N*2403+N*(18*N+1)+(N+(1+Fintype.card Move)+1+90*q+3)*(4*N+1)
  let k := max 3 (max ks km)
  refine ⟨1+N*A+H,k,?_⟩
  intro d V E w
  let S := V+E+1
  let W := d+w+Nat.clog 2 (V+2*E+1)+3
  let B := W^k
  let U := S*B
  have hp : 0 < W := by dsimp [W]; omega
  have hS : 0 < S := by dsimp [S]; omega
  have hB : 0 < B := Nat.pow_pos hp
  have hu : 1 ≤ U := Nat.mul_pos hS hB
  have su : S ≤ U := Nat.le_mul_of_pos_right _ hB
  have bu : B ≤ U := Nat.le_mul_of_pos_left _ hS
  have wb : W ≤ B := Nat.le_self_pow (by dsimp [k]; omega) _
  have leB {a h : ℕ} (ha : a ≤ W) (hh : h ≤ k) : a^h ≤ B :=
    (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right hp hh)
  have hd : d+3 ≤ W := by dsimp [W]; omega
  have hw : w ≤ W := by dsimp [W]; omega
  have hv : V ≤ S := by dsimp [S]; omega
  have he : E ≤ S := by dsimp [S]; omega
  have he1 : E+1 ≤ S := by dsimp [S]; omega
  have hrect : V+2*E+1 ≤ 2*S := by dsimp [S]; omega
  have logV := Nat.clog_mono_right 2 (show V+2*E ≤ V+2*E+1 by omega)
  have logE := Nat.clog_mono_right 2 (show E+1 ≤ V+2*E+1 by omega)
  have cubic {z c : ℕ} (h : z ≤ c*W) : z^3 ≤ c^3*B :=
    (Nat.pow_le_pow_left h 3).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (leB le_rfl (le_max_left ..)))
  have large : Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1 ≤ (90*q+1)*W := by
    have hz : Nat.clog 2 (V+2*E)+w+1 ≤ W := by dsimp [W]; omega
    have hq := Nat.mul_le_mul_left (90*q) hd
    rw [Nat.add_mul,one_mul]
    omega
  have candidate : 1+V*Cs*(d+3)^ks +
      300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
      (1+E*Cm*(d+3)^km) ≤ U*A := by
    have hs := leB hd ((le_max_left ks km).trans (le_max_right ..))
    have hm := leB hd ((le_max_right ks km).trans (le_max_right ..))
    calc
      _ ≤ U+S*Cs*B + 300*(2*S)*((90*q+1)^3*B) + (U+S*Cm*B) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu (Nat.mul_le_mul (Nat.mul_le_mul_right _ hv) hs))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hrect) (cubic large)))
          (Nat.add_le_add hu (Nat.mul_le_mul (Nat.mul_le_mul_right _ he) hm))
      _ = _ := by dsimp [U,A]; ring
  have small : 2*Nat.clog 2 (E+1)+w+1 ≤ 2*W := by dsimp [W]; omega
  have sc : scoreCost E w ≤ U*2403 := by
    calc
      _ ≤ U*3 + 300*S*(2^3*B) := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul he (hw.trans wb)))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ he1) (cubic small))
      _ = _ := by dsimp [U]; ring
  have word : sumBits (Fin E) w ≤ U := by
    apply (le_trans _ (wb.trans bu))
    simp only [sumBits,Fintype.card_fin,W]
    omega
  have pick : N*((15*sumBits (Fin E) w+3)*N+1) ≤ U*(N*(18*N+1)) := by
    calc
      _ ≤ N*((15*U+3*U)*N+U) := Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ word) (Nat.le_mul_of_pos_right _ hu))) hu)
      _ = _ := by ring
  have cardBound : N + Fintype.card (Pins Move q (d+2) V E w) ≤
      U*(N+(1+Fintype.card Move)+1+90*q+3) := by
    rw [pins_card]
    have sites : V*q*(90*(d+2+1)) ≤ U*(90*q) := by
      calc
        _ = V*(d+3)*(90*q) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hv (hd.trans wb))
    have widths : E*(3*w) ≤ U*3 := by
      calc
        _ = E*w*3 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul he (hw.trans wb))
    calc
      _ ≤ N*U + (U*(1+Fintype.card Move)+U+U*(90*q)+U*3) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hu) (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (he.trans su)) (he.trans su)) sites) widths)
      _ = _ := by ring
  have chosen : cost Move N q (d+2) V E w ≤ U*H := by
    calc
      _ ≤ U + N*(U*2403) + U*(N*(18*N+1)) + (U*(N+(1+Fintype.card Move)+1+90*q+3))*(4*N+1) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu (Nat.mul_le_mul_left _ sc)) pick)
          (Nat.mul_le_mul_right _ cardBound)
      _ = _ := by dsimp [H]; ring
  calc
    _ ≤ U+N*(U*A)+U*H := Nat.add_le_add (Nat.add_le_add hu (Nat.mul_le_mul_left _ candidate)) chosen
    _ = _ := by change S*B+N*(S*B*A)+S*B*H = S*(1+N*A+H)*B; ring

end PackedHistoryCircuit.TerminalArgmin

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalCellOrdinals.lean
section

/-! # Numbering the actual final cells from the returned integral site routes

A fixed public table numbers the finite product cover. Each site submits its
returned quaternion residue as a sparse lookup key. There is one table row per
actual product tile, including tiles with no final sites. No rectangular table
over the much larger binary quaternion key space is allocated.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D q d V E w C b : ℕ} {I : Type} [Fintype I] (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (fit : C ≤ 2^b)

private def query {Move : Type*} (v : Fin V) (j : Fin (keyWidth q (d+1))) :
    Expr (RouteRows.Pins Move q (d+1) V E w) :=
  .input (.inr (.inr (.inl (v,(keySlots q (d+1)).symm j))))

/-- The public owner table is indexed by the encoded residue, with its real
finite cell ordinal as payload. -/
noncomputable def frame (Move : Type*) [Fintype Move] :
    Frame (RouteRows.Pins Move q (d+1) V E w) (Fin V × Fin b) :=
  PackedLookup.lookup (layout (Fin q → Deck (d+1)) (Fin V)) (productKey q (d+1))
    (fun a => fixed ((number (a ∘ enum.symm)).castLE fit)) query

variable {P K : Type*} {bits : P → ℕ} (N : Pack D P bits K) {L : ℝ} (r : SiteRoutes N I d L)
    {S : Shape} (rows : Rows S N.layout) (dummy : Fin S.edges → N.layout.Site)
    (x : RouteRows.Pins (allowedMoves I L) q (d+1) S.sites S.edges w → Bool)
    (ready : RouteRows.Ready enum N r rows dummy x)

include ready in
/-- Site ownership is the public ordinal of the original terminal integral route
reduced modulo its actual final cover level. -/
theorem owner_value (v : N.layout.Site) :
    value (fun j => (frame enum number fit (allowedMoves I L)).eval x (rows.site v,j)) =
      (number (reduceMove d (r.origin v))).val := by
  let tile : Fin q → Deck (d+1) := fun i => r.origin v (enum i)
  have key : wordValue x (query (rows.site v)) = (productKey q (d+1) tile).val := by
    change value (fun j => x (.inr (.inr (.inl (rows.site v,(keySlots q (d+1)).symm j))))) = _
    have encoded : (fun j => x (.inr (.inr (.inl (rows.site v,(keySlots q (d+1)).symm j))))) =
        keyWord q (d+1) tile := funext fun j => ready.origins v _
    rw [encoded]
    rfl
  have chosen := PackedLookup.lookup_value (layout (Fin q → Deck (d+1)) (Fin S.sites))
    (productKey q (d+1)) (fun a => fixed ((number (a ∘ enum.symm)).castLE fit)) query x
    (rows.site v) tile key
  have canonical : tile ∘ enum.symm = reduceMove d (r.origin v) := by
    funext i
    simp [tile,reduceMove]
  simpa only [frame,fixed_value,canonical,Fin.val_castLE] using chosen

omit [Fintype I] in
/-- The lookup cost depends on the cell and site counts, plus their binary sort
and encoding widths. -/
theorem frame_size (Move : Type*) [Fintype Move] :
    let h := Nat.clog 2 (C+V)
    let k := keyWidth q (d+1)
    (frame (V:=V) (E:=E) (w:=w) enum number fit Move).size ≤
      2^h*((k+1+b)+((b+h)+1+k)+h^2*(24*((b+h)+1+k)+1)+b*(60*k+16*b+33)+h^2*(24*(b+h)+1)) := by
  have equivalent : (Fin q → Deck (d+1)) ≃ Fin C := (Equiv.arrowCongr enum (Equiv.refl _)).trans number
  have card := Fintype.card_congr equivalent
  rw [Fintype.card_fin] at card
  have bounds := queries_size (layout (Fin q → Deck (d+1)) (Fin V)) (fun z => fixed (productKey q (d+1) z))
    (fun z => fixed ((number (z ∘ enum.symm)).castLE fit)) (query (Move:=Move) (E:=E) (w:=w)) 1
    (by decide) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [frame,PackedLookup.lookup,Nat.mul_one,card,Fintype.card_fin] using bounds

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicBottomCapacity.lean
section

/-!
# Bottom grid rows and the actual site moves at the start of an epoch

The repeated public grid keeps one site per product tile and one cable per
directed neighbor per tile. Repetition multiplies the cable width, without
adding any cable identifiers. For every nonlocal cable its public direction
gives an explicit allowed integral move with the recorded endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing Packing DeckGrid GridPlacement
open scoped Classical

variable {q D z leaves copies s hops : ℕ} {P : Type} {bits : P → ℕ}

/-- The actual directed-neighbor public rectangle. -/
def gridShape (tiles directions : ℕ) : Shape := ⟨tiles,tiles*directions⟩

/-- The repeated bottom bundle has a fixed number of public rows per tile. -/
theorem grid_volume {tiles : ℕ} (ht : 1 ≤ tiles) (directions : ℕ) :
    (gridShape tiles directions).volume tiles ≤ (directions+3)*tiles := by
  simp only [gridShape,Shape.volume]
  nlinarith

variable (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (input : P ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

/-- The public grid used for the repeated polynomial batch, with its literal
neighbor channels and per-channel binary widths. -/
noncomputable abbrev grid :=
  (GridPlacement.publicGrid position (DeckGrid.step q (z+1)) input order bits s hops).repeatGrid copies

/-- The physical bottom rows are identified by the given tile order, followed
by the public direction number within each tile. -/
noncomputable def gridRows : Rows (gridShape (Fintype.card (Fin q → Deck (z+1))) (Fintype.card (Direction q)))
    (grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)) where
  site := order.symm.toEmbedding
  edge := ((Equiv.prodCongr order.symm (Fintype.equivFin (Direction q))).trans finProdFinEquiv).toEmbedding

/-- The actual batch compiler uses the same stable rows for all copy counts. -/
noncomputable def batchGridRows {D q depth m r : ℕ} (copies : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    Rows (gridShape (Fintype.card (Fin q → Deck (depth+2))) (Fintype.card (Direction q)))
      ((DeckGrid.batchGrid q depth m r order position).repeatGrid copies) :=
  gridRows position finProdFinEquiv order

variable {I : Type} [Fintype I] (enum : Fin q ≃ I)

/-- The integral lift of a public directed neighbor, in the physical factor ordering. -/
noncomputable def liftDirection (a : Direction q) : I → gamma 1 :=
  fun i => if enum.symm i = a.1 then ⟨a.2.val,routingGenerators_mem _ a.2.property⟩ else 1

omit [Fintype I] in
/-- Each integral letter reduces to its actual deck-grid channel. -/
theorem liftDirection_reduce (a : Direction q) (d : ℕ) (i : I) :
    (liftDirection enum a i : Deck d) = DeckGrid.step q d a (enum.symm i) := by
  by_cases h : enum.symm i = a.1 <;> simp [liftDirection,DeckGrid.step,productStep,h]

/-- All nonlocal public neighbor channels have genuine allowed integral moves.
The tile at their terminal endpoint is obtained by right multiplication. -/
noncomputable def gridRoutes {R : Type*} (table :
    (grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)).Tables R)
    {L : ℝ} (allows : ∀ a : I → gamma 1, a ≠ 1 → (∀ i, a i = 1 ∨ (a i).val ∈ routingGenerators) →
      a ∈ allowedMoves I L) : SiteRoutes (Pack.mk _ table) I z L := by
  let M := grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)
  let origin (v : M.Site) (i : I) := (v (enum.symm i)).out
  let active (e : M.Edge) := decide (DeckGrid.step q (z+1) e.2 ≠ 1)
  have lift (e : M.Edge) (ha : active e = true) : liftDirection enum e.2 ∈ allowedMoves I L := by
    apply allows
    · intro he
      have dne : DeckGrid.step q (z+1) e.2 ≠ 1 := of_decide_eq_true ha
      apply dne
      funext i
      have hi := liftDirection_reduce enum e.2 (z+1) (enum i)
      simpa [he] using hi.symm
    · intro i
      by_cases h : enum.symm i=e.2.1 <;> simp [liftDirection,h,e.2.2.property]
  refine ⟨origin,active,fun e he => ⟨_,lift e he⟩,?_⟩
  intro e he
  funext i
  change (↑(((e.1 * DeckGrid.step q (z+1) e.2) (enum.symm i)).out) : Deck (z+1)) =
    ↑((e.1 (enum.symm i)).out) * ↑(liftDirection enum e.2 i)
  rw [QuotientGroup.out_eq',QuotientGroup.out_eq',liftDirection_reduce]
  rfl

include enum in
/-- One catalog budget supplies these grid routes at every depth and for
arbitrary public widths and private site tables. -/
theorem exists_grid_budget (h : ℝ) : ∃ L > 0, ∀ {R : Type*}
    (table : (grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)).Tables R),
    ∃ r : SiteRoutes (Pack.mk _ table) I z L, ∀ c, r.active c = decide (DeckGrid.step q (z+1) c.2 ≠ 1) := by
  obtain ⟨L,hL,hgen,_⟩ := exists_move_budget (I := I) h
  exact ⟨L,hL,fun t => ⟨gridRoutes position input order enum t hgen,fun _ => rfl⟩⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicWordRange.lean
section

/-!
# The actual depth and sorting logarithms of a public stage

For stable row capacities bounded by the processor address range, the canonical
binary width holds every pointer and every multiplied population. The measured
congruence depth, product-address encoding, site catalog and optional pointer
bits then meet the common width hypotheses of the public histogram compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Cover.AddressCircuit Epoch TeamScales PublicSegments PublicPopulation
open scoped Classical

/-- A checked population count from any bin is bounded by the expanded load
on the complete set of physical old sites. -/
theorem count_words {D : ℕ} {P T : Type*} {A : Type} [Fintype P] [Fintype T] {bits : P → ℕ}
    (N : Crossing.Network D P bits) (tile : N.Site → T) (prior payload : N.Site → ℕ) (cap μ V E : ℕ)
    (hc : ∀ t, localRecords N true prior payload (fun v => tile v=t) ≤ cap)
    (bin : N.Edge → Option A) (a : A) :
    μ * SeedIntervals.count N bin a < 2^wordSize V E μ (Fintype.card T) cap := by
  have total := totalWidth_le_records N tile prior payload cap hc
  have h : SeedIntervals.count N bin a ≤ ∑ e, N.width e := by
    rw [SeedIntervals.count_eq_sum]
    exact Finset.sum_le_sum fun e _ => by split <;> omega
  exact (Nat.mul_le_mul_left μ (h.trans total)).trans_lt (wordSize_fits V E μ (Fintype.card T) cap).2.2

/-- The sort width, high congruence input, and actual site data are simultaneously
at most a fixed multiple of log(2nr). `ptr` allows several width-sized pointer
columns to be carried in each physical site's public record. -/
theorem public_word_ranges (I : Type*) [Fintype I] [Nonempty I] (q tags bins nWord ptr : ℕ) (factor : ℕ := 3) :
    ∃ Z : ℕ, ∀ n r V E l w data, 1 ≤ n → 1 ≤ r →
      V+E+Fintype.card (I → Deck l)+1 ≤ r*n →
      w ≤ factor*logWidth r n →
      data ≤ tags+90*q*(l+2*nWord+1)+ptr*w →
      let W := Z*logWidth r n
      l+2*nWord+1 ≤ W ∧ Nat.clog 2 (V+2*E)+w+data+1 ≤ W ∧
        Nat.clog 2 (E+Fintype.card (I → Deck l)*bins)+(Nat.clog 2 bins+keyWidth q l)+w+1 ≤ W := by
  let Z := 20+factor+2*nWord+tags+90*q*(4+2*nWord)+factor*ptr+Nat.clog 2 (bins+1)+Nat.clog 2 bins+360*q
  refine ⟨Z,?_⟩
  intro n r V E l w data hn hr hrows hw hdata W
  let tiles := Fintype.card (I → Deck l)
  let L := logWidth r n
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    have hz : 2 ≤ 2*n*r := by nlinarith [Nat.mul_le_mul hn hr]
    exact (Nat.clog_mono_right 2 hz).trans' (by decide)
  have vr : V+E+tiles+1 ≤ 2*n*r := by
    change V+E+tiles+1 ≤ r*n at hrows
    nlinarith
  have index : Nat.clog 2 (V+2*E) ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    apply Nat.clog_mono_right
    change V+E+tiles+1 ≤ r*n at hrows
    nlinarith
  have tileLog : Nat.clog 2 tiles ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.clog_mono_right 2 (show tiles ≤ 2*n*r by omega)
  have depth := depth_le_clog_tiles I l
  change l ≤ Nat.clog 2 tiles+2 at depth
  have lL : l+1 ≤ 4*L := by omega
  have dn : l+2*nWord+1 ≤ (4+2*nWord)*L := by
    have := Nat.le_mul_of_pos_right (2*nWord) hL
    rw [Nat.add_mul]
    omega
  have dat : data ≤ (tags+90*q*(4+2*nWord)+factor*ptr)*L := by
    have old := Nat.mul_le_mul_left (90*q) dn
    have pointer := Nat.mul_le_mul_left ptr hw
    change w ≤ factor*L at hw
    change ptr*w ≤ ptr*(factor*L) at pointer
    have t := Nat.le_mul_of_pos_right tags hL
    nlinarith only [hdata,old,pointer,t]
  have sortLog : Nat.clog 2 (E+tiles*bins) ≤ Nat.clog 2 (bins+1)+L := by
    apply Nat.clog_le_of_le_pow
    have range : E+tiles*bins ≤ (bins+1)*(2*n*r) := by
      have ht : tiles ≤ 2*n*r := by omega
      nlinarith only [vr,Nat.mul_le_mul_left bins ht]
    rw [pow_add,show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact range.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  have kw : keyWidth q l ≤ 360*q*L := by
    change q*(30*(l+1)*3) ≤ _
    nlinarith only [Nat.mul_le_mul_left (90*q) lL]
  have logs := Nat.le_mul_of_pos_right (Nat.clog 2 (bins+1)) hL
  have binLog := Nat.le_mul_of_pos_right (Nat.clog 2 bins) hL
  change w ≤ factor*L at hw
  change _ ≤ Z*L ∧ _ ≤ Z*L ∧ _ ≤ Z*L
  change Nat.clog 2 (E+tiles*bins) ≤ _ at sortLog
  dsimp [Z]
  constructor
  · exact dn.trans (Nat.mul_le_mul_right L (by omega))
  constructor
  · calc
      _ ≤ L+factor*L+(tags+90*q*(4+2*nWord)+factor*ptr)*L+L := by omega
      _ = (tags+90*q*(4+2*nWord)+factor*ptr+factor+2)*L := by ring
      _ ≤ _ := Nat.mul_le_mul_right L (by omega)
  · change Nat.clog 2 (E+tiles*bins)+(Nat.clog 2 bins+keyWidth q l)+w+1 ≤ _
    calc
      _ ≤ (Nat.clog 2 (bins+1)*L+L)+(Nat.clog 2 bins*L+360*q*L)+factor*L+L := by omega
      _ = (Nat.clog 2 (bins+1)+Nat.clog 2 bins+360*q+factor+2)*L := by ring
      _ ≤ _ := Nat.mul_le_mul_right L (by omega)

/-- The same three-address word also holds both successor pointer arrays,
including the seed and band rectangles reserved at this very stage. -/
theorem successorPointers_fit {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)
    (s : Shape) (V seeds bins r n : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hcap : s.volume V ≤ r*n) (hseeds : seeds ≤ V*bins) (hfixed : sewFactor e bins ≤ n) :
    StaticRows.siteCapacity e s.sites seeds ≤ 2^(3*logWidth r n) ∧
      StaticRows.edgeCapacity e s.edges seeds ≤ 2^(3*logWidth r n) := by
  let U := 2*n*r
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hsu : s.volume V ≤ U := hcap.trans (by dsimp [U]; nlinarith)
  have cap : (s.sew e seeds).volume V ≤ U^2 :=
    (Shape.sew_volume e s bins V seeds hseeds).trans ((Nat.mul_le_mul (hfixed.trans hnu) hsu).trans_eq (sq U).symm)
  have cube : U^2 ≤ 2^(3*logWidth r n) := by
    rw [public_logWidth, mul_comm 3 _,pow_mul]
    exact (Nat.pow_le_pow_right hU (by decide : 2 ≤ 3)).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 3)
  have ht := cap.trans cube
  change StaticRows.siteCapacity e s.sites seeds + StaticRows.edgeCapacity e s.edges seeds + V + 1 ≤ _ at ht
  omega

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryRectangleRange.lean
section

/-! # Address and level range for every actual epoch rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Shortening.PublicCapacity Shortening.PublicPopulation Cover Packing TeamScales Filter
open scoped Classical

/-- At a physical cover of depth z the true level and the sort addresses fit the
same logarithmic bound at both ends of each epoch. The fixed offset accounts
for a bounded number of extra congruence levels in a relative motion table. -/
theorem boundary_width (I : Type*) [Fintype I] [Nonempty I] {r n z d w : ℕ}
    (s : Shape) (extra factor : ℕ) (hr : 1≤r) (hn : 1≤n)
    (hvol : s.volume (Fintype.card (I → Deck z)) ≤ r*n) (hd : d ≤ z+extra)
    (hw : w ≤ factor*logWidth r n) :
    d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3 ≤ (factor+extra+7)*logWidth r n := by
  let L := logWidth r n
  have hl : 1≤L := by
    change 1 ≤ logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  change s.sites+s.edges+Fintype.card (I → Deck z)+1 ≤ r*n at hvol
  have hsort : Nat.clog 2 (s.sites+2*s.edges+1) ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.clog_mono_right 2 (by nlinarith only [hvol])
  have htile : Nat.clog 2 (Fintype.card (I → Deck z)) ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.clog_mono_right 2 (by nlinarith only [hvol])
  have hz := depth_le_clog_tiles I z
  have he := Nat.le_mul_of_pos_right extra hl
  change w ≤ factor*L at hw
  change _ ≤ (factor+extra+7)*L
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- The true maximal rectangle volume (including the final rounded boundary)
lies within the processor address range uniformly in r. -/
theorem eventually_rectangle_range {α τ : ℝ} {g : ℕ} (hα : α<1/1000) (hτ : 0≤τ)
    (hg : 1≤g) (hsmall : τ*Real.logb 2 g ≤ α/10) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r initial : ℕ), (initial:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) →
      g^(epochs τ n)*initial ≤ r*n := by
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : 0<(1/20:ℝ))).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop A]
    with n hn hA
  intro r initial hi
  change A ≤ (n:ℝ)^(1/20:ℝ) at hA
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have h := epoch_growth_le (by exact_mod_cast hg : 1≤(g:ℝ)) hn hτ hsmall
  have hpow := h.trans (Real.rpow_le_rpow_of_exponent_le hn' (show α/10≤1/20 by linarith))
  have hc : ((g:ℝ)^epochs τ n)*(initial:ℝ) ≤ (r:ℝ)*n := by
    calc
      _ ≤ (n:ℝ)^(1/20:ℝ)*(A*(r*(n:ℝ)^(9/10:ℝ))) := mul_le_mul hpow hi (by positivity) (by positivity)
      _ ≤ (n:ℝ)^(1/20:ℝ)*((n:ℝ)^(1/20:ℝ)*(r*(n:ℝ)^(9/10:ℝ))) := by gcongr
      _ = r*((n:ℝ)^(1/20:ℝ)*(n:ℝ)^(1/20:ℝ)*(n:ℝ)^(9/10:ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hn'),← Real.rpow_add (zero_lt_one.trans_le hn')]
        norm_num
  exact_mod_cast hc

/-- The original repeated-width grid uses one physical site per cover tile.
The number of children appears in the tree; widening the repeated bottom
channels does not allocate extra grid sites or extra grid cables. -/
theorem eventually_grid_volume (I : Type*) [Fintype I] [Nonempty I] (dirs : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let V := Fintype.card (I → Deck (CoverScale.initialDepth I r n+1))
      ((gridShape V dirs).volume V : ℝ) ≤ ((dirs:ℝ)+3)*(r*(n:ℝ)^(9/10:ℝ)) := by
  have large := ((tendsto_rpow_atTop (show 0<(9/10:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (CoverScale.sites I 1 : ℝ)
  filter_upwards [large] with n hbase
  intro r hr V
  change (CoverScale.sites I 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ) at hbase
  have hr' : 1≤(r:ℝ) := by exact_mod_cast hr
  have scale := (CoverScale.initial_sites I (r := r) (n := n)
    (hbase.trans (le_mul_of_one_le_left (by positivity) hr'))).2
  have hV : (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by simpa [CoverScale.sites,V,Fintype.card_fun] using scale
  have hn : 1 ≤ V := Fintype.card_pos
  have hshape : ((gridShape V dirs).volume V : ℝ) ≤ ((dirs:ℝ)+3)*V := by exact_mod_cast grid_volume hn dirs
  exact hshape.trans (mul_le_mul_of_nonneg_left hV (by positivity))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
