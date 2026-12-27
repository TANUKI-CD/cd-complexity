-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.ResidueEntryBudgetFamily
import OAI.Computability.BorderVNP.CubeTeamOwnedGeometryWords
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.DiagonalCubeNetwork

-- OAI/Computability/BorderVNP/PackedRoutingOutputs.lean
section

/-! # The packed geometry result array consumed by routing

The cable triples come first. The suffix contains the source/destination supplied
offsets, each cell's supplied length, zeroed per-cell private counters, original
site placement pairs, and live grouped-port placement pairs. Any additional
geometry output and the validity flag follow these fixed regions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressViews ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private pad pad_value pad_size from OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
open scoped Classical

variable {s m n C d k w J A o : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Five successive routing subarrays. The last two carry pairs per original or live site. -/
abbrev Column (m C J A : ℕ) := ((((Fin m × Fin 2) ⊕ Fin C) ⊕ Fin C) ⊕ (Fin J × Fin 2)) ⊕ (Fin A × Fin 2)

/-- Word length after the cable triples and before further geometry results. -/
def count (m C J A : ℕ) := m*2+C+C+J*2+A*2

/-- Public order agrees with the native pointer arithmetic. -/
def order : Column m C J A ≃ Fin (count m C J A) :=
  (((((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr (Equiv.refl _)).trans
    finSumFinEquiv).sumCongr finProdFinEquiv |>.trans finSumFinEquiv).sumCongr finProdFinEquiv |>.trans finSumFinEquiv

private abbrev Work (σ : Type*) (m n C k w : ℕ) :=
  σ ⊕ ((End m n × Fin k) ⊕ (SuppliedOffsets.Result m n C × Fin w))

private noncomputable def prepared : Frame σ (Work σ m n C k w) :=
  (parallelFrame (labels F) (SuppliedOffsets.frame F)).withInput

/-- Choose source on column zero and destination on column one. -/
def endpoint (i : Fin m) (c : Fin 2) : End m n := .inl (if c=0 then .inl i else .inr i)

private def bits (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) :
    Column m C J A → Fin w → Expr (Work σ m n C k w)
  | .inl (.inl (.inl (.inl (i,c)))),j => .input (.inr (.inr (.inl (endpoint i c),j)))
  | .inl (.inl (.inl (.inr c))),j => .input (.inr (.inr (.inr c,j)))
  | .inl (.inl (.inr _)),_ => .const false
  | .inl (.inr (i,c)),j =>
    if c=0 then pad hk (fun u => .input (.inl (F.owner (old i) u))) j else .const false
  | .inr (i,c),j =>
    if c=0 then pad hk (fun u => .input (.inr (.inl (.inr (ports i),u)))) j
    else .input (.inr (.inr (.inl (.inr (ports i)),j)))

/-- Geometric routing suffix, with rows encoded most-significant-bit first. -/
noncomputable def tail (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) :
    Frame σ (Fin (count m C J A) × Fin w) :=
  (prepared F).step fun q => bits F hk old ports (order.symm q.1) q.2

/-- Numerical interpretation of the native routing suffix. -/
noncomputable def entry (old : Fin J → Fin s) (ports : Fin A → Fin n) (x : σ → Bool) :
    Column m C J A → ℕ
  | .inl (.inl (.inl (.inl (i,c)))) => value fun j => (SuppliedOffsets.frame F).eval x (.inl (endpoint i c),j)
  | .inl (.inl (.inl (.inr c))) => value fun j => (SuppliedOffsets.frame F).eval x (.inr c,j)
  | .inl (.inl (.inr _)) => 0
  | .inl (.inr (i,c)) => if c=0 then (data F x).owner (old i) else 0
  | .inr (i,c) => if c=0 then (data F x).loc (.inr (ports i))
    else value fun j => (SuppliedOffsets.frame F).eval x (.inl (.inr (ports i)),j)

private theorem zero_value : ∀ w, value (fun _ : Fin w => false) = 0
  | 0 => rfl
  | w+1 => by simp [value,zero_value w]

/-- Every routing suffix word decodes to the computed placement or offset, including
the concrete zero-initialization of the private prefix pass. -/
theorem tail_value (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) (x : σ → Bool)
    (i : Column m C J A) :
    value (fun j => (tail F hk old ports).eval x (order i,j)) = entry F old ports x i := by
  simp only [tail,Frame.step_eval,Equiv.symm_apply_apply]
  rcases i with ((((⟨i,c⟩ | c) | c) | ⟨i,c⟩) | ⟨i,c⟩)
  · simp [bits,entry,prepared,StatementCircuit.Expr.eval]
  · simp [bits,entry,prepared,StatementCircuit.Expr.eval]
  · exact zero_value w
  · by_cases h : c=0
    · simp only [bits,entry,h,ite_true]
      change wordValue ((prepared F).eval x) (pad hk _) = _
      rw [pad_value]
      simp [wordValue,prepared,StatementCircuit.Expr.eval,data,Function.comp_def]
    · simpa only [bits,entry,ite_eq_right h,StatementCircuit.Expr.eval] using zero_value w
  · by_cases h : c=0
    · simp only [bits,entry,h,ite_true]
      change wordValue ((prepared F).eval x) (pad hk _) = _
      rw [pad_value]
      simp [wordValue,prepared,StatementCircuit.Expr.eval,data]
    · simp [bits,entry,h,prepared,StatementCircuit.Expr.eval]

/-- The two arrays run on the same physical input and precede the caller's further
geometry outputs. The caller's validity bit remains the validity bit of the full program. -/
noncomputable def full (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : Frame σ (Outputs o w)) :
    Frame σ (Outputs (m*3+(count m C J A+o)) w) :=
  GeometryOutput.prepend (CableTriples.frame F hk le_rfl) (GeometryOutput.prepend (tail F hk old ports) rest)

/-- Sharing the two address circuits, the routing suffix uses at most one additional
expression node per result bit. -/
theorem tail_size (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) :
    (tail F hk old ports).size ≤ (labels F).size+(SuppliedOffsets.frame F).size+(count m C J A)*w := by
  have h (i : Column m C J A) (j : Fin w) : (bits F hk old ports i j).size ≤ 1 := by
    rcases i with ((((⟨i,c⟩ | c) | c) | ⟨i,c⟩) | ⟨i,c⟩)
    all_goals simp only [bits]
    all_goals first | exact le_rfl | (split <;> first | exact le_rfl | exact le_of_eq (pad_size _ _ (fun _ => rfl) _))
  have hh := Frame.step_size_le (prepared F) (fun q : Fin (count m C J A) × Fin w =>
    bits F hk old ports (order.symm q.1) q.2) 1 (fun q => h _ _)
  simpa only [tail,prepared,Frame.withInput_size,parallelFrame_size,Fintype.card_prod,Fintype.card_fin,Nat.mul_one] using hh

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingImage.lean
section

/-! # Physical addressing of all compiled routing subarrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open ParseBatchSort CellAddressCircuit VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {s m n C d k w J A W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Starting addresses for the geometry result ABI at frame words 6, 87, 64 and 65. -/
structure Bases where
  /-- Cable triples. -/
  cables : ℕ
  /-- Source and destination relative offsets. -/
  ends : ℕ
  /-- Canonical supplied sizes. -/
  supplied : ℕ
  /-- Scratch counters initialized to zero. -/
  counters : ℕ
  /-- Private original-site placement pairs. -/
  privatePairs : ℕ
  /-- Live grouped-port placement pairs. -/
  livePairs : ℕ

/-- All addresses are public offsets from the output allocation. -/
def bases (origin m C J : ℕ) : Bases :=
  let ends := origin+m*3
  let sizes := ends+m*2
  let counters := sizes+C
  let pp := counters+C
  ⟨origin,ends,sizes,counters,pp,pp+J*2⟩

/-- Values exported by the complete public geometry program at its actual native addresses. -/
structure Image (old : Fin J → Fin s) (ports : Fin A → Fin n) (x : σ → Bool) (origin : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Original cable order and normalized columns. -/
  cable : ∀ (i : Fin m) (c : Fin 3), mem (origin+i.val*3+c.val) = CableTriples.get (CableTriples.row F x i) c
  /-- The routing suffix's explicit physical word addressing. -/
  columns : ∀ (i : Column m C J A), mem ((bases origin m C J).ends+(order i).val) = entry F old ports x i

variable {F} {old : Fin J → Fin s} {ports : Fin A → Fin n} {x : σ → Bool} {origin : ℕ} {mem : ℕ → ℕ}
    (h : Image F old ports x origin mem)

private def endColumn (i : Fin m) (c : Fin 2) : Column m C J A := .inl (.inl (.inl (.inl (i,c))))
private def sizeColumn (c : Fin C) : Column m C J A := .inl (.inl (.inl (.inr c)))
private def countColumn (c : Fin C) : Column m C J A := .inl (.inl (.inr c))
private def privateColumn (j : Fin J) (c : Fin 2) : Column m C J A := .inl (.inr (j,c))
private def liveColumn (j : Fin A) (c : Fin 2) : Column m C J A := .inr (j,c)

include h

/-- The two source/destination slots for the cell-host scatter are in frame 87. -/
theorem Image.endAt (i : Fin m) (c : Fin 2) :
    mem ((bases origin m C J).ends+i.val*2+c.val) = value fun j =>
      (SuppliedOffsets.frame F).eval x (.inl (endpoint i c),j) := by
  have h' := h.columns (endColumn i c)
  change mem ((bases origin m C J).ends+(c.val+2*i.val)) = _ at h'
  simpa only [endColumn,entry,Nat.add_assoc,Nat.mul_comm i.val 2,Nat.add_comm c.val] using h'

/-- The total words immediately after the endpoint array provide the canonical supplied sizes. -/
theorem Image.suppliedAt (c : Fin C) :
    mem ((bases origin m C J).supplied+c.val) = value fun j => (SuppliedOffsets.frame F).eval x (.inr c,j) := by
  have h' := h.columns (sizeColumn c)
  change mem (origin+m*3+(m*2+c.val)) = _ at h'
  simpa only [sizeColumn,entry,bases,Nat.add_assoc] using h'

/-- The real prefix pass starts with a zero counter in every cell. -/
theorem Image.counterAt (c : Fin C) : mem ((bases origin m C J).counters+c.val) = 0 := by
  have h' := h.columns (countColumn c)
  change mem (origin+m*3+(m*2+C+c.val)) = 0 at h'
  simpa only [bases,Nat.add_assoc] using h'

/-- Initial private rows contain the current owner of each retained original site. -/
theorem Image.privateAt (i : Fin J) :
    Directory.ISA.placement mem (bases origin m C J).privatePairs i = ((data F x).owner (old i),0) := by
  have a := h.columns (privateColumn i 0)
  have b := h.columns (privateColumn i 1)
  change mem (origin+m*3+(m*2+C+C+(0+2*i.val))) = (data F x).owner (old i) at a
  change mem (origin+m*3+(m*2+C+C+(1+2*i.val))) = 0 at b
  exact Prod.ext (by simpa only [bases,Directory.ISA.placement,Nat.zero_add,Nat.mul_comm i.val 2,Nat.add_assoc] using a)
    (by simpa only [bases,Directory.ISA.placement,Nat.mul_comm i.val 2,Nat.add_comm 1,Nat.add_assoc] using b)

/-- A live pair directly addresses its surviving named grouped port in the final cell. -/
theorem Image.liveAt (i : Fin A) :
    Directory.ISA.placement mem (bases origin m C J).livePairs i =
      ((data F x).loc (.inr (ports i)),value fun j => (SuppliedOffsets.frame F).eval x (.inl (.inr (ports i)),j)) := by
  have a := h.columns (liveColumn i 0)
  have b := h.columns (liveColumn i 1)
  change mem (origin+m*3+(m*2+C+C+J*2+(0+2*i.val))) = (data F x).loc (.inr (ports i)) at a
  change mem (origin+m*3+(m*2+C+C+J*2+(1+2*i.val))) = value (fun j => (SuppliedOffsets.frame F).eval x (.inl (.inr (ports i)),j)) at b
  exact Prod.ext (by simpa only [bases,Directory.ISA.placement,Nat.zero_add,Nat.mul_comm i.val 2,Nat.add_assoc] using a)
    (by simpa only [bases,Directory.ISA.placement,Nat.mul_comm i.val 2,Nat.add_comm 1,Nat.add_assoc] using b)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingExport.lean
section

/-! # Native execution exporting the routing and placement arrays

A single return of the geometry decoder supplies all addressed cable, endpoint,
supplied-count, private counter, and placement arrays, in their native word ABI.
The public frame and other inputs preceding the geometry allocation survive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open RoutingISA GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort CellAddressCircuit

variable {s m n C d k w J A o u W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- The actual geometry ISA reconstructs all routing outputs and leaves the base/count
frame words below its allocation unchanged. No arrays are supplied by an oracle. -/
theorem export_runs (hk : k ≤ w) (width : w ≤ W) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : VerifierNetwork.Frame σ (Outputs o w)) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s0 : Bank W) (m0 : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let t := compile (full F hk old ports rest) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m0 f st L P l base start src t x →
    rest.eval input (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s0 m0 es z mz ∧
      traceCost es ≤ GeometryAdvice.cost W u t.size (m*3+(count m C J A+o)) w ∧
      Image F old ports input l.dest (readings mz) ∧
      (∀ i : Fin o, mz (l.dest+m*3+count m C J A+i.val) = word W (value fun j => rest.eval input (.inl (i,j)))) ∧
      ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m0 addr := by
  intro t input place physical valid
  let p := CableTriples.frame F hk (le_refl w)
  let e := tail F hk old ports
  let q := GeometryOutput.prepend e rest
  obtain ⟨es,z,mz,run,ct,first,next,preserve⟩ := GeometryOutput.prefix_runs pub mac s0 m0 f st L P l
    base start src p q pins x fit space place physical ((GeometryOutput.prepend_valid e rest input).trans valid)
  have convert (v : Fin w → Bool) : (word W (value v)).val = value v :=
    word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width))
  refine ⟨es,z,mz,run,ct,⟨?_,?_⟩,?_,preserve⟩
  · intro i c
    have a := first (CableTriples.index i c)
    have hc := (congrArg Fin.val a).trans (convert _)
    rw [CableTriples.index_val] at hc
    exact (by simpa only [readings,Nat.add_assoc] using hc.trans (CableTriples.frame_value F hk le_rfl input i c))
  · intro col
    have a := next ((order col).castAdd o)
    simp only [q,GeometryOutput.prepend_first,Fin.val_castAdd] at a
    exact ((congrArg Fin.val a).trans (convert _)).trans (tail_value F hk old ports input col)
  · intro i
    have a := next (Fin.natAdd (count m C J A) i)
    simpa only [q,GeometryOutput.prepend_rest,Fin.val_natAdd,Nat.add_assoc] using a

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingPrivateViews.lean
section

/-! # The real private assignment extent and original site staging addresses

The caller's remaining output array starts after the live placement pairs.
Its first words can provide the private assignment length per cell, followed
by the staging base of every original box and the internal-wire length per
cell. These references use the same physical address scan as cable offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit CellAddressViews CellAddressPhysical Crossing ParseBatchSort
open GeometryFrameEncoding VPVNP.VerifierNetwork

variable {s m n C d k w J A o : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Stable markers and sites to feed the owned-cell and original-box row producers. -/
noncomputable def privateViews (old : Fin J → Fin s) : Frame σ (Fin (C+(J+C)) × Fin w) :=
  (CellAddressViews.frame F).select fun q =>
    (Fin.addCases (fun c => .inr (.inr (1,c)))
      (Fin.addCases (fun i => .inr (.inl (old i))) (fun c => .inr (.inr (0,c)))) q.1,q.2)

/-- Appending these views leaves the geometry validity check and all subsequent words accessible. -/
noncomputable def withPrivateViews (old : Fin J → Fin s) (rest : Frame σ (Outputs o w)) :
    Frame σ (Outputs ((C+(J+C))+o) w) := GeometryOutput.prepend (privateViews F old) rest

/-- Only references to the address scan are selected. -/
theorem privateViews_size (old : Fin J → Fin s) : (privateViews F old).size = (CellAddressViews.frame F).size := rfl

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (net : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+
  CellAddresses.suppliedSize N cell c < 2^w)

include net fit

/-- The first appended array is the full private region length of each true cell,
used by the compact cell-call initializer. -/
theorem privateViews_wires (old : Fin J → Fin s) (c : Fin C) :
    value (fun j => (privateViews F old).eval x (c.castAdd (J+C),j)) =
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux := by
  simpa [privateViews] using marker_value N cell aux siteID edgeID portID F net fit c 1

/-- The second array is the absolute staging base of each retained original box. -/
theorem privateViews_site (old : Fin J → N.Site) (i : Fin J) :
    value (fun j => (privateViews F (siteID ∘ old)).eval x (Fin.natAdd C (i.castAdd C),j)) =
      CellAddresses.siteBase N cell (cell (old i)) siteID aux ⟨old i,rfl⟩ := by
  simpa [privateViews] using site_value N cell aux siteID edgeID portID F net fit (old i)

/-- The final marker array is the start of site staging after the internal cable guesses. -/
theorem privateViews_internal (old : Fin J → Fin s) (c : Fin C) :
    value (fun j => (privateViews F old).eval x (Fin.natAdd C (Fin.natAdd J c),j)) =
      CellAddresses.guessedSize N cell c := by
  simpa [privateViews] using marker_value N cell aux siteID edgeID portID F net fit c 0

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingCost.lean
section

/-! # Sparse public cost of all routing, placement, and owned-cell output wires

The three batched table operations and their sorts use the sparse physical row
capacities. The extra cost is linear in that capacity, times a cubic polynomial
in the pointer and word lengths. No bit-expanded cable directory is scanned.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit CellAddressViews GeometryFrameEncoding VPVNP.VerifierNetwork
open scoped Classical

variable {s m n C d k w J A o L R : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private theorem lookup_poly {x y z : ℕ} (hx : x ≤ L) (hy : y ≤ L) (hz : z ≤ L) :
    ((x+1+y)+((y+z)+1+x)+z^2*(24*((y+z)+1+x)+1)+y*(60*x+16*y+33)+z^2*(24*(y+z)+1)) ≤
      500*(L+1)^3 := by
  calc
    _ ≤ ((L+1+L)+((L+L)+1+L)+L^2*(24*((L+L)+1+L)+1)+L*(60*L+16*L+33)+L^2*(24*(L+L)+1)) := by gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]

private theorem sort_poly {x y z : ℕ} (hx : x ≤ L) (hy : y ≤ L) (hz : z ≤ L) :
    ((x+y)*(30*x+8)+((y+z)+1+x)+z^2*(24*((y+z)+1+x)+1)+y*(60*x+40*y+63)+z^2*(24*(y+z)+1)) ≤
      500*(L+1)^3 := by
  calc
    _ ≤ ((L+L)*(30*L+8)+((L+L)+1+L)+L^2*(24*((L+L)+1+L)+1)+L*(60*L+40*L+63)+L^2*(24*(L+L)+1)) := by gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]

private theorem padded {x : ℕ} (h : x ≤ R) (pos : 0 < R) : 2^(Nat.clog 2 x) ≤ 2*R := by
  by_cases hx : x=0
  · subst x; simp; omega
  · exact (TeamSorting.padding_lt_twice (Nat.pos_of_ne_zero hx)).le.trans (by omega)

set_option maxHeartbeats 500000 in
/-- Explicit joint bound for the real output frame, including extra original-box
and cell marker rows. R bounds the sum of static site, edge, cell, port and original
row capacities; L bounds the largest word width and the binary sorting logarithm. -/
theorem full_size_le (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : Frame σ (Outputs o w)) (rows : 1+CellAddressCircuit.count s m n C+J+A ≤ R)
    (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    (full F hk old ports (withPrivateViews F old rest)).size ≤ rest.size + 15000*R*(L+1)^3 := by
  obtain ⟨hd,hk',hw,log⟩ := widths
  let unit := R*(L+1)^3
  have baseRows : 1+(((m+C)+(s+C))+(((m+m)+n)+C))+J+A ≤ R := rows
  have p : 0 < R := by omega
  have lrows : s+(m+m+n) ≤ R := by omega
  have arows : CellAddressCircuit.count s m n C ≤ R := by omega
  have qrows : C+(m+m+n) ≤ R := by omega
  have logBound (x : ℕ) (hx : x ≤ R) := (Nat.clog_mono_right 2 hx).trans log
  have label : labelBound s m n d k ≤ 1000*unit := by
    unfold labelBound
    exact (Nat.mul_le_mul (padded lrows p) (lookup_poly hd hk' (logBound _ lrows))).trans (by dsimp [unit]; ring_nf; rfl)
  have address : gateBound s m n C d k w ≤ 2001*unit := by
    have part := Nat.mul_le_mul (padded arows p) (sort_poly hk' hw (logBound _ arows))
    have part' : 2*R*(500*(L+1)^3) = 1000*unit := by unfold unit; ring
    have up : 1 ≤ unit := Nat.mul_pos p (by positivity : 0 < (L+1)^3)
    dsimp only [gateBound]
    rw [part'] at part
    omega
  have source := CellAddressViews.frame_size F
  simp only [View,End,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at source
  have viewRows : m+m+n+(s+3*C) ≤ R := by omega
  have poly₁ : w*(60*k+16) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 60*k+16 ≤ 60*L+16)).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have viewCost := Nat.mul_le_mul viewRows poly₁
  have scale (c : ℕ) : R*(c*(L+1)^3) = c*unit := by unfold unit; ring
  rw [scale] at viewCost
  have src : (CellAddressViews.frame F).size ≤ 3101*unit := by
    rw [Nat.mul_assoc (m+m+n+(s+3*C))] at source
    omega
  have lab := (labels_size F).trans label
  have off := SuppliedOffsets.frame_size F
  have qt := Nat.mul_le_mul (padded qrows p) (lookup_poly hk' hw (logBound _ qrows))
  have qr : 2*R*(500*(L+1)^3) = 1000*unit := by unfold unit; ring
  rw [qr] at qt
  have sub : w*(100*(w+1)) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 100*(w+1) ≤ 100*(L+1))).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have qc := Nat.mul_le_mul (show m+m+n+C ≤ R by omega) sub
  rw [scale] at qc
  have offsets : (SuppliedOffsets.frame F).size ≤ 5201*unit := by
    dsimp only at off
    rw [Nat.mul_assoc (m+m+n+C)] at off
    omega
  have ft := tail_size F hk old ports
  have tw : count m C J A ≤ 2*R := by unfold count; omega
  have oneWord : w ≤ (L+1)^3 := by nlinarith only [hw,Nat.zero_le (L^2),Nat.zero_le (L^3)]
  have bits := Nat.mul_le_mul tw oneWord
  have two : 2*R*(L+1)^3 = 2*unit := by unfold unit; ring
  rw [two] at bits
  have cb := CableTriples.frame_size F hk (le_refl w)
  have cm : m*3 ≤ R := by omega
  have per : w*(30*k+30*w+11) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 30*k+30*w+11 ≤ 60*L+11)).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have cc := Nat.mul_le_mul cm per
  rw [scale] at cc
  rw [Nat.mul_assoc (m*3)] at cb
  simp only [full,withPrivateViews,GeometryOutput.prepend_size,privateViews_size]
  rw [show 15000*R*(L+1)^3 = 15000*unit by unfold unit; ring]
  omega

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingHeaders.lean
section

/-! # Frame fields for the routing result arrays

The public initialization table supplies fields 6, 7 and 11. The extended
literal header installs 64, 65 and 87, which point directly into the geometry
result. Other stage-specific fields can be selected independently.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- ABI entries for cable rows, private/live placements, and supplied wire offsets. -/
structure Header (head origin m C J : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Cable triples start at the geometry result. -/
  cables : mem (head+6) = origin
  /-- Sparse edge capacity includes hole slots. -/
  edges : mem (head+7) = m
  /-- Native cell ordinals range up to this count. -/
  cells : mem (head+11) = C
  /-- The private pairs are overwritten in place by the private prefix stage. -/
  privatePairs : mem (head+64) = (bases origin m C J).privatePairs
  /-- Live pairs already carry their final supplied offsets. -/
  livePairs : mem (head+65) = (bases origin m C J).livePairs
  /-- The cable source/destination supplied offsets follow the triples. -/
  ends : mem (head+87) = (bases origin m C J).ends

/-- Native boot copies public argument j+1 into frame slot j. -/
def core {W : ℕ} (other : Arg → Word W) (origin m C : ℕ) (i : Arg) : Word W :=
  match i.val with
  | 7 => word W origin
  | 8 => word W m
  | 12 => word W C
  | _ => other i

/-- The three array pointers carried in the 81-word extended header. -/
def extension {W : ℕ} (other : Fin 81 → Word W) (origin m C J : ℕ) (i : Fin 81) : Word W :=
  let h := bases origin m C J
  match i.val+31 with
  | 64 => word W h.privatePairs
  | 65 => word W h.livePairs
  | 87 => word W h.ends
  | _ => other i

/-- Inputs of the other native stages can be selected independently. -/
theorem extension_other {W : ℕ} (other : Fin 81 → Word W) (origin m C J : ℕ) (i : Fin 81)
    (outside : i.val+31 ∉ [64,65,87]) : extension other origin m C J i = other i := by
  unfold extension
  split <;> simp_all

/-- Read the routing header directly from the physical boot and extended-frame installer images. -/
theorem installed_header {W : ℕ} (pub : Arg → Word W) (ext : Fin 81 → Word W) (before : Memory W)
    (origin m C J : ℕ) (room : (bases origin m C J).livePairs < 2^W) :
    let args := core pub origin m C
    let mem := ExtendedFrame.installed (bootMemory args before 31) (args 0).val (extension ext origin m C J)
    Header (args 0).val origin m C J (readings mem) := by
  intro args mem
  have coreAt (i : Fin 31) : mem ((args 0).val+i.val) = args ⟨i.val+1,by omega⟩ := by
    have outside : (args 0).val+i.val < (args 0).val+31 := by have := i.isLt; omega
    rw [show mem ((args 0).val+i.val) = bootMemory args before 31 ((args 0).val+i.val) from
      ExtendedFrame.installed_outside _ _ _ _ (Or.inl outside)]
    simp [bootMemory,i.isLt]
  have extAt (j : Fin 81) : mem ((args 0).val+31+j.val) = extension ext origin m C J j :=
    ExtendedFrame.installed_at ..
  have v1 := congrArg Fin.val (coreAt 6)
  have v2 := congrArg Fin.val (coreAt 7)
  have v3 := congrArg Fin.val (coreAt 11)
  have v4 := congrArg Fin.val (extAt 33)
  have v5 := congrArg Fin.val (extAt 34)
  have v6 := congrArg Fin.val (extAt 56)
  dsimp only [bases] at room
  constructor
  · exact v1.trans (word_val _ _ (by omega))
  · exact v2.trans (word_val _ _ (by omega))
  · exact v3.trans (word_val _ _ (by omega))
  · simpa only [readings,Nat.add_assoc,show 31+(33 : Fin 81).val = 64 by decide] using v4.trans (word_val _ _ (by dsimp [bases]; omega))
  · simpa only [readings,Nat.add_assoc,show 31+(34 : Fin 81).val = 65 by decide] using v5.trans (word_val _ _ room)
  · simpa only [readings,Nat.add_assoc,show 31+(56 : Fin 81).val = 87 by decide] using v6.trans (word_val _ _ (by dsimp [bases]; omega))

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingOwnedArrays.lean
section

/-! # Native original-box and owned-cell operands following the live placement rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressPhysical CellAddresses GeometryFrameEncoding
open VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA DiagonalResidueRAM ParseBatchSort

variable {D s m n C d k w J A o W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include net fit

/-- Every appended field occupies the address read by the original-box and owned-cell
native row producers. The output hypothesis is the remaining word array from export_runs. -/
theorem owned_words (old : Fin J → N.Site) (rest : Frame σ (Outputs o w)) (origin : ℕ) (mz : Memory W)
    (width : w ≤ W) (out : ∀ i : Fin ((C+(J+C))+o), mz (origin+m*3+count m C J A+i.val) =
      word W (value fun j => (withPrivateViews F (siteID ∘ old) rest).eval x (.inl (i,j)))) :
    let first := (bases origin m C J).livePairs+2*A
    (∀ c : Fin C, readings mz (first+c.val) = guessedSize N cell c+siteSize N cell c aux) ∧
    (∀ i : Fin J, readings mz (first+C+i.val) = siteBase N cell (cell (old i)) siteID aux ⟨old i,rfl⟩) ∧
      ∀ c : Fin C, readings mz (first+C+J+c.val) = guessedSize N cell c := by
  intro first
  have val (i : Fin (C+(J+C))) : readings mz (first+i.val) =
      value (fun j => (privateViews F (siteID ∘ old)).eval x (i,j)) := by
    have raw := out (i.castAdd o)
    simp only [withPrivateViews,GeometryOutput.prepend_first,Fin.val_castAdd] at raw
    have exactWord := (congrArg Fin.val raw).trans
      (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) width)))
    change (mz (first+i.val)).val = _
    have start : first = origin+m*3+count m C J A := by dsimp [first,bases,count]; omega
    rwa [start]
  refine ⟨fun c => ?_,fun i => ?_,fun c => ?_⟩
  · exact (val (c.castAdd (J+C))).trans (privateViews_wires F N cell aux siteID edgeID portID net fit _ c)
  · simpa only [Fin.val_natAdd,Fin.val_castAdd,Nat.add_assoc] using
      (val (Fin.natAdd C (i.castAdd C))).trans (privateViews_site F N cell aux siteID edgeID portID net fit old i)
  · simpa only [Fin.val_natAdd,Nat.add_assoc] using
      (val (Fin.natAdd C (Fin.natAdd J c))).trans (privateViews_internal F N cell aux siteID edgeID portID net fit _ c)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingPlaced.lean
section

/-! # The native geometry arrays supply the true cell-bank placement

Old descriptions and grouped ports are resolved by their retained sparse IDs.
The separate private prefix pass then places each description after supplied
words, the reserved report gap, and the earlier descriptions for the same cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
open private portKey from OAI.Computability.BorderVNP.PackedCellAddressScatter
open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include net code fit in
/-- The source directory of original sites is read at the current retained vertex.
The count row and the live placement are exact network-supplied positions. -/
theorem Image.placed (original : Fin J → N.Site) (live : Fin A → P) (origin : ℕ) (mem : ℕ → ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin mem) :
    (∀ j : Fin J, Directory.ISA.placement mem (bases origin m C J).privatePairs j =
      ((cell (original j)).val,0)) ∧
    (∀ c : Fin C, mem ((bases origin m C J).supplied+c.val) = suppliedSize N cell c) ∧
    (∀ c : Fin C, mem ((bases origin m C J).counters+c.val) = 0) ∧
    ∀ i : Fin A, let p := live i; let c := cell (N.attach p)
      Directory.ISA.placement mem (bases origin m C J).livePairs i =
        (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p,rfl⟩)) := by
  refine ⟨?_,?_,img.counterAt,?_⟩
  · intro j
    exact (img.privateAt j).trans (Prod.ext ((net.owner _).trans (code _)) rfl)
  · intro c
    exact (img.suppliedAt c).trans (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F net fit c)
  · intro i
    exact (img.liveAt i).trans (Prod.ext ((portKey N cell aux siteID edgeID portID F net _).trans (code _))
      (SuppliedOffsets.port_base N cell aux siteID edgeID portID F net fit _))

/-- The layout the fixed private-prefix program reads for these arrays. -/
def privateLayout (head origin m C J desc gap : ℕ) : PrivatePlacement.Layout :=
  ⟨head,(bases origin m C J).privatePairs,J,desc,C,m,(bases origin m C J).ends,gap⟩

/-- Its six public operands and indirect tail capacity are the installed frame fields. -/
theorem privateFields {head origin m C J desc gap : ℕ} {mem : ℕ → ℕ} (h : Header head origin m C J mem)
    (entries : mem (head+66) = J) (width : mem (head+69) = desc) (tail : mem (mem (head+92)+8) = gap) :
    (privateLayout head origin m C J desc gap).Fields mem :=
  ⟨⟨h.privatePairs,entries,width⟩,⟨h.ends,h.cells,h.edges⟩,tail⟩

/-- The computed current owners, counts and live offsets are exactly the inputs of
the proved native bank allocation, in the true team-major grouped-port order. -/
noncomputable def Image.networkPlacement (dir : Directory.Layout) (original : Fin dir.entries → N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P) (width : ∀ p, bits (live p) = dir.block)
    (head origin gap : ℕ) (before after : ℕ → ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before) {W : ℕ}
    (run : (privateLayout head origin m C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin m C dir.entries dir.description gap).Fits W before) :=
  let b := bases origin m C dir.entries
  let l := privateLayout head origin m C dir.entries dir.description gap
  let facts := img.placed N cell aux siteID edgeID portID F net code fit original (live ∘ finProdFinEquiv.symm) origin before
  Directory.PrivateBank.networkPlacement N cell edgeID portID dir l before after run room rfl rfl (cell ∘ original)
    (fun i => by
      change before (b.privatePairs+2*i.val) = (cell (original i)).val
      simpa only [Directory.ISA.placement,Nat.mul_comm i.val 2] using congrArg Prod.fst (facts.1 i))
    live width
    (fun c => by simpa only [l,privateLayout,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m] using facts.2.1 c)
    b.livePairs
    (by dsimp only [l,b,privateLayout,bases]; rw [Nat.mul_comm 2 dir.entries])
    (by dsimp only [l,b,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
        rw [Nat.mul_comm 2 m]; omega)
    (fun a => by
      let result (p : P) := ( (cell (N.attach p)).val,CellSlabs.start
        (suppliedRow N cell (cell (N.attach p)) edgeID portID) (suppliedWidth N cell (cell (N.attach p)))
        (.inr ⟨p,rfl⟩))
      have hp := facts.2.2.2 (finProdFinEquiv a)
      change Directory.ISA.placement before b.livePairs (finProdFinEquiv a).val =
        result (live (finProdFinEquiv.symm (finProdFinEquiv a))) at hp
      rw [Equiv.symm_apply_apply] at hp
      change Directory.ISA.placement before b.livePairs (a.1.val*dir.sites+a.2.val) = result (live a)
      simpa only [finProdFinEquiv_apply_val,Nat.mul_comm dir.sites,Nat.add_comm a.2.val] using hp)


end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingPrefix.lean
section

/-! # Executing the private-prefix pass on the emitted geometry words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (original : Fin J → N.Site) (live : Fin A → P)

private theorem prefix_le (owners : ℕ → ℕ) (desc i c : ℕ) : PrivatePlacement.prefixCounts owners desc i c ≤ i*desc := by
  unfold PrivatePlacement.prefixCounts
  calc
    _ ≤ ∑ _j ∈ Finset.range i, desc := Finset.sum_le_sum fun j _ => by split <;> omega
    _ = i*desc := by simp

include net code fit

/-- Numerical address room and the real emitted owners/counts imply every bounded-word
premise of the native placement loop. -/
theorem Image.privateFit {W : ℕ} (head origin desc gap : ℕ) (before : ℕ → ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin before)
    (headRoom : head+92 < 2^W) (control : before (head+92)+8 < 2^W)
    (arrayRoom : (bases origin m C J).livePairs < 2^W)
    (bankRoom : ∀ c, suppliedSize N cell c+gap+J*desc < 2^W) :
    (privateLayout head origin m C J desc gap).Fits W before := by
  let b := bases origin m C J
  let l := privateLayout head origin m C J desc gap
  have h := img.placed N cell aux siteID edgeID portID F net code fit original live origin before
  have owner (i : Fin J) : l.owner before i = (cell (original i)).val := by
    simpa only [l,privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 i.val] using
      congrArg Prod.fst (h.1 i)
  constructor
  case frame => exact headRoom
  case control => exact control
  case owners => intro i hi; rw [owner ⟨i,hi⟩]; exact Fin.isLt _
  case values =>
    intro i hi
    let p : Fin J := ⟨i,hi⟩
    let c := cell (original p)
    have a := owner p
    have total := h.2.1 c
    have initial : l.supplied = b.supplied := by dsimp [l,b,privateLayout,bases,PrivatePlacement.Layout.supplied]; omega
    have charge := bankRoom c
    have one := prefix_le (l.owner before) desc i c.val
    have bound := Nat.mul_le_mul_right desc (show i+1 ≤ J from hi)
    rw [Nat.add_mul,Nat.one_mul] at bound
    change before (l.supplied+l.owner before i)+gap+PrivatePlacement.prefixCounts (l.owner before) desc i (l.owner before i) < 2^W ∧
      PrivatePlacement.prefixCounts (l.owner before) desc i (l.owner before i)+desc < 2^W
    change l.owner before i = c.val at a
    rw [a,initial,total]
    omega
  all_goals dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied] at *
  all_goals omega

/-- Start at the real reconstructed word memory. The fixed prefix program returns
the true per-cell description placement with its linear tick charge. -/
theorem Image.private_run {W : ℕ} (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8)
    (s₀ : Bank W) (mz : Memory W) (origin desc gap : ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin (readings mz))
    (header : Header (pub 0).val origin m C J (readings mz))
    (entries : readings mz ((pub 0).val+66) = J) (descField : readings mz ((pub 0).val+69) = desc)
    (gapField : readings mz (readings mz ((pub 0).val+92)+8) = gap)
    (headRoom : (pub 0).val+92 < 2^W) (control : readings mz ((pub 0).val+92)+8 < 2^W)
    (arrayRoom : (bases origin m C J).livePairs < 2^W)
    (bankRoom : ∀ c, suppliedSize N cell c+gap+J*desc < 2^W) :
    let l := privateLayout (pub 0).val origin m C J desc gap
    BoundedRun pub mac PrivatePlacement.program s₀ mz (PrivatePlacement.setup.slots+(J*15+1))
      (fun z => l.Image (readings mz) J z.mem) := by
  intro l
  apply PrivatePlacement.run_program pub mac l s₀ mz
    (img.privateFit N cell aux siteID edgeID portID F net code fit original live (pub 0).val origin desc gap
      (readings mz) headRoom control arrayRoom bankRoom) rfl (privateFields header entries descField gapField)
  intro c hc
  simpa only [l,privateLayout,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m] using
    img.counterAt ⟨c,hc⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingTraffic.lean
section

/-! # Traffic of the native geometry, private-prefix, and demand-table stages

The private pass touches only its counters and slots. The directory pass then
publishes the exact positive rows. The sparse chooser on this memory therefore
uses the loads of the genuine crossed cables and grouped literal/pin deliveries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open BorderVNP.Cube Cube.LabelIndex Cube.Physical DiagonalResidueRAM ParseBatchSort
open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- Every cable word emitted by geometry survives the native private prefix pass. -/
theorem Image.cable_after_private {W : ℕ} (hk : k ≤ w) (wFit : w ≤ W) (old : Fin J → Fin s)
    (ports : Fin A → Fin n) (head origin desc gap : ℕ) (before : ℕ → ℕ) (mz : Memory W)
    (h : Image F old ports x origin before)
    (run : (privateLayout head origin m C J desc gap).Image before J (readings mz))
    (a : Fin (m*3)) : mz (origin+a.val) = word W (value fun j => (CableTriples.frame F hk le_rfl).eval x (a,j)) := by
  let u := finProdFinEquiv.symm a
  have ord : CableTriples.index u.1 u.2 = a := finProdFinEquiv.apply_symm_apply a
  have addr : a.val = u.1.val*3+u.2.val := (congrArg Fin.val ord).symm.trans (CableTriples.index_val ..)
  have preserve : readings mz (origin+a.val) = before (origin+a.val) := by
    apply run.outside
    · intro i hi
      dsimp [privateLayout,bases]
      have := a.isLt
      omega
    · left
      dsimp [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
      have := a.isLt
      omega
  apply Fin.ext
  rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) wFit))]
  calc
    _ = before (origin+a.val) := preserve
    _ = CableTriples.get (CableTriples.row F x u.1) u.2 := by simpa only [addr,Nat.add_assoc] using h.cable u.1 u.2
    _ = _ := by rw [←ord,CableTriples.frame_value]

/-- The real prefix and demand writers preserve the cable array and produce precisely
the incoming rows at their actual physical cells. -/
theorem after_private_placement {W : ℕ} (l : LabelIndex.Layout) (N : Network D P bits)
    (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
    (F : Fields s l.cableCount n l.cells d k w σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (hk : k ≤ w) (wFit : w ≤ W) (cells : 0 < l.cells)
    (dir : Directory.Layout) (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ k, bits (live k) = dir.block) (bound : dir.DestinationBounds)
    (head gap : ℕ) (before : ℕ → ℕ) (mz : Memory W) :
    let q := privateLayout head l.cables l.cableCount l.cells dir.entries dir.description gap
    let pairs := bases l.cables l.cableCount l.cells dir.entries
    let pp := Directory.ISA.placement (readings mz) q.raw
    let lp := Directory.ISA.placement (readings mz) pairs.livePairs
    let rows := dir.directory pp lp
    let mem := readings (Directory.ISA.publish mz head l.deliveries rows)
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x l.cables before →
    q.Image before dir.entries (readings mz) → q.Fits W before →
    rows.length = l.deliveryCount → head+9 < l.cables → head+9 < l.deliveries →
    (l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables) →
    (∀ i : Fin rows.length, ∀ a ∈ rows[i.val].words, a < 2^W) →
    ∃ recv : Fin rows.length → Fin l.cells, (∀ i, (recv i).val = rows[i.val].cell) ∧
      ∃ ep : Endpoints l mem, ∃ dataOrd : Fin rows.length ≃ Fin l.deliveryCount,
        MeanChoice.RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables l mem ep)
          (Equiv.refl _) ((CableTriples.wireOrd N cell edgeID).sumMap dataOrd.toEmbedding) := by
  intro q pairs pp lp rows mem h run room count headC headD sep rawFit
  let place := h.networkPlacement N cell aux siteID edgeID portID F net code fit dir original live width
    head l.cables gap before (readings mz) run room
  have legal (key : dir.DestinationKey) : (dir.keyPlacement pp lp key).1 < l.cells := by
    have eq := congrArg Prod.fst (place.entry key)
    exact eq ▸ Fin.isLt _
  have cable := h.cable_after_private F hk wFit _ _ head l.cables dir.description gap before mz run
  obtain ⟨ep,chosen⟩ := CableTriples.published_placement N l cell aux siteID edgeID portID F hk le_rfl wFit
    net code cells mz head cable dir pp lp bound legal count headC headD sep rawFit
  exact ⟨_,fun _ => rfl,ep,finCongr count,chosen⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingChooserHeader.lean
section

/-! # The sparse chooser decodes its actual frame after the two placement passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Cube.LabelIndex

/-- The private placement writes after the cable triples, so it preserves the
public frame and the entire triple array at their original addresses. -/
theorem private_before_ends {head origin m C J desc gap i : ℕ} {before after : ℕ → ℕ}
    (run : (privateLayout head origin m C J desc gap).Image before i after) (a : ℕ)
    (lt : a < (bases origin m C J).ends) : after a = before a := by
  apply run.outside
  · intro j _
    dsimp [privateLayout,bases] at *
    omega
  · left
    dsimp [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied] at *
    omega

/-- Frame 6 is the actual geometry result, 7 the full physical cable count, 8 the
demand base, 9 its populated length, and 11 the true cell count after publication. -/
theorem chooser_header {W head origin m C J desc gap base : ℕ} (before : ℕ → ℕ)
    (after : Memory W) (rows : List Directory.Row) (initial : Header head origin m C J before)
    (f8 : before (head+8) = base) (headGeom : head+11 < origin) (headDemand : head+11 < base)
    (run : (privateLayout head origin m C J desc gap).Image before J (readings after))
    (fit : rows.length < 2^W) :
    let mem := readings (Directory.ISA.publish after head base rows)
    let l := Cube.LabelIndex.layout head mem
    l.cables = origin ∧ l.cableCount = m ∧ l.deliveries = base ∧
      l.deliveryCount = rows.length ∧ l.cells = C := by
  intro mem l
  have kept (i : ℕ) (hi : i ≤ 11) (ne : i ≠ 9) : mem (head+i) = before (head+i) := by
    have d := CableTriples.published_outside after head base rows (head+i) (by omega) (Or.inl (by omega))
    have p := private_before_ends run (head+i) (by dsimp [bases]; omega)
    exact (congrArg Fin.val d).trans p
  have cnt := (Directory.ISA.publish_read after head base rows (by omega)).1
  exact ⟨(kept 6 (by decide) (by decide)).trans initial.cables,
    (kept 7 (by decide) (by decide)).trans initial.edges,
    (kept 8 (by decide) (by decide)).trans f8,(congrArg Fin.val cnt).trans (word_val _ _ fit),
    (kept 11 (by decide) (by decide)).trans initial.cells⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingTeamAgreement.lean
section

/-! # Agreement of the positive delivery directories reconstructed on different teams

The current-team RAM can contain arbitrary unrelated words. Only actual
occupied private/live placement keys are relevant to the populated directory.
Their owners and within-cell offsets come from the same numbered network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open private slot_exists width_eq from OAI.Computability.BorderVNP.PackedDirectoryEval

/-- The original processor, field, source offset and width of a candidate are
independent of the RAM values read by the placement tables. -/
private theorem source_parts (d : Layout) (p l p' l' : ℕ → ℕ × ℕ) (i : ℕ) :
    let a := d.row p l i
    let b := d.row p' l' i
    (a.team,a.processor,a.field,a.offset,a.width) = (b.team,b.processor,b.field,b.offset,b.width) := by
  simp only [Layout.row]
  split <;> rfl

/-- The ordered compact row lists agree as soon as all genuine destination
keys agree, including runs where unused final-slice reads differ. -/
theorem Layout.directory_congr_keys (d : Layout) (p l p' l' : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (keys : ∀ k, d.keyPlacement p l k = d.keyPlacement p' l' k) :
    d.directory p l = d.directory p' l' := by
  let z : ℕ → ℕ × ℕ := fun _ => (0,0)
  let positive (i : ℕ) := decide (0 < (d.row z z i).width)
  have same (pp lp : ℕ → ℕ × ℕ) : (fun (r : Row) => decide (0 < r.width)) ∘ d.row pp lp = positive := by
    funext j
    exact congrArg (fun w => decide (0<w)) (width_eq d pp lp j)
  simp only [Layout.directory,List.filter_map,same]
  apply List.map_congr_left
  intro i hi
  obtain ⟨range,h⟩ := List.mem_filter.mp hi
  have inRange := List.mem_range.mp range
  have nonzero : 0 < (d.row z z i).width := of_decide_eq_true h
  obtain ⟨k,_,occ⟩ := slot_exists d bounds ⟨i,inRange⟩ 0 nonzero
  obtain ⟨hc,hs⟩ := occ p l
  obtain ⟨hc',hs'⟩ := occ p' l'
  have cell : (d.row p l i).cell = (d.row p' l' i).cell := hc.trans ((congrArg Prod.fst (keys k.1)).trans hc'.symm)
  have slot : (d.row p l i).slot = (d.row p' l' i).slot := by
    simpa only [Nat.add_zero] using hs.trans ((congrArg (fun v : ℕ × ℕ => v.2+k.2.val) (keys k.1)).trans hs'.symm)
  have src := source_parts d p l p' l' i
  generalize d.row p l i = a at src cell slot ⊢
  generalize d.row p' l' i = b at src cell slot ⊢
  cases a
  cases b
  simpa only [Row.mk.injEq,Prod.mk.injEq] using
    (show _ from by simp only [Prod.mk.injEq] at src; exact ⟨src.1,src.2.1,src.2.2.1,src.2.2.2.1,cell,slot,src.2.2.2.2⟩)

end Packing.Directory

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D s m n C d k w W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ]

/-- Two actual private placement returns yield the same seven-word directory
at the same selected external network, irrespective of their physical origins. -/
theorem common_directory (dir : Directory.Layout) (bounds : dir.DestinationBounds)
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n C d k w σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ i, bits (live i) = dir.block) (gap : ℕ) (head origin : Bool → ℕ) (before after : Bool → ℕ → ℕ)
    (image : ∀ i, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x (origin i) (before i))
    (run : ∀ i, (privateLayout (head i) (origin i) m C dir.entries dir.description gap).Image
      (before i) dir.entries (after i))
    (room : ∀ i, (privateLayout (head i) (origin i) m C dir.entries dir.description gap).Fits W (before i)) :
    let p i := Directory.ISA.placement (after i) (bases (origin i) m C dir.entries).privatePairs
    let l i := Directory.ISA.placement (after i) (bases (origin i) m C dir.entries).livePairs
    dir.directory (p false) (l false) = dir.directory (p true) (l true) := by
  intro p l
  let place (i : Bool) := (image i).networkPlacement N cell aux siteID edgeID portID F net code fit dir original live
    width (head i) (origin i) gap (before i) (after i) (run i) (room i)
  exact dir.directory_congr_keys (p false) (l false) (p true) (l true) bounds
    (fun a => ((place false).entry a).trans ((place true).entry a).symm)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingOccupiedOffsets.lean
section

/-! # Receiving offsets from the physical private-placement return

The private table stores the checked original cell owner and its prefix of earlier
descriptions. The live table stores the exact offset in the cell's supplied bank. The
same public bound therefore controls every meaningful operand of the native directory
pass, including when multiple old sites move to one cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
open scoped Classical


variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ]

set_option maxHeartbeats 1200000 in
/-- All native occupied slot words satisfy the actual cell-bank capacity. No bound
is imposed on values of unrelated RAM words outside these two arrays. -/
theorem Image.occupied_offsets (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n C d k w σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (original : Fin J → N.Site) (live : Fin A → P)
    (head origin desc gap extent : ℕ) (before after : ℕ → ℕ)
    (h : Image F (siteID ∘ original) (portID ∘ live) x origin before)
    (run : (privateLayout head origin m C J desc gap).Image before J after)
    (cap : ∀ c, suppliedSize N cell c+gap+J*desc ≤ extent) :
    let b := bases origin m C J
    (∀ j < J, (Directory.ISA.placement after b.privatePairs j).2 ≤ extent) ∧
      ∀ a < A, (Directory.ISA.placement after b.livePairs a).2 ≤ extent := by
  intro b
  let q := privateLayout head origin m C J desc gap
  have facts := h.placed N cell aux siteID edgeID portID F net code fit original live origin before
  constructor
  · intro j hj
    let i : Fin J := ⟨j,hj⟩
    let c := cell (original i)
    have owner : q.owner before j = c.val := by
      simpa only [q,privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 j]
        using congrArg Prod.fst (facts.1 i)
    have counts := facts.2.1 c
    have sup : q.supplied = b.supplied := by dsimp [b,q,privateLayout,bases,PrivatePlacement.Layout.supplied]; omega
    have val := run.slots j hj
    change after (q.raw+2*j+1) = before (q.supplied+q.owner before j)+gap+
      PrivatePlacement.prefixCounts (q.owner before) desc j (q.owner before j) at val
    rw [owner,sup,counts] at val
    have earlier := (prefix_le (q.owner before) desc j c.val).trans (Nat.mul_le_mul_right desc hj.le)
    change after (q.raw+j*2+1) ≤ extent
    rw [Nat.mul_comm j 2,val]
    exact (Nat.add_le_add_left earlier _).trans (cap c)
  · intro a ha
    let i : Fin A := ⟨a,ha⟩
    let p := live i
    let c := cell (N.attach p)
    have beforeSlot := congrArg Prod.snd (facts.2.2.2 i)
    have same := run.outside (b.livePairs+a*2+1)
      (fun j hj => by dsimp [b,privateLayout,bases]; omega)
      (Or.inr (by dsimp [b,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
    have bound := CellSlabs.end_le_capacity (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
      (Sum.inr ⟨p,rfl⟩)
    let port : Supplied N cell c := .inr ⟨p,rfl⟩
    let pos := CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) port
    have bound' : pos + suppliedWidth N cell c port ≤ suppliedSize N cell c := by
      unfold suppliedSize
      convert! bound using 1
      congr 2
      exact Subsingleton.elim _ _
    change after (b.livePairs+a*2+1) ≤ extent
    change before (b.livePairs+a*2+1) = pos at beforeSlot
    rw [same,beforeSlot]
    exact (Nat.le_add_right ..).trans (bound'.trans (by have := cap c; omega))

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDirectoryIncoming.lean
section

/-! # Incoming data bits at each actual packed cell

A populated row of the seven-word directory uses a subinterval of a private description or
a live site word. Its source processor and offset can be recovered from that word and lane.
Consequently the incident widths can be charged once to retained private boxes and attached
external intervals. The reserved gap in the native address space carries no incoming bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Crossing Shortening Finset
open scoped Classical
open private rawBit_injective from OAI.Computability.BorderVNP.PackedDirectoryEval

private theorem embedded_sum_le {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J) (f : J → ℕ) :
    ∑ i, f (e i) ≤ ∑ j, f j := by
  rw [← Finset.sum_map univ e f]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem sum_lanes {I : Type*} [Fintype I] (width : I → ℕ) (test : I → Prop) [DecidablePred test] :
    (∑ b : (i : I) × Fin (width i), if test b.1 then 1 else 0) = testedWidth width test := by
  rw [Fintype.sum_sigma, testedWidth]
  apply sum_congr rfl
  intro i _
  by_cases hi : test i <;> simp [hi]

/-- Even when a destination description or live word straddles several processors, each
of its lanes can be counted at most once by the compact delivery directory. -/
theorem Layout.populated_incoming (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (c : ℕ) :
    testedWidth (fun i : Fin (d.directory pp lp).length => (d.directory pp lp)[i.val].width)
        (fun i => (d.directory pp lp)[i.val].cell = c) ≤
      (∑ j : Fin d.entries, if (pp j.val).1 = c then d.description else 0) +
      ∑ a : Fin d.teams × Fin d.sites, if (lp (a.1.val*d.sites+a.2.val)).1 = c then d.block else 0 := by
  let toSlot : d.PopulatedBit pp lp ↪ d.DestinationSlot :=
    ⟨d.destinationKey pp lp bounds ∘ d.rawBit pp lp,
      (d.destinationKey_injective pp lp bounds).comp (rawBit_injective d pp lp)⟩
  have owner (b : d.PopulatedBit pp lp) :
      (d.directory pp lp)[b.1.val].cell = (d.keyPlacement pp lp (toSlot b).1).1 :=
    (congrArg Row.cell (d.populatedRow pp lp b.1)).trans
      (d.destinationKey_placement pp lp bounds (d.rawBit pp lp b)).1
  rw [←sum_lanes]
  simp_rw [owner]
  have bound := embedded_sum_le toSlot (fun b => if (d.keyPlacement pp lp b.1).1 = c then 1 else 0)
  rw [sum_lanes d.keyWidth (fun k => (d.keyPlacement pp lp k).1 = c),testedWidth,
    Fintype.sum_sum_type] at bound
  refine bound.trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · apply sum_congr rfl
    intro j _
    by_cases h : (pp j.val).1 = c <;> simp [Layout.keyPlacement,Layout.keyWidth,h]
  · apply sum_congr rfl
    intro a _
    by_cases h : (lp (a.1.val*d.sites+a.2.val)).1 = c <;> simp [Layout.keyPlacement,Layout.keyWidth,h]

/-- The native destination widths fit the receiving cell's retained payloads and physical
free port widths. Both injections are used, since distinct descriptions and distinct live
words may have the same cell owner. -/
theorem Layout.incoming_le_records {D C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (d : Layout) (N : Network D P bits) (cell : N.Site → Fin C) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (old : Fin d.entries ↪ N.Site)
    (live : (Fin d.teams × Fin d.sites) ↪ P) (prior payload : N.Site → ℕ)
    (desc : ∀ j, d.description ≤ payload (old j)) (block : ∀ a, bits (live a) = d.block)
    (privateCell : ∀ j : Fin d.entries, (pp j.val).1 = (cell (old j)).val)
    (liveCell : ∀ a : Fin d.teams × Fin d.sites,
      (lp (a.1.val*d.sites+a.2.val)).1 = (cell (N.attach (live a))).val)
    (c : Fin C) :
    testedWidth (fun i : Fin (d.directory pp lp).length => (d.directory pp lp)[i.val].width)
      (fun i => (d.directory pp lp)[i.val].cell = c.val) ≤
        localRecords N true prior payload (fun v => cell v = c) := by
  have b := d.populated_incoming pp lp bounds c.val
  simp_rw [privateCell,liveCell,← Fin.ext_iff] at b
  have privateBound := embedded_sum_le old
    (fun v => if cell v = c then boxCost true (prior v) (payload v) else 0)
  have liveBound := embedded_sum_le live
    (fun p => if cell (N.attach p) = c then recordCost true (bits p) else 0)
  have pr : (∑ j : Fin d.entries, if cell (old j) = c then d.description else 0) ≤
      testedWidth (fun v => boxCost true (prior v) (payload v)) (fun v => cell v = c) := by
    refine le_trans (sum_le_sum (s := univ) ?_) (privateBound.trans_eq ?_)
    swap
    · unfold testedWidth
      exact sum_congr rfl fun j _ => by by_cases h : cell j = c <;> simp [h]
    intro j _
    by_cases hj : cell (old j) = c
    · simp only [hj, ite_true, boxCost, recordCost]
      have := desc j
      omega
    · simp [hj]
  have lv : (∑ a : Fin d.teams × Fin d.sites, if cell (N.attach (live a)) = c then d.block else 0) ≤
      testedWidth (fun p => recordCost true (bits p)) (fun p => cell (N.attach p) = c) := by
    refine le_trans (sum_le_sum (s := univ) ?_) (liveBound.trans_eq ?_)
    swap
    · unfold testedWidth
      exact sum_congr rfl fun p _ => by by_cases h : cell (N.attach p) = c <;> simp [h]
    intro a _
    by_cases ha : cell (N.attach (live a)) = c <;> simp [ha,recordCost,block]
  unfold localRecords
  dsimp only
  omega

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingIncidence.lean
section

/-! # Incidence at the physical cells of the routed batch

Both inputs to the public label selector count individual lanes. Their sparse directory
pointers and widths come from the same packed network and prefix pass. The incidence
bound follows from the local expanded record count of that network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing Shortening CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Finset
open Cube.Physical Cube.Balancing
open scoped Classical
open OAI.Computability.BorderVNP.Packing.Directory (sum_lanes embedded_sum_le)

variable {D C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- The live cable incidence count used by the balancing scan is bounded by the
expanded weights at the same physical cell. -/
theorem cable_incidence_le_records (N : Network D P bits) (cell : N.Site → Fin C)
    (prior payload : N.Site → ℕ) (c : Fin C) :
    (univ.filter (fun b : LiveBit N cell =>
      c ∈ ({crossSrc N cell b.1, crossDst N cell b.1} : Finset (Fin C)))).card ≤
      localRecords N true prior payload (fun v => cell v = c) := by
  let hit (e : N.Edge) := c ∈ ({cell (N.src e), cell (N.dst e)} : Finset (Fin C))
  rw [card_filter, sum_lanes (crossWidth N cell) (fun e => hit e.val),testedWidth]
  let inc (e : N.Edge) :=
    (if cell (N.src e) = c then recordCost true (N.width e) else 0) +
      if cell (N.dst e) = c then recordCost true (N.width e) else 0
  have first : (∑ e : N.CrossingEdge cell, if hit e.val then N.width e.val else 0) ≤
      ∑ e : N.CrossingEdge cell, inc e.val := by
    apply sum_le_sum
    intro e _
    by_cases hs : c = cell (N.src e.val) <;> by_cases hd : c = cell (N.dst e.val) <;>
      simp [hit,inc,hs,hd,eq_comm,recordCost] <;> omega
  have second := embedded_sum_le (Function.Embedding.subtype (fun e : N.Edge => cell (N.src e) ≠ cell (N.dst e))) inc
  have ends : (∑ e, inc e) =
      testedWidth (fun e => recordCost true (N.width e)) (fun e => cell (N.src e) = c) +
      testedWidth (fun e => recordCost true (N.width e)) (fun e => cell (N.dst e) = c) := by
    unfold inc testedWidth
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases hs : cell (N.src e) = c <;> by_cases hd : cell (N.dst e) = c <;> simp [hs,hd]
  have f := first.trans (second.trans_eq ends)
  have hb : testedWidth (fun e => recordCost true (N.width e)) (fun e => cell (N.src e) = c) +
      testedWidth (fun e => recordCost true (N.width e)) (fun e => cell (N.dst e) = c) ≤
      localRecords N true prior payload (fun v => cell v = c) := by
    unfold localRecords
    dsimp only
    omega
  refine le_trans ?_ (f.trans hb)
  apply le_of_eq
  apply sum_congr rfl
  intro e _
  by_cases he : hit e.val <;> simp [he,crossWidth]

/-- The positive seven-word delivery rows in the actual private-prefix image give the
per-cell incoming-bit incidence used by the balancing scan, including any pinned field. -/
theorem Image.private_incoming {s m n d k w W : ℕ} {σ : Type*} [Fintype σ]
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (F : Fields s m n C d k w σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ p, bits (live p) = dir.block) (bound : dir.DestinationBounds)
    (head origin gap : ℕ) (before after : ℕ → ℕ)
    (img : Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin m C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin m C dir.entries dir.description gap).Fits W before)
    (prior payload : N.Site → ℕ) (desc : ∀ j, dir.description ≤ payload (old j)) :
    let pp := Directory.ISA.placement after (bases origin m C dir.entries).privatePairs
    let lp := Directory.ISA.placement after (bases origin m C dir.entries).livePairs
    let rows := dir.directory pp lp
    ∀ (recv : Fin rows.length → Fin C), (∀ i, (recv i).val = rows[i.val].cell) → ∀ c,
      (univ.filter (fun b : Bits (fun i : Fin rows.length => rows[i.val].width) => c = recv b.1)).card ≤
        localRecords N true prior payload (fun v => cell v = c) := by
  intro pp lp rows recv atCell c
  let p := img.networkPlacement N cell aux siteID edgeID portID F net code fit dir old live width
    head origin gap before after run room
  have oldCell (j : Fin dir.entries) : (pp j.val).1 = (cell (old j)).val :=
    congrArg Prod.fst (p.entry (.inl j))
  have liveCell (a : Fin dir.teams × Fin dir.sites) :
      (lp (a.1.val*dir.sites+a.2.val)).1 = (cell (N.attach (live a))).val :=
    congrArg Prod.fst (p.entry (.inr a))
  have h := dir.incoming_le_records N cell pp lp bound old live prior payload desc width oldCell liveCell c
  rw [card_filter, sum_lanes (fun i : Fin rows.length => rows[i.val].width) (fun i => c = recv i)]
  convert h using 2
  funext i
  exact propext (Fin.ext_iff.trans ((eq_comm).trans (by rw [atCell])))

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedNativeDemandRows.lean
section

/-! # Native delivery rows determined by the sewn history before any team runs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)

/-- The private descriptor prefix follows genuine supplied slots and the report gap.
Live destinations use the original supplied-port row ordinal. -/
noncomputable def destination (k : dir.DestinationKey) : Fin C × ℕ :=
  let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin C → Fin C)
  let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)
  let si := PrivateBank.reserveID (C:=C) (suppliedID N cell edgeID portID)
  let owner := Sum.elim sc (cell ∘ old)
  let widths := Sum.elim sw (fun _ : Fin dir.entries => dir.description)
  let key := Sum.elim Sum.inr (fun u => Sum.inl (Sum.inl (suppliedPort N cell (live u)))) k
  (owner key,DataSlabs.base owner (PrivateBank.numbered si) widths key)

private def pair {I : Type} (f : I → Fin C × ℕ) (i : I) := ((f i).1.val,(f i).2)

local notation "coords" => destination N cell edgeID portID dir old live gap
/-- Fully defined address table, with zero in inaccessible private slots. -/
noncomputable def privatePair (j : ℕ) : ℕ × ℕ := if h : j < dir.entries then pair coords (.inl ⟨j,h⟩) else (0,0)
/-- Fully defined team-major address table for live grouped words. -/
noncomputable def livePair (j : ℕ) : ℕ × ℕ :=
  if h : j < dir.teams*dir.sites then pair coords (.inr (finProdFinEquiv.symm ⟨j,h⟩)) else (0,0)

local notation "pp" => privatePair N cell edgeID portID dir old live gap
local notation "lp" => livePair N cell edgeID portID dir old live gap

theorem keyPair (k : dir.DestinationKey) : dir.keyPlacement pp lp k = pair coords k := by
  cases k with
  | inl j => exact dite_eq_left j.isLt
  | inr p =>
    have val : (finProdFinEquiv p).val = p.1.val*dir.sites+p.2.val := by
      simp only [finProdFinEquiv_apply_val]; ring
    change lp (p.1.val*dir.sites+p.2.val) = _
    rw [←val]
    simp only [livePair,dite_eq_left (finProdFinEquiv p).isLt,Fin.eta,Equiv.symm_apply_apply]

/-- The complete positive-length seven-word directory determined by the sewn network. -/
noncomputable def rows := dir.directory pp lp

/-- Any real invocation that returns on this history emits this very directory,
including the source offsets and the absolute destination slots. -/
theorem rows_eq_native {s d k w word : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s ne np C d k w σ) (x : σ → Bool) (head origin : ℕ) (before after : ℕ → ℕ)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (bounds : dir.DestinationBounds) (width : ∀ p, bits (live p) = dir.block)
    (img : Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin ne C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin ne C dir.entries dir.description gap).Fits word before) :
    rows N cell edgeID portID dir old live gap = dir.directory
      (ISA.placement after (bases origin ne C dir.entries).privatePairs)
      (ISA.placement after (bases origin ne C dir.entries).livePairs) := by
  let image := img.networkPlacement N cell aux siteID edgeID portID F net code fit dir old live width
    head origin gap before after run room
  apply dir.directory_congr_keys _ _ _ _ bounds
  intro k
  refine (keyPair N cell edgeID portID dir old live gap k).trans ?_
  cases k with
  | inl j => exact (image.entry (.inl j)).symm
  | inr p => exact (image.entry (.inr p)).symm

local notation "rows₀" => rows N cell edgeID portID dir old live gap

private theorem positive_width (i : Fin (rows₀).length) : 0 < rows₀[i.val].width := by
  have h : rows₀[i.val] ∈ rows₀ := List.getElem_mem i.isLt
  exact of_decide_eq_true (List.mem_filter.mp h).2

/-- The native cell ordinal for each occupied delivery. -/
noncomputable def receiver (bounds : dir.DestinationBounds) (i : Fin (rows₀).length) : Fin C :=
  let lane : dir.PopulatedBit pp lp := ⟨i,0,positive_width N cell edgeID portID dir old live gap i⟩
  (coords (dir.destinationKey pp lp bounds (dir.rawBit pp lp lane)).1).1

/-- Every typed receiver is precisely the cell on the published seven-word row. -/
theorem receiver_val (bounds : dir.DestinationBounds) (i : Fin (rows₀).length) :
    (receiver N cell edgeID portID dir old live gap bounds i).val = rows₀[i.val].cell := by
  let lane : dir.PopulatedBit pp lp := ⟨i,0,positive_width N cell edgeID portID dir old live gap i⟩
  let raw := dir.rawBit pp lp lane
  let dest := dir.destinationKey pp lp bounds raw
  have h := (dir.destinationKey_placement pp lp bounds raw).1
  exact (h.trans (congrArg Prod.fst (keyPair N cell edgeID portID dir old live gap dest.1))).symm.trans
    (congrArg Directory.Row.cell (dir.populatedRow pp lp i)).symm

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end
