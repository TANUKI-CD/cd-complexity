-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedHistoryRectangleRange
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.PackedInheritedFlatValue
import OAI.Computability.BorderVNP.PackedSewnRecordCost
import OAI.Computability.BorderVNP.PackedCompleteBoundary
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.PackedFrozenSeedRead
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom
import OAI.Computability.BorderVNP.PackedNativeDemandRows

-- OAI/Computability/BorderVNP/PackedTerminalEmitterCost.lean
section

/-! # Cost of the terminal deck and routing emitter

The final catalog lookup uses one sparse table and one query per reserved
site. The same frame then supplies all cable, delivery, address and public
control words. The original history is read once by wire selection.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork GeometryFrameEncoding
open private padded lookup_poly from OAI.Computability.BorderVNP.PackedNativeDemandRows

variable {I X Y Move : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype Move]
    {q d V E C b w L R n J o v reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b)

omit [Fintype I] in
/-- Linear-in-rows cubic-in-word-length cost of the finite cover lookup. -/
theorem owner_cost (rows : C+V ≤ R) (hr : 0<R) (word : keyWidth q (d+1) ≤ L)
    (bits : b ≤ L) (logs : Nat.clog 2 R ≤ L) :
    (frame (V:=V) (E:=E) (w:=w) enum number cf Move).size ≤ 1000*R*(L+1)^3 := by
  have h := frame_size (V:=V) (E:=E) (w:=w) enum number cf Move
  have ord := (Nat.clog_mono_right 2 rows).trans logs
  exact h.trans ((Nat.mul_le_mul (padded rows hr) (lookup_poly word bits ord)).trans (by ring_nf; rfl))

omit [Fintype I] in
/-- Both immutable field bits and all dynamic source arrays contribute their
actual gate counts. The three slot-marker arrays and length-only control
fields are included. All remaining packet outputs contribute through rest. -/
theorem emitter_cost (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ)
    (name : ℕ → ℕ → ℕ) (hb : b ≤ w) (old : Fin J → Fin V)
    (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin V × Fin w)) (read : RouteRows.Pins Move q (d+1) V E w → Y)
    (controls : Fin v → Fin (2^w)) (rest : Frame (Wires Move q d V E w b ⊕ Bool) (Outputs o w))
    (rows : 1+CellAddressCircuit.count V (E+p.slots) ((p.R+1)*p.sites) C + J + ((p.R+1)*p.sites) ≤ R)
    (word : keyWidth q (d+1) ≤ L) (widths : b ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    let src := boundFrame enum number cf (Frame.initial (Sum.inr ∘ read)) aux
    let F := TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width
    let B := FieldExport.fields F p name
    let em := terminalEmitter B hb old id (withPrivateViews B old (withControls controls rest)) (withSewnFields src)
    em.size ≤ aux.size + rest.size + 16000*R*(L+1)^3 + 4 := by
  intro src F B em
  have base : 1+(((E+p.slots+C)+(V+C))+(((E+p.slots+(E+p.slots))+(p.R+1)*p.sites)+C))+J+(p.R+1)*p.sites ≤ R := rows
  have lookup := owner_cost (V:=V) (E:=E) (w:=w) (Move:=Move) enum number cf
    (show C+V ≤ R by omega) (by omega) word widths.1 widths.2.2
  have source := boundFrame_size enum number cf
    (Frame.initial (Sum.inr ∘ read) : Frame ((X ⊕ Fin reserve) ⊕ Y) _) aux
  have total := sewn_export_size p F src name hb old (withControls controls rest) rows
    ⟨widths.2.1,widths.1,widths.2.1,widths.2.2⟩
  simp only [Frame.initial_size,Nat.zero_add] at source
  simp only [terminalEmitter,Frame.subst_size,Frame.select_size,em]
  simp only [Frame.subst_size,withControls_size] at total
  change (withSewnFields src).size+(full B hb old id (withPrivateViews B old (withControls controls rest))).size ≤
    src.size+2+rest.size+15000*R*(L+1)^3 at total
  change src.size ≤ aux.size+_+2 at source
  have both : 1000*R*(L+1)^3+15000*R*(L+1)^3 = 16000*R*(L+1)^3 := by ring
  omega

/-- The actual interpreter output-word count includes the cable triples,
placement pairs, private-size views, immutable controls, and remaining
packet words. Its routing contribution is bounded by the same rectangle. -/
theorem output_count {s m n C J A v o R : ℕ}
    (rows : 1+CellAddressCircuit.count s m n C+J+A ≤ R) :
    3*m+(RoutingOutputs.count m C J A+((C+(J+C))+(v+o))) ≤ 3*R+v+o := by
  unfold CellAddressCircuit.count at rows
  unfold RoutingOutputs.count
  omega

/-- The actual quaternion-word key and both pointer widths are polylogarithmic
in the selected team parameters, even when most reserved site rows are vacant. -/
theorem sorting_width (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] {r n R d : ℕ} (hr : 1≤r) (hn : 1≤n)
    (tiles : Fintype.card (I → Deck (d+1)) ≤ R) (space : R ≤ r*n) :
    let H := TeamScales.logWidth r n
    let K := (360*Fintype.card I+60)*H
    keyWidth (Fintype.card I) (d+1) ≤ K ∧ 60*H ≤ K ∧ Nat.clog 2 R ≤ K := by
  classical
  intro H K
  have budget : Nat.clog 2 R ≤ H := by
    change Nat.clog 2 R ≤ TeamScales.logWidth r n
    rw [Shortening.PublicCapacity.public_logWidth]
    exact Nat.clog_mono_right 2 (space.trans (by nlinarith only [Nat.zero_le (r*n)]))
  have hH : 1≤H := by
    change 1 ≤ TeamScales.logWidth r n
    rw [Shortening.PublicCapacity.public_logWidth]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hr hn]))
  have hdepth := Shortening.PublicPopulation.depth_le_clog_tiles I (d+1)
  have hsort := (Nat.clog_mono_right 2 tiles).trans budget
  have hd : d+2 ≤ 4*H := by omega
  have hkey := Nat.mul_le_mul_left (90*Fintype.card I) hd
  have eq : keyWidth (Fintype.card I) (d+1) = 90*Fintype.card I*(d+2) := by
    dsimp [keyWidth,Cover.AddressCircuit.width]; ring
  have base : 60*H ≤ K := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  have tail : H ≤ 60*H := Nat.le_mul_of_pos_left H (by decide)
  refine ⟨?_,base,budget.trans (tail.trans base)⟩
  rw [eq]
  exact hkey.trans (by dsimp only [K]; rw [Nat.add_mul]; nlinarith only [Nat.zero_le H])

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalShape.lean
section

/-! # Length-only dimensions of the terminal native geometry

The allocated arrays include the entire final product cover and every
reserved old cable and sewn exterior slot. Their dimensions depend only
on the calibrated schedule and the processor count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit BorderVNP.Epoch Packing Shortening Shortening.PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {a x : ℕ} (scale : EpochScales S a x)

/-- All circuit sizes and numeric widths passed to the full routed-cell
word emitter on the actual final cover. Padding and empty cells are charged
for every branch before any count profile is read. -/
theorem eventually_compiled_dimensions :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let T := epochs scale.τ n
      let d := EnrichedOuter.depth S start T
      let C := CoverScale.sites (Cube D) d
      let A := teams scale.α scale.τ (S.fanIn^S.rounds) n*V
      let J := (S.fanIn^S.rounds)^T*V
      let old := boundary S start T
      let M := old.edges+4*A
      let R := routingRows old C J A
      let W := (360*Fintype.card (Cube D)+60)*logWidth r n
      C≤V ∧ (R:ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) ∧ R≤r*n ∧
        keyWidth (Fintype.card (Cube D)) (d+1)≤W ∧ 60*logWidth r n≤W ∧ Nat.clog 2 R≤W ∧
        ∀ controls extra, 3*M+(RoutingOutputs.count M C J A+((C+(J+C))+(controls+extra))) ≤ 3*R+controls+extra := by
  filter_upwards [eventually_routing_rows S scale,eventually_ge_atTop 1] with n bound hn
  intro r hr start V T d C A J old M R W
  have smaller : d+1 ≤ start+1 := by dsimp only [d,EnrichedOuter.depth]; omega
  have cells : C≤V := tiles_mono (Cube D) smaller
  have rows : (R:ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) := bound r hr C cells
  have small : R≤r*n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,← Real.rpow_one (n:ℝ)]
    exact rows.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) (by norm_num)) (Nat.cast_nonneg r))
  have allocated : 1+CellAddressCircuit.count old.sites M A C+J+A ≤ R := le_rfl
  have inRows : C≤R := by unfold CellAddressCircuit.count at allocated; omega
  have words := TerminalCells.sorting_width (Cube D) hr hn (d:=d) inRows small
  exact ⟨cells,rows,small,words.1,words.2.1,words.2.2,fun _ _ => TerminalCells.output_count allocated⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCubePrimitiveScales.lean
section

/-! # Scaled operands of the selected cube's native memory allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

/-- The rounded alphabet, exterior volume and block count used by the native
header installation have positive size. Its million-scaled team budget fits
the actual arithmetic word. -/
theorem JointSchedule.eventually_cube_primitives {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      let X := R*exterior ξ r n
      let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
      1 ≤ symbols ∧ symbols ≤ n ∧ R ≤ n ∧ 1 ≤ X ∧ X ≤ (r*n+1)^2 ∧
        0 < blocks ∧ 1000000 < 2^b.physical.word n ∧ 1000000*X < 2^b.physical.word n := by
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 1000000 2,eventually_ge_atTop 1]
    with n lengths room hn
  intro r R ξ symbols X blocks
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have xpos : 0 < 1-ξ := by dsimp only [ξ]; linarith only [s.alpha_small,s.tau_small]
  have sy : 0 < symbols := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity : 0 < (n:ℝ)) _)
  have sb : symbols ≤ n := Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le one
    (by linarith only [s.alpha_small] : 3*(s.α:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have teams : R ≤ n := by
    have bounded := lengths.teams.2.trans ((Real.rpow_le_rpow_of_exponent_le one
      (by linarith only [s.alpha_small] : 2*(s.α:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    exact_mod_cast bounded
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one
      (by dsimp only [ξ]; linarith only [τpos] : 1-ξ ≤ 1))
    simpa [TeamScales.width] using upper
  have lanePos : 1 ≤ TeamScales.width n (1-ξ) := Nat.le_floor (by simpa using Real.one_le_rpow one xpos.le)
  have hr := stretch_one b.ρ n
  have xp : 0 < X := Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hr lanePos)
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n hr).trans (Nat.le_succ _)
  have size : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (teams.trans nn) ((Nat.mul_le_mul_left r lane).trans (Nat.le_succ _))
  have blockPos : 0 < blocks := Nat.ceil_pos.mpr (div_pos (by positivity)
    (Nat.cast_pos.mpr (Nat.mul_pos cube.block_pos (pow_pos (pow_pos sy _) _))))
  have million := (Nat.mul_le_mul_left 1000000 size).trans_lt room.2.2.1
  exact ⟨sy,sb,teams,xp,size,blockPos,(Nat.le_mul_of_pos_right _ xp).trans_lt million,million⟩

/-- The actual fixed cube allocates at least one endpoint bit in each packet
bank, including a packet whose selector or supply width is zero. -/
theorem FixedCube.packet_bank_pos {K : Type*} [Field K] (cube : FixedCube K) :
    0 < Cube.Tally.bankWidth cube.pred cube.b cube.h cube.copies cube.width := by
  have ends : 0 < Fintype.card (Cube.Ends cube.pred)*(cube.h*cube.b) :=
    Nat.mul_pos Fintype.card_pos cube.block_pos
  unfold Cube.Tally.bankWidth Cube.Tally.supplyBase
  omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalRetainedEmitter.lean
section

/-! # Terminal routing and packet output with the separately retained chronological tape

The canonical routing outputs depend on the terminal field bus. The complete cell
packet also reads the saved public history. Both buses are evaluated on the same
native input before the routing fields and packet programs are joined.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs GeometryFrameEncoding VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {Z H Γ A : Type*} [Fintype Z] [Fintype H] [Fintype Γ] [Fintype A]
variable {s m n C d k w J P o u v : ℕ}

/-- Lift a field computation by wiring all its primary inputs to the first
part of the common terminal bus. This adds no gates. -/
noncomputable def lift (f : Frame Z A) : Frame (Z ⊕ H) A := f.subst (Frame.initial Sum.inl)

@[simp] theorem lift_size (f : Frame Z A) : (lift (H := H) f).size = f.size := by simp [lift]

@[simp] theorem lift_eval (f : Frame Z A) (z : Z → Bool) (h : H → Bool) (i : A) :
    (lift f).eval (Sum.elim z h) i = f.eval z i := by
  have eqn : (Frame.initial (Sum.inl : Z → Z ⊕ H)).eval (Sum.elim z h) = z := by funext j; simp
  simp only [lift,Frame.subst_eval,eqn]

/-- Hold only the additional pins fixed in the evaluation lemma. The emitted
program itself always reads them from its actual separately retained tape. -/
noncomputable def atExtra (f : Frame (Z ⊕ H) A) (h : H → Bool) : Frame Z A :=
  f.subst ((Frame.initial (id : Z → Z)).step (Sum.elim StatementCircuit.Expr.input (StatementCircuit.Expr.const ∘ h)))

@[simp] theorem atExtra_eval (f : Frame (Z ⊕ H) A) (h : H → Bool) (z : Z → Bool) (i : A) :
    (atExtra f h).eval z i = f.eval (Sum.elim z h) i := by
  have eqn : ((Frame.initial (id : Z → Z)).step (Sum.elim StatementCircuit.Expr.input (StatementCircuit.Expr.const ∘ h))).eval z = Sum.elim z h := by
    funext p; cases p <;> simp [StatementCircuit.Expr.eval]
  simp only [atExtra,Frame.subst_eval,eqn]

private theorem prepended {l : ℕ} (f : Frame Z (Fin l × Fin w)) (rest : Frame (Z ⊕ H) (Outputs o w))
    (r : Frame Z (Outputs o w)) (z : Z → Bool) (h : H → Bool)
    (same : ∀ j, rest.eval (Sum.elim z h) j = r.eval z j) (i : Outputs (l+o) w) :
    (GeometryOutput.prepend (lift f) rest).eval (Sum.elim z h) i = (GeometryOutput.prepend f r).eval z i := by
  rcases i with ⟨i,j⟩ | ⟨⟩
  · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp [same]
  · exact (GeometryOutput.prepend_valid ..).trans ((same _).trans (GeometryOutput.prepend_valid ..).symm)

/-- Insert control words as aliases of the two shared constant input wires.
The packet's gate table does not depend on any chosen control address. -/
noncomputable def joinedControls (controls : Fin v → Fin (2^w))
    (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) : Frame ((Z ⊕ Bool) ⊕ H) (Outputs (v+o) w) :=
  packet.withInput.select (Sum.elim (fun p => Fin.addCases
    (fun i => Sum.inl (.inl (.inr ((ParseBatchCounts.numberWords w).symm (controls i) p.2))))
    (fun i => Sum.inr (.inl (i,p.2))) p.1) (fun j => Sum.inr (.inr j)))

@[simp] theorem joinedControls_first (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (z : Z ⊕ Bool → Bool) (h : H → Bool) (i : Fin v) (j : Fin w) :
    (joinedControls controls packet).eval (Sum.elim z h) (.inl (i.castAdd o,j)) = (controlWords controls).eval z (i,j) := by
  simp [joinedControls,controlWords]

@[simp] theorem joinedControls_rest (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (x : (Z ⊕ Bool) ⊕ H → Bool) (i : Fin o) (j : Fin w) :
    (joinedControls controls packet).eval x (.inl (Fin.natAdd v i,j)) = packet.eval x (.inl (i,j)) := by simp [joinedControls]

@[simp] theorem joinedControls_valid (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (x : (Z ⊕ Bool) ⊕ H → Bool) :
    (joinedControls controls packet).eval x (.inr ()) = packet.eval x (.inr ()) := by simp [joinedControls]

/-- Public addresses and the length-only control words precede the joined
private packet. The packet can read both current fields and retained rows. -/
noncomputable def privateControls (F : Fields s m n C d k w (Z ⊕ Bool)) (old : Fin J → Fin s)
    (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) :
    Frame ((Z ⊕ Bool) ⊕ H) (Outputs ((C+(J+C))+(v+o)) w) :=
  GeometryOutput.prepend (lift (privateViews F old)) (joinedControls controls packet)

theorem privateControls_size (F : Fields s m n C d k w (Z ⊕ Bool)) (old : Fin J → Fin s)
    (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) :
    (privateControls F old controls packet).size = (privateViews F old).size+packet.size := by
  simp [privateControls,joinedControls]

theorem privateControls_eval (F : Fields s m n C d k w (Z ⊕ Bool)) (old : Fin J → Fin s)
    (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (z : Z ⊕ Bool → Bool) (h : H → Bool) (i : Outputs ((C+(J+C))+(v+o)) w) :
    (privateControls F old controls packet).eval (Sum.elim z h) i =
      (withPrivateViews F old (withControls controls (atExtra packet h))).eval z i := by
  apply prepended
  intro col
  rcases col with ⟨i,j⟩ | ⟨⟩
  · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp
  · exact (joinedControls_valid ..).trans ((atExtra_eval ..).symm.trans (withControls_valid ..).symm)

variable (F : Fields s m n C d k w Z) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
variable (rest : Frame (Z ⊕ H) (Outputs o w)) (src : Frame Γ Z) (keep : Frame Γ H)

/-- One fixed native emitter on the original branch. The retained program is
compiled once alongside the terminal fields, before all numeric outputs are selected. -/
noncomputable def emitter : Frame Γ (Fin (m*3+(RoutingOutputs.count m C J P+o)) × Fin w) :=
  let f := GeometryOutput.prepend (lift (CableTriples.frame F hk le_rfl))
    (GeometryOutput.prepend (lift (tail F hk old ports)) rest)
  (f.select Sum.inl).subst (parallelFrame src keep)

theorem emitter_size : (emitter F hk old ports rest src keep).size =
    src.size+keep.size+(CableTriples.frame F hk le_rfl).size+(tail F hk old ports).size+rest.size := by
  simp [emitter]
  omega

/-- The native retained emitter has the ordinary routing prefix and exactly
the new packet suffix evaluated on the same branch's real historical outputs. -/
theorem emitter_eval (y : Γ → Bool) (i : Fin (m*3+(RoutingOutputs.count m C J P+o)) × Fin w) :
    (emitter F hk old ports rest src keep).eval y i =
      (full F hk old ports (atExtra rest (keep.eval y))).eval (src.eval y) (.inl i) := by
  have joined : (parallelFrame src keep).eval y = Sum.elim (src.eval y) (keep.eval y) := by
    funext z; cases z <;> simp
  simp only [emitter,Frame.subst_eval,Frame.select_eval,joined,full]
  apply prepended
  intro c
  apply prepended
  intro j
  exact (atExtra_eval ..).symm

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalRetainedReturn.lean
section

/-! # Actual retained-terminal execution, original routing fields, and the compact packet address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Packing Packing.CellAddressCircuit Packing.RoutingOutputs GeometryFrameEncoding VPVNP.VerifierNetwork
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM ParseBatchSort

variable {X Y V Z H : Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z] [Fintype H]
variable {s m n C d k w J P o W active reserve v : ℕ}

variable (F : Fields s m n C d k w Z) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
variable (rest : Frame (Z ⊕ H) (Outputs o w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z) (keep : Frame ((X ⊕ Fin reserve) ⊕ V) H)

/-- Relabeling the additional inputs gives a comparison circuit with the
same number of gates as the actual rest program. -/
noncomputable def wiresOnly (extra : H → Z) : Frame Z (Outputs o w) := rest.subst (Frame.initial (Sum.elim id extra))

theorem emitter_size_relative (extra : H → Z) :
    (emitter F hk old ports rest src keep).size =
      keep.size+(terminalEmitter F hk old ports (wiresOnly rest extra) src).size := by
  rw [emitter_size]
  simp [terminalEmitter,full,wiresOnly]
  omega

/-- The fixed profile interpretation on the real public input and its checked
terminal output pins. -/
noncomputable def branch (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
    (x : X → Bool) (word : Fin reserve → Bool) : ((X ⊕ Fin reserve) ⊕ V) → Bool :=
  Sum.elim (Sum.elim x word) (fun j => history.eval (Sum.elim x (readProfile order fit word)) (.inl j))

variable (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool)
local notation3 "y₀" => branch history order fit x word

/-- For proofs about the ordinary routing arrays the concrete, retained
execution can use the established exporter with the very same numerical outputs. -/
theorem emitted_eq :
    emittedWords history order fit (emitter F hk old ports rest src keep) x word =
      emittedWords history order fit (terminalEmitter F hk old ports (atExtra rest (keep.eval y₀)) src) x word := by
  funext i
  apply congrArg value
  funext j
  exact (emitter_eval F hk old ports rest src keep y₀ (i,j)).trans (by simp [terminalEmitter,branch])

variable {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : Bank W} {mem result : Memory W}
variable {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}

/-- The same native execution returns its routing image and every true joined
packet value. The output addresses are those used by the existing row producers. -/
theorem routing_return (width : w≤W)
    (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords history order fit (emitter F hk old ports rest src keep) x word) es after result) :
    Image F old ports (src.eval y₀) dest (readings result) ∧
      ∀ i : Fin o, result (dest+m*3+RoutingOutputs.count m C J P+i.val) =
        DiagonalResidueRAM.word W (value fun j => rest.eval (Sum.elim (src.eval y₀) (keep.eval y₀)) (.inl (i,j))) := by
  rw [emitted_eq] at run
  obtain ⟨_,_,image,other,_⟩ :=
    GeometryReturn.routing_image history order fit F hk width old ports (atExtra rest (keep.eval y₀)) src x word run
  exact ⟨image,fun i => (other i).trans (by simp [branch])⟩

/-- First RAM word of the actual packet output, following the fixed routing,
private-view and control words. -/
def packetBase (origin m C J P v : ℕ) := controlsBase origin m C J P+v

variable (B : Fields s m n C d k w (Z ⊕ Bool)) (controls : Fin v → Fin (2^w))
variable (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool))

/-- The native placement stage returns the real packet words at the exact
following contiguous segment. Both current geometry and the old tape are
read on the same reserved profile branch. -/
theorem packet_return (width : w≤W)
    (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords history order fit
        (emitter B hk old ports (privateControls B old controls packet) sewn keep) x word) es after result) :
    Image B old ports (sewn.eval y₀) dest (readings result) ∧
      ∀ i : Fin o, readings result (packetBase dest m C J P v+i.val) =
        value (fun j => packet.eval (Sum.elim (sewn.eval y₀) (keep.eval y₀)) (.inl (i,j))) := by
  obtain ⟨img,other⟩ := routing_return B hk old ports (privateControls B old controls packet) sewn keep
    history order fit x word width run
  refine ⟨img,fun i => ?_⟩
  have raw := other (Fin.natAdd (C+(J+C)) (Fin.natAdd v i))
  simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_rest,Fin.val_natAdd] at raw
  have addr : packetBase dest m C J P v+i.val =
      dest+m*3+RoutingOutputs.count m C J P+(C+(J+C)+(v+i.val)) := by
    dsimp [packetBase,controlsBase,bases,RoutingOutputs.count]; omega
  rw [addr]
  exact (congrArg Fin.val raw).trans (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) width)))

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRetainedControlReturn.lean
section

/-! # Physical length-only controls of the retained packet emitter

The actual geometry decoder returns all control words at their numbered
positions before the packet. Changing the values of these controls leaves
the size of the serialized gate table fixed even when an additional public
history is required for the private packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open Packing Packing.CellAddressCircuit Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport
open BinPackingGames.Foundations.Complexity.CookLevin
open private spliceCore from OAI.Computability.VPVNP.VerifierMachineSelector
open private compile_gates subst_gates prepend_gates from OAI.Computability.BorderVNP.PackedHistoryRoutingControls

variable {X Y V Z H : Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z] [Fintype H]
variable {s m n C d k w J P o W active reserve v : ℕ}
variable (B : Fields s m n C d k w (Z ⊕ Bool)) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
    (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (keep : Frame ((X ⊕ Fin reserve) ⊕ V) H)
    (hist : Frame (X ⊕ Y) (V ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve) (x : X → Bool)

local notation3 "emit" ctrl => emitter B hk old ports (privateControls B old ctrl packet) (withSewnFields src) keep

/-- Arbitrary shared terminal staging can forward the two constant wires.
The stored word uses those actual wire values at the caller's branch. -/
theorem controls_return_of_pins (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool))
    (controls : Fin v → Fin (2^w)) (word : Fin reserve → Bool) (hw : w≤W)
    (constants : ∀ b, sewn.eval (branch hist ord fit x word) (.inr b) = b)
    {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {start after : Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
    (run : GeometryReturn pub mac start mem fresh dest clock (emittedWords hist ord fit
      (emitter B hk old ports (privateControls B old controls packet) sewn keep) x word) es after result) :
    ∀ i : Fin v, readings result (controlsBase dest m C J P+i.val) = (controls i).val := by
  let y := branch hist ord fit x word
  obtain ⟨_,raw⟩ := routing_return B hk old ports (privateControls B old controls packet) sewn keep
    hist ord fit x word hw run
  intro i
  have atWord := raw (Fin.natAdd (C+(J+C)) (i.castAdd o))
  simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_first,controlWords,Frame.initial_eval,
    constants,Fin.val_natAdd,Fin.val_castAdd,ParseBatchCounts.value_encode] at atWord
  have addr : controlsBase dest m C J P+i.val = dest+m*3+RoutingOutputs.count m C J P+(C+(J+C)+i.val) := by
    dsimp only [controlsBase,bases,RoutingOutputs.count]; omega
  rw [addr]
  exact (congrArg Fin.val atWord).trans (word_val _ _ ((controls i).isLt.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) hw)))

/-- All controls read by the task, sparse fragment, and report stages come
from the same retained public execution as the packet and cable arrays. -/
theorem controls_return (controls : Fin v → Fin (2^w)) (word : Fin reserve → Bool) (hw : w≤W)
    {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {start after : Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
    (run : GeometryReturn pub mac start mem fresh dest clock
      (emittedWords hist ord fit (emit controls) x word) es after result) :
    ∀ i : Fin v, readings result (controlsBase dest m C J P+i.val) = (controls i).val := by
  let y := branch hist ord fit x word
  obtain ⟨_,raw⟩ := routing_return B hk old ports (privateControls B old controls packet) (withSewnFields src) keep
    hist ord fit x word hw run
  apply controls_at B src y old controls (atExtra packet (keep.eval y)) dest result hw
  intro i
  simpa only [privateControls_eval] using raw i

/-- Absolute task addresses may be computed using an all-zero provisional
control vector and then embedded at the actual values. The compiled native
gate count, hence the geometry allocation, agrees exactly. -/
theorem geometryTable_size_controlWords (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool)) (a b : Fin v → Fin (2^w)) :
    let rows := fun ctrl => emitter B hk old ports (privateControls B old ctrl packet) sewn keep
    (geometryTable hist ord fit (rows a) x).size=(geometryTable hist ord fit (rows b) x).size := by
  intro rows
  have same : (rows a).core.fragment.gates=(rows b).core.fragment.gates := by
    apply subst_gates
    change (GeometryOutput.prepend (lift (CableTriples.frame B hk le_rfl))
      (GeometryOutput.prepend (lift (tail B hk old ports)) (privateControls B old a packet))).core.fragment.gates = _
    apply prepend_gates
    apply prepend_gates
    apply prepend_gates
    rfl
  apply compile_gates
  apply subst_gates
  simp only [Crossing.parallelFrame,JointScalar.parallel,Frame.select,Frame.withInput,Frame.subst,
    spliceCore,CircuitBatch.Fragment.append,Frame.initial,CircuitBatch.Frame.initial,CircuitBatch.Fragment.empty,
    List.map_nil,List.append_nil,same]

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRetainedProfileImage.lean
section

/-! # Routing and packet arrays at a complete signed or field profile return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP.VerifierNetwork VPVNP.BurstRAM RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open Packing Packing.CellAddressCircuit Packing.RoutingOutputs ParseBatchSort

variable {Γ Z H : Type*} [Fintype Γ] [Fintype Z] [Fintype H] {s m n C d k b J A v o W : ℕ}

/-- Recover every section of the actual returned packet emitter from the
physical words at the end of startup and pin preparation. This also applies
when the caller has kept the complete prefix return instead of its inner
geometry-only trace. -/
theorem packet_image_of_words (B : Fields s m n C d k b (Z ⊕ Bool)) (keys : k≤b) (width : b≤W)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (controls : Fin v → Fin (2^b))
    (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o b)) (src : Frame Γ (Z ⊕ Bool)) (keep : Frame Γ H)
    (y : Γ → Bool) (constants : ∀ bit, src.eval y (.inr bit) = bit)
    (dest : ℕ) (result : Memory W)
    (returned : ∀ i, readings result (dest+i.val) = value (fun j =>
      (emitter B keys old ports (privateControls B old controls packet) src keep).eval y (i,j))) :
    Image B old ports (src.eval y) dest (readings result) ∧
      (∀ i : Fin (C+(J+C)), readings result (dest+m*3+RoutingOutputs.count m C J A+i.val) =
        value (fun j => (privateViews B old).eval (src.eval y) (i,j))) ∧
      (∀ i : Fin v, readings result (controlsBase dest m C J A+i.val) = (controls i).val) ∧
      ∀ i : Fin o, readings result (packetBase dest m C J A v+i.val) =
        value (fun j => packet.eval (Sum.elim (src.eval y) (keep.eval y)) (.inl (i,j))) := by
  let rest := atExtra (privateControls B old controls packet) (keep.eval y)
  have low (f : Fin b → Bool) : (word W (value f)).val=value f :=
    word_val W _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) width))
  have raw (i : Fin (m*3+(RoutingOutputs.count m C J A+((C+(J+C))+(v+o))))) :
      result (dest+i.val) = word W (value (fun j => (full B keys old ports rest).eval (src.eval y) (.inl (i,j)))) := by
    apply Fin.ext
    rw [low]
    simpa only [emitter_eval,readings,rest] using returned i
  obtain ⟨image,extra⟩ := of_packed_words B keys width old ports rest (src.eval y) dest result raw
  have data (i : Fin ((C+(J+C))+(v+o))) :
      readings result (dest+m*3+RoutingOutputs.count m C J A+i.val) =
        value (fun j => (privateControls B old controls packet).eval (Sum.elim (src.eval y) (keep.eval y)) (.inl (i,j))) := by
    simpa only [rest,atExtra_eval,readings] using (congrArg Fin.val (extra i)).trans (low _)
  refine ⟨image,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · simpa only [privateControls,GeometryOutput.prepend_first,lift_eval,Fin.val_castAdd] using data (i.castAdd (v+o))
  · have val := data (Fin.natAdd (C+(J+C)) (i.castAdd o))
    simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_first,controlWords,
      Frame.initial_eval,constants,Fin.val_natAdd,Fin.val_castAdd,ParseBatchCounts.value_encode] at val
    have addr : controlsBase dest m C J A+i.val =
      dest+m*3+RoutingOutputs.count m C J A+(C+(J+C)+i.val) := by dsimp [controlsBase,bases,RoutingOutputs.count]; omega
    exact addr ▸ val
  · have val := data (Fin.natAdd (C+(J+C)) (Fin.natAdd v i))
    simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_rest,Fin.val_natAdd] at val
    have addr : packetBase dest m C J A v+i.val =
      dest+m*3+RoutingOutputs.count m C J A+(C+(J+C)+(v+i.val)) := by
      dsimp [packetBase,controlsBase,bases,RoutingOutputs.count]; omega
    exact addr ▸ val

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalPacketCost.lean
section

/-! # One Boolean emitter for routing and the ordered sparse cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork GeometryFrameEncoding
open CellPacketGeometry CellPacketGeometry.LiveWords

variable {I X Y Move EPin IPin Orig HistoryPins : Type} [Fintype HistoryPins] [Fintype I] [Fintype X] [Fintype Y] [Fintype Move]
  [Fintype EPin] [Fintype IPin] {q d V E C PC b w L R n J v reserve s k a : ℕ}
  (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
  (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ)
  (name : ℕ → ℕ → ℕ) (hb : b ≤ w) (old : Fin J → Fin V)
  (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin V × Fin w)) (read : RouteRows.Pins Move q (d+1) V E w → Y)
  (controls : Fin v → Fin (2^w)) (keep : Frame ((X ⊕ Fin reserve) ⊕ Y) HistoryPins)
  (T : Template EPin IPin Orig s PC)
  (up : Frame ((Wires Move q d V E w b ⊕ Bool) ⊕ HistoryPins) (Base s k w EPin IPin))
  (anchors : Frame ((Wires Move q d V E w b ⊕ Bool) ⊕ HistoryPins) (Fin s × Fin a)) (baseOwner : Fin s → Fin PC)
  (pin : Orig → T.Fields) (pad : s < 2^a) (dest H : ℕ)

local notation "rest" => T.orderedFrame up anchors baseOwner pin pad dest H
local notation "packetWords" => Total T.publicDepth T.chunkDepth
local notation "sites" => (p.R+1)*p.sites
local notation "cables" => E+p.slots
local notation "words" => cables*3+(RoutingOutputs.count cables C J sites+((C+(J+C))+(v+packetWords)))
local notation "src" => boundFrame enum number cf (Frame.initial (Sum.inr ∘ read)) aux
local notation "F" => TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width
local notation "B" => FieldExport.fields F p name

omit [Fintype I] in
/-- Actual retained-emitter cost for any joint packet program. In particular
the packet may share a single evaluation of its historical and final-row
feeds. Its gate count and output arity appear once each. -/
theorem retainedPacket_bits {o : ℕ} (packet : Frame ((Wires Move q d V E w b ⊕ Bool) ⊕ HistoryPins) (Outputs o w))
    (rows : 1+CellAddressCircuit.count V cables sites C+J+sites ≤ R)
    (key : keyWidth q (d+1) ≤ L) (widths : b ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    let output := cables*3+(RoutingOutputs.count cables C J sites+((C+(J+C))+(v+o)))
    let emitted := Retained.emitter B hb old id (Retained.privateControls B old controls packet) (withSewnFields src) keep
    emitted.size+output*w ≤ aux.size+keep.size+packet.size+16000*R*(L+1)^3+4+(3*R+v+o)*w := by
  intro output emitted
  let view := packet.subst (Frame.initial (Sum.elim id (fun _ : HistoryPins => Sum.inr false)))
  let common := terminalEmitter B hb old id (withPrivateViews B old (withControls controls view)) (withSewnFields src)
  have shares : emitted.size = keep.size+common.size := by
    dsimp only [emitted]
    rw [Retained.emitter_size,Retained.privateControls_size]
    simp [common,terminalEmitter,RoutingOutputs.full,withPrivateViews,withControls_size,view]
    omega
  have size : view.size = packet.size := by simp [view]
  have legacy := emitter_cost (Move:=Move) enum number cf p vf host width name hb old aux read controls view rows key widths
  change common.size ≤ aux.size+view.size+16000*R*(L+1)^3+4 at legacy
  have arity : output ≤ 3*R+v+o := by
    simpa only [output,Nat.mul_comm 3 cables] using (output_count (v:=v) (o:=o) rows)
  have wordCost := Nat.mul_le_mul_right w arity
  omega

/-- The genuine pre-lowering Boolean emitter. The real cumulative history pins and the current terminal
field bus are both computed from the same public input. The packet gate DAG is joined to the real routing,
private-view and control words in the same native output table. -/
noncomputable def packetEmitter : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin words × Fin w) :=
  Retained.emitter B hb old id (Retained.privateControls B old controls rest) (withSewnFields src) keep

local notation "em" => packetEmitter enum number cf p vf host width name hb old aux read controls keep T
  up anchors baseOwner pin pad dest H

omit [Fintype I] in
/-- Gate and output-bit count of the single actual emitter. Its public-volume
term charges the sparse source words before padding and their expression nodes. -/
theorem packetEmitter_size
    (rows : 1+CellAddressCircuit.count V cables sites C+J+sites ≤ R)
    (key : keyWidth q (d+1) ≤ L) (widths : b ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L)
    (wk : k≤L) (wa : a≤L) (wp : T.publicDepth≤L) (wd : T.chunkDepth≤L)
    (wb : T.recordDepth≤L) (wh : Nat.clog 2 (s+PC) ≤ L) :
    (em).size+words*w ≤ aux.size+keep.size+up.size+anchors.size+
      (20000*R+250050*T.publicVolume+v)*(L+1)^3 := by
  have route := retainedPacket_bits enum number cf p vf host width name hb old aux read controls keep rest rows key widths
  have packet := T.orderedFrame_cubic up anchors baseOwner pin pad dest H L wk widths.2.1 wa wp wd wb wh
  have ones : 1 ≤ (L+1)^3 := Nat.succ_le_of_lt (pow_pos (by omega) _)
  have hw : w ≤ (L+1)^3 := widths.2.1.trans (by nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)])
  have num : (3*R+v+packetWords)*w ≤ (3*R+v+20*T.publicVolume)*(L+1)^3 :=
    Nat.mul_le_mul (Nat.add_le_add_left T.output_linear _) hw
  change (em).size+words*w ≤ aux.size+keep.size+(rest).size+16000*R*(L+1)^3+4+(3*R+v+packetWords)*w at route
  have add : 4 ≤ 4*R*(L+1)^3 := by
    have hr : 1 ≤ R := by omega
    calc
      4 = 4*1*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) ones
  calc
    _ ≤ aux.size+keep.size+up.size+anchors.size+250000*T.publicVolume*(L+1)^3+
        16000*R*(L+1)^3+4+(3*R+v+20*T.publicVolume)*(L+1)^3 := by omega
    _ ≤ _ := by
      simp only [Nat.add_mul,Nat.mul_assoc] at add ⊢
      omega

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalPacketRate.lean
section

/-! # Physical time of the shared terminal packet and routing emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit BorderVNP.Epoch Packing Shortening Shortening.PublicCapacity Diagonal TeamScales Filter
open VPVNP.VerifierNetwork GeometryAdviceRate CellPacketGeometry CellPacketGeometry.LiveWords
open TerminalCells Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical BorderVNP.Epoch.Cube

/-- A sparse scalar volume bounded per routing rectangle converts the complete
one-table terminal emitter's cubic cost into a single power of the physical
logarithmic word width. -/
theorem packet_cost_polynomial {R volume controls L h A K d : ℕ}
    (positive : 1≤h) (width : L ≤ K*h) (shape : volume+controls ≤ A*R*h^d) :
    (20000*R+250050*volume+controls)*(L+1)^3 ≤
      ((20000+250050*A)*(K+1)^3)*R*h^(d+3) := by
  have power : 1≤h^d := Nat.succ_le_of_lt (pow_pos positive d)
  have hr : R ≤ R*h^d := Nat.le_mul_of_pos_right _ power
  have linear : 20000*R+250050*volume+controls ≤ (20000+250050*A)*R*h^d := by
    calc
      _ ≤ 20000*(R*h^d)+250050*(volume+controls) := by
        have bound := Nat.mul_le_mul_left 20000 hr
        omega
      _ ≤ 20000*(R*h^d)+250050*(A*R*h^d) := Nat.add_le_add_left (Nat.mul_le_mul_left _ shape) _
      _ = _ := by ring
  have len : L+1 ≤ (K+1)*h := by rw [Nat.add_mul]; omega
  exact (Nat.mul_le_mul linear (Nat.pow_le_pow_left len 3)).trans_eq (by rw [pow_add]; ring)

/-- The three sort depths and the input-owner histogram fit the same physical
word once the actual public scalar volume fits. -/
theorem packet_depths {EPin IPin Orig : Type} [Fintype EPin] {s C L : ℕ}
    (T : Template EPin IPin Orig s C) (room : 4*T.publicVolume ≤ 2^L) :
    T.publicDepth≤L ∧ T.chunkDepth≤L ∧ T.recordDepth≤L ∧ Nat.clog 2 (s+C)≤L := by
  dsimp only [Template.publicDepth,Template.chunkDepth,Template.recordDepth]
  dsimp only [Template.publicVolume] at room
  exact ⟨Nat.clog_le_of_le_pow (by omega),Nat.clog_le_of_le_pow (by omega),
    Nat.clog_le_of_le_pow (by omega),Nat.clog_le_of_le_pow (by omega)⟩

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
  (S : SiteSchedule e) {alpha xx : ℕ} (scale : EpochScales S alpha xx)

/-- The native geometry clock and its entire serialized table at the true
terminal grid shape. The remaining numerical inputs are the source-pin DAG
charge and the sparse packet scalar volume; the joint emitter's size, all row
references and the number of output bits are derived from the constructed frame. -/
theorem eventually_terminal_packet_program (degree : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ H : ℝ, 0≤H → ∀ A : ℕ,
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
    let start := CoverScale.initialDepth (Cube D) r n
    let tiles := CoverScale.sites (Cube D) start
    let epochsN := epochs scale.τ n
    let depth := EnrichedOuter.depth S start epochsN
    let shape := boundary S start epochsN
    let cells := CoverScale.sites (Cube D) depth
    let live := teams scale.α scale.τ (S.fanIn^S.rounds) n*tiles
    let originals := (S.fanIn^S.rounds)^epochsN*tiles
    let rows := routingRows shape cells originals live
    let L := (360*Fintype.card (Cube D)+60)*logWidth r n
    ∀ {X G Y Move EPin IPin Orig HistoryPins : Type} [Fintype HistoryPins] [Fintype X] [Fintype G] [Fintype Y] [Fintype Move] [Fintype EPin] [Fintype IPin]
      {reserve active b w ports v s k a pcells : ℕ}
      (hist : Frame (X ⊕ G) (Y ⊕ Unit)) (ord : G ≃ Fin active) (fits : active≤reserve) (input : X → Bool)
      (enum : Fin (Fintype.card (Cube D)) ≃ Cube D) (number : (Cube D → Deck (depth+1)) ≃ Fin cells)
      (cf : cells≤2^b) (p : Params) (_liveEq : (p.R+1)*p.sites = live) (vf : shape.sites≤2^w) (host width : Fin ports → ℕ)
      (name : ℕ → ℕ → ℕ) (hb : b≤w) (old : Fin originals → Fin shape.sites)
      (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin shape.sites × Fin w))
      (read : RouteRows.Pins Move (Fintype.card (Cube D)) (depth+1) shape.sites shape.edges w → Y)
      (controls : Fin v → Fin (2^w)) (keep : Frame ((X ⊕ Fin reserve) ⊕ Y) HistoryPins) (T : Template EPin IPin Orig s pcells)
      (up : Frame ((Wires Move (Fintype.card (Cube D)) depth shape.sites shape.edges w b ⊕ Bool) ⊕ HistoryPins) (Base s k w EPin IPin))
      (anchors : Frame ((Wires Move (Fintype.card (Cube D)) depth shape.sites shape.edges w b ⊕ Bool) ⊕ HistoryPins) (Fin s × Fin a))
      (owner : Fin s → Fin pcells) (pin : Orig → T.Fields) (pad : s<2^a) (dest head : ℕ),
      1≤w → w≤60*logWidth r n → k≤L → a≤L →
      T.publicVolume+v ≤ A*rows*(logWidth r n)^degree →
      let shared := aux.size+keep.size+up.size+anchors.size
      ((hist.size+3*(reserve-active)+3+reserve+shared:ℕ):ℝ) ≤ H*r*(n:ℝ)^(92/100:ℝ) →
      let em := packetEmitter enum number cf p vf host width name hb old aux read controls keep T up anchors owner pin pad dest head
      let table := geometryTable hist ord fits em input
      let o := (shape.edges+p.slots)*3+
        (Packing.RoutingOutputs.count (shape.edges+p.slots) cells originals live+
          ((cells+(originals+cells))+(v+Total T.publicDepth T.chunkDepth)))
      ((ticks table.size reserve o w (60*logWidth r n)+GeometryAdviceRate.packetWords table.size reserve o w*(60*logWidth r n):ℕ):ℝ) <
        r*(n:ℝ)^(93/100:ℝ) := by
  let coeff := 360*Fintype.card (Cube D)+60
  obtain ⟨ω₁,hω₁,rate⟩ := eventually_terminal_program S scale (degree+3) 1
  obtain ⟨ω₂,hω₂,logSmall⟩ := exists_polylog_budget degree (by norm_num : (0:ℝ)<1)
  refine ⟨min ω₁ ω₂,lt_min hω₁ hω₂,fun H hH A => ?_⟩
  let B := (20000+250050*A)*(coeff+1)^3
  filter_upwards [rate H (B:ℝ) 60 hH (Nat.cast_nonneg _) (by norm_num),eventually_compiled_dimensions S scale,
    logSmall,eventually_ge_atTop 1,eventually_ge_atTop (4*A)] with n clock dims logs hn coefficient
  intro r hr bound start tiles epochsN depth shape cells live originals rows L X G Y Move EPin IPin Orig HistoryPins _ _ _ _ _ _ _
    reserve active b w ports v s k a pcells hist ord fits input enum number cf p liveEq vf host width name hb old aux read controls keep
    T up anchors owner pin pad dest head positive words wk wa mass shared sharedBound em table o
  obtain ⟨cfit,_,rowCap,key,sixty,logR,_⟩ := dims r hr
  have narrow (v : ℝ) (hv : min ω₁ ω₂ ≤ v) : (r:ℝ) ≤ 2^((n:ℝ)^v) :=
    bound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hv))
  have logN : (logWidth r n)^degree ≤ n := by
    have logR := logs r hr (narrow ω₂ (min_le_right ..))
    rw [Real.rpow_one] at logR
    exact_mod_cast logR
  have nle : n≤r*n := Nat.le_mul_of_pos_left _ hr
  have polynomial := Nat.mul_le_mul (Nat.mul_le_mul (coefficient.trans nle) rowCap) (logN.trans nle)
  have limit : 4*T.publicVolume ≤ (r*n)^3 := by
    calc
      _ ≤ 4*(A*rows*(logWidth r n)^degree) := Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans mass)
      _ = ((4*A)*rows)*(logWidth r n)^degree := by ring
      _ ≤ (r*n)*(r*n)*(r*n) := polynomial
      _ = _ := by ring
  have baseRoom : r*n≤2^(logWidth r n) := by
    rw [public_logWidth]
    exact (show r*n≤2*n*r by nlinarith only [Nat.zero_le (n*r)]).trans (Nat.le_pow_clog (by decide) _)
  have paddedRoom : 4*T.publicVolume ≤ 2^L := by
    have h₃ : (2^(logWidth r n))^3 = 2^(3*logWidth r n) := by rw [← pow_mul,Nat.mul_comm]
    exact limit.trans ((Nat.pow_le_pow_left baseRoom 3).trans (h₃.le.trans
      (Nat.pow_le_pow_right (by decide) (show 3*logWidth r n ≤ L by omega))))
  obtain ⟨wp,wd,wb,wh⟩ := packet_depths T paddedRoom
  have wr : w≤L := words.trans sixty
  have allocation : 1+Packing.CellAddressCircuit.count shape.sites (shape.edges+p.slots) ((p.R+1)*p.sites) cells+
      originals+(p.R+1)*p.sites ≤ rows := by
    have slot : p.slots = 4*live := by unfold Params.slots; rw [←liveEq]; ring
    rw [slot,liveEq]; rfl
  have actual := packetEmitter_size enum number cf p vf host width name hb old aux read controls keep T up anchors owner pin
    pad dest head allocation key ⟨hb.trans wr,wr,logR⟩ wk wa wp wd wb wh
  have charge := packet_cost_polynomial (GeometryAdviceRate.indexWidths hr hn).1
    (le_rfl : L≤coeff*logWidth r n) mass
  have total := actual.trans (Nat.add_le_add_left charge _)
  have boundEm : ((em.size+o*w:ℕ):ℝ) ≤ shared+(B:ℝ)*rows*(logWidth r n:ℝ)^(degree+3) := by
    have numerals : em.size+o*w ≤ shared+B*rows*(logWidth r n)^(degree+3) := by
      dsimp only [o]
      rw [←liveEq]
      exact total
    exact_mod_cast numerals
  have program := clock r hr (narrow ω₁ (min_le_left ..)) cells cfit (60*logWidth r n) shared hist ord fits em input positive
    (by norm_num) sharedBound
  specialize program (by
    simpa only [o,liveEq] using boundEm)
  simpa only [o,liveEq] using program

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalAugmentedPins.lean
section

/-! # Zero-gate terminal geometry, private extent and chronology on the actual augmented history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained.Terminal

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork

variable {X G Geo : Type} [Fintype X] [Fintype G] [Fintype Geo] {a w d active reserve : ℕ}
variable (S : Format)

local notation "allInputs" => ((X ⊕ Fin reserve) ⊕ S.Output Geo a w d)

/-- Retain the full terminal state for post-sewing work and history adapters. -/
noncomputable def saved : Frame allInputs (S.Output Geo a w d) := Frame.initial Sum.inr

@[simp] theorem saved_size : (saved (X := X) (Geo := Geo) (a := a) (w := w) (d := d) (reserve := reserve) S).size=0 := rfl

/-- Select a terminal route or geometry bit from the saved full outer program. -/
noncomputable def route : Frame allInputs Geo := Frame.initial fun i => .inr (.inl (.inl i))

/-- The width used by the address/export stage. The false column is the true
private work width and the true column is the installed full site extent. -/
noncomputable def width (extent : Bool) : Frame allInputs (Fin a × Fin w) := Frame.initial fun z => .inr (.inl (.inr (z.1,extent,z.2)))

/-- Every frozen enable, owner and scalar field comes from the very same saved
terminal history. No additional evaluation of the chronological tree is needed. -/
noncomputable def history : Frame allInputs (Pins S.Rows S.Payload d) := Frame.initial fun z => .inr (.inr z)

@[simp] theorem route_size : (route (X := X) (a := a) (w := w) (d := d) (reserve := reserve) S (Geo := Geo)).size = 0 := rfl
@[simp] theorem width_size (b : Bool) : (width (X := X) (Geo := Geo) (d := d) (reserve := reserve) (a := a) (w := w) S b).size = 0 := rfl
@[simp] theorem history_size : (history (X := X) (Geo := Geo) (a := a) (w := w) (d := d) (reserve := reserve) S).size = 0 := rfl

variable (aug : Frame (X ⊕ G) ((S.Output Geo a w d) ⊕ Unit)) (ord : G ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (raw : Fin reserve → Bool)
local notation3 "out₀" => fun j : S.Output Geo a w d => aug.eval (Sum.elim x (readProfile ord fit raw)) (.inl j)
local notation3 "branch₀" => Retained.branch aug ord fit x raw

/-- The complete numerical and chronological saved state, at the actual native
profile literal, is exposed directly on these three input selections. -/
theorem read :
    (route S).eval branch₀ = (fun i => out₀ (.inl (.inl i))) ∧
    (∀ b, (width S b).eval branch₀ = fun z => out₀ (.inl (.inr (z.1,b,z.2)))) ∧
    (history S).eval branch₀ = fun j => out₀ (.inr j) := by
  refine ⟨funext fun j => ?_,fun b => funext fun j => ?_,funext fun j => ?_⟩
  · simp [route,Retained.branch]
  · simp [width,Retained.branch]
  · simp [history,Retained.branch]

/-- The input bank for post-sewing transformations and original tape projection
is exactly the augmented history output evaluated on the active broadcast. -/
theorem saved_read : (saved S).eval branch₀ = out₀ := by
  funext j; simp [saved,Retained.branch]

/-- Transport the selected schedule's actual semantic image onto the history
pins consumed by the joined terminal packet. -/
theorem image {A : Type} (siteID : A ↪ Fin a) (program : A → Site) (g : G → Bool)
    (code : readProfile ord fit raw=g)
    (selected : S.schema.Image (fun j => aug.eval (Sum.elim x g) (.inl (.inr j)))
      (siteID.trans Fin.valEmbedding) program) :
    S.schema.Image ((history S).eval branch₀) (siteID.trans Fin.valEmbedding) program := by
  rw [(read S aug ord fit x raw).2.2,code]
  exact selected

end PackedHistoryCircuit.Retained.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSewnSelectedAux.lean
section

/-! # Cost of the staged private extent on the frozen terminal input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Packing Packing.CellAddressCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open Packing.Inherited.FrozenTape
open scoped Classical

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {q d V E C b w n reserve : ℕ} (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (fmt : Format) (read : RouteRows.Pins Move q (d+1) V E w → Geo)
    (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ) (name : ℕ → ℕ → ℕ)

local notation "Γ" => (X ⊕ Fin reserve) ⊕ fmt.Output Geo V w w
local notation "Z" => Wires Move q d V E w b
local notation3 (prettyPrint := false) "route₀" =>
  (Retained.Terminal.route (X := X) (Geo := Geo) (reserve := reserve) (a := V) (w := w) (d := w) fmt).select read
local notation3 (prettyPrint := false) "width₀" =>
  Retained.Terminal.width (X := X) (Geo := Geo) (reserve := reserve) (a := V) (w := w) (d := w) fmt true

/-- Terminal site owners and retained extents are read from the same
augmented output, using one shared lookup for all the routed site names. -/
noncomputable def frozenPrimary : Frame Γ Z := boundFrame enum number cf route₀ width₀

local notation3 (prettyPrint := false) "primary₀" =>
  frozenPrimary (X := X) (reserve := reserve) enum number cf fmt read
local notation3 (prettyPrint := false) "B₀" =>
  FieldExport.fields (TerminalCells.fields (Move := Move) (q := q) (d := d) (E := E) vf cf host width) p name
local notation3 (prettyPrint := false) "source₀" => stagedSource B₀ (withSewnFields primary₀)
local notation3 (prettyPrint := false) "save₀" =>
  Retained.Terminal.saved (X := X) (Geo := Geo) (reserve := reserve) (a := V) (w := w) (d := w) fmt

omit [Fintype I] in
/-- Reading the saved output needs no gates. The bound includes both the
finite-cover lookup and the incidence scan defining the private extent
after exterior sewing, charged to the actual sewn cable and port rectangle. -/
theorem frozen_staged_cost {R L : ℕ}
    (rows : 1+count V (E+p.slots) ((p.R+1)*p.sites) C ≤ R)
    (key : keyWidth q (d+1) ≤ L) (bits : b ≤ L) (word : w ≤ L) (depth : Nat.clog 2 R ≤ L) :
    (source₀).size + (save₀).size ≤ 433004*R*(L+1)^3 := by
  have room : C+V ≤ R := by unfold count at rows; omega
  have hr : 0<R := by omega
  have owner := owner_cost (E := E) (w := w) (Move := Move) enum number cf room hr key bits depth
  have primary := boundFrame_size enum number cf route₀ width₀
  simp only [Frame.select_size, Retained.Terminal.route_size, Retained.Terminal.width_size, zero_add] at primary
  have pc : (primary₀).size ≤ 1000*R*(L+1)^3+2 := primary.trans (Nat.add_le_add_right owner 2)
  have raw := withSewnFields_size primary₀
  have staged := staged_routing_cost (src := withSewnFields primary₀) B₀ rows word depth
  have positive : 1 ≤ R*(L+1)^3 := Nat.mul_pos hr (pow_pos (Nat.succ_pos L) 3)
  rw [Retained.Terminal.saved_size,Nat.add_zero]
  simp only [Nat.mul_assoc] at staged pc ⊢
  omega

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalDirectStagedCost.lean
section

/-! # Gate cost of the bare frozen route used by the original-bundle sorter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Diagonal.ExternalSew FieldExport
open Packing.Inherited.FrozenTape VPVNP.VerifierNetwork

private theorem select_id {X Y : Type} [Fintype X] [Fintype Y] (f : Frame X Y) : f.select id = f := by
  rcases f with ⟨⟨frag,wire⟩⟩
  unfold Frame.select
  congr 2
  funext i
  simp [Function.comp_apply]

variable {I X Move : Type} [Fintype I] [Fintype X] [Fintype Move]
    {q d V E C b w n reserve : ℕ} (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (fmt : Format) (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ) (name : ℕ → ℕ → ℕ)

local notation "RoutePins" => RouteRows.Pins Move q (d+1) V E w
local notation3 (prettyPrint := false) "route" => Retained.Terminal.route (X:=X) (Geo:=RoutePins) (reserve:=reserve) (a:=V) (w:=w) (d:=w) fmt
local notation3 (prettyPrint := false) "extent" => Retained.Terminal.width (X:=X) (Geo:=RoutePins) (reserve:=reserve) (a:=V) (w:=w) (d:=w) fmt true
local notation3 (prettyPrint := false) "fields" => FieldExport.fields (TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width) p name

omit [Fintype I] in
/-- Use the raw route and extent outputs directly. Selection by identity
has no effect on wire references, including the two enumerations of the
finite route-pin rectangle. -/
theorem direct_staged_cost {R L : ℕ} (rows : 1+count V (E+p.slots) ((p.R+1)*p.sites) C ≤ R)
    (key : keyWidth q (d+1) ≤ L) (bits : b ≤ L) (word : w ≤ L) (depth : Nat.clog 2 R ≤ L) :
    (stagedSource fields (withSewnFields (boundFrame enum number cf route extent))).size ≤ 433004*R*(L+1)^3 := by
  have total := frozen_staged_cost (Move:=Move) (X:=X) (Geo:=RoutePins) (reserve:=reserve) enum number cf fmt id
    p vf host width name rows key bits word depth
  rw [Retained.Terminal.saved_size,Nat.add_zero] at total
  unfold frozenPrimary at total
  rw [select_id] at total
  exact total

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenProfilePins.lean
section

/-! # All saved terminal pins on the genuine selected profile of the frozen signed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose

/-- Geometry, the two true private extents (including every zero hole),
and the full chronological tape are on the three zero-gate selections of
one augmented output at the original native profile. -/
theorem frozen_profile_pins (room : 2*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory seed₀ (compiled).machine.epoch T).Index) :
    let s := ((packHistory seed₀ (compiled).machine.epoch T).term q).val
    let p := (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
    let raw := ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
    let input := Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x raw
    (Retained.Terminal.route epochFormat).eval input = s.words ∧
      (∀ b, Covers s.rows.flatten.site (fun v => if b then (p v).program.size else (p v).program.work)
        (Retained.Terminal.width epochFormat b) input) ∧
      (epochFormat).schema.Image ((Retained.Terminal.history epochFormat).eval input)
        (s.rows.flatten.site.trans Fin.valEmbedding) (fun v => (p v).program) := by
  intro s p raw input
  let y := output steps T le_rfl (repeatLeaf (fan S) source T) x ((compiled).machine.packBits seed₀ T le_rfl q)
  have original := plan.frozen_terminal_read G order position W tag sites edges ports table x wr hm seeds number room hook q
  have code := (compiled).machine.nativeCode_readProfile seed₀ base x rfl widths ord fit q
  have views := Retained.Terminal.read epochFormat aug (broadcastOrder (fan S) widths ord T) fit x raw
  have rawEq : readProfile (broadcastOrder (fan S) widths ord T) fit raw = (compiled).machine.packBits seed₀ T le_rfl q := code
  rw [rawEq] at views
  refine ⟨views.1.trans original.1,fun b => ?_,views.2.2.symm ▸ original.2.2⟩
  have sets := original.2.1 b
  have selected : (Retained.Terminal.width epochFormat b).eval input = (assignedColumn b).eval (y ∘ Sum.inl) := by
    refine (views.2.1 b).trans (funext fun z => ?_)
    exact (Frame.initial_eval (fun z => Sum.inr (z.1,b,z.2)) (y ∘ Sum.inl) z).symm
  exact ⟨fun i => by rw [selected]; exact sets.live i, fun i hi => by rw [selected]; exact sets.hole i hi⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSignedIndexRange.lean
section

/-! # Hardware index limits of the two retained signed packet tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Filter TeamScales Diagonal Packing Packing.Inherited.FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords Shortening.PublicCapacity TerminalCells CellSparse.Packet
open scoped Classical

/-- The row and factor counts of the terminal directory are independent of its
final binding-word width. Early geometry words can stay short when the signed
report and final bindings use the full hardware word. -/
theorem signedSource_width_irrel {R B Orig E : Type} [Fintype E]
    {s C m n : ℕ} (S : Schema R B) (boxes : Fin s → List (Source.Box Orig))
    (rep : Fin (C+1) → List (List E)) (u v : ℕ) :
    sourceVolume S (Inherited.FinalTies.tieSchema m n u) boxes rep =
    sourceVolume S (Inherited.FinalTies.tieSchema m n v) boxes rep := rfl

/-- A fixed number of times any polynomial in the logarithmic report width
and the signed rectangle fits an actual native word. The threshold is uniform
in the batch count, including one. -/
theorem eventually_signed_packet_room (A degree E : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ∀ rows vol : ℕ, rows ≤ r*n →
      vol ≤ A*rows*(logWidth r n)^degree →
      256*vol+2*rows+1 < 2^((logWidth r n)^(E+2)) := by
  filter_upwards [eventually_polynomial_words (256*A+3) (degree+1) E] with n all
  intro r hr rows vol rowCap cap
  let z := r*n+1
  have logFit : logWidth r n ≤ z := by
    rw [public_logWidth]
    apply Nat.clog_le_of_le_pow
    change 2*n*r ≤ 2^(r*n+1)
    rw [pow_succ]
    have h := Nat.mul_le_mul_right 2 (Nat.lt_two_pow_self (n := r*n)).le
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
  have room : rows ≤ z := rowCap.trans (Nat.le_succ _)
  have zpos : 1 ≤ z := Nat.succ_pos _
  have grow : z ≤ z^(degree+1) := (Nat.le_mul_of_pos_left _ (Nat.pow_pos zpos)).trans_eq (pow_succ ..).symm
  have volBound : vol ≤ A*z^(degree+1) := cap.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ room)
    (Nat.pow_le_pow_left logFit degree)).trans_eq (by rw [pow_succ]; ring))
  apply lt_of_le_of_lt _ (all r hr)
  change 256*vol+2*rows+1 ≤ (256*A+3)*z^(degree+1)
  have scaled := Nat.mul_le_mul_left 256 volBound
  have remaining := room.trans grow
  have pos := zpos.trans grow
  simp only [Nat.add_mul,Nat.mul_assoc] at scaled ⊢
  omega

/-- The common sparse volume gives all five ordered packet sort depths and
the strict site and row bounds used by the signed index encoders. -/
theorem signedPacket_depths {Row B U V E Orig : Type} [Fintype E] {s C cap W : ℕ}
    (S : Schema Row B) (T : Schema U V) (boxes : Fin s → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (th : ∀ r, (T.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (room : 256*sourceVolume S T boxes rep < 2^W) :
    let tpl := template S T boxes sh th priv rep
    let l := (roster s S T).length
    s < 2^W ∧ C < 2^W ∧ l < 2^W ∧
    tpl.publicDepth ≤ W ∧ tpl.chunkDepth ≤ W ∧ tpl.recordDepth ≤ W ∧
    Nat.clog 2 (l+(C+1)) ≤ W ∧ Nat.clog 2 ((s+1)+l) ≤ W := by
  intro tpl l
  let volume := sourceVolume S T boxes rep
  have pay : 4*tpl.publicVolume ≤ 2^W := (Nat.mul_le_mul_left 4
    (publicVolume_le_source S T boxes sh th priv rep)).trans (by
      change 4*(64*volume) ≤ 2^W
      change 256*volume < 2^W at room
      omega)
  obtain ⟨pub,chunk,recDepth,clog⟩ := packet_depths tpl pay
  have rows : (s+1)+l ≤ 3*volume ∧ C ≤ volume := by
    dsimp only [l,volume,sourceVolume,roster]
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]
    omega
  change 256*volume < 2^W at room
  exact ⟨by omega,by omega,by omega,pub,chunk,recDepth,clog,Nat.clog_le_of_le_pow (by omega)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSignedSelectedRange.lean
section

/-! # The signed packet's actual two schemas and all its native word fits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch DeckGrid Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.Normalized.EnrichedOuter Diagonal Diagonal.ExternalSew TeamScales Filter
open Cover.AddressCircuit CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)
local notation "axes" => Fintype.card (Cube D)

/-- Fixed terminal tag capacity, independent of the length, chart and every
profile of the chronology. It includes the two sewn interval row shapes. -/
noncomputable def signedTagCapacity : ℕ := max 9 (birthTagBound e (0,false))

/-- Both word widths on the selected native signed tape. Its chronological
records retain their short scalar fields; the binding and report tables use
the actual hardware word. The same native capacity fits both anchor sorts
and every level of the ordered packet. -/
theorem eventually_signed_directory_bounds {a x : ℕ} (scale : EpochScales S a x)
    (holesCap g E : ℕ) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let log := logWidth r n
      let w := 60*log
      let native := log^(E+2)
      let tiles := CoverScale.sites (Cube D) start
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S start T)
      let live := teams scale.α scale.τ (fan S) n*tiles
      let shape := boundaryShape S start T
      let cap := signedTagCapacity (e := e)
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount axes depth) ≃ (Fin axes → Deck (depth+2)))
        (position : (Fin axes → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin axes → Deck (depth+2)) × Direction axes) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount axes depth) ↪ Fin qa) (copies holes : ℕ),
        holes ≤ holesCap*GridHosts.tileCount axes depth →
        ∀ (dir : Directory.Layout) (_sites : dir.sites=tiles) (count : dir.entries=(fan S)^T*dir.sites)
          (number : e.Entry → ℕ) (positive : 0<shape.sites),
          let G := epoch S start w (Format.bottom (Seed.rows n r order position channels groups copies) holes w) T
          let F := G.schema.append (Sewn.schema (2*shape.edges+6*live) w)
          let L := FinalTies.tieSchema (shape.edges+4*live) live native
          let boxes := scheduledBoxes dir count number positive
          let rep := FinalReports.Spare.reports (C:=cells) (g:=g) (digits:=native) (E:=Fin dir.entries)
          let priv := FinalReports.Spare.priv (C:=cells) (g:=g) (digits:=native) (E:=Fin dir.entries)
          let rows := routingRows shape cells dir.entries live
          sourceVolume F L boxes rep ≤ A*rows*log^(max 2 (E+2)) ∧
          (256*sourceVolume F L boxes rep+2*rows+1 < 2^native ∧
            keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native ∧ Nat.clog 2 rows ≤ native ∧
            w ≤ native ∧ cells+1 < 2^w ∧ shape.sites ≤ 2^w) ∧
          (∀ z, F.width z ≤ native) ∧ (∀ z, L.width z ≤ native) ∧
          ∃ sh : ∀ z, (F.tags z).length ≤ cap, ∃ th : ∀ z, (L.tags z).length ≤ cap,
          let tpl := template F L boxes sh th priv rep
          let len := (roster shape.sites F L).length
          shape.sites < 2^native ∧ cells < 2^native ∧ len < 2^native ∧
          tpl.publicDepth ≤ native ∧ tpl.chunkDepth ≤ native ∧ tpl.recordDepth ≤ native ∧
          Nat.clog 2 (len+(cells+1)) ≤ native ∧ Nat.clog 2 ((shape.sites+1)+len) ≤ native := by
  obtain ⟨A,source⟩ := eventually_scheduled_sourceVolume S scale holesCap g 1 (E+2)
  refine ⟨A,?_⟩
  filter_upwards [source,eventually_signed_packet_room A (max 2 (E+2)) E,
    eventually_compiled_dimensions S scale,eventually_ge_atTop (2^(360*axes+60))] with n numerator capacity dim hn
  intro r hr start depth T log w native tiles cells live shape cap qe qa order position channels groups copies holes holesBound
    dir siteCount count number positive G F L boxes rep priv rows
  let seed := Seed.rows n r order position channels groups copies
  let base := Format.bottom seed holes w
  have dims := dim r hr
  have rowFit : rows≤r*n := by
    change routingRows shape cells dir.entries live ≤ r*n
    rw [count,siteCount]
    exact dims.2.2.1
  have num := numerator r hr order position channels groups copies holes holesBound cells live dir count number positive
    native (by change native≤1*native; omega)
  have volume : sourceVolume F L boxes rep ≤ A*rows*log^(max 2 (E+2)) := by
    rw [signedSource_width_irrel F boxes rep native w]
    exact num
  have range := capacity r hr rows (sourceVolume F L boxes rep) rowFit volume
  have low : 360*axes+60 ≤ log := by
    change 360*axes+60 ≤ logWidth r n
    rw [public_logWidth,← Nat.clog_pow 2 (360*axes+60) (by decide)]
    exact Nat.clog_mono_right 2 (hn.trans ((Nat.le_mul_of_pos_left n (by decide : 0<2)).trans (Nat.le_mul_of_pos_right _ hr)))
  have maxWidth : (360*axes+60)*log ≤ native :=
    (Nat.mul_le_mul_right log low).trans ((sq log).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have large : w ≤ native := (Nat.mul_le_mul_right log (Nat.le_add_left 60 (360*axes))).trans maxWidth
  have keySize : keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native := dims.2.2.2.1.trans maxWidth
  have logs : Nat.clog 2 rows ≤ native := by
    change Nat.clog 2 (routingRows shape cells dir.entries live) ≤ native
    rw [count,siteCount]
    exact dims.2.2.2.2.2.1.trans maxWidth
  have rowWords : rows+1 < 2^w := by
    have npos : 0 < n := (Nat.two_pow_pos _).trans_le hn
    have rn : r*n+1 ≤ 2*n*r := by nlinarith only [Nat.mul_pos npos hr]
    have boxed : 2*n*r ≤ 2^log := by
      change 2*n*r ≤ 2^logWidth r n
      rw [public_logWidth]
      exact Nat.le_pow_clog (by decide) _
    exact ((Nat.succ_le_succ rowFit).trans (rn.trans boxed)).trans_lt (Nat.pow_lt_pow_right (by decide) (by
      change log < 60*log
      omega))
  have cellsSmall : cells+1 < 2^w := (Nat.succ_le_succ (show cells ≤ rows by
    dsimp only [rows,routingRows,CellAddressCircuit.count]; omega)).trans_lt rowWords
  have sitesSmall : shape.sites ≤ 2^w := (show shape.sites ≤ rows by
    dsimp only [rows,routingRows,CellAddressCircuit.count]; omega).trans (by omega)
  have h9 : 9 ≤ cap := le_max_left ..
  have initial : base.Bounded cap native := Format.bounded_bottom seed holes w
    (fun v u hu => (Seed.row_fields n r order position channels groups copies v u hu).elim
      (fun h => h.le.trans ((by decide : 5≤9).trans h9)) (fun h => h.le.trans h9)) large
  have prior := (all_bounded S start w h9 (le_max_right ..) large base initial).1 T
  have full := prior.append (Sewn.schema_bounded (2*shape.edges+6*live) w h9 large)
  have fixar (z : FinalTies.Row (shape.edges+4*live) live) : (L.tags z).length ≤ cap := by
    change (List.ofFn Layer.kind).length ≤ cap
    simpa only [List.length_ofFn] using h9
  exact ⟨volume,⟨range,keySize,logs,large,cellsSmall,sitesSmall⟩,full.width,fun _ => le_rfl,full.fields,fixar,
    signedPacket_depths F L boxes full.fields fixar priv rep
      ((Nat.le_add_right (256*sourceVolume F L boxes rep) (2*rows)).trans_lt ((Nat.le_succ _).trans_lt range))⟩

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedNativeDemandCableCast.lean
section

/-! # Reindexing the private and live placement tables of native demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing

variable {D C ne ne' np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (he : ne = ne') (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ)

/-- The entire native table of original descriptor placements, including its default
outside the declared entries, is invariant under reindexing the cable rectangle. -/
theorem privatePair_cast_cables :
    privatePair N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      privatePair N cell edge port dir old live gap := by
  subst ne'
  rfl

/-- The team-major live placement table has the same addresses at every index. -/
theorem livePair_cast_cables :
    livePair N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      livePair N cell edge port dir old live gap := by
  subst ne'
  rfl

/-- The original ordered list of seven-word demand rows, including the widths
that index later claims, survives the cable rectangle cast. -/
theorem rows_cast_cables :
    rows N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      rows N cell edge port dir old live gap := by
  subst ne'
  rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end
