-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.HCForward
import OAI.Computability.VPVNP.SlotGraph
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import OAI.Computability.VPVNP.PermanentRegroup

-- OAI/Computability/VPVNP/HCGadgetSpanning.lean
section

/-!
# Connectivity of the directed Hamiltonian-cycle gadget

If each pair of ports and each buffer belongs to the same permutation cycle as its
neighbors, the whole variable track lies in one cycle. The separators join the tracks
in cyclic order, and a single incident port suffices to attach each clause.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv.Perm

variable {k h c : ℕ}

/-- The local connectivity conditions for variable tracks, separators and clause
vertices suffice to make the permutation a Hamiltonian cycle. -/
theorem isCycleOn_of_track_connections (π : Equiv.Perm (Vertex k h c)) (hk : 0 < k)
    (buffers : ∀ i j, π.SameCycle (prevPort i j) (.buffer i j) ∧
      π.SameCycle (.buffer i j) (nextPort i j))
    (pairs : ∀ i j, π.SameCycle (.port i j false) (.port i j true))
    (entries : ∀ i, ∃ b, π.SameCycle (.sep i) (.endpoint i b))
    (exits : ∀ i, ∃ b, π.SameCycle (.endpoint i b) (.sep (finRotate k i)))
    (clauses : ∀ a, ∃ i j b, π.SameCycle (.port i j b) (.clause a)) :
    π.IsCycleOn Set.univ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have toBuffer (i : Fin (k + 1)) (j : Fin (h + 1)) :
      π.SameCycle (.endpoint i false) (.buffer i j) := by
    induction j using Fin.induction with
    | zero => simpa using (buffers i 0).1
    | succ j ih =>
      have left : π.SameCycle (.buffer i j.castSucc) (.port i j false) := by
        simpa using (buffers i j.castSucc).2
      have right : π.SameCycle (.port i j true) (.buffer i j.succ) := by
        simpa using (buffers i j.succ).1
      exact ((ih.trans left).trans (pairs i j)).trans right
  have toEndpoint (i : Fin (k + 1)) (b : Bool) :
      π.SameCycle (.endpoint i false) (.endpoint i b) := by
    cases b with
    | false => exact SameCycle.rfl
    | true => simpa using (toBuffer i (Fin.last h)).trans (buffers i (Fin.last h)).2
  have fromSep (i : Fin (k + 1)) : π.SameCycle (.sep i) (.endpoint i false) := by
    obtain ⟨b, hb⟩ := entries i
    exact hb.trans (toEndpoint i b).symm
  have toSep (i : Fin (k + 1)) : π.SameCycle (.sep 0) (.sep i) := by
    induction i using Fin.induction with
    | zero => exact SameCycle.rfl
    | succ i ih =>
      obtain ⟨b, hb⟩ := exits i.castSucc
      have rot : finRotate (k + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      rw [rot] at hb
      exact ((ih.trans (fromSep i.castSucc)).trans (toEndpoint i.castSucc b)).trans hb
  have track (i : Fin (k + 1)) : π.SameCycle (.sep 0) (.endpoint i false) :=
    (toSep i).trans (fromSep i)
  have port (i : Fin (k + 1)) (j : Fin h) (b : Bool) : π.SameCycle (.sep 0) (.port i j b) := by
    have left : π.SameCycle (.buffer i j.castSucc) (.port i j false) := by
      simpa using (buffers i j.castSucc).2
    have first := ((track i).trans (toBuffer i j.castSucc)).trans left
    cases b with
    | false => exact first
    | true => exact first.trans (pairs i j)
  have all (v : Vertex (k + 1) h c) : π.SameCycle (.sep 0) v := by
    cases v with
    | sep i => exact toSep i
    | endpoint i b => exact (track i).trans (toEndpoint i b)
    | buffer i j => exact (track i).trans (toBuffer i j)
    | port i j b => exact port i j b
    | clause a =>
      obtain ⟨i, j, b, hab⟩ := clauses a
      exact (port i j b).trans hab
  exact ⟨π.bijective.bijOn_univ, fun x _ y _ => (all x).symm.trans (all y)⟩

end HCGadget

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/HCForwardSpanning.lean
section

/-! The assignment traversal connects all track and clause vertices in one directed cycle. -/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv.Perm

variable {k h c : ℕ} (occ : Fin h → Fin k × Fin c × Bool) (x : Fin k → Bool) (hx : Exact occ x)

private theorem same_of_step {a b : Vertex k h c} (e : nextVertex occ x hx a = b) :
    (cycleOfAssignment occ x hx).SameCycle a b := by
  change cycleOfAssignment occ x hx a = b at e
  rw [← e]
  exact (SameCycle.refl _ _).apply_right

theorem cycleOfAssignment_buffers (i : Fin k) (j : Fin (h+1)) :
    (cycleOfAssignment occ x hx).SameCycle (prevPort i j) (.buffer i j) ∧
      (cycleOfAssignment occ x hx).SameCycle (.buffer i j) (nextPort i j) := by
  cases hi : x i with
  | false =>
    refine ⟨(same_of_step occ x hx ?_).symm,
      (same_of_step occ x hx (nextVertex_nextPort occ x hx hi j)).symm⟩
    simp [nextVertex, hi]
  | true =>
    refine ⟨same_of_step occ x hx (nextVertex_prevPort occ x hx hi j), same_of_step occ x hx ?_⟩
    simp [nextVertex, hi]

theorem cycleOfAssignment_slots (i : Fin k) (j : Fin h) :
    (cycleOfAssignment occ x hx).SameCycle (.port i j false) (.port i j true) := by
  have cross : (cycleOfAssignment occ x hx).SameCycle (.port i j (!x i)) (.port i j (x i)) := by
    by_cases ha : (occ j).1 = i ∧ (occ j).2.2 = x i
    · have hin : nextVertex occ x hx (.port i j (!x i)) = .clause (occ j).2.1 := by
        rw [nextVertex_ingress, ite_eq_left ha]
      exact (same_of_step occ x hx hin).trans (same_of_step occ x hx (nextVertex_clause_of_active occ x hx ha))
    · exact same_of_step occ x hx (by rw [nextVertex_ingress, ite_eq_right ha])
  cases hi : x i
  · simpa [hi] using cross.symm
  · simpa [hi] using cross

theorem cycleOfAssignment_enter (i : Fin k) :
    ∃ b, (cycleOfAssignment occ x hx).SameCycle (.sep i) (.endpoint i b) :=
  ⟨!x i, same_of_step occ x hx rfl⟩

theorem cycleOfAssignment_exit (i : Fin k) :
    ∃ b, (cycleOfAssignment occ x hx).SameCycle (.endpoint i b) (.sep (finRotate k i)) :=
  ⟨x i, same_of_step occ x hx (by simp [nextVertex])⟩

theorem cycleOfAssignment_clauses (a : Fin c) :
    ∃ i j b, (cycleOfAssignment occ x hx).SameCycle (.port i j b) (.clause a) := by
  let j := chosen occ x hx a
  have hc := chosen_spec occ x hx a
  refine ⟨(occ j).1, j, !x (occ j).1, same_of_step occ x hx ?_⟩
  rw [nextVertex_ingress, ite_eq_left ⟨rfl, hc.2.symm⟩, hc.1]

/-- Every exact-one assignment yields a spanning directed cycle using allowed arcs. -/
theorem cycleOfAssignment_spanning (hk : 0 < k) :
    (cycleOfAssignment occ x hx).IsCycleOn Set.univ :=
  isCycleOn_of_track_connections _ hk (cycleOfAssignment_buffers occ x hx)
    (cycleOfAssignment_slots occ x hx) (cycleOfAssignment_enter occ x hx)
    (cycleOfAssignment_exit occ x hx) (cycleOfAssignment_clauses occ x hx)

end HCGadget

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/GadgetPorts.lean
section

/-! # Port neighborhoods of the exact-one Hamiltonian-cycle graph -/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

variable {k h c : ℕ} {occ : Fin h → Fin k × Fin c × Bool}

private theorem prevPort_buffer {i i' : Fin k} {j : Fin h} {b : Bool}
    (t : Fin (h + 1)) (he : prevPort (c := c) i' t = .port i j b) :
    .buffer i' t = portBuffer (c := c) i j b := by
  induction t using Fin.cases with
  | zero => simp at he
  | succ t => simp only [prevPort_succ, Vertex.port.injEq] at he; rcases he with ⟨rfl,rfl,rfl⟩; rfl

private theorem nextPort_buffer {i i' : Fin k} {j : Fin h} {b : Bool}
    (t : Fin (h + 1)) (he : nextPort (c := c) i' t = .port i j b) :
    .buffer i' t = portBuffer (c := c) i j b := by
  induction t using Fin.lastCases with
  | last => simp at he
  | cast t => simp only [nextPort_castSucc, Vertex.port.injEq] at he; rcases he with ⟨rfl,rfl,rfl⟩; rfl

theorem Allowed.from_port {i : Fin k} {j : Fin h} {b : Bool} {v : Vertex k h c}
    (edge : Allowed occ (.port i j b) v) :
    v = portBuffer i j b ∨ (v = .port i j (!b) ∧ ((occ j).1 ≠ i ∨ (occ j).2.2 = b)) ∨
      (v = .clause (occ j).2.1 ∧ (occ j).1 = i ∧ b = !(occ j).2.2) := by
  generalize hs : Vertex.port i j b = u at edge
  cases edge with
  | prevBuffer i' t => exact Or.inl (prevPort_buffer t hs.symm)
  | nextBuffer i' t => exact Or.inl (nextPort_buffer t hs.symm)
  | cross i' j' b' hcross => cases hs; exact Or.inr (Or.inl ⟨rfl, hcross⟩)
  | enterClause j' => cases hs; simp
  | _ => cases hs

theorem Allowed.to_port {i : Fin k} {j : Fin h} {b : Bool} {u : Vertex k h c}
    (edge : Allowed occ u (.port i j b)) :
    u = portBuffer i j b ∨ (u = .port i j (!b) ∧ ((occ j).1 ≠ i ∨ (occ j).2.2 = !b)) ∨
      (u = .clause (occ j).2.1 ∧ (occ j).1 = i ∧ b = (occ j).2.2) := by
  generalize hs : Vertex.port i j b = v at edge
  cases edge with
  | bufferPrev i' t => exact Or.inl (prevPort_buffer t hs.symm)
  | bufferNext i' t => exact Or.inl (nextPort_buffer t hs.symm)
  | cross i' j' b' hcross => cases hs; exact Or.inr (Or.inl (by simpa using hcross))
  | exitClause j' => cases hs; simp
  | _ => cases hs

/-- The buffer next to an endpoint, indexed by its side of the track. -/
def endpointBuffer (i : Fin k) (b : Bool) : Vertex k h c :=
  .buffer i (if b then Fin.last h else 0)

private theorem prevEndpoint_buffer {i i' : Fin k} {b : Bool}
    (t : Fin (h + 1)) (he : prevPort (c := c) i' t = .endpoint i b) :
    .buffer i' t = endpointBuffer (c := c) i b := by
  induction t using Fin.cases with
  | zero => simp only [prevPort_zero, Vertex.endpoint.injEq] at he; rcases he with ⟨rfl,rfl⟩; rfl
  | succ t => simp at he

private theorem nextEndpoint_buffer {i i' : Fin k} {b : Bool}
    (t : Fin (h + 1)) (he : nextPort (c := c) i' t = .endpoint i b) :
    .buffer i' t = endpointBuffer (c := c) i b := by
  induction t using Fin.lastCases with
  | last => simp only [nextPort_last, Vertex.endpoint.injEq] at he; rcases he with ⟨rfl,rfl⟩; rfl
  | cast t => simp at he

theorem Allowed.from_endpoint {i : Fin k} {b : Bool} {v : Vertex k h c}
    (edge : Allowed occ (.endpoint i b) v) :
    v = endpointBuffer i b ∨ v = .sep (finRotate k i) := by
  generalize hs : Vertex.endpoint i b = u at edge
  cases edge with
  | prevBuffer i' t => exact Or.inl (prevEndpoint_buffer t hs.symm)
  | nextBuffer i' t => exact Or.inl (nextEndpoint_buffer t hs.symm)
  | exitTrack i' b' => cases hs; exact Or.inr rfl
  | _ => cases hs

theorem Allowed.to_endpoint {i : Fin k} {b : Bool} {u : Vertex k h c}
    (edge : Allowed occ u (.endpoint i b)) : u = endpointBuffer i b ∨ u = .sep i := by
  generalize hs : Vertex.endpoint i b = v at edge
  cases edge with
  | bufferPrev i' t => exact Or.inl (prevEndpoint_buffer t hs.symm)
  | bufferNext i' t => exact Or.inl (nextEndpoint_buffer t hs.symm)
  | enterTrack i' b' => cases hs; exact Or.inr rfl
  | _ => cases hs

/-- The left and right neighbor of a buffer are distinct, including an empty track. -/
theorem prev_next_ne (i : Fin k) (t : Fin (h + 1)) :
    prevPort (c := c) i t ≠ nextPort i t := by
  suffices disjoint : ∀ l r : Fin (h + 1), prevPort (c := c) i l ≠ nextPort i r from disjoint t t
  intro l r
  induction l using Fin.cases <;> induction r using Fin.lastCases <;> simp

/-- A spanning permutation cannot contain a 2-cycle: a track has at least four vertices. -/
theorem no_two_cycle (π : Equiv.Perm (Vertex k h c)) (cycle : π.IsCycleOn Set.univ)
    (i : Fin k) (v : Vertex k h c) : π (π v) ≠ v := by
  intro hv
  have hcy : π.IsCycleOn (Finset.univ : Finset (Vertex k h c)) := by simpa using cycle
  have hdiv := (hcy.pow_apply_eq (Finset.mem_univ v) (n := 2)).mp
    (by simpa [pow_two] using hv)
  rw [Finset.card_univ, card_vertex] at hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  have hi : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hmul := Nat.le_mul_of_pos_left (3*h+4) hi
  omega

/-- A tour passes through each degree-two buffer from one side to the other. -/
theorem buffer_directions (π : Equiv.Perm (Vertex k h c)) (cycle : π.IsCycleOn Set.univ)
    (allowed : ∀ v, Allowed occ v (π v)) (i : Fin k) (t : Fin (h + 1)) :
    (π (.buffer i t) = nextPort i t ∧ π (prevPort i t) = .buffer i t) ∨
    (π (.buffer i t) = prevPort i t ∧ π (nextPort i t) = .buffer i t) := by
  obtain ⟨v, hv⟩ := π.surjective (.buffer i t)
  have he := allowed v
  rw [hv] at he
  have hin := allowed_to_buffer_iff.mp he
  have hout := allowed_from_buffer_iff.mp (allowed (.buffer i t))
  have hne := no_two_cycle π cycle i v
  rw [hv] at hne
  rcases hin with rfl | rfl
  · exact Or.inl ⟨hout.resolve_left hne, hv⟩
  · exact Or.inr ⟨hout.resolve_right hne, hv⟩

end HCGadget

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/HCReadback.lean
section

/-!
# Reading an assignment from a spanning cycle of the exact-one graph

At a buffer, the predecessor and successor must lie on opposite sides. Two
consecutive buffers must point in the same direction: otherwise both intervening
ports would have to send edges to the same clause vertex, or both would need
incoming edges from it. Thus a single bit determines the direction of each track.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv

variable {k h c : ℕ} {occ : Fin h → Fin k × Fin c × Bool} {π : Perm (Vertex k h c)}

private theorem cannot_return (cyc : π.IsCycleOn Set.univ) (i : Fin k) {u v : Vertex k h c}
    (go : π u = v) : π v ≠ u := by
  simpa only [go] using no_two_cycle π cyc i u

private theorem allowed_predecessor (edge : ∀ v, Allowed occ v (π v)) (v : Vertex k h c) :
    Allowed occ (π.symm v) v := by simpa using edge (π.symm v)

private theorem no_two_incoming_buffers (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (i : Fin k) (j : Fin h)
    (arrive : ∀ b, π (portBuffer i j b) = .port i j b) : False := by
  have out (b : Bool) : π (.port i j b) = .clause (occ j).2.1 := by
    rcases (edge (.port i j b)).from_port with hb | ⟨hc, _⟩ | ⟨hcl, _⟩
    · exact (cannot_return cyc i (arrive b) hb).elim
    · have he := π.injective (hc.trans (arrive (!b)).symm)
      simp [portBuffer] at he
    · exact hcl
  have he := π.injective ((out false).trans (out true).symm)
  simp at he

private theorem no_two_outgoing_buffers (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (i : Fin k) (j : Fin h)
    (depart : ∀ b, π (.port i j b) = portBuffer i j b) : False := by
  have src (b : Bool) : π.symm (.port i j b) = .clause (occ j).2.1 := by
    rcases (allowed_predecessor edge (.port i j b)).to_port with hb | ⟨hc, _⟩ | ⟨hcl, _⟩
    · have hback := (π.symm_apply_eq.mp hb).symm
      exact (cannot_return cyc i (depart b) hback).elim
    · have he := (π.symm_apply_eq.mp hc).trans (depart (!b))
      simp [portBuffer] at he
    · exact hcl
  have he := π.symm.injective ((src false).trans (src true).symm)
  simp at he

/-- The two edges of a cycle incident to a buffer have the direction indicated
by the variable bit. -/
private def trackDirection (π : Perm (Vertex k h c)) (i : Fin k) (j : Fin (h + 1))
    (bit : Bool) : Prop :=
  if bit then π (.buffer i j) = nextPort i j ∧ π (prevPort i j) = .buffer i j
  else π (.buffer i j) = prevPort i j ∧ π (nextPort i j) = .buffer i j

private theorem trackDirection_step (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (i : Fin k) (j : Fin h) (bit : Bool)
    (here : trackDirection π i j.castSucc bit)
    (options : trackDirection π i j.succ true ∨ trackDirection π i j.succ false) :
    trackDirection π i j.succ bit := by
  cases bit with
  | false =>
    rcases options with right | left
    · have dep : ∀ b, π (.port i j b) = portBuffer i j b := by
        intro b
        cases b
        · simpa [portBuffer] using (show _ ∧ _ from here).2
        · simpa [portBuffer] using (show _ ∧ _ from right).2
      exact (no_two_outgoing_buffers cyc edge i j dep).elim
    · exact left
  | true =>
    rcases options with right | left
    · exact right
    · have arr : ∀ b, π (portBuffer i j b) = .port i j b := by
        intro b
        cases b
        · simpa [portBuffer] using (show _ ∧ _ from here).1
        · simpa [portBuffer] using (show _ ∧ _ from left).1
      exact (no_two_incoming_buffers cyc edge i j arr).elim

private theorem trackDirections (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) :
    ∃ x : Fin k → Bool, ∀ i t, trackDirection π i t (x i) := by
  classical
  have options (i : Fin k) (t : Fin (h + 1)) :
      trackDirection π i t true ∨ trackDirection π i t false :=
    buffer_directions π cyc edge i t
  let x (i : Fin k) := decide (trackDirection π i 0 true)
  refine ⟨x, fun i t => ?_⟩
  induction t using Fin.induction with
  | zero =>
    by_cases hi : trackDirection π i 0 true
    · simp [x, hi]
    · simpa [x, hi] using (options i 0).resolve_left hi
  | succ j ih =>
    exact trackDirection_step cyc edge i j (x i) ih (options i j.succ)

private theorem aligned_port_buffers {x : Fin k → Bool}
    (align : ∀ i t, trackDirection π i t (x i)) (i : Fin k) (j : Fin h) :
    π (portBuffer i j (!x i)) = .port i j (!x i) ∧
    π (.port i j (x i)) = portBuffer i j (x i) := by
  have left := align i j.castSucc
  have right := align i j.succ
  cases hx : x i <;> simp [trackDirection, hx] at left right <;> simp [portBuffer, left, right]

private theorem aligned_endpoint_buffers {x : Fin k → Bool}
    (align : ∀ i t, trackDirection π i t (x i)) (i : Fin k) :
    π (endpointBuffer i (x i)) = .endpoint i (x i) ∧
    π (.endpoint i (!x i)) = endpointBuffer i (!x i) := by
  have left := align i 0
  have right := align i (Fin.last h)
  cases hx : x i <;> simp [trackDirection, hx] at left right <;> simp [endpointBuffer, left, right]

private theorem aligned_ingress {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (i : Fin k) (j : Fin h) :
    π (.port i j (!x i)) =
      if (occ j).1 = i ∧ (occ j).2.2 = x i then .clause (occ j).2.1 else .port i j (x i) := by
  rcases (edge (.port i j (!x i))).from_port with hb | ⟨direct, hinactive⟩ | ⟨detour, hi, hb⟩
  · exact (cannot_return cyc i (aligned_port_buffers align i j).1 hb).elim
  · have h : ¬ ((occ j).1 = i ∧ (occ j).2.2 = x i) := by
      rintro ⟨hi, hb⟩
      rcases hinactive with hn | hn
      · exact hn hi
      · simp [hb] at hn
    simpa [h] using direct
  · have h : (occ j).1 = i ∧ (occ j).2.2 = x i := ⟨hi, by simpa using (congrArg Bool.not hb).symm⟩
    simpa [h] using detour

private theorem aligned_detour_exit {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (i : Fin k) (j : Fin h) (active : (occ j).1 = i ∧ (occ j).2.2 = x i) :
    π (.clause (occ j).2.1) = .port i j (x i) := by
  rcases (allowed_predecessor edge (.port i j (x i))).to_port with hb | ⟨cross, _⟩ | ⟨detour, _⟩
  · exact (cannot_return cyc i (aligned_port_buffers align i j).2
      (π.symm_apply_eq.mp hb).symm).elim
  · have depart := aligned_ingress cyc edge align i j
    rw [ite_eq_left active] at depart
    have he := (π.symm_apply_eq.mp cross).trans depart
    cases he
  · exact (π.symm_apply_eq.mp detour).symm

private theorem aligned_track_end {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (i : Fin k) :
    π (.sep i) = .endpoint i (!x i) ∧ π (.endpoint i (x i)) = .sep (finRotate k i) := by
  obtain ⟨arrive, depart⟩ := aligned_endpoint_buffers align i
  constructor
  · rcases (allowed_predecessor edge (.endpoint i (!x i))).to_endpoint with hb | hs
    · exact (cannot_return cyc i depart (π.symm_apply_eq.mp hb).symm).elim
    · exact (π.symm_apply_eq.mp hs).symm
  · exact (edge (.endpoint i (x i))).from_endpoint.resolve_left (cannot_return cyc i arrive)

private theorem aligned_exact {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i)) :
    Exact occ x := by
  intro a
  obtain ⟨j, hcl, hpred⟩ := allowed_to_clause_iff.mp (allowed_predecessor edge (.clause a))
  have toClause := (π.symm_apply_eq.mp hpred).symm
  have active : x (occ j).1 = (occ j).2.2 := by
    by_contra h
    have he : (!(occ j).2.2) = x (occ j).1 := by
      cases ha : (occ j).2.2 <;> cases hx : x (occ j).1 <;> simp_all
    rw [he, (aligned_port_buffers align (occ j).1 j).2] at toClause
    cases toClause
  refine ⟨j, ⟨hcl, active⟩, ?_⟩
  rintro s ⟨hs, hv⟩
  have from_s := aligned_ingress cyc edge align (occ s).1 s
  rw [ite_eq_left ⟨rfl, hv.symm⟩, hs] at from_s
  have he := π.injective (from_s.trans toClause.symm)
  exact (Vertex.port.inj he).2.1

private theorem read_aligned_cycle {x : Fin k → Bool} (cyc : π.IsCycleOn Set.univ)
    (edge : ∀ v, Allowed occ v (π v)) (align : ∀ i t, trackDirection π i t (x i))
    (exactly : Exact occ x) (v : Vertex k h c) : π v = nextVertex occ x exactly v := by
  cases v with
  | sep i => exact (aligned_track_end cyc edge align i).1
  | endpoint i b =>
    by_cases hb : b = x i
    · subst b
      simpa [nextVertex] using (aligned_track_end cyc edge align i).2
    · have he : b = !(x i) := by cases b <;> cases hx : x i <;> simp_all
      rw [nextVertex, ite_eq_right hb, he]
      exact (aligned_endpoint_buffers align i).2
  | buffer i j =>
    have atBuffer := align i j
    cases hi : x i <;> simp [trackDirection, hi] at atBuffer <;> simp [nextVertex, hi, atBuffer]
  | port i j b =>
    by_cases hb : b = x i
    · subst b
      simpa [nextVertex] using (aligned_port_buffers align i j).2
    · have he : b = !(x i) := by cases b <;> cases hx : x i <;> simp_all
      rw [he, nextVertex_ingress]
      exact aligned_ingress cyc edge align i j
  | clause a =>
    let j := chosen occ x exactly a
    obtain ⟨hcl, hv⟩ := chosen_spec occ x exactly a
    have he := aligned_detour_exit cyc edge align (occ j).1 j ⟨rfl, hv.symm⟩
    change π (.clause a) = .port (occ j).1 j (occ j).2.2
    simpa only [j, hcl, hv] using he

/-- Every allowed spanning cycle is precisely the traversal constructed from
an assignment satisfying every exact-one constraint. -/
theorem exists_exact_assignment (cyc : π.IsCycleOn Set.univ) (edge : ∀ v, Allowed occ v (π v)) :
    ∃ (x : Fin k → Bool) (hx : Exact occ x), π = cycleOfAssignment occ x hx := by
  obtain ⟨x, align⟩ := trackDirections cyc edge
  let hx := aligned_exact cyc edge align
  exact ⟨x, hx, Equiv.ext (read_aligned_cycle cyc edge align hx)⟩

/-- The outgoing arc at each separator recovers its track bit, so distinct
satisfying assignments give distinct tours. -/
theorem cycleOfAssignment_injective (occ : Fin h → Fin k × Fin c × Bool) :
    Function.Injective (fun x : {x : Fin k → Bool // Exact occ x} =>
      cycleOfAssignment occ x.val x.property) := by
  intro x y he
  apply Subtype.ext
  funext i
  have e := Equiv.congr_fun he (.sep i)
  have hb := (Vertex.endpoint.inj (show Vertex.endpoint (h := h) (c := c) i (!(x.val i)) =
    .endpoint i (!(y.val i)) from e)).2
  simpa using congrArg Bool.not hb

end HCGadget

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/HCWeighted.lean
section

/-!
# Exact-one generating polynomials as Hamiltonian-cycle projections

Each satisfying assignment yields one allowed spanning cycle. Its entry arcs
record the selected variable weights. Summing the weights of these cycles
therefore gives the weighted exact-one polynomial over any commutative ring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open MvPolynomial Equiv
open scoped Classical

variable {R τ : Type*} [CommSemiring R] {k h c : ℕ}
variable (occ : Fin h → Fin k × Fin c × Bool)

/-- The entering arc records a true bit by its variable or scalar weight. All
other allowed arcs carry one. -/
def arcWeight (w : Projection R (Fin k) τ) : Vertex k h c → Vertex k h c → τ ⊕ R
  | .sep i, .endpoint _ false => w i
  | _, _ => .inr 1

theorem product_cycleOfAssignment (w : Projection R (Fin k) τ) (x : Fin k → Bool)
    (hx : Exact occ x) :
    (∏ v, (arcWeight w v (cycleOfAssignment occ x hx v)).elim X C) =
      ∏ i, if x i then (w i).elim X C else 1 := by
  classical
  let S : Finset (Vertex k h c) := Finset.univ.image Vertex.sep
  have toS : (∏ v, (arcWeight w v (cycleOfAssignment occ x hx v)).elim X C) =
      ∏ v ∈ S, (arcWeight w v (cycleOfAssignment occ x hx v)).elim X C := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro v _ hv
    cases v with
    | sep i => exact False.elim (hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    | endpoint | buffer | port | clause => simp [arcWeight]
  rw [toS, show S = _ from rfl, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro i _
    cases hi : x i <;> simp [nextVertex, hi, arcWeight]
  · exact fun _ _ _ _ he => Vertex.sep.inj he

/-- Spanning cycles in the exact-one gadget that follow an allowed directed edge at every
vertex. -/
abbrev Admissible (occ : Fin h → Fin k × Fin c × Bool) :=
  {π : Perm (Vertex k h c) // π.IsCycleOn Set.univ ∧ ∀ v, Allowed occ v (π v)}

/-- Turn an exact satisfying assignment into its directed spanning cycle through the variable
tracks and clause vertices. -/
noncomputable def toCycle (hk : 0 < k) (x : {x : Fin k → Bool // Exact occ x}) : Admissible occ :=
  ⟨cycleOfAssignment occ x x.2, cycleOfAssignment_spanning occ x x.2 hk, nextVertex_allowed occ x x.2⟩

/-- The weight-preserving encoding of exact-one assignments as allowed Hamiltonian tours. -/
noncomputable def assignmentsEquiv (hk : 0 < k) :
    {x : Fin k → Bool // Exact occ x} ≃ Admissible occ :=
  Equiv.ofBijective (toCycle occ hk) ⟨
    fun _ _ e => cycleOfAssignment_injective occ (congrArg Subtype.val e),
    fun π => by
      obtain ⟨x, hx, he⟩ := exists_exact_assignment π.2.1 π.2.2
      exact ⟨⟨x, hx⟩, Subtype.ext he.symm⟩⟩

section

variable {S : Type*} [CommRing S]

theorem weightedProjectionSlots (hk : 0 < k) (w : Projection S (Fin k) τ) :
    ∃ ψ : Projection S (Fin (k * (3 * h + 4) + c) × Fin (k * (3 * h + 4) + c)) τ,
      ψ.hom (hamiltonianCyclePolynomial S (k * (3 * h + 4) + c)) =
        ∑ x : {x : Fin k → Bool // Exact occ x}, ∏ i, if x.val i then (w i).elim X C else 1 := by
  classical
  let e := (Fintype.equivFinOfCardEq (card_vertex k h c)).symm
  have hm : 0 < k * (3 * h + 4) + c := Nat.add_pos_left (Nat.mul_pos hk (by omega)) _
  obtain ⟨ψ, he⟩ := hamiltonian_projection_on_allowed e hm (Allowed occ) (arcWeight w)
  refine ⟨ψ, he.trans ?_⟩
  symm
  let aweight (x : {x : Fin k → Bool // Exact occ x}) :=
    ∏ i, if x.val i then (w i).elim X C else 1
  let cweight (π : Admissible occ) := ∏ v, (arcWeight w v (π.val v)).elim X C
  refine @Fintype.sum_equiv _ _ _ ?_ ?_ _ (assignmentsEquiv occ hk) aweight cweight ?_
  intro x
  exact (product_cycleOfAssignment occ w x.val x.2).symm

/-- Projection from a Hamiltonian polynomial of explicit order for any positive-width
exact-one formula, allowing repeated literals and empty clauses. -/
theorem weighted_projection (φ : HardnessCNF.CNF k) (hk : 0 < k) (w : Projection S (Fin k) τ) :
    ∃ ψ : Projection S (Fin (k * (3 * HardnessCNF.literalCount φ + 4) + φ.length) ×
        Fin (k * (3 * HardnessCNF.literalCount φ + 4) + φ.length)) τ,
      ψ.hom (hamiltonianCyclePolynomial S (k * (3 * HardnessCNF.literalCount φ + 4) + φ.length)) =
        ExactOne.weightedExactOne φ (fun i => (w i).elim X C) := by
  obtain ⟨ψ, he⟩ := weightedProjectionSlots (ExactOne.occurrences φ) hk w
  refine ⟨ψ, he.trans ?_⟩
  rw [ExactOne.weightedExactOne_eq_sum]
  let e : {x : Fin k → Bool // Exact (ExactOne.occurrences φ) x} ≃
      {x : Fin k → Bool // ExactOne.Holds φ x} := Equiv.subtypeEquivRight (fun x => (ExactOne.holds_iff_unique_occurrence φ x).symm)
  let wt (x : Fin k → Bool) : MvPolynomial τ S := ∏ i, if x i then (w i).elim X C else 1
  exact Fintype.sum_equiv e (fun x => wt x.val) (fun x => wt x.val) fun _ => rfl

end

end HCGadget

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentCoefficient.lean
section

/-!
# The permanent as a squarefree column coefficient

In a product of row forms, a summand chooses one column in each row. It contributes
to the monomial using every column once precisely when the choices form a permutation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped BigOperators

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]

/-- One occurrence of each column. -/
noncomputable def fullDegree (V : Type*) [Fintype V] : V →₀ ℕ :=
  ∑ j : V, Finsupp.single j 1

@[simp] theorem fullDegree_apply (j : V) : fullDegree V j = 1 := by
  simp [fullDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem degrees_eq_full_iff (f : V → V) :
    (∑ i, Finsupp.single (f i) 1) = fullDegree V ↔ Function.Bijective f := by
  constructor
  · intro h
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, rfl⟩
    intro j
    by_contra! hmiss
    have hj := DFunLike.congr_fun h j
    simp [Finsupp.finsetSum_apply, hmiss] at hj
  · intro hf
    exact (Equiv.ofBijective f hf).sum_comp (fun j => Finsupp.single j 1)

omit [Fintype V] [DecidableEq V] in
theorem prod_monomials {I : Type*} (s : Finset I) (d : I → V →₀ ℕ) (a : I → R) :
    (∏ i ∈ s, monomial (d i) (a i)) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- The product of the row forms over an arbitrary finite index type. -/
noncomputable def rowProduct (M : Matrix V V R) : MvPolynomial V R :=
  ∏ i, ∑ j, C (M i j) * X j

theorem coeff_rowProduct (M : Matrix V V R) : (rowProduct M).coeff (fullDegree V) = M.permanent := by
  classical
  simp only [rowProduct, Fintype.prod_sum, C_mul_X_eq_monomial, prod_monomials, coeff_sum,
    coeff_monomial, degrees_eq_full_iff]
  rw [← Finset.sum_filter]
  have hsub := Finset.sum_subtype (p := Function.Bijective (α := V) (β := V))
    (F := inferInstance)
    (Finset.univ.filter Function.Bijective) (fun x => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))
    (fun f : V → V => ∏ i, M i (f i))
  rw [hsub]
  calc
    _ = ∑ e : Equiv.Perm V, ∏ i, M i (e i) :=
      Equiv.bijectiveEquiv.sum_comp (fun e : Equiv.Perm V => ∏ i, M i (e i))
    _ = M.permanent := Matrix.permanent_transpose M

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentEquality.lean
section

/-!
# An equality gadget for the permanent

The three internal rows have column weights `(-b,-b,b)`, `(-1,-1,1)`,
and `(1,1,1)`. The first two rows can also exit with weights `A` and `B`.
Taking the coefficient that fills every internal column exactly once
cancels the choices that use only one incoming port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- Product of the three internal row forms, including the two possible exits. -/
noncomputable def equalityRows (b A B : R) : MvPolynomial (Fin 3) R :=
  (-C b * X 0 - C b * X 1 + C b * X 2 + C A) *
    (-X 0 - X 1 + X 2 + C B) * (X 0 + X 1 + X 2)

/-- Weights of the internal directed edges, in port order. -/
def equalityMatrix (b : R) : Matrix (Fin 3) (Fin 3) R :=
  !![-b, -b, b; -1, -1, 1; 1, 1, 1]

/-- Each row chooses an internal column or exits the gadget. -/
theorem equalityRows_eq_prod (b A B : R) :
    equalityRows b A B = ∏ i : Fin 3,
      ((∑ j : Fin 3, C (equalityMatrix b i j) * X j) + C (![A, B, 0] i)) := by
  rw [Fin.prod_univ_three]
  simp [equalityRows, equalityMatrix, Fin.sum_univ_three, sub_eq_add_neg]

private theorem eq_fullDegree_three (d : Fin 3 →₀ ℕ) :
    d = fullDegree (Fin 3) ↔ d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 1 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h₀, h₁, h₂⟩
    ext j
    fin_cases j <;> simpa

/-- When neither port enters, the internal cycle covers have total weight
one. When both enter, the two exits contribute `A * B`. -/
theorem coeff_equalityRows (b A B : R) (hb : -2 * b = 1) (i₀ i₁ : Bool) :
    ((if i₀ then X 0 else 1) * (if i₁ then X 1 else 1) *
      equalityRows b A B).coeff (fullDegree (Fin 3)) =
      if i₀ then (if i₁ then A * B else 0) else (if i₁ then 0 else 1) := by
  cases i₀ <;> cases i₁ <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one] <;>
    simp only [equalityRows, X, C_apply, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg,
      monomial_mul_monomial, AddMonoidAlgebra.coeff_add, coeff_neg, coeff_monomial, eq_fullDegree_three,
      Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_apply] <;>
    simp (config := { decide := true })
  · calc
      _ = -2 * b := by ring
      _ = 1 := hb
  all_goals ring

/-- In a field of characteristic different from two, the required weight
`b = −1/2` remains normalized after applying any coefficient homomorphism. -/
theorem map_neg_half_normalized {F : Type*} [Field F] (q : ℕ) [CharP F q]
    (hq : q ≠ 2) (φ : F →+* R) : -2 * φ (-(2 : F)⁻¹) = 1 := by
  have h₂ : (2 : F) ≠ 0 := Ring.two_ne_zero (by simpa [ringChar.eq F q] using hq)
  have h : -(2 : F) * (-(2 : F)⁻¹) = 1 := by simp [h₂]
  simpa [map_ofNat] using congrArg φ h

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentRings.lean
section

/-!
# Variable rings in the permanent reduction

Each row of a variable ring chooses its own column or the next column cyclically.
Covering all columns exactly once forces a common choice throughout each ring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open scoped BigOperators

/-- One ring of length `m + 2` for each of the `k` variables. -/
abbrev RingRow (k m : ℕ) := Fin k × Fin (m + 2)

variable {k m : ℕ}

/-- The false edge stays in the column of its row. The true edge advances cyclically. -/
def ringTarget (u : RingRow k m) (b : Bool) : RingRow k m :=
  (u.1, if b then u.2 + 1 else u.2)

/-- Two consecutive rows of a permutation must make the same choice. -/
private theorem ringChoice_step (b : RingRow k m → Bool)
    (hb : Function.Bijective fun u => ringTarget u (b u))
    (v : Fin k) (j : Fin (m + 1)) :
    b (v, j.succ) = b (v, j.castSucc) := by
  cases hj : b (v, j.castSucc) <;> cases hs : b (v, j.succ)
  · rfl
  · obtain ⟨⟨v', i⟩, hi⟩ := hb.2 (v, j.succ)
    have hv : v' = v := congrArg Prod.fst hi
    subst v'
    have hc := congrArg Prod.snd hi
    cases h : b (v, i) with
    | false =>
      have e : i = j.succ := by simpa [ringTarget, h] using hc
      rw [e, hs] at h
      contradiction
    | true =>
      have e : i + 1 = j.castSucc + 1 := by simpa [ringTarget, h, Fin.coeSucc_eq_succ] using hc
      rw [add_right_cancel e, hj] at h
      contradiction
  · have e := hb.1 (a₁ := (v, j.castSucc)) (a₂ := (v, j.succ))
        (by simp [ringTarget, hj, hs, Fin.coeSucc_eq_succ])
    exact (Fin.castSucc_lt_succ.ne (congrArg Prod.snd e)).elim
  · rfl

/-- The destinations permute all ring positions exactly when each variable chooses
one of its two orientations consistently. -/
theorem ringTarget_bijective_iff (b : RingRow k m → Bool) :
    (Function.Bijective fun u => ringTarget u (b u)) ↔
      ∀ v j, b (v, j) = b (v, 0) := by
  constructor
  · intro hb v j
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact (ringChoice_step b hb v j).trans ih
  · intro h
    constructor
    · rintro ⟨v, i⟩ ⟨w, j⟩ he
      have hw : v = w := congrArg Prod.fst he
      subst w
      have hc := congrArg Prod.snd he
      cases hv : b (v, 0) <;> simpa [ringTarget, h v i, h v j, hv] using hc
    · rintro ⟨v, i⟩
      cases hv : b (v, 0) with
      | false => exact ⟨(v, i), by simp [ringTarget, h v i, hv]⟩
      | true => exact ⟨(v, i - 1), by simp [ringTarget, h v (i - 1), hv]⟩

/-- The full column monomial selects precisely the consistent ring choices. -/
theorem ringDegrees_eq_full_iff (b : RingRow k m → Bool) :
    (∑ u, Finsupp.single (ringTarget u (b u)) 1) = fullDegree (RingRow k m) ↔
      ∀ v j, b (v, j) = b (v, 0) := by
  rw [degrees_eq_full_iff, ringTarget_bijective_iff]

/-- Reading the orientation at position zero identifies consistent choices with
Boolean assignments to the variables. -/
def ringChoicesEquiv (k m : ℕ) :
    {b : RingRow k m → Bool // ∀ v j, b (v, j) = b (v, 0)} ≃ (Fin k → Bool) where
  toFun b v := b.1 (v, 0)
  invFun x := ⟨fun u => x u.1, fun _ _ => rfl⟩
  left_inv b := Subtype.ext (funext fun u => (b.2 u.1 u.2).symm)
  right_inv _ := rfl

open scoped Classical in
/-- After imposing the full ring-column degree, the sum over row choices counts
each Boolean assignment once, with its original weight. -/
theorem sum_ring_choices {A : Type*} [AddCommMonoid A] (weight : (RingRow k m → Bool) → A) :
    (∑ b, if (∑ u, Finsupp.single (ringTarget u (b u)) 1) = fullDegree (RingRow k m)
      then weight b else 0) = ∑ x : Fin k → Bool, weight (fun u => x u.1) := by
  simp_rw [ringDegrees_eq_full_iff]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun b : RingRow k m → Bool =>
    ∀ v j, b (v, j) = b (v, 0)) _ (by simp)]
  exact (ringChoicesEquiv k m).symm.sum_comp (fun b => weight b.val) |>.symm

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentGraph.lean
section

/-!
# The cycle-cover graph for exact-one clauses

For each occurrence `g` there are three internal vertices. Its first port meets the
arc of the variable ring corresponding to the satisfying literal. Its second port
meets the loop of its clause. Separate occurrence gadgets distinguish all parallel
clause loops. One unmarked row on each ring carries the weight of a true assignment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

/-- Vertices outside the equality gadgets, consisting of variable-ring rows and clause
vertices. -/
abbrev Exterior (k m c : ℕ) := RingRow k m ⊕ Fin c
/-- The three internal vertices of each literal occurrence's equality gadget. -/
abbrev Interior (m : ℕ) := Fin m × Fin 3
/-- The full index set of the permanent matrix, including the equality gadgets, rings, and
clauses. -/
abbrev Vertex (k m c : ℕ) := Interior m ⊕ Exterior k m c

variable {k m c : ℕ} (occ : Fin m → Fin k × Fin c × Bool)

/-- The ring row assigned to an occurrence, on the ring of that occurrence's variable. -/
def markedPosition (g : Fin m) : RingRow k m := ((occ g).1, ⟨g.val, by omega⟩)

/-- The marked arc exists only on the ring of the occurrence's variable and only in
its satisfying direction. -/
def markedPort (u : RingRow k m) (choice : Bool) : Option (Fin m) :=
  if h : u.2.val < m then
    let g : Fin m := ⟨u.2.val, h⟩
    if (occ g).1 = u.1 ∧ choice = (occ g).2.2 then some g else none
  else none

theorem markedPort_eq_some (u : RingRow k m) (a : Bool) (g : Fin m) :
    markedPort occ u a = some g ↔ u = markedPosition occ g ∧ a = (occ g).2.2 := by
  rcases u with ⟨v, j⟩
  by_cases h : j.val < m
  · let z : Fin m := ⟨j.val, h⟩
    simp only [markedPort, h, dite_true]
    change (if (occ z).1 = v ∧ a = (occ z).2.2 then some z else none) = some g ↔ _
    split_ifs with hz
    · constructor
      · rintro hg
        obtain rfl := Option.some.inj hg
        exact ⟨Prod.ext hz.1.symm (Fin.ext rfl), hz.2⟩
      · rintro ⟨hpos, _⟩
        congr 1
        exact Fin.ext (congrArg (fun u : RingRow k m => u.2.val) hpos)
    · simp
      intro hpos hbit
      have he : z = g := Fin.ext (congrArg (fun u : RingRow k m => u.2.val) hpos)
      exact hz ⟨he ▸ (congrArg Prod.fst hpos).symm, he ▸ hbit⟩
  · simp [markedPort, h]
    intro hpos _
    have := congrArg (fun u : RingRow k m => u.2.val) hpos
    change j.val = g.val at this
    omega

/-- Destination of a ring arc, before the gadget's internal rows are expanded. -/
def ringEntry (u : RingRow k m) (a : Bool) : Vertex k m c :=
  (markedPort occ u a).elim (.inr (.inl (ringTarget u a))) (fun g => .inl (g, 0))

/-- The exterior ring vertex reached when an occurrence gadget takes the satisfying ring
direction. -/
def ringExit (g : Fin m) : Exterior k m c := .inl (ringTarget (markedPosition occ g) (occ g).2.2)

/-- The clause vertex connected to the outgoing clause port of this occurrence. -/
def clauseExit (g : Fin m) : Exterior k m c := .inr (occ g).2.1

/-- A true ring direction uses a variable label only on the dedicated row `m`. -/
def ringLabel {F : Type*} [One F] (u : RingRow k m) (a : Bool) : Fin k ⊕ F :=
  if a = true ∧ u.2.val = m then .inl u.1 else .inr 1

/-- Evaluate a ring arc at the supplied weights. Only the true direction on the dedicated row
`m` contributes the variable weight. -/
def ringWeight {R : Type*} [One R] (w : Fin k → R) (u : RingRow k m) (a : Bool) : R :=
  (ringLabel u a).elim w id

/-- The two ring arcs have distinct endpoints, including at a marked occurrence. -/
theorem ringEntry_ne (u : RingRow k m) : ringEntry occ u false ≠ ringEntry occ u true := by
  intro he
  cases h₀ : markedPort occ u false with
  | none =>
    cases h₁ : markedPort occ u true with
    | none =>
      simp [ringEntry, h₀, h₁, ringTarget] at he
      have hz : (0 : Fin (m + 2)) = 1 := add_left_cancel (a := u.2)
        (by simpa using congrArg Prod.snd he)
      exact zero_ne_one hz
    | some g => simp [ringEntry, h₀, h₁] at he
  | some g =>
    cases h₁ : markedPort occ u true with
    | none => simp [ringEntry, h₀, h₁] at he
    | some z =>
      have eq : g = z := by simpa [ringEntry, h₀, h₁] using he
      subst z
      have ha := (markedPort_eq_some occ _ _ _).mp h₀
      have hb := (markedPort_eq_some occ _ _ _).mp h₁
      exact Bool.false_ne_true (ha.2.trans hb.2.symm)

/-- Every adjacency entry is a single variable or a single scalar. -/
def graphLabels {F : Type*} [CommRing F] (b : F) : Vertex k m c → Vertex k m c → Fin k ⊕ F
  | .inl (g, i), .inl (h, j) => .inr (if g = h then equalityMatrix b i j else 0)
  | .inl (g, i), .inr v => .inr (if (i = 0 ∧ v = ringExit occ g) ∨
      (i = 1 ∧ v = clauseExit occ g) then 1 else 0)
  | .inr (.inl u), v => if v = ringEntry occ u false then ringLabel u false else
      if v = ringEntry occ u true then ringLabel u true else .inr 0
  | .inr (.inr a), .inl (g, j) => .inr (if (occ g).2.1 = a ∧ j = 1 then 1 else 0)
  | .inr (.inr _), .inr _ => .inr 0

/-- The matrix obtained by evaluating all arc labels of the permanent gadget at the specified
weights and equality-gadget parameter. -/
def graphMatrix {R : Type*} [CommRing R] (w : Fin k → R) (b : R) : Matrix (Vertex k m c) (Vertex k m c) R :=
  fun u v => (graphLabels occ b u v).elim w id

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentExpandedTerm.lean
section

/-!
# Expanding the rows outside the equality gadgets

A term chooses a direction in each variable-ring row and an occurrence in
each clause row. The internal gadget rows are kept together until their
three squarefree column coefficients are extracted.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {k m c : ℕ} {R : Type*} [CommRing R]

/-- The summand associated to the choices in all exterior rows. -/
noncomputable def expandedTerm (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) (a : RingRow k m → Bool) (y : Fin c → Fin m) :
    MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R) :=
  (∏ g, rename (Prod.mk g) (equalityRows (C b) (X (ringExit occ g)) (X (clauseExit occ g)))) *
    (∏ u, C (C (ringWeight w u (a u))) *
      sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u (a u)))) *
    (∏ i, if (occ (y i)).2.1 = i then X (y i, 1) else 0)

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentGraphRows.lean
section

/-!
# Row factors of the exact-one cycle-cover graph

Regard the exterior columns as variables of the coefficient ring. Each occurrence
then supplies its three internal row factors, with the two exits contributing
exterior column variables. Each variable-ring row chooses one of two directions,
and each clause row chooses an occurrence in that clause.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {k m c : ℕ} {R : Type*} [CommRing R]
variable (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R) (b : R)

private theorem equalityMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (i j : Fin 3) :
    f (equalityMatrix b i j) = equalityMatrix (f b) i j := by
  fin_cases i <;> fin_cases j <;> simp [equalityMatrix]

private theorem interiorRow (g : Fin m) (i : Fin 3) :
    sumAlgEquiv R (Interior m) (Exterior k m c)
      (∑ v, C (graphMatrix occ w b (.inl (g, i)) v) * X v) =
      rename (Prod.mk g)
        ((∑ j : Fin 3, C (equalityMatrix (C b) i j) * X j) +
          C (![X (ringExit occ g), X (clauseExit occ g), 0] i)) := by
  rw [Fintype.sum_sum_type]
  simp only [map_add, map_sum, map_mul, rename_C, rename_X,
    sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, sumAlgEquiv_C_inl]
  congr 1
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [graphMatrix, graphLabels, apply_ite, ite_mul, equalityMatrix_map]
  · fin_cases i <;> simp [graphMatrix, graphLabels, apply_ite, ite_mul]

private theorem ringRow (u : RingRow k m) :
    sumAlgEquiv R (Interior m) (Exterior k m c)
      (∑ v, C (graphMatrix occ w b (.inr (.inl u)) v) * X v) =
      ∑ a : Bool, C (C (ringWeight w u a)) *
        sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u a)) := by
  have e (v : Vertex k m c) :
      graphMatrix occ w b (.inr (.inl u)) v =
        (if v = ringEntry occ u true then ringWeight w u true else 0) +
        (if v = ringEntry occ u false then ringWeight w u false else 0) := by
    by_cases h : v = ringEntry occ u false
    · subst v
      simp [graphMatrix, graphLabels, ringWeight, ringEntry_ne]
    · by_cases ht : v = ringEntry occ u true <;>
        simp [graphMatrix, graphLabels, h, ht, ringWeight, (ringEntry_ne occ u).symm]
  simp only [e, Fintype.sum_bool, map_add, add_mul, Finset.sum_add_distrib, apply_ite C,
    map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_mul,
    sumAlgEquiv_C_inl]

private theorem clauseRow (a : Fin c) :
    sumAlgEquiv R (Interior m) (Exterior k m c)
      (∑ v, C (graphMatrix occ w b (.inr (.inr a)) v) * X v) =
      ∑ g : Fin m, if (occ g).2.1 = a then X (g, 1) else 0 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, map_add, map_sum, map_mul,
    sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, sumAlgEquiv_C_inl]
  simp only [graphMatrix, graphLabels, Sum.elim_inr, id_eq, map_zero, zero_mul, Finset.sum_const_zero,
    add_zero]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : (occ g).2.1 = a <;> simp [hg, apply_ite, ite_mul]

/-- Decomposition into one equality factor per occurrence and one choice factor per
exterior row. The coefficients of the internal polynomials are exterior polynomials. -/
theorem rowProduct_split :
    sumAlgEquiv R (Interior m) (Exterior k m c) (rowProduct (graphMatrix occ w b)) =
      (∏ g, rename (Prod.mk g)
        (equalityRows (C b) (X (ringExit occ g)) (X (clauseExit occ g)))) *
      (∏ u : RingRow k m, ∑ a : Bool, C (C (ringWeight w u a)) *
        sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u a))) *
      (∏ a : Fin c, ∑ g, if (occ g).2.1 = a then X (g, 1) else 0) := by
  rw [rowProduct, map_prod]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, interiorRow, ringRow,
    clauseRow, equalityRows_eq_prod, map_prod, mul_assoc]

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentDirect.lean
section

/-!
# Direct ring edges

An unmarked edge contributes its destination column immediately. A marked edge
acquires its exterior column when the occurrence gadget uses its ring exit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

/-- Product of the exterior column variables contributed by direct ring edges. -/
noncomputable def directProduct {k m c : ℕ} {R : Type*} [CommSemiring R]
    (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool) :
    MvPolynomial (Exterior k m c) R :=
  ∏ u, if (markedPort occ u (a u)).isSome then 1 else X (.inl (ringTarget u (a u)))

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentExteriorDegree.lean
section

/-!
# The exterior column coefficient of the exact-one graph

After the internal gadgets have supplied their exits, each clause contributes its
own column and each ring row contributes the column of its chosen direction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped BigOperators Classical

/-- The squarefree exterior monomial occurs exactly when every variable ring has
a single common orientation. -/
theorem coeff_ring_clause_columns {k m c : ℕ} {R : Type*} [CommSemiring R]
    (a : RingRow k m → Bool) :
    ((∏ u : RingRow k m, (X (.inl (ringTarget u (a u))) : MvPolynomial (Exterior k m c) R)) *
      ∏ z : Fin c, (X (Sum.inr z) : MvPolynomial (Exterior k m c) R)).coeff
        (fullDegree (Exterior k m c)) =
      if ∀ v j, a (v, j) = a (v, 0) then 1 else 0 := by
  let f : Exterior k m c → Exterior k m c := Sum.map (fun u => ringTarget u (a u)) id
  erw [← Fintype.prod_sum_type (fun u => (X (f u) : MvPolynomial (Exterior k m c) R))]
  simp only [X, prod_monomials, Finset.prod_const_one, coeff_monomial,
    degrees_eq_full_iff, f, Sum.map_bijective, Function.bijective_id, and_true,
    ringTarget_bijective_iff]

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentRingWeight.lean
section

/-!
# Weight of a consistent variable ring

Only position `m` of each ring carries the variable weight. Multiplying the
row weights for a consistent choice therefore contributes one factor for
each variable assigned true.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

/-- For consistent ring orientations the product of all row weights is the
weight of the corresponding Boolean assignment. -/
theorem prod_ringWeight {k m : ℕ} {R : Type*} [CommMonoid R] (w : Fin k → R)
    (a : RingRow k m → Bool) (x : Fin k → Bool) (hx : ∀ v j, a (v, j) = x v) :
    (∏ u, ringWeight w u (a u)) = ∏ v, if x v then w v else 1 := by
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro v _
  let j₀ : Fin (m + 2) := ⟨m, by omega⟩
  rw [Finset.prod_eq_single_of_mem j₀ (Finset.mem_univ _)]
  · cases hv : x v <;> simp [ringWeight, ringLabel, hx, hv, j₀]
  · intro j _ hj
    have hval : j.val ≠ m := fun he => hj (Fin.ext he)
    simp [ringWeight, ringLabel, hval]

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentFactors.lean
section

/-!
# Coefficient extraction on disjoint variable blocks

When a product has one factor for each block of variables, each choice of monomials
in the factors contributes to a different monomial of the product.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped BigOperators

variable {G J V R : Type*} [CommSemiring R]

private theorem blockDegrees_apply [Fintype G] (d : G → J →₀ ℕ) (g : G) (j : J) :
    (∑ i, (d i).mapDomain (Prod.mk i)) (g, j) = d g j := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single g]
  · exact Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective g) _ _
  · intro i _ hi
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨_, he⟩
    exact hi (congrArg Prod.fst he)
  · simp

private theorem blockDegrees_eq_full_iff [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] (d : G → J →₀ ℕ) :
    (∑ i, (d i).mapDomain (Prod.mk i)) = fullDegree (G × J) ↔ d = fun _ => fullDegree J := by
  constructor
  · intro h
    funext g
    ext j
    simpa only [blockDegrees_apply, fullDegree_apply] using DFunLike.congr_fun h (g, j)
  · rintro rfl
    ext ⟨g, j⟩
    simp only [blockDegrees_apply, fullDegree_apply]

/-- Each block must supply exactly its own squarefree monomial. -/
theorem coeff_fullDegree_prod_rename [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J]
    (f : G → MvPolynomial J R) :
    (∏ g, rename (Prod.mk g) (f g)).coeff (fullDegree (G × J)) =
      ∏ g, (f g).coeff (fullDegree J) := by
  classical
  have hexp (g : G) : rename (Prod.mk g) (f g) =
      ∑ d ∈ (f g).support, monomial (d.mapDomain (Prod.mk g)) ((f g).coeff d) := by
    conv_lhs => rw [(f g).as_sum, map_sum]
    simp only [rename_monomial]
  simp only [hexp, Finset.prod_univ_sum, prod_monomials, coeff_sum, coeff_monomial,
    blockDegrees_eq_full_iff, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Fintype.mem_piFinset, mem_support_iff, not_forall, not_not] at h
    obtain ⟨g, hg⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ g) hg).symm

/-- Squarefree coefficient extraction across a sum of variable types can be performed
in two steps, first in the left block and then in the right block. -/
theorem coeff_fullDegree_sum [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    (p : MvPolynomial (J ⊕ V) R) :
    p.coeff (fullDegree (J ⊕ V)) =
      ((sumAlgEquiv R J V p).coeff (fullDegree J)).coeff (fullDegree V) := by
  change p.coeff (fullDegree (J ⊕ V)) =
    (AddMonoidAlgebra.domCongr R R Finsupp.sumFinsuppAddEquivProdFinsupp p).coeff
      (fullDegree J, fullDegree V)
  rw [AddMonoidAlgebra.coeff_domCongr]
  congr 1
  ext (j | v) <;> simp only [fullDegree_apply, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl,
    Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr]

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentPortProduct.lean
section

/-!
# Coefficient of a product of equality gadgets

Each copy has three private columns. Once the incoming port choices have been
fixed, the squarefree coefficient factors across copies. A disagreement in a
single copy makes the entire coefficient vanish.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- All incoming port pairs must agree, and each used pair contributes both
of its exit weights. -/
theorem coeff_portProduct {m : ℕ} (b : R) (hb : -2 * b = 1) (A B : Fin m → R)
    (active picked : Fin m → Bool) :
    ((∏ g, rename (Prod.mk g) (equalityRows b (A g) (B g))) *
      (∏ g, if active g then X (g, (0 : Fin 3)) else 1) *
      (∏ g, if picked g then X (g, (1 : Fin 3)) else 1)).coeff
        (fullDegree (Fin m × Fin 3)) =
      if ∀ g, active g = picked g then ∏ g, if active g then A g * B g else 1 else 0 := by
  let localRows (g : Fin m) : MvPolynomial (Fin 3) R :=
    (if active g then X 0 else 1) * (if picked g then X 1 else 1) * equalityRows b (A g) (B g)
  have hprod :
      (∏ g, rename (Prod.mk g) (equalityRows b (A g) (B g))) *
        (∏ g, if active g then X (g, (0 : Fin 3)) else 1) *
        (∏ g, if picked g then X (g, (1 : Fin 3)) else 1) =
      ∏ g, rename (Prod.mk g) (localRows g) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    cases ha : active g <;> cases hp : picked g <;> simp [localRows, ha, hp, mul_comm, mul_left_comm, mul_assoc]
  rw [hprod, coeff_fullDegree_prod_rename]
  simp only [localRows, coeff_equalityRows b _ _ hb]
  by_cases h : ∀ g, active g = picked g
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro g _
    rw [h g]
    cases picked g <;> rfl
  · rw [ite_eq_right h]
    obtain ⟨g, hg⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ g)
    cases ha : active g <;> cases hp : picked g <;> simp_all

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentEntryProduct.lean
section

/-!
# Separating exterior ring edges from occurrence ports

A ring row chooses either a direct edge to the next exterior column or an
edge to the first interior column of its occurrence gadget. Multiplying the
row choices uses each active occurrence port exactly once.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

variable {R : Type*} [CommSemiring R] {k m c : ℕ}

/-- Under the variable-splitting equivalence, ring inputs factor into the
direct exterior product and one interior variable for each active occurrence. -/
theorem ringEntry_product (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool) :
    (∏ u, sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u (a u)))) =
      C (directProduct (R := R) occ a) *
        ∏ g, if a (markedPosition occ g) = (occ g).2.2 then X (g, (0 : Fin 3)) else 1 := by
  let pick (u : RingRow k m) := markedPort occ u (a u)
  let direct (u : RingRow k m) : MvPolynomial (Exterior k m c) R :=
    if (pick u).isSome then 1 else X (.inl (ringTarget u (a u)))
  let port (g : Fin m) : MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R) := X (g, 0)
  have entry (u : RingRow k m) :
      sumAlgEquiv R (Interior m) (Exterior k m c) (X (ringEntry occ u (a u))) =
        C (direct u) * (pick u).elim 1 port := by
    cases hp : markedPort occ u (a u) <;> simp [pick, direct, port, ringEntry, hp]
  have hpick (u : RingRow k m) (g : Fin m) :
      pick u = some g ↔ u = markedPosition occ g ∧ decide (a (markedPosition occ g) = (occ g).2.2) = true := by
    simp only [pick, decide_eq_true_eq, markedPort_eq_some]
    exact and_congr_right fun he => he ▸ Iff.rfl
  rw [Finset.prod_congr rfl (fun u _ => entry u), Finset.prod_mul_distrib, ← map_prod]
  congr 1
  simpa [port] using prod_optional_ports pick (markedPosition occ)
    (fun g => decide (a (markedPosition occ g) = (occ g).2.2)) hpick port

end PermanentReduction

end VPVNP
end Computability
end OAI

end
