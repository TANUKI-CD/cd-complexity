-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.RoutingISATableProof
import OAI.Computability.BorderVNP.RoutingISACallInversion
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.CubeISALengthScan
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.GeometryAdvicePrepareGather
import Lean

-- OAI/Computability/BorderVNP/CubeTeamRowDispatch.lean
section

/-! # Dispatch of the two physical row programs on one team

Each ordered pair (s,t) addresses the endpoint view at group s. The first guard
reads the actual group-owner table. The second chooses the repeated-symbol or
strict-pair program. Both owned sides of a co-located strict pair are visited,
with their own directed input views and their respective local vertices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Enter only this team's endpoint, with the diagonal case selected by its two symbols. -/
def select (strict diagonal : Code) : Code :=
  .ifEq 46 47 (.ifEq 48 49 diagonal strict) .nop

/-- Advance the reserved row ordinal without depending on any callback scratch value. -/
def advance : Code := .seq (.constant 59 1) (.binary .add 22 22 59)

/-- Physical row preparation, owner selection and the cursor advance. -/
def body (strict diagonal : Code) : Code :=
  TeamRowPrepare.prepare.seq ((select strict diagonal).seq advance)

/-- Complete ordered-symbol scan at one team. -/
def scan (strict diagonal : Code) : Code :=
  TeamRowPrepare.setup.seq (.whileLt 22 23 (body strict diagonal))

/-- Chronological private bits from this team's roles alone. -/
def choices (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ) (bits : ℕ → List Bool) :=
  (List.range (l.d*l.d)).flatMap fun q => if owner (q/l.d) = l.teamID then bits q else []

/-- Constant classification work at every ordered pair, with local work charged only
to the group that the physical owner table assigns to this team. -/
def ticks (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) :=
  TeamRowPrepare.setup.slots + (∑ q ∈ Finset.range (l.d*l.d),
    (TeamRowPrepare.prepare.slots+5 + if owner (q/l.d) = l.teamID then cost q else 0)) + 1

/-- An unsigned setup or preparation also preserves the vertex-directory cursor
whenever the assembled code never assigns register 7. -/
private theorem prepare_trace {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m : Memory w} {n : ℕ} {P : NatState → Prop}
    (run : BoundedRun pub mac c s m n P) (unsigned : c.unsigned = true) (h7 : c.keeps 7 = true) :
    TraceRun pub mac c s m [] n (fun t mt => P (.ofWords t mt) ∧ t 7 = s 7) := by
  obtain ⟨es,t,mt,r,tr,cap,h⟩ := traceRun_unsigned run unsigned
  exact ⟨_,_,_,r,tr,cap,h,r.keepsReg h7⟩

private theorem run_advance {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (i N : ℕ) (hi : i < N) (hc : readings s 22 = i)
    (hN : readings s 23 = N) :
    TraceRun pub mac advance s m [] 2 (fun t mt =>
      readings t 22 = i+1 ∧ readings t 23 = N ∧ t 7 = s 7 ∧ mt = m) := by
  have fit : i+1 < 2^w := Nat.lt_of_le_of_lt hi (hN ▸ (show readings s 23 < _ from (s 23).isLt))
  have one : 1 < 2^w := by omega
  have saf : advance.fixedSafe w (readings pub) (.ofWords s m) := by
    simp [advance,Code.fixedSafe,Code.fixedEval,Code.evalNat,Code.safeReadOnly,addressOpFits,NatState.ofWords,hc]
    exact ⟨fun he => by subst w; simp at one,fit⟩
  obtain ⟨es,t,mt,r,tr,cap,eqn,h7⟩ := prepare_trace (advance.runFixed pub mac s m saf) (by decide) (by decide)
  have rg := congrArg NatState.reg eqn
  refine ⟨_,_,_,r,tr,cap,?_,?_,h7,?_⟩
  · have e := congrFun rg 22
    simpa (config := {decide := true}) [advance,Code.fixedEval,Code.evalNat,NatState.ofWords,addressOp,hc] using e
  · exact (congrArg Fin.val (r.keepsReg (k := 23) (by decide))).trans hN
  · funext a
    exact Fin.ext (congrFun (congrArg NatState.mem eqn) a)

/-- A returning role body has advanced the semantic row prefix and retained the
two outer loop registers. The vertex cursor and all memory words are part of
the semantic prefix state. -/
def Next {w : ℕ} (l : TeamRowPrepare.Layout) (I : ℕ → Word w → Memory w → Prop)
    (q : ℕ) (t : Bank w) (mt : Memory w) :=
  I (q+1) (t 7) mt ∧ readings t 22 = q ∧ readings t 23 = l.d*l.d

private theorem select_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) (bits : ℕ → List Bool)
    (I : ℕ → Word w → Memory w → Prop) (q : ℕ) (s : Bank w) (m : Memory w)
    (ready : TeamRowPrepare.ReadyRow l (readings m) q (.ofWords s m))
    (own : readings m (l.ownerBase+q/l.d) = owner (q/l.d))
    (skip : owner (q/l.d) ≠ l.teamID → I (q+1) (s 7) m)
    (diag : owner (q/l.d) = l.teamID → q/l.d = q%l.d →
      TraceRun pub mac diagonal s m (bits q) (cost q) (Next l I q))
    (both : owner (q/l.d) = l.teamID → q/l.d ≠ q%l.d →
      TraceRun pub mac strict s m (bits q) (cost q) (Next l I q)) :
    TraceRun pub mac (select strict diagonal) s m
      (if owner (q/l.d) = l.teamID then bits q else [])
      (2 + if owner (q/l.d) = l.teamID then cost q else 0) (Next l I q) := by
  have hteam : s 46 = s 47 ↔ owner (q/l.d) = l.teamID := by
    rw [← Fin.val_inj,show (s 46).val = _ from ready.owner,own,show (s 47).val = _ from ready.team]
  have hpair : s 48 = s 49 ↔ q/l.d = q%l.d := by
    rw [← Fin.val_inj,show (s 48).val = _ from ready.left,show (s 49).val = _ from ready.right]
  by_cases ho : owner (q/l.d) = l.teamID
  · rw [ite_eq_left ho,ite_eq_left ho]
    have chosen : TraceRun pub mac (if s 48 = s 49 then diagonal else strict)
        s m (bits q) (cost q) (Next l I q) := by
      by_cases he : q/l.d = q%l.d
      · rw [ite_eq_left (hpair.mpr he)]
        exact diag ho he
      · rw [ite_eq_right (hpair.not.mpr he)]
        exact both ho he
    have inner := TraceRun.branch chosen
    have outer : TraceRun pub mac (if s 46 = s 47 then Code.ifEq 48 49 diagonal strict else .nop)
        s m (bits q) (1+cost q) (Next l I q) := by simpa [hteam.mpr ho] using inner
    exact outer.branch.mono (by omega) (fun _ _ h => h)
  · rw [ite_eq_right ho,ite_eq_right ho]
    have r : Runs pub mac .nop s m [RoutingISA.tick w] s m := Runs.localStep m rfl rfl
    have outer : TraceRun pub mac (if s 46 = s 47 then Code.ifEq 48 49 diagonal strict else .nop)
        s m [] 1 (Next l I q) := by
      rw [ite_eq_right (hteam.not.mpr ho)]
      exact ⟨_,_,_,r,by simp [DiagonalResidueRAM.TraceOK,RoutingISA.tick],le_rfl,
        skip ho,ready.cursor,ready.bound⟩
    exact outer.branch

/-- The full ordered physical scan concatenates the private bits of exactly the
team's owned row roles. Its final memory and vertex cursor satisfy the last
prefix of the supplied row invariant. -/
theorem scan_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) (bits : ℕ → List Bool)
    (I : ℕ → Word w → Memory w → Prop) (s : Bank w) (m : Memory w)
    (fit : l.Fits w) (hf : readings pub 0 = l.frame) (start : I 0 (s 7) m)
    (inventory : ∀ q u mu, I q u mu → l.Fields (readings mu) ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = owner g)
    (skip : ∀ q < l.d*l.d, owner (q/l.d) ≠ l.teamID → ∀ u mu, I q u mu → I (q+1) u mu)
    (visit : ∀ q < l.d*l.d, owner (q/l.d) = l.teamID → ∀ u mu, I q (u 7) mu →
      TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu) →
      TraceRun pub mac (if q/l.d = q%l.d then diagonal else strict) u mu (bits q) (cost q) (Next l I q)) :
    TraceRun pub mac (scan strict diagonal) s m (choices l owner bits) (ticks l owner cost)
      (fun t mt => I (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d) := by
  let N := l.d*l.d
  let B q := if owner (q/l.d) = l.teamID then bits q else []
  let C q := if owner (q/l.d) = l.teamID then cost q else 0
  let J (q : ℕ) (t : Bank w) (mt : Memory w) :=
    I q (t 7) mt ∧ readings t 22 = q ∧ readings t 23 = N
  have regs (q : ℕ) (t : Bank w) (mt : Memory w) (h : J q t mt) :
      readings t 22 = q ∧ readings t 23 = N := h.2
  have step (q : ℕ) (hq : q < N) (t : Bank w) (mt : Memory w) (h : J q t mt) :
      TraceRun pub mac (body strict diagonal) t mt (B q)
        (TeamRowPrepare.prepare.slots + (2+C q+2)) (J (q+1)) := by
    obtain ⟨fields,owners⟩ := inventory q (t 7) mt h.1
    have hd : 0 < l.d := by
      change q < l.d*l.d at hq
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he] at hq
      omega
    have gfit : q/l.d < l.d := (Nat.div_lt_iff_lt_mul hd).2 hq
    have prep := prepare_trace
      (TeamRowPrepare.run_prepare pub mac l t mt q fit hf fields hq h.2.1 h.2.2)
      (by decide) TeamRowPrepare.prepare_keeps
    have next (u : Bank w) (mu : Memory w) (rd : TeamRowPrepare.ReadyRow l (readings mt) q (.ofWords u mu))
        (r7 : u 7 = t 7) :
        TraceRun pub mac ((select strict diagonal).seq advance) u mu ((B q)++[])
          (2+C q+2) (J (q+1)) := by
      obtain rfl : mu = mt := funext fun a => Fin.ext (congrFun rd.mem a)
      have inv : I q (u 7) mu := r7 ▸ h.1
      have sel := select_run pub mac strict diagonal l owner cost bits I q u mu rd
        (owners _ gfit) (fun ho => skip q hq ho (u 7) mu inv)
        (fun ho he => by simpa [he] using visit q hq ho u mu inv rd)
        (fun ho he => by simpa [he] using visit q hq ho u mu inv rd)
      apply sel.seq
      intro v mv hv
      apply (run_advance pub mac v mv q N hq hv.2.1 hv.2.2).mono le_rfl
      rintro a ma ⟨ha,hb,h7,rfl⟩
      exact ⟨h7 ▸ hv.1,ha,hb⟩
    have run := prep.seq (fun u mu hpre => next u mu hpre.1 hpre.2)
    simpa only [body,List.nil_append,List.append_nil] using run
  have init := prepare_trace (TeamRowPrepare.run_setup pub mac l s m fit hf (inventory _ _ _ start).1)
    (by decide) TeamRowPrepare.setup_keeps
  have tail (u : Bank w) (mu : Memory w) (h22 : readings u 22 = 0) (h23 : readings u 23 = N)
      (hm : readings mu = readings m) (h7 : u 7 = s 7) :=
    trace_counted 22 23 (body strict diagonal) N (fun q => TeamRowPrepare.prepare.slots+(2+C q+2))
      B J regs step 0 (Nat.zero_le _) u mu (show J 0 u mu by
        have he : mu = m := funext fun a => Fin.ext (congrFun hm a)
        exact ⟨he ▸ h7 ▸ start,h22,h23⟩)
  have run := init.seq (fun u mu h => tail u mu h.1.1 h.1.2.1 h.1.2.2 h.2)
  have tickEq : ∀ q, TeamRowPrepare.prepare.slots+(2+C q+2)+1 =
      TeamRowPrepare.prepare.slots+5+C q := by intro q; omega
  simp only [tickEq] at run
  simpa only [choices,ticks,scan,N,J,List.nil_append,Nat.sub_zero,← List.range_eq_range',
    Nat.Ico_zero_eq_range,C,B,Nat.add_assoc] using run

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRowFold.lean
section

/-! # Chronological memory and vertex-directory image of the owned row scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM

/-- The two mutable outputs threaded through the group roles. -/
structure ViewState (w : ℕ) where
  /-- Word address of the next free vertex triple. -/
  out : ℕ
  /-- The entire physical RAM image, including shared views, private stores and declarations. -/
  mem : Memory w

/-- The public symbols corresponding to a native square-table ordinal. -/
def pairAt (d : ℕ) (q : Fin (d*d)) : Fin d × Fin d := finProdFinEquiv.symm q

/-- The successive physical row images in the exact order used by the native loop. -/
def fold {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w) :
    ℕ → ViewState w
  | 0 => start
  | q+1 =>
    let before := fold l owner step start q
    if h : q < l.d*l.d then
      let p := pairAt l.d ⟨q,h⟩
      if owner p.1 = l.teamID then step p.1 p.2 before else before
    else before

/-- One in-range row either updates the two outputs by its actual role or
retains them at the next ordinal. -/
theorem fold_succ {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (q : ℕ) (hq : q < l.d*l.d) :
    fold l owner step start (q+1) =
      let p := pairAt l.d ⟨q,hq⟩
      let prev := fold l owner step start q
      if owner p.1 = l.teamID then step p.1 p.2 prev else prev := by
  simp only [fold,hq,dite_true]

/-- At an owned endpoint the role's exact memory transformer is applied once. -/
theorem fold_role {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (q : ℕ) (hq : q < l.d*l.d) (own : owner (pairAt l.d ⟨q,hq⟩).1 = l.teamID) :
    fold l owner step start (q+1) =
      step (pairAt l.d ⟨q,hq⟩).1 (pairAt l.d ⟨q,hq⟩).2 (fold l owner step start q) := by
  rw [fold_succ _ _ _ _ _ hq, ite_eq_left own]

/-- A row whose first group belongs to another team leaves both outputs in place. -/
theorem fold_skip {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (q : ℕ) (hq : q < l.d*l.d) (own : owner (pairAt l.d ⟨q,hq⟩).1 ≠ l.teamID) :
    fold l owner step start (q+1) = fold l owner step start q := by
  rw [fold_succ _ _ _ _ _ hq, ite_eq_right own]

/-- Numeric array lookup on in-range group indices; the default is never read
by the physical iterator. -/
def wordOwner {d : ℕ} (owner : Fin d → ℕ) (i : ℕ) := if h : i < d then owner ⟨i,h⟩ else 0

/-- Instantiate the native scan with the chronological row transformers. Each
owned row supplies its concrete emitted trace and resulting memory and pointer.
The final native state is the full ordered fold, including its unchanged input
words and all earlier row stores. -/
theorem scan_fold {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (cost : ℕ → ℕ) (bits : ℕ → List Bool) (step : Fin l.d → Fin l.d → ViewState w → ViewState w)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (hf : readings pub 0 = l.frame)
    (inventory : ∀ q, let z := fold l owner step ⟨readings s 7,m⟩ q
      l.Fields (readings z.mem) ∧ ∀ g : Fin l.d, readings z.mem (l.ownerBase+g.val) = owner g)
    (role : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let prev := fold l owner step ⟨readings s 7,m⟩ q.val
      let next := step p.1 p.2 prev
      owner p.1 = l.teamID → ∀ u : Bank w, readings u 7 = prev.out →
        TeamRowPrepare.ReadyRow l (readings prev.mem) q.val (.ofWords u prev.mem) →
        TraceRun pub mac (if p.1 = p.2 then diagonal else strict) u prev.mem (bits q.val) (cost q.val)
          (fun t mt => readings t 7 = next.out ∧ mt = next.mem ∧
            readings t 22 = q.val ∧ readings t 23 = l.d*l.d)) :
    let last := fold l owner step ⟨readings s 7,m⟩ (l.d*l.d)
    TraceRun pub mac (scan strict diagonal) s m (choices l (wordOwner owner) bits)
      (ticks l (wordOwner owner) cost) (fun t mt =>
        readings t 7 = last.out ∧ mt = last.mem ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d) := by
  let initial : ViewState w := ⟨readings s 7,m⟩
  let I (q : ℕ) (u : Word w) (mu : Memory w) :=
    u.val = (fold l owner step initial q).out ∧ mu = (fold l owner step initial q).mem
  have pubWords (q : ℕ) (u : Word w) (mu : Memory w) (ih : I q u mu) :
      l.Fields (readings mu) ∧ ∀ g < l.d, readings mu (l.ownerBase+g) = wordOwner owner g := by
    rw [ih.2]
    refine ⟨(inventory q).1,fun g hg => ?_⟩
    simpa only [wordOwner,hg,dite_true] using (inventory q).2 ⟨g,hg⟩
  have ownAt (q : ℕ) (hq : q < l.d*l.d) :
      wordOwner owner (q/l.d) = owner (pairAt l.d ⟨q,hq⟩).1 := by
    have hd : q/l.d < l.d := (pairAt l.d ⟨q,hq⟩).1.isLt
    simp only [wordOwner,hd,dite_true]
    rfl
  have skip (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) ≠ l.teamID)
      (u : Word w) (mu : Memory w) (ih : I q u mu) : I (q+1) u mu := by
    change _ = (fold l owner step initial (q+1)).out ∧ _ = (fold l owner step initial (q+1)).mem
    rw [fold_skip _ _ _ _ _ hq (ownAt q hq ▸ ho)]
    exact ih
  have visit (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) = l.teamID)
      (u : Bank w) (mu : Memory w) (ih : I q (u 7) mu)
      (ready : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) :
      TraceRun pub mac (if q/l.d = q%l.d then diagonal else strict) u mu (bits q) (cost q) (Next l I q) := by
    let p := pairAt l.d ⟨q,hq⟩
    have owned : owner p.1 = l.teamID := ownAt q hq ▸ ho
    have eqn : (q/l.d = q%l.d) ↔ p.1 = p.2 := by
      change p.1.val = p.2.val ↔ p.1 = p.2
      exact Fin.val_inj
    have hm := ih.2
    subst mu
    have hcode : (if q/l.d = q%l.d then diagonal else strict) =
        (if p.1 = p.2 then diagonal else strict) := by
      by_cases he : p.1 = p.2
      · simp [he,eqn.mpr he]
      · simp [he,eqn.not.mpr he]
    rw [hcode]
    apply (role ⟨q,hq⟩ owned u ih.1 ready).mono le_rfl
    rintro t mt ⟨ptr,mem,cur,bound⟩
    refine ⟨?_,cur,bound⟩
    change _ = (fold l owner step initial (q+1)).out ∧ _ = (fold l owner step initial (q+1)).mem
    rw [fold_role _ _ _ _ _ hq owned]
    exact ⟨ptr,mem⟩
  have run := scan_run pub mac strict diagonal l (wordOwner owner) cost bits I s m fit hf
    ⟨rfl,rfl⟩ pubWords skip visit
  exact run.mono le_rfl fun _ _ h => ⟨h.1.1,h.1.2,h.2⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRowInverse.lean
section

/-! # Inverting the ordered symbol-row dispatch

A returned execution gives one inner history per ordered pair, in increasing
cursor order. An unowned pair has empty inner history. Every entry records the
prepared state, the branch that ran, and the state passed to the next row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch VPVNP.BurstRAM DiagonalResidueRAM TeamRowPrepare

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Inner execution selected by the owner table and the two decoded symbols. -/
inductive Visit (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (strict diagonal : Code) (q : ℕ) (s : Bank w) (m : Memory w) :
    List (TeamRAM.Event w) → Bank w → Memory w → Prop where
  | skip (miss : readings m (l.ownerBase+q/l.d) ≠ l.teamID) : Visit pub mac l strict diagonal q s m [] s m
  | offDiagonal {es t mt} (owned : readings m (l.ownerBase+q/l.d) = l.teamID)
      (different : q/l.d ≠ q%l.d) (run : Runs pub mac strict s m es t mt) :
      Visit pub mac l strict diagonal q s m es t mt
  | onDiagonal {es t mt} (owned : readings m (l.ownerBase+q/l.d) = l.teamID)
      (equal : q/l.d = q%l.d) (run : Runs pub mac diagonal s m es t mt) :
      Visit pub mac l strict diagonal q s m es t mt

/-- Exact sequence of physical rows, indexed by its intermediate states and trace.
The two dispatch ticks are the owner and diagonal tests for an owned row, or
the owner test and fall-through instruction for an unowned row. -/
inductive ReturnedRows (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (strict diagonal : Code) :
    ℕ → Bank w → Memory w → List (List (TeamRAM.Event w)) → List (TeamRAM.Event w) →
    Bank w → Memory w → Prop where
  | done {s m} (cursor : readings s 22 = l.d*l.d) (bound : readings s 23 = l.d*l.d) :
      ReturnedRows pub mac l strict diagonal (l.d*l.d) s m [] [tick w] s m
  | row {q s m ps ys a bs b mt c rs gs t mz}
      (inRange : q < l.d*l.d) (prep : Runs pub mac TeamRowPrepare.prepare s m ps a m)
      (ready : ReadyRow l (readings m) q (.ofWords a m))
      (visit : Visit pub mac l strict diagonal q a m ys b mt)
      (bump : Runs pub mac advance b mt bs c mt)
      (tail : ReturnedRows pub mac l strict diagonal (q+1) c mt rs gs t mz) :
      ReturnedRows pub mac l strict diagonal q s m (ys::rs)
        (tick w :: ((ps ++ ((tick w :: tick w :: ys) ++ bs)) ++ gs)) t mz

/-- Number of rows remaining in the chronological history. -/
theorem ReturnedRows.length {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    q + rows.length = l.d*l.d := by
  induction h with
  | done => simp
  | row _ _ _ _ _ _ ih => simp only [List.length_cons]; omega

private theorem unsignedTrace {c : Code} {s m es t mt}
    (run : Runs pub mac c s m es t mt) (hu : c.unsigned = true) : TraceOK es [] es.length := by
  have p := run.unsigned_events hu
  exact ⟨rfl,List.flatMap_eq_nil_iff.mpr (fun e he => (p e he).1),fun e he => (p e he).2⟩

/-- Administrative instructions consume no private words. Only the recovered
inner executions contribute to the chronological choice tape. -/
theorem ReturnedRows.choices {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    es.flatMap TeamRAM.Event.choices = rows.flatMap (List.flatMap TeamRAM.Event.choices) := by
  induction h with
  | done => simp [tick]
  | row _ prep _ _ bump _ ih =>
    simp [tick,(unsignedTrace prep (by decide)).2.1,(unsignedTrace bump (by decide)).2.1,ih]

/-- All signs are positive exactly when they are positive on every recovered
inner execution. -/
theorem ReturnedRows.signs_iff {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    (∀ e ∈ es, e.sign = .plus) ↔ ∀ ys ∈ rows, ∀ e ∈ ys, e.sign = .plus := by
  induction h with
  | done => simp [tick]
  | row _ prep _ _ bump _ ih =>
    simp only [List.mem_cons,List.mem_append,or_imp,forall_and,tick] at *
    grind [unsignedTrace prep (by decide),unsignedTrace bump (by decide),TraceOK]

private theorem ofBounded {c : Code} {s m es t mt budget P} (det : c.deterministic = true)
    (good : BoundedRun pub mac c s m budget P) (run : Runs pub mac c s m es t mt) :
    P (.ofWords t mt) := by
  obtain ⟨_,_,_,first,_,post⟩ := good
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic det run
  exact post

private theorem prepare_decode {l : Layout} {s m es t mt q}
    (fit : l.Fits w) (frame : readings pub 0 = l.frame) (fields : l.Fields (readings m))
    (more : q < l.d*l.d) (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d)
    (run : Runs pub mac TeamRowPrepare.prepare s m es t mt) :
    mt = m ∧ ReadyRow l (readings m) q (.ofWords t mt) := by
  have ready := ofBounded (by decide) (run_prepare pub mac l s m q fit frame fields more cur bound) run
  exact ⟨funext fun j => Fin.ext (congrFun ready.mem j),ready⟩

private theorem owner_guard {l : Layout} {s : Bank w} {m : Memory w} {q}
    (ready : ReadyRow l (readings m) q (.ofWords s m)) :
    s 46 = s 47 ↔ readings m (l.ownerBase+q/l.d) = l.teamID := by
  rw [Fin.ext_iff,show (s 46).val = _ from ready.owner,show (s 47).val = _ from ready.team]

private theorem symbols_guard {l : Layout} {s : Bank w} {m : Memory w} {q}
    (ready : ReadyRow l (readings m) q (.ofWords s m)) : s 48 = s 49 ↔ q/l.d = q%l.d := by
  rw [Fin.ext_iff,show (s 48).val = _ from ready.left,show (s 49).val = _ from ready.right]

private theorem select_decode {l : Layout} {strict diagonal : Code} {s m q es t mt}
    (ready : ReadyRow l (readings m) q (.ofWords s m))
    (run : Runs pub mac (select strict diagonal) s m es t mt) :
    ∃ ys, es = tick w :: tick w :: ys ∧ Visit pub mac l strict diagonal q s m ys t mt := by
  obtain ⟨fs,rfl,h⟩ := eq_split run
  have owner := owner_guard ready
  have symbols := symbols_guard ready
  by_cases owned : readings m (l.ownerBase+q/l.d) = l.teamID
  · rw [ite_eq_left (owner.mpr owned)] at h
    obtain ⟨ys,rfl,hr⟩ := eq_split h
    by_cases same : q/l.d = q%l.d
    · rw [ite_eq_left (symbols.mpr same)] at hr
      exact ⟨ys,rfl,.onDiagonal owned same hr⟩
    · rw [ite_eq_right (symbols.not.mpr same)] at hr
      exact ⟨ys,rfl,.offDiagonal owned same hr⟩
  · rw [ite_eq_right (owner.not.mpr owned)] at h
    have nop : Runs pub mac .nop s m [tick w] s m := Runs.localStep m rfl rfl
    obtain ⟨rfl,rfl,rfl⟩ := nop.unique_of_deterministic rfl h
    exact ⟨[],rfl,.skip owned⟩

private theorem advance_decode {q : ℕ} {s m es t mt} (cur : readings s 22 = q)
    (fit : q+1 < 2^w) (run : Runs pub mac advance s m es t mt) :
    readings t 22 = q+1 ∧ t 23 = s 23 ∧ mt = m := by
  let a : Bank w := Function.update s 59 1
  let b : Bank w := Function.update a 22 (a 22 + a 59)
  have r : Runs pub mac advance s m ([tick w] ++ [tick w]) b m :=
    (Runs.localStep (c := .constant 59 1) m rfl rfl).seq (Runs.localStep (c := .binary .add 22 22 59) m rfl rfl)
  obtain ⟨rfl,rfl,rfl⟩ := r.unique_of_deterministic (by decide) run
  have one : (1 : Word w).val = 1 := word_val w 1 (by omega)
  have cap : (s 22).val + (1 : Word w).val < 2^w := by simpa only [← cur,one,readings] using fit
  have hw : 0 < w := by by_contra! he; have hw := Nat.eq_zero_of_le_zero he; subst w; simp at fit
  simp (config := {decide := true}) [b,a,readings,Fin.val_add_eq_of_add_lt cap,hw,←cur]

/-- A reachable input memory supplies the public frame, and a row's actual
branch preserves reachability. The two protected outer registers are checked
directly on each inserted program. -/
structure ScanFrame (l : Layout) (strict diagonal : Code) (reachable : Memory w → Prop)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) : Prop where
  fields : ∀ m, reachable m → l.Fields (readings m)
  strictCursor : strict.keeps 22 = true
  strictBound : strict.keeps 23 = true
  diagonalCursor : diagonal.keeps 22 = true
  diagonalBound : diagonal.keeps 23 = true
  visit : ∀ {q s m es t mt}, q < l.d*l.d → reachable m →
    ReadyRow l (readings m) q (.ofWords s m) → Visit pub mac l strict diagonal q s m es t mt → reachable mt

private theorem visit_regs {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) {s m q es t mt}
    (ready : ReadyRow l (readings m) q (.ofWords s m)) (visit : Visit pub mac l strict diagonal q s m es t mt) :
    readings t 22 = q ∧ readings t 23 = l.d*l.d := by
  cases visit with
  | skip => exact ⟨ready.cursor,ready.bound⟩
  | offDiagonal _ _ run =>
    exact ⟨(congrArg Fin.val (run.keepsReg F.strictCursor)).trans ready.cursor,
      (congrArg Fin.val (run.keepsReg F.strictBound)).trans ready.bound⟩
  | onDiagonal _ _ run =>
    exact ⟨(congrArg Fin.val (run.keepsReg F.diagonalCursor)).trans ready.cursor,
      (congrArg Fin.val (run.keepsReg F.diagonalBound)).trans ready.bound⟩

private theorem loop_decode_indexed {l : Layout} {strict diagonal : Code}
    (I : ℕ → Word w → Memory w → Prop) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (fields : ∀ {q v m}, I q v m → l.Fields (readings m))
    (step : ∀ {q a ma ys b mb}, q < l.d*l.d → I q (a 7) ma →
      ReadyRow l (readings ma) q (.ofWords a ma) → Visit pub mac l strict diagonal q a ma ys b mb → Next l I q b mb)
    {k q : ℕ} {s m es t mt} (hlen : q+k = l.d*l.d) (hm : I q (s 7) m)
    (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d)
    (run : Runs pub mac (.whileLt 22 23 (body strict diagonal)) s m es t mt) :
    ∃ rows, ReturnedRows pub mac l strict diagonal q s m rows es t mt ∧
      I (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d := by
  induction k generalizing q s m es with
  | zero =>
    simp only [Nat.add_zero] at hlen
    obtain ⟨rfl,rfl,rfl⟩ := while_last run (by change ¬readings s 22 < readings s 23; omega)
    subst q
    exact ⟨[],.done cur bound,hm,cur,bound⟩
  | succ k ih =>
    have more : q < l.d*l.d := by omega
    obtain ⟨gs,u,mu,fs,rfl,row,tail⟩ := while_next run (by change readings s 22 < readings s 23; omega)
    obtain ⟨ps,a,ma,ys,rfl,prep,finish⟩ := seq_split row
    obtain ⟨rfl,ready⟩ := prepare_decode fit frame (fields hm) more cur bound prep
    obtain ⟨ys,b,mb,bs,rfl,dispatch,bump⟩ := seq_split finish
    obtain ⟨inner,rfl,visit⟩ := select_decode ready dispatch
    obtain ⟨next,cursor,limit⟩ := step more (prep.keepsReg prepare_keeps ▸ hm) ready visit
    obtain ⟨inc,stable,rfl⟩ := advance_decode cursor ((Nat.succ_le_of_lt more).trans_lt fit.square) bump
    obtain ⟨rs,ht,hm',hc,hb⟩ := ih (by omega) (bump.keepsReg (k := 7) (by decide) ▸ next) inc
      ((congrArg Fin.val stable).trans limit) tail
    exact ⟨inner::rs,.row more prep ready visit bump ht,hm',hc,hb⟩

/-- Invert the complete scan while following a prefix invariant on the actual
row ordinal, vertex cursor, and memory. Only the currently visited row needs
to preserve the invariant, and its two outer register values are verified on
that return. -/
theorem scan_decode_indexed {l : Layout} {strict diagonal : Code}
    (I : ℕ → Word w → Memory w → Prop) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (fields : ∀ {q v m}, I q v m → l.Fields (readings m))
    (step : ∀ {q a ma ys b mb}, q < l.d*l.d → I q (a 7) ma →
      ReadyRow l (readings ma) q (.ofWords a ma) → Visit pub mac l strict diagonal q a ma ys b mb → Next l I q b mb)
    {s m es t mt} (hm : I 0 (s 7) m) (run : Runs pub mac (scan strict diagonal) s m es t mt) :
    ∃ init a rows rest, es = init ++ rest ∧ Runs pub mac TeamRowPrepare.setup s m init a m ∧
      ReturnedRows pub mac l strict diagonal 0 a m rows rest t mt ∧
      I (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d := by
  obtain ⟨init,a,ma,rest,rfl,start,loop⟩ := seq_split run
  obtain ⟨cur,bound,mem⟩ := ofBounded (by decide) (run_setup pub mac l s m fit frame (fields hm)) start
  have same : ma = m := funext fun j => Fin.ext (congrFun mem j)
  subst ma
  obtain ⟨rows,hr,hf,hc,hb⟩ := loop_decode_indexed I fit frame fields step (Nat.zero_add _)
    (start.keepsReg setup_keeps ▸ hm) cur bound loop
  exact ⟨init,a,rows,rest,rfl,start,hr,hf,hc,hb⟩

/-- Inversion with a memory-only invariant and protected outer registers. -/
theorem scan_decode {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    {s m es t mt} (hm : reachable m) (run : Runs pub mac (scan strict diagonal) s m es t mt) :
    ∃ init a rows rest, es = init ++ rest ∧ Runs pub mac TeamRowPrepare.setup s m init a m ∧
      ReturnedRows pub mac l strict diagonal 0 a m rows rest t mt ∧
      reachable mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d :=
  scan_decode_indexed (fun _ _ m => reachable m) fit frame (fun h => F.fields _ h)
    (fun hq h ready visit => ⟨F.visit hq h ready visit,visit_regs F ready visit⟩) hm run

private theorem Visit.run {l : Layout} {strict diagonal : Code} {q s m es t mt}
    (h : Visit pub mac l strict diagonal q s m es t mt) (ready : ReadyRow l (readings m) q (.ofWords s m)) :
    Runs pub mac (select strict diagonal) s m (tick w :: tick w :: es) t mt := by
  apply Runs.ifEq
  cases h with
  | skip miss =>
    rw [ite_eq_right ((owner_guard ready).not.mpr miss)]
    exact Runs.localStep _ rfl rfl
  | offDiagonal owned different run =>
    rw [ite_eq_left ((owner_guard ready).mpr owned)]
    apply Runs.ifEq
    simpa only [ite_eq_right ((symbols_guard ready).not.mpr different)] using run
  | onDiagonal owned equal run =>
    rw [ite_eq_left ((owner_guard ready).mpr owned)]
    apply Runs.ifEq
    simpa only [ite_eq_left ((symbols_guard ready).mpr equal)] using run

/-- Replay the recovered history, with its exact native events and return state. -/
theorem ReturnedRows.runs {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    Runs pub mac (.whileLt 22 23 (body strict diagonal)) s m es t mt := by
  induction h with
  | done cur bound =>
    apply Runs.whileDone
    change ¬ readings _ 22 < readings _ 23
    rw [cur,bound]
    exact Nat.lt_irrefl _
  | row inRange prep ready visit bump _ ih =>
    have cur := (congrArg Fin.val (prep.keepsReg (k := 22) (by decide))).symm.trans ready.cursor
    have bound := (congrArg Fin.val (prep.keepsReg (k := 23) (by decide))).symm.trans ready.bound
    refine Runs.whileStep ?_ (prep.seq ((visit.run ready).seq bump)) ih
    change readings _ 22 < readings _ 23
    simpa only [readings,cur,bound] using inRange

/-- Exact event histories of the native team scan are exactly the histories
formed by its fixed setup and the ordered, owner-checked row executions. -/
theorem scan_iff_returnedRows {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    {s m es t mt} (hm : reachable m) :
    Runs pub mac (scan strict diagonal) s m es t mt ↔
      ∃ init a rows rest, es = init ++ rest ∧ Runs pub mac TeamRowPrepare.setup s m init a m ∧
        ReturnedRows pub mac l strict diagonal 0 a m rows rest t mt := by
  constructor
  · intro run
    obtain ⟨init,a,rows,rest,eqn,start,hr,_,_,_⟩ := scan_decode F fit frame hm run
    exact ⟨init,a,rows,rest,eqn,start,hr⟩
  · rintro ⟨_,_,_,_,rfl,start,hr⟩
    exact start.seq hr.runs

/-- A semantic history obtained from the returning roles. Its state boundaries
are the vertex-directory cursor and the entire shared memory, including every
scatter image. -/
inductive DecodedRows (step : ℕ → Word w → Memory w → List Bool → Word w → Memory w → Prop)
    (count : ℕ) : ℕ → Word w → Memory w → List (List Bool) → Word w → Memory w → Prop where
  | done {v m} : DecodedRows step count count v m [] v m
  | row {q v m bs u mu rows z mz} (decoded : step q v m bs u mu)
      (tail : DecodedRows step count (q+1) u mu rows z mz) :
      DecodedRows step count q v m (bs::rows) z mz

private theorem decode_history {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt)
    (I : ℕ → Word w → Memory w → Prop)
    (step : ℕ → Word w → Memory w → List Bool → Word w → Memory w → Prop)
    (decode : ∀ {k a ma ys b mb}, k < l.d*l.d → I k (a 7) ma →
      ReadyRow l (readings ma) k (.ofWords a ma) →
      Visit pub mac l strict diagonal k a ma ys b mb →
      step k (a 7) ma (ys.flatMap TeamRAM.Event.choices) (b 7) mb ∧ I (k+1) (b 7) mb ∧
        ∀ e ∈ ys, e.sign = .plus)
    (start : I q (s 7) m) :
    DecodedRows step (l.d*l.d) q (s 7) m (rows.map (List.flatMap TeamRAM.Event.choices)) (t 7) mt ∧
      I (l.d*l.d) (t 7) mt ∧ ∀ ys ∈ rows, ∀ e ∈ ys, e.sign = .plus := by
  induction h with
  | done => exact ⟨.done,start,by simp⟩
  | row inRange prep ready visit bump _ ih =>
    have prepared := prep.keepsReg prepare_keeps
    have advanced := bump.keepsReg (k := 7) (by decide)
    obtain ⟨sem,post,sgn⟩ := decode inRange (prepared ▸ start) ready visit
    obtain ⟨rest,done,sgns⟩ := ih (advanced ▸ post)
    refine ⟨.row (prepared ▸ sem) (advanced ▸ rest),done,?_⟩
    simpa only [List.forall_mem_cons] using And.intro sgn sgns

/-- Branch-specific semantic inversions compose along an actual returned scan.
Its recovered private words concatenate in order, all signs are positive, and
the semantic final state retains the returned vertex cursor and complete memory. -/
theorem scan_interpret {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (I : ℕ → Word w → Memory w → Prop)
    (step : ℕ → Word w → Memory w → List Bool → Word w → Memory w → Prop)
    (decode : ∀ {q a ma ys b mb}, q < l.d*l.d → I q (a 7) ma →
      ReadyRow l (readings ma) q (.ofWords a ma) →
      Visit pub mac l strict diagonal q a ma ys b mb →
      step q (a 7) ma (ys.flatMap TeamRAM.Event.choices) (b 7) mb ∧ I (q+1) (b 7) mb ∧
        ∀ e ∈ ys, e.sign = .plus)
    {s m es t mt} (hm : reachable m) (hi : I 0 (s 7) m)
    (run : Runs pub mac (scan strict diagonal) s m es t mt) :
    ∃ words : List (List Bool), words.length = l.d*l.d ∧
      DecodedRows step (l.d*l.d) 0 (s 7) m words (t 7) mt ∧
      TraceOK es words.flatten es.length ∧ I (l.d*l.d) (t 7) mt := by
  obtain ⟨init,a,rows,rest,rfl,first,hr,_,_,_⟩ := scan_decode F fit frame hm run
  have keep := first.keepsReg setup_keeps
  obtain ⟨sem,done,sgns⟩ := decode_history hr I step decode (keep ▸ hi)
  have startTrace := unsignedTrace first (by decide)
  have restTrace : TraceOK rest (rows.flatMap (List.flatMap TeamRAM.Event.choices)) rest.length :=
    ⟨rfl,hr.choices,hr.signs_iff.mpr sgns⟩
  refine ⟨_,by simpa using hr.length,keep ▸ sem,?_,done⟩
  simpa only [List.nil_append,List.length_append,← List.flatMap_def] using startTrace.append restTrace

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRowVisitAt.lean
section

/-! # Locating an actual ordered-pair visit in a returned team traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA VPVNP.BurstRAM TeamRowPrepare

/-- At each ordinal in the remaining interval there is an actual visit, with its
prepared control bank and input memory. A memory property propagated by the genuine
visits still holds at the chosen ordinal. -/
theorem ReturnedRows.visit_at {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {l : Layout} {strict diagonal : Code} {k r m rows es t mt}
    (returned : ReturnedRows pub mac l strict diagonal k r m rows es t mt)
    (resident : ℕ → Word w → Memory w → Prop) (start : resident k (r 7) m)
    (step : ∀ {q a ma gs u mu}, q < l.d*l.d → resident q (a 7) ma → ReadyRow l (readings ma) q (.ofWords a ma) →
      Visit pub mac l strict diagonal q a ma gs u mu → resident (q+1) (u 7) mu)
    (j : ℕ) (lo : k ≤ j) (hi : j < l.d*l.d) :
    ∃ a ma gs u mu, resident j (a 7) ma ∧ ReadyRow l (readings ma) j (.ofWords a ma) ∧
      Visit pub mac l strict diagonal j a ma gs u mu := by
  induction returned with
  | done => omega
  | @row q _ _ _ _ a _ b _ _ _ _ _ _ inRange prep ready visit bump _ ih =>
    have prep7 := prep.keepsReg prepare_keeps
    have bumped := bump.keepsReg (k := 7) (by decide)
    by_cases atHead : j = q
    · subst j
      exact ⟨a,_,_,b,_,prep7 ▸ start,ready,visit⟩
    · exact ih (bumped ▸ step inRange (prep7 ▸ start) ready visit) (by omega)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterDispatch.lean
section

/-! # Finite native dispatch of the owned packet layout

Register 43 names the selector, 44 carries the one-hot coordinate and 45 the
owner bit. Register 59 contains one. The generated code scans consecutive
selector numbers by increment and coordinate masks by doubling. It writes only
register 58 before the selected layout begins. Exhaustion or a nonbinary owner
reaches the rejecting opcode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

private def scan (key : Reg) (advance : Code) : {k : ℕ} → (Fin k → Code) → Code
  | 0, _ => .reject
  | _+1, branches => .ifEq key 58 (branches 0) (.seq advance (scan key advance (branches ∘ Fin.succ)))

private inductive Indexing where
  | selector | coordinate

private def Indexing.key : Indexing → Reg | .selector => 43 | .coordinate => 44

private def Indexing.value : Indexing → ℕ → ℕ | .selector, i => i | .coordinate, i => 2^i

private def Indexing.advance : Indexing → Code
  | .selector => .binary .add 58 58 59
  | .coordinate => .binary .add 58 58 58

private def Indexing.initial : Indexing → Word 8 | .selector => 0 | .coordinate => 1

private def Indexing.lookup {k : ℕ} (idx : Indexing) (branches : Fin k → Code) : Code :=
  .seq (.constant 58 idx.initial) (scan idx.key idx.advance branches)

private def ownerCode (branches : Bool → Code) : Code :=
  .seq (.constant 58 0) (.ifEq 45 58 (branches false) (.ifEq 45 59 (branches true) .reject))

/-- Finite length-independent layout selection on selector, coordinate, and owner. -/
def dispatch {count a : ℕ} (branch : Fin count → Fin a → Bool → Code) : Code :=
  Indexing.selector.lookup fun k => Indexing.coordinate.lookup fun i => ownerCode (branch k i)

private abbrev mark {w : ℕ} (s : Bank w) (x : Word w) := Function.update s (58 : Reg) x

private abbrev ticks {w : ℕ} (k : ℕ) (fs : List (TeamRAM.Event w)) := List.replicate k (tick w) ++ fs

private theorem ticks_add {w : ℕ} (j k : ℕ) (fs : List (TeamRAM.Event w)) :
    ticks j (ticks k fs) = ticks (j+k) fs := by simp only [ticks, List.replicate_add, List.append_assoc]

private theorem ticks_two {w : ℕ} (i : ℕ) (fs : List (TeamRAM.Event w)) :
    ticks (2*(i+1)+1) fs = tick w :: tick w :: ticks (2*i+1) fs := by
  rw [show 2*(i+1)+1 = (2*i+1)+1+1 by omega]
  simp only [ticks, List.replicate_succ, List.cons_append]

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem reject_false {s m es t mt} (r : Runs pub mac .reject s m es t mt) : False := by
  cases r with | atom h _ _ => cases h

private theorem ifEq_iff {x y : Reg} {a b : Code} {s m es t mt} :
    Runs pub mac (.ifEq x y a b) s m es t mt ↔ ∃ gs, es = tick w :: gs ∧
      Runs pub mac (if s x = s y then a else b) s m gs t mt := by
  constructor
  · intro h
    cases h with
    | atom h _ _ => cases h
    | ifEq h => exact ⟨_, rfl, h⟩
  · rintro ⟨_,rfl,h⟩
    exact .ifEq h

private theorem seq_tick_iff {a b : Code} {s m u es t mt} (det : a.deterministic = true)
    (head : Runs pub mac a s m [tick w] u m) :
    Runs pub mac (.seq a b) s m es t mt ↔ ∃ gs, es = tick w :: gs ∧ Runs pub mac b u m gs t mt := by
  constructor
  · intro h
    obtain ⟨v,mv,fs,gs,he,hf,hg⟩ := Runs.seq_iff.mp h
    obtain ⟨rfl,rfl,rfl⟩ := hf.unique_of_deterministic det head
    exact ⟨gs, he, hg⟩
  · rintro ⟨_,rfl,h⟩
    exact head.seq h

private theorem Indexing.advance_run (idx : Indexing) (s : Bank w) (m : Memory w)
    (one : s 59 = 1) (i : ℕ) :
    Runs pub mac idx.advance (mark s (word w (idx.value i))) m [tick w]
      (mark s (word w (idx.value (i+1)))) m := by
  apply Runs.localStep m (by cases idx <;> rfl)
  cases idx with
  | selector =>
    simp (config := {decide := true}) [Indexing.advance, Indexing.value, Code.atom, BinaryOp.eval,
      mark, Function.update_of_ne, one, Function.update_idem]
  | coordinate =>
    have h : 2^(i+1) = 2^i+2^i := by rw [pow_succ]; omega
    simp [Indexing.advance, Indexing.value, Code.atom, BinaryOp.eval, mark, Function.update_idem, h]

private theorem Indexing.guard_eq (idx : Indexing) (s : Bank w) (i : ℕ) :
    mark s (word w (idx.value i)) idx.key = mark s (word w (idx.value i)) 58 ↔
    s idx.key = word w (idx.value i) := by
  cases idx <;> simp (config := {decide := true}) [mark, Indexing.key, Function.update_of_ne]

private theorem Indexing.value_inj (idx : Indexing) {i j : ℕ}
    (hi : idx.value i < 2^w) (hj : idx.value j < 2^w)
    (h : word w (idx.value i) = word w (idx.value j)) : i = j := by
  have he := congrArg Fin.val h
  rw [word_val _ _ hi, word_val _ _ hj] at he
  cases idx with
  | selector => exact he
  | coordinate => exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) he

private theorem Indexing.scan_iff (idx : Indexing) (s : Bank w) (m : Memory w) (one : s 59 = 1)
    (off k : ℕ) (branch : Fin k → Code) (fit : ∀ j : Fin k, idx.value (off+j.val) < 2^w)
    {es t mt} : Runs pub mac (scan idx.key idx.advance branch) (mark s (word w (idx.value off))) m es t mt ↔
      ∃ j : Fin k, s idx.key = word w (idx.value (off+j.val)) ∧ ∃ fs,
        es = ticks (2*j.val+1) fs ∧ Runs pub mac (branch j) (mark s (word w (idx.value (off+j.val)))) m fs t mt := by
  induction k generalizing off es with
  | zero =>
    exact ⟨fun h => (reject_false h).elim, fun ⟨j,_⟩ => j.elim0⟩
  | succ k ih =>
    have add_succ (j : Fin k) : (off+1)+j.val = off+j.succ.val := by simp only [Fin.val_succ]; omega
    have fit' (j : Fin k) : idx.value ((off+1)+j.val) < 2^w := by
      rw [add_succ]; exact fit j.succ
    have tail (gs : List (TeamRAM.Event w)) := ih (off+1) (branch ∘ Fin.succ) fit' (es := gs)
    have heq := idx.guard_eq s off
    rw [scan, ifEq_iff]
    constructor
    · rintro ⟨gs,rfl,run⟩
      by_cases he : s idx.key = word w (idx.value off)
      · rw [ite_eq_left (heq.mpr he)] at run
        exact ⟨0, by simpa using he, gs, rfl, by simpa using run⟩
      · rw [ite_eq_right (fun h => he (heq.mp h))] at run
        obtain ⟨hs,rfl,hr⟩ := (seq_tick_iff (by cases idx <;> rfl) (idx.advance_run s m one off)).mp run
        obtain ⟨j,hj,fs,hes,hf⟩ := (tail _).mp hr
        refine ⟨j.succ, by simpa only [add_succ] using hj, fs, ?_, ?_⟩
        · rw [Fin.val_succ, ticks_two, hes]
        · simpa only [Function.comp_apply, add_succ] using hf
    · rintro ⟨j,hj,fs,rfl,hf⟩
      cases j using Fin.cases with
      | zero =>
        have he : s idx.key = word w (idx.value off) := by simpa using hj
        refine ⟨fs, rfl, ?_⟩
        rw [ite_eq_left (heq.mpr he)]
        simpa using hf
      | succ j =>
        have he : s idx.key ≠ word w (idx.value off) := by
          intro h0
          have hv := idx.value_inj (i := off+0) (j := off+j.succ.val) (fit 0) (fit j.succ) (h0.symm.trans hj)
          simp at hv
        refine ⟨tick w :: ticks (2*j.val+1) fs, ticks_two j.val fs, ?_⟩
        rw [ite_eq_right (fun h => he (heq.mp h))]
        apply (seq_tick_iff (by cases idx <;> rfl) (idx.advance_run s m one off)).mpr
        refine ⟨_,rfl,(tail _).mpr ⟨j, ?_, fs, rfl, ?_⟩⟩
        · simpa only [add_succ] using hj
        · simpa only [Function.comp_apply, add_succ] using hf

private theorem Indexing.lookup_iff (idx : Indexing) {k : ℕ} (branch : Fin k → Code)
    (s : Bank w) (m : Memory w) (one : s 59 = 1) (fit : ∀ j : Fin k, idx.value j.val < 2^w)
    {es t mt} : Runs pub mac (idx.lookup branch) s m es t mt ↔
      ∃ j : Fin k, s idx.key = word w (idx.value j.val) ∧ ∃ fs,
        es = ticks (2*j.val+2) fs ∧ Runs pub mac (branch j) (mark s (word w (idx.value j.val))) m fs t mt := by
  have init : Runs pub mac (.constant 58 idx.initial) s m [tick w] (mark s (word w (idx.value 0))) m :=
    Runs.localStep m rfl (by cases idx <;> rfl)
  have tail (gs : List (TeamRAM.Event w)) :=
    idx.scan_iff (pub := pub) (mac := mac) s m one 0 k branch (by simpa using fit) (es := gs) (t := t) (mt := mt)
  simp only [Nat.zero_add] at tail
  rw [lookup, seq_tick_iff rfl init]
  constructor
  · rintro ⟨gs,rfl,h⟩
    obtain ⟨j,hj,fs,rfl,hf⟩ := (tail gs).mp h
    exact ⟨j,hj,fs,rfl,hf⟩
  · rintro ⟨j,hj,fs,rfl,hf⟩
    exact ⟨_, rfl, (tail _).mpr ⟨j,hj,fs,rfl,hf⟩⟩

private theorem owner_iff (branch : Bool → Code) (s : Bank w) (m : Memory w)
    (one : s 59 = 1) (hne : (1 : Word w) ≠ 0) {es t mt} :
    Runs pub mac (ownerCode branch) s m es t mt ↔ ∃ b : Bool, s 45 = wordBit w b ∧ ∃ fs,
      es = ticks (2+b.toNat) fs ∧ Runs pub mac (branch b) (mark s 0) m fs t mt := by
  have init : Runs pub mac (.constant 58 0) s m [tick w] (mark s 0) m := Runs.localStep m rfl rfl
  have h0 : mark s 0 45 = mark s 0 58 ↔ s 45 = 0 := by simp (config := {decide := true}) [mark,Function.update]
  have h1 : mark s 0 45 = mark s 0 59 ↔ s 45 = 1 := by simp (config := {decide := true}) [mark,Function.update,one]
  rw [ownerCode, seq_tick_iff rfl init]
  constructor
  · rintro ⟨gs,rfl,r⟩
    obtain ⟨hs,rfl,guard⟩ := ifEq_iff.mp r
    by_cases hz : s 45 = 0
    · rw [ite_eq_left (h0.mpr hz)] at guard
      exact ⟨false,hz,hs,rfl,guard⟩
    · rw [ite_eq_right (fun h => hz (h0.mp h))] at guard
      obtain ⟨fs,rfl,test⟩ := ifEq_iff.mp guard
      by_cases hu : s 45 = 1
      · rw [ite_eq_left (h1.mpr hu)] at test
        exact ⟨true,hu,fs,rfl,test⟩
      · rw [ite_eq_right (fun h => hu (h1.mp h))] at test
        exact (reject_false test).elim
  · rintro ⟨b,hb,fs,rfl,hf⟩
    cases b with
    | false =>
      refine ⟨_, rfl, ifEq_iff.mpr ⟨fs,rfl,?_⟩⟩
      rwa [ite_eq_left (h0.mpr hb)]
    | true =>
      have hu : s 45 = 1 := hb
      have hz : s 45 ≠ 0 := hu.symm ▸ hne
      refine ⟨_,rfl,ifEq_iff.mpr ⟨_,rfl,?_⟩⟩
      rw [ite_eq_right (fun h => hz (h0.mp h))]
      refine ifEq_iff.mpr ⟨fs,rfl,?_⟩
      rwa [ite_eq_left (h1.mpr hu)]

/-- Exact number of ordinary positive ticks before the branch, including all
failed candidates and the valid owner test. -/
def dispatchTicks {count a : ℕ} (k : Fin count) (i : Fin a) (owner : Bool) : ℕ :=
  2*k.val + 2*i.val + 6 + owner.toNat

/-- Linear dispatch cost in the two finite table dimensions. -/
theorem dispatchTicks_le {count a : ℕ} (k : Fin count) (i : Fin a) (owner : Bool) :
    dispatchTicks k i owner ≤ 2*(count+a)+3 := by
  have hk := k.isLt
  have hi := i.isLt
  have hb := owner.toNat_le
  unfold dispatchTicks
  omega

/-- Complete forward and inverse execution of the dispatcher. The prefix is
probe-free and contains no choices. At the branch entry register 58 contains
zero, all other registers retain their values, and the memory is unchanged. -/
theorem dispatch_iff {count a : ℕ} (branch : Fin count → Fin a → Bool → Code) (s : Bank w) (m : Memory w)
    (one : s 59 = 1) (fit : max count (2^a) < 2^w) {es t mt} :
    Runs pub mac (dispatch branch) s m es t mt ↔ ∃ k : Fin count, ∃ i : Fin a, ∃ owner : Bool,
      s 43 = word w k.val ∧ s 44 = word w (2^i.val) ∧ s 45 = wordBit w owner ∧
      ∃ fs, es = List.replicate (dispatchTicks k i owner) (tick w) ++ fs ∧
        Runs pub mac (branch k i owner) (Function.update s (58 : Reg) 0) m fs t mt := by
  let byCoord (k : Fin count) := Indexing.coordinate.lookup fun i => ownerCode (branch k i)
  let bankK (k : Fin count) := mark s (word w k.val)
  let bankI (i : Fin a) := mark s (word w (2^i.val))
  have fitsK (k : Fin count) : Indexing.selector.value k.val < 2^w :=
    k.isLt.trans ((le_max_left ..).trans_lt fit)
  have fitsI (i : Fin a) : Indexing.coordinate.value i.val < 2^w :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) i.isLt.le).trans_lt ((le_max_right ..).trans_lt fit)
  have keyLookup := Indexing.selector.lookup_iff (pub := pub) (mac := mac) byCoord s m one fitsK (es := es) (t := t) (mt := mt)
  change Runs pub mac (Indexing.selector.lookup byCoord) s m es t mt ↔ _
  rw [keyLookup]
  have coords (k : Fin count) (gs : List (TeamRAM.Event w)) :
      Runs pub mac (byCoord k) (bankK k) m gs t mt ↔
      ∃ i : Fin a, s 44 = word w (2^i.val) ∧ ∃ hs, gs = ticks (2*i.val+2) hs ∧
        Runs pub mac (ownerCode (branch k i)) (bankI i) m hs t mt := by
    simpa (config := {decide := true}) only [Indexing.key, Indexing.value, byCoord, bankK, bankI,
      mark, Function.update_of_ne (show (44 : Reg) ≠ 58 by decide), Function.update_idem] using
      (Indexing.coordinate.lookup_iff (fun i => ownerCode (branch k i)) (bankK k) m
        (by simpa (config := {decide := true}) [bankK, mark, Function.update] using one) fitsI (es := gs) (t := t) (mt := mt) (pub := pub) (mac := mac))
  have hne : (1 : Word w) ≠ 0 := by
    have hfit : 1 < 2^w := (Nat.one_le_pow a 2 (by decide)).trans_lt ((le_max_right ..).trans_lt fit)
    intro he
    have hz : (word w 1).val = (word w 0).val := congrArg Fin.val he
    rw [word_val _ _ hfit, word_val _ _ (by omega)] at hz
    contradiction
  have owns (k : Fin count) (i : Fin a) (hs : List (TeamRAM.Event w)) :
      Runs pub mac (ownerCode (branch k i)) (bankI i) m hs t mt ↔ ∃ b : Bool, s 45 = wordBit w b ∧
      ∃ fs, hs = ticks (2+b.toNat) fs ∧ Runs pub mac (branch k i b) (mark s 0) m fs t mt := by
    simpa only [bankI, mark, Function.update_of_ne (show (45 : Reg) ≠ 58 by decide), Function.update_idem] using
      (owner_iff (branch k i) (bankI i) m (by simpa (config := {decide := true}) [bankI, mark, Function.update] using one)
        hne (es := hs) (t := t) (mt := mt) (pub := pub) (mac := mac))
  have clock (k : Fin count) (i : Fin a) (b : Bool) (fs : List (TeamRAM.Event w)) :
      ticks (2*k.val+2) (ticks (2*i.val+2) (ticks (2+b.toNat) fs)) = ticks (dispatchTicks k i b) fs := by
    rw [ticks_add, ticks_add, dispatchTicks]
    congr 1
    omega
  constructor
  · rintro ⟨k,hk,gs,rfl,hr⟩
    obtain ⟨i,hi,hs,rfl,hc⟩ := (coords k gs).mp hr
    obtain ⟨b,hb,fs,rfl,hf⟩ := (owns k i hs).mp hc
    exact ⟨k,i,b,hk,hi,hb,fs,clock k i b fs,hf⟩
  · rintro ⟨k,i,b,hk,hi,hb,fs,rfl,hf⟩
    refine ⟨k,hk,_,(clock k i b fs).symm,(coords k _).mpr ⟨i,hi,_,rfl,(owns k i _).mpr ⟨b,hb,fs,rfl,hf⟩⟩⟩

/-- Native layout branches give a fully native dispatch table, even when the number of
selectors and coordinates is a symbolic parameter. -/
theorem dispatch_nativeOnly {count a : ℕ} (branch : Fin count → Fin a → Bool → Code)
    (native : ∀ k i owner, (branch k i owner).nativeOnly = true) : (dispatch branch).nativeOnly = true := by
  have scanNative (key : Reg) (step : Code) (hs : step.nativeOnly = true) (l : ℕ) (f : Fin l → Code)
      (hf : ∀ i, (f i).nativeOnly = true) : (scan key step f).nativeOnly = true := by
    induction l with
    | zero => rfl
    | succ l ih =>
      simp only [scan,Code.nativeOnly,hf,hs,Bool.true_and]
      exact ih _ (fun j => hf j.succ)
  have lookup (idx : Indexing) {l : ℕ} (f : Fin l → Code) (hf : ∀ i, (f i).nativeOnly = true) :
      (idx.lookup f).nativeOnly = true := by
    simp only [Indexing.lookup,Code.nativeOnly,Bool.true_and]
    exact scanNative _ _ (by cases idx <;> rfl) _ f hf
  apply lookup
  intro k
  apply lookup
  intro i
  simp [ownerCode,Code.nativeOnly,native]

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterSingleton.lean
section

/-! # Native scatter from a classified singleton row

The chosen symbol row is diagonal precisely when its singleton bits are
private to one group. Otherwise the shared suffix supplies the bits. A row
contains the runtime block count times the fixed block width, and the native
setup calculates its destination from the two actual label codes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The endpoint label codes occupy registers 24 and 25, and 21 holds the interval length.
The product alphabet and singleton bank are read from their physical frame positions. -/
def startSingle : Code := .block [
  readFrame 55 62 63 56,readFrame 56 62 63 88,.constant 59 1,
  .binary .mul 38 24 55,.binary .add 38 38 25,.binary .mul 38 38 21,
  .binary .add 38 38 56,.binary .add 57 38 21]

/-- Row-major destination of the entire singleton family. -/
def singleBase (bank alphabet len u v : ℕ) := bank+(u*alphabet+v)*len

private theorem frame_safe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (st : NatState)
    (w : ℕ) (hf : pub 0+f.val < 2^w) :
    (readFrame d 62 63 f).fixedSafe w pub st := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.fixedSafe,Code.fixedEval,
    Code.safeReadOnly,Code.evalNat,addressOpFits,hf]
  omega

private theorem frame_eval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (st : NatState) :
    (readFrame d 62 63 f).fixedEval pub st = ⟨Function.update
      (Function.update (Function.update st.reg 63 f.val) 62 (pub 0+f.val)) d
        (st.mem (pub 0+f.val)), st.mem⟩ := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

/-- The concrete frame reads and mixed-radix multiplication produce the exact start/end sentinels. -/
theorem startSingle_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (bank alphabet len u v : ℕ) (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = len)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet len u v+len < 2^w) :
    ∃ es t, Runs pub mac startSingle r m es t m ∧ traceCost es ≤ startSingle.slots ∧
      t 38 = word w (singleBase bank alphabet len u v) ∧
      t 57 = word w (singleBase bank alphabet len u v+len) ∧ t 59 = 1 ∧
      ∀ j : Reg, j ∉ ([38,55,56,57,59,62,63] : List Reg) → t j = r j := by
  let st := NatState.ofWords r m
  have hz : readings m (readings pub 0 + 56) = alphabet := alphabetAt
  have hb : readings m (readings pub 0 + 88) = bank := bankAt
  have ha (z : NatState) := frame_safe (55 : Reg) (56 : Word 8) (readings pub) z w (by change (pub 0).val+56 < _; omega)
  have ha' (z : NatState) := frame_safe (56 : Reg) (88 : Word 8) (readings pub) z w frameFit
  have hdest : bank+(u*alphabet+v)*len+len < 2^w := destFit
  have safe : startSingle.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [startSingle,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.evalNat,Code.safeReadOnly,addressOpFits,addressOp,ha,ha',frame_eval,st,NatState.ofWords,hz,hb,
      ru,rv,rl]
    have small : w ≠ 0 := by rintro rfl; simp at frameFit
    omega
  obtain ⟨es,t,mt,run,cost,post⟩ := startSingle.runFixed pub mac r m safe
  have out : readings mt = readings m := by
    have hm := congrArg NatState.mem post
    simpa (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,frame_eval,NatState.ofWords] using hm
  have eq : mt = m := funext fun j => Fin.ext (congrFun out j)
  subst mt
  have bankRead (j : Reg) := congrArg (fun z : NatState => z.reg j) post
  have read38 : (t 38).val = singleBase bank alphabet len u v := by
    change readings t 38 = _
    have eq := bankRead 38
    simp (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,Code.evalNat,
      frame_eval,addressOp,NatState.ofWords,hz,hb,ru,rv,rl] at eq
    simpa only [singleBase,Nat.add_comm bank] using eq
  have read57 : (t 57).val = singleBase bank alphabet len u v+len := by
    change readings t 57 = _
    have eq := bankRead 57
    simp (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,Code.evalNat,
      frame_eval,addressOp,NatState.ofWords,hz,hb,ru,rv,rl] at eq
    simpa only [singleBase,Nat.add_comm bank] using eq
  have read59 : (t 59).val = 1 := by
    change readings t 59 = 1
    simpa (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,Code.evalNat,frame_eval,NatState.ofWords] using bankRead 59
  refine ⟨es,t,run,cost,Fin.ext (read38.trans (word_val _ _ (by omega)).symm),
    Fin.ext (read57.trans (word_val _ _ destFit).symm),Fin.ext (read59.trans (word_val _ 1 (by omega)).symm),?_⟩
  intro j hj
  simp at hj
  apply Fin.ext
  change readings t j = readings r j
  simpa [startSingle,Code.block,Code.fixedEval,Code.evalNat,frame_eval,Function.update,hj,NatState.ofWords] using bankRead j

/-- The native branch uses one private bit per singleton on a diagonal symbol row and
copies the crossing suffix in the same ordinal order on an off-diagonal row. -/
def singleBody : Code := .ifEq 14 15 (.whileLt 38 57 Mode.privateBit.code) (.whileLt 38 57 Mode.crossing.code)

/-- Scatter one classified singleton family into its actual bank interval. -/
def scatterSingle : Code := .seq startSingle singleBody

/-- Both the forward and reverse descriptions of the singleton family use the
same native chronological trace. The shared interval contributes no private choices. -/
theorem singleBody_iff (len start : ℕ) (r : Bank w) (m : Memory w)
    (one : r 59 = 1) (cur : r 38 = word w start) (stop : r 57 = word w (start+len))
    (fits : start+len < 2^w) {es t mt} :
    Runs pub mac singleBody r m es t mt ↔
      ∃ ds : List Digit, ds.map Digit.mode = List.replicate len
        (if r 14 = r 15 then Mode.privateBit else Mode.crossing) ∧
        es = tick w :: walkTrace ds r m ∧ t = (result ds r m).bank ∧ mt = (result ds r m).mem := by
  by_cases same : r 14 = r 15
  all_goals
    simp only [same,ite_true,ite_false]
    constructor
    · intro run
      cases run with
      | atom ha _ _ => cases ha
      | ifEq branch =>
        simp only [same,ite_true,ite_false] at branch
        obtain ⟨ds,hs,rfl,ht,hm⟩ := (walk_iff _ len start r m one cur stop fits).mp branch
        exact ⟨ds,hs,rfl,ht,hm⟩
    · rintro ⟨ds,hs,rfl,ht,hm⟩
      apply Runs.ifEq
      simp only [same,ite_true,ite_false]
      exact (walk_iff _ len start r m one cur stop fits).mpr ⟨ds,hs,rfl,ht,hm⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterRawSingletonFrame.lean
section

/-! # Write confinement for singleton scatters on arbitrary routed words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA RoutingISA.CellDispatch VPVNP.BurstRAM DiagonalResidueRAM
/-- Inverting a real singleton family scatter gives its exact write interval without
any precondition on the routed source. -/
theorem scatterSingle_raw_outside {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {es t mt} (bank alphabet len u v : ℕ)
    (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = len)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet len u v+len < 2^w) (run : Runs pub mac scatterSingle r m es t mt) :
    ∀ x, x < singleBase bank alphabet len u v ∨ singleBase bank alphabet len u v+len ≤ x → mt x = m x := by
  obtain ⟨_,r',m',_,_,init,body⟩ := seq_split run
  obtain ⟨_,z,native,_,dst,stop,one,_⟩ := startSingle_run pub mac r m bank alphabet len u v ru rv rl
    alphabetAt bankAt frameFit keyFit destFit
  obtain ⟨_,rfl,rfl⟩ := native.unique_of_deterministic (by decide) init
  obtain ⟨ds,modes,_,_,image⟩ := (singleBody_iff len _ z m one dst stop destFit).mp body
  have size : ds.length = len := by simpa only [List.length_map,List.length_replicate] using congrArg List.length modes
  intro x hx
  rw [image]
  exact (result_frame ds z m _ one dst (size ▸ destFit.le)).2.2.1 x (size ▸ hx)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowScan.lean
section

/-! # Clearing and comparing an incident declaration row

Both operations visit exactly the number of cube coordinates. Clearing precedes
each owned role, including the second role when both endpoints have one team.
Comparison uses that row's two addresses and leaves the shared table intact.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM CubeLengths

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- Clear the addressed coordinate and advance the local cursor. -/
def clearBody : Code := .block [.binary .add 62 58 56, .store 62 0, .binary .add 56 56 1]

/-- Clear one incident row of the true subtotal array before tallying it. -/
def clear : Code := .whileLt 56 57 clearBody

/-- Compare this row's local subtotal to the saved declaration at all coordinates. -/
def compare : Code := .whileLt 56 57 rowBody

/-- The physically cleared interval contains exactly the required zero initialization. -/
theorem clear_run (r : Bank w) (m : Memory w) (base a : ℕ)
    (zero : readings r 0 = 0) (one : readings r 1 = 1) (start : readings r 56 = 0)
    (dim : readings r 57 = a) (ptr : readings r 58 = base) (room : base+a ≤ 2^w) :
    BoundedRun pub mac clear r m (4*a+1) (fun z => z.mem = zeroPrefix base a (readings m)) := by
  let P (k : ℕ) (z : NatState) := z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 56 = k ∧
    z.reg 57 = a ∧ z.reg 58 = base ∧ z.mem = zeroPrefix base k (readings m)
  have step (k : ℕ) (hk : k < a) (t : Bank w) (mt : Memory w) (hs : P k (.ofWords t mt)) :
      BoundedRun pub mac clearBody t mt 3 (P (k+1)) := by
    let z := NatState.ofWords t mt
    obtain ⟨h0,h1,h56,h57,h58,hm⟩ := hs
    change z.reg 0 = 0 at h0
    change z.reg 1 = 1 at h1
    change z.reg 56 = k at h56
    change z.reg 57 = a at h57
    change z.reg 58 = base at h58
    change z.mem = _ at hm
    have inc : k+1 < 2^w := by have := (r 57).isLt; change readings r 57 < _ at this; omega
    have addr : base+k < 2^w := by omega
    have safe : clearBody.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [clearBody,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,addressOpFits,h56,h58,h1,addr,inc]
    apply (clearBody.runFixed pub mac t mt safe).mono (by decide)
    rintro y rfl
    change P (k+1) (clearBody.fixedEval _ z)
    simp (config := {decide := true}) [P,clearBody,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      h0,h1,h56,h57,h58,hm,extend_zeroPrefix]
  have init : P 0 (.ofWords r m) :=
    ⟨zero,one,start,dim,ptr,by funext x; simp [zeroPrefix,NatState.ofWords]⟩
  apply (run_counted_loop pub mac 56 57 clearBody a 3 P (fun _ _ h => ⟨h.2.2.1,h.2.2.2.1⟩)
    step 0 (Nat.zero_le _) r m init).mono (by omega)
  exact fun _ h => h.2.2.2.2.2

private theorem evalReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).evalNat p m s = s := by simp [requireEq,Code.evalNat]

private theorem safeReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).safeReadOnly w p m s ↔ s x = s y := by simp [requireEq,Code.safeReadOnly]

private theorem fitReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).relaxReject.safeReadOnly w p m s := by
  simp [requireEq,Code.relaxReject,Code.safeReadOnly]

/-- The local guard accepts exactly pointwise equality between the addressed
rows. The runtime scan never modifies memory or caller registers below 56. -/
theorem compare_run (r : Bank w) (m : Memory w) (A B N : ℕ)
    (cur : readings r 56 = 0) (lim : readings r 57 = N) (left : readings r 58 = A)
    (right : readings r 59 = B) (one : readings r 60 = 1)
    (fitA : A+N ≤ 2^w) (fitB : B+N ≤ 2^w) :
    TestRun pub mac compare r m (N*(rowBody.slots+1)+1)
      (∀ j : Fin N, readings m (A+j.val) = readings m (B+j.val))
      (Kept (readings r) (readings m)) := by
  let p := readings pub
  let mem := readings m
  let I := ScanState (readings r) mem N A B (readings r 61)
  let good j := mem (A+j) = mem (B+j)
  have step (i : ℕ) (hi : i < N) (t : Bank w) (mt : Memory w) (hs : I i (.ofWords t mt)) :
      TestRun pub mac rowBody t mt rowBody.slots (good i) (I (i+1)) := by
    have a : A+i < 2^w := by omega
    have b : B+i < 2^w := by omega
    have inc : i+1 < 2^w := by have := (r 57).isLt; change readings r 57 < _ at this; omega
    have h56 : readings t 56 = i := hs.cursor
    have h58 : readings t 58 = A := hs.left
    have h59 : readings t 59 = B := hs.right
    have h60 : readings t 60 = 1 := hs.one
    have hm : readings mt = mem := hs.kept.1
    apply readTest _ t mt _ _ (by decide)
    · change (Code.block [.binary .add 62 58 56, .load 62 62, .binary .add 63 59 56,
        .load 63 63, (requireEq 62 63).relaxReject, .binary .add 56 56 60]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,
        evalReqEq,fitReqEq,Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,a,b,inc]
    · simp (config := {decide := true}) [rowBody,Code.block,safeReqEq,Code.safeReadOnly,evalReqEq,Code.evalNat,
        addressOp,addressOpFits,h56,h58,h59,h60,hm,a,b,inc,good]
    · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [rowBody,Code.block,evalReqEq,Code.evalNat,addressOp,
          h56,h58,h59,h60] <;> first | exact hs.limit | exact hs.value
  have init : I 0 (.ofWords r m) := ⟨⟨rfl,fun _ _ => rfl⟩,cur,lim,left,right,one,rfl⟩
  apply (test_counted_loop 56 57 rowBody N (fun _ => rowBody.slots) good I
    (fun _ _ hs => ⟨hs.cursor,hs.limit⟩) step 0 (Nat.zero_le _) r m init).mono
  · simp [Finset.sum_const]
  · simp only [Nat.zero_le, good, mem]
    exact ⟨fun h j => h j.val trivial j.isLt, fun h j _ hj => h ⟨j,hj⟩⟩
  · exact fun _ h => h.kept

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyScatterGuards.lean
section

/-! # Necessary word-range checks on a returning scatter instruction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem tail_run {a b : Code} {s m es t mt gs y my}
    (hd : a.deterministic = true) (pre : Runs pub mac a s m gs y my)
    (run : Runs pub mac (.seq a b) s m es t mt) :
    ∃ fs, Runs pub mac b y my fs t mt := by
  cases run with
  | atom h _ _ => cases h
  | seq first second =>
    obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic hd first
    exact ⟨_, second⟩

private theorem requireLt {a : Code} {x y : Reg} {s m es t mt}
    (run : Runs pub mac (.ifLt x y a .reject) s m es t mt) :
    s x < s y ∧ ∃ fs, Runs pub mac a s m fs t mt := by
  cases run with
  | atom h _ _ => cases h
  | ifLt child =>
    by_cases h : s x < s y
    · exact ⟨h, _, by simpa only [ite_eq_left h] using child⟩
    · rw [ite_eq_right h] at child
      cases child with | atom ha _ _ => cases ha

private theorem requireLe {a : Code} {x y : Reg} {s m es t mt}
    (run : Runs pub mac (.ifLt x y .reject a) s m es t mt) :
    s y ≤ s x ∧ ∃ fs, Runs pub mac a s m fs t mt := by
  cases run with
  | atom h _ _ => cases h
  | ifLt child =>
    by_cases h : s x < s y
    · rw [ite_eq_left h] at child
      cases child with | atom ha _ _ => cases ha
    · exact ⟨le_of_not_gt h, _, by simpa only [ite_eq_right h] using child⟩

private theorem no_wrap (x y : Word w) (h : x ≤ x+y) : x.val + y.val < 2^w := by
  change x.val ≤ (x+y).val at h
  rw [Fin.val_add_eq_ite] at h
  have := y.isLt
  split at h <;> omega

/-- On an arbitrary returning body trace, the coordinate is in range, the increment
word is before the end of the record stream, and neither the tally address nor the
new tally wraps. These properties follow from the four emitted comparisons. -/
theorem body_guards {s t : Bank w} {m mt : Memory w} {es}
    (run : Runs pub mac body s m es t mt) :
    let coord := m (s 50).val
    let inc := m (s 50+s 63).val
    let old := m (s 48 + coord).val
    s 50+s 63 < s 51 ∧ coord < s 49 ∧ (s 48).val + coord.val < 2^w ∧ old.val + inc.val < 2^w := by
  let u := effect false s m (readNext 52)
  let v := effect false u.bank u.mem (readNext 53)
  let y := effect false v.bank v.mem (.binary .add 54 48 52)
  obtain ⟨_,r₁⟩ := tail_run (by decide) (effect_runs pub mac false s m (readNext 52) (by decide)) run
  obtain ⟨h₁,_,r₂⟩ := requireLt r₁
  obtain ⟨_,r₃⟩ := tail_run (by decide) (effect_runs pub mac false u.bank u.mem (readNext 53) (by decide)) r₂
  obtain ⟨h₂,_,r₄⟩ := requireLt r₃
  obtain ⟨_,r₅⟩ := tail_run (by decide) (effect_runs pub mac false v.bank v.mem (.binary .add 54 48 52) (by decide)) r₄
  obtain ⟨h₃,_,r₆⟩ := requireLe r₅
  obtain ⟨_,r₇⟩ := tail_run (by decide) (effect_runs pub mac false y.bank y.mem sumStep (by decide)) r₆
  obtain ⟨h₄,_,_⟩ := requireLe r₇
  simp [u,v,y,readNext,sumStep,effect,BinaryOp.eval,Function.update] at h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,no_wrap _ _ h₃,no_wrap _ _ h₄⟩

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRecordedApplicationTerm.lean
section

/-! # Recovering a native operation from its returned data

Both a retained reporter and its earlier writer store the indices needed by their
joint operations. Recovering the argument positions on the general declaration
first avoids searching for those indices in a complete calibrated circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.RecordedApplication

open Lean Meta

private def throughBinder (type : Expr) (last : Name) (count : Nat := 0) : MetaM Nat := do
  match type with
  | .forallE name _ body _ =>
    if name == last then return count + 1
    throughBinder body last (count + 1)
  | _ => throwError "the native declaration has no initial segment ending in {last}"

private def findBinder (parameters : Array Expr) (label : Name) : MetaM Expr := do
  for parameter in parameters do
    if (← parameter.fvarId!.getUserName) == label then return parameter
  throwError "the native declaration has no {label} argument in the requested segment"

/-- Read the arguments through the named binder of `operation` from the pre-existing
typed `evidence`. The same `coordinates` projection is applied to the declaration's
general parameters and to the particular physical receipts. A missing general
parameter fails elaboration before any application is constructed. -/
def fromEvidence (operation last : Name) (evidence : Array (Name × Expr))
    (coordinates : Array Expr → MetaM (Array Expr × List Level)) : MetaM Expr := do
  let info ← getConstInfo operation
  let count ← throughBinder info.type last
  let positions ← forallBoundedTelescope info.type (some count) fun parameters _ => do
    let general ← evidence.mapM fun (label, _) => findBinder parameters label
    let (available, _) ← coordinates general
    parameters.mapM fun parameter => do
      let some position := available.idxOf? parameter
        | throwError "the receipts do not determine the native argument {← parameter.fvarId!.getUserName}"
      return position
  let (observed, levels) ← coordinates (evidence.map Prod.snd)
  unless levels.length == info.levelParams.length do
    throwError "the native declaration and its receipt have different universe parameters"
  let arguments ← positions.mapM fun i => do
    let some value := observed[i]? | throwError "the returned receipt has too few coordinates"
    return value
  return mkAppN (mkConst operation levels) arguments

end Diagonal.RecordedApplication

end BorderVNP
end Computability
end OAI

end
