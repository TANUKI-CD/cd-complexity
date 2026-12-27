-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.RoutingISAFiniteScalarMemory
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
import OAI.Computability.BorderVNP.CubeScatterPaddingSetup
import OAI.Computability.BorderVNP.ResidueEntryBudgetFamily
import OAI.Computability.BorderVNP.RoutingISALoops
import OAI.Computability.BorderVNP.RoutingISACallInversion
import OAI.Computability.BorderVNP.RoutingISAScheduleClockLocalRoles
import OAI.Computability.BorderVNP.CubeTeamRowCoverage
import OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation
import OAI.Computability.BorderVNP.DiagonalReportOrder
import OAI.Computability.BorderVNP.RoutingISATypedBudget

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeScan.lean
section

/-! # Finite-field scalar calls on the owned cube vertices

The native scan reads the vertex count from frame word 46 and the start of the
stored scalar column from frame word 71. Each iteration supplies a single
consecutive memory word to private routine one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeScan

open VPVNP.BurstRAM RoutingISA RoutingISA.CellDispatch
open private noBursts from OAI.Computability.BorderVNP.RoutingISAFiniteScalarMemory

/-- Load the owned vertex count and scalar pointer, and initialize the row counter. -/
def setup : Code := .block [readFrame 42 62 63 46,readFrame 41 62 63 71,.constant 43 0,.constant 47 1]

/-- Each successful private return advances both the pointer and the row counter. -/
def body : Code := .block [.call 1 41 47,.binary .add 41 41 47,.binary .add 43 43 47]

/-- Fixed code of the scalar scan over the local vertex column. -/
def code : Code := .seq setup (.whileLt 43 42 body)

/-- The private event at address `a` records the actual previous memory word. -/
def event {w : ℕ} (m : Memory w) (a : ℕ) : TeamRAM.Event w :=
  FiniteScalarCall.event a [m a]

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The cursor at the terminating guard may wrap when the column fills the
word address space. Every address supplied to the routine is in range. -/
private def Ready (base count i : ℕ) (s : Bank w) : Prop :=
  (s 41).val = (base+i) % 2^w ∧ (s 42).val=count ∧ (s 43).val=i ∧ (s 47).val=1

private theorem setup_run {base count : ℕ} (s : Bank w) (m : Memory w)
    (frame : (pub 0).val+71 < 2^w) (num : (m ((pub 0).val+46)).val=count)
    (ptr : (m ((pub 0).val+71)).val=base) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready base count 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,readings]
    have pos : w ≠ 0 := by rintro rfl; simp at frame
    omega
  obtain ⟨es,t,r,c,hr⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,r,c,?_⟩
  change readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧ readings t 47 = _
  have fit : base < 2^w := ptr ▸ (m ((pub 0).val+71)).isLt
  rw [hr]
  simp (config := {decide := true}) [setup,readFrame,Code.block,Code.evalNat,addressOp,readings,num,ptr,Nat.mod_eq_of_lt fit]

private theorem body_run {base count i : ℕ} (s : Bank w) (m : Memory w) (ready : Ready base count i s)
    (lt : i<count) (space : base+count ≤ 2^w)
    (scalar : ∀ bs, mac 1 [m (base+i)] bs = if bs.isEmpty then some .plus else none) :
    let es := [event m (base+i),tick w,tick w]
    ∃ t, Runs pub mac body s m es t m ∧ Ready base count (i+1) t ∧
      ∀ fs z mz, Runs pub mac body s m fs z mz → fs=es ∧ z=t ∧ mz=m := by
  intro es
  obtain ⟨ptr,num,idx,one⟩ := ready
  rw [Nat.mod_eq_of_lt (by omega)] at ptr
  have read : TeamRAM.previous m (.burst (base+i) 1) = [m (base+i)] := rfl
  have call : Runs pub mac (.call 1 41 47) s m [event m (base+i)] s m := by
    rw [private_iff]
    dsimp only
    rw [ptr,one,read]
    exact ⟨by omega,rfl,rfl,([], .plus),by simpa only [List.isEmpty_nil,ite_true] using scalar [],rfl⟩
  let u := Function.update s (41 : Reg) (PrivateRAM.BinaryOp.add.eval (s 41) (s 47))
  let t := Function.update u (43 : Reg) (PrivateRAM.BinaryOp.add.eval (u 43) (u 47))
  have a : Runs pub mac (.binary .add 41 41 47) s m [tick w] u m := .localStep _ rfl rfl
  have b : Runs pub mac (.binary .add 43 43 47) u m [tick w] t m := .localStep _ rfl rfl
  refine ⟨t,call.seq (a.seq b),?_,?_⟩
  · have limit := num ▸ (s 42).isLt
    simp (config := {decide := true}) [Ready,u,t,PrivateRAM.BinaryOp.eval,Fin.val_add,
      ptr,num,idx,one,Nat.mod_eq_of_lt (by omega : i+1 < 2^w),Nat.add_assoc]
  · intro fs z mz r
    obtain ⟨v,mv,gs,hs,rfl,first,rest⟩ := Runs.seq_iff.mp r
    obtain ⟨_,rfl,rfl,o,path,rfl⟩ := private_iff.mp first
    rw [ptr,one,read,scalar] at path
    obtain ⟨choices,sign⟩ : o.1=[] ∧ o.2=.plus := by cases h : o.1 <;> simp_all
    obtain ⟨rfl,rfl,rfl⟩ := (a.seq b).unique_of_deterministic (by decide) rest
    rw [ptr,one,read,choices,sign]
    exact ⟨rfl,rfl,rfl⟩

private theorem loop {base count : ℕ} (m : Memory w) (space : base+count ≤ 2^w)
    (scalar : ∀ i<count, ∀ bs, mac 1 [m (base+i)] bs = if bs.isEmpty then some .plus else none)
    (i : ℕ) (hi : i≤count) (s : Bank w) (ready : Ready base count i s) :
    ∃ es t, Runs pub mac (.whileLt 43 42 body) s m es t m ∧ traceCost es = 5*(count-i)+1 ∧
      FiniteScalarBatch.bursts es = (List.range' i (count-i)).map (fun j => event m (base+j)) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs z mz, Runs pub mac (.whileLt 43 42 body) s m fs z mz → fs=es ∧ z=t ∧ mz=m := by
  have num := ready.2.1
  have idx := ready.2.2.1
  by_cases done : i=count
  · rw [done]
    have guard : ¬ s 43 < s 42 := show ¬ (s 43).val < (s 42).val by omega
    refine ⟨_,s,.whileDone guard,?_,?_,?_,fun _ _ _ r => while_last r guard⟩
    · simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add]; rfl
    · simp [FiniteScalarBatch.bursts,FiniteScalarBatch.isBurst,tick]
    · simp [tick]
  · have lt : i<count := by omega
    have guard : s 43 < s 42 := show (s 43).val < (s 42).val by omega
    obtain ⟨u,first,next,unique⟩ := body_run (pub:=pub) s m ready lt space (scalar i lt)
    obtain ⟨ys,t,rest,cost,bursts,clean,only⟩ := loop m space scalar (i+1) lt u next
    refine ⟨_,t,.whileStep guard first rest,?_,?_,?_,?_⟩
    · change 1+(2+(1+(1+traceCost ys))) = _
      omega
    · have h : count-i = (count-(i+1))+1 := by omega
      change event m (base+i) :: FiniteScalarBatch.bursts ys = _
      rw [bursts,h,List.range'_succ,List.map_cons]
    · intro e he
      simp only [List.cons_append,List.nil_append,List.mem_cons] at he
      rcases he with rfl | rfl | rfl | rfl | h
      all_goals first | exact ⟨rfl,rfl⟩ | exact clean _ h
    · intro fs z mz r
      obtain ⟨gs,b,mb,zs,rfl,step,tailRun⟩ := while_next r guard
      obtain ⟨rfl,rfl,rfl⟩ := unique _ _ _ step
      obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ tailRun
      exact ⟨rfl,rfl,rfl⟩
termination_by count-i

/-- All returning runs have the same trace, terminal bank, and original memory.
Their ordered bursts call routine one on exactly the stored local scalar words.
The charge is at most ten setup ticks, five ticks per word, and one final guard. -/
theorem run {base count : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : (pub 0).val+71 < 2^w)
    (num : (m ((pub 0).val+46)).val=count) (ptr : (m ((pub 0).val+71)).val=base)
    (space : base+count ≤ 2^w)
    (scalar : ∀ i<count, ∀ bs, mac 1 [m (base+i)] bs = if bs.isEmpty then some .plus else none) :
    ∃ es t, Runs pub mac code s m es t m ∧ traceCost es ≤ setup.slots+5*count+1 ∧
      FiniteScalarBatch.bursts es = (List.range count).map (fun i => event m (base+i)) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs z mz, Runs pub mac code s m fs z mz → fs=es ∧ z=t ∧ mz=m := by
  obtain ⟨gs,u,first,setupCost,ready⟩ := setup_run (mac:=mac) s m frame num ptr
  obtain ⟨ys,t,rest,cost,bursts,clean,only⟩ := loop (pub:=pub) m space scalar 0 (Nat.zero_le _) u ready
  refine ⟨_,t,first.seq rest,?_,?_,?_,?_⟩
  · rw [show traceCost (gs++ys) = traceCost gs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
    omega
  · have empty := noBursts first (by decide)
    change FiniteScalarBatch.bursts (gs++ys) = _
    rw [show FiniteScalarBatch.bursts (gs++ys) = FiniteScalarBatch.bursts gs++FiniteScalarBatch.bursts ys from List.filter_append ..,
      empty,List.nil_append,bursts]
    simp [List.range_eq_range']
  · exact fun e h => (List.mem_append.mp h).elim (first.unsigned_events (by decide) e) (clean e)
  · intro fs z mz r
    obtain ⟨v,mv,ts,ss,rfl,init,last⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) init
    obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ last
    exact ⟨rfl,rfl,rfl⟩

/-- Every native instruction of the scan respects a cap of one extra word. -/
theorem burst_bound {m : Memory w} {base count : ℕ} {es : List (TeamRAM.Event w)}
    (calls : FiniteScalarBatch.bursts es = (List.range count).map (fun i => event m (base+i))) :
    ∀ e ∈ es, e.action.extra ≤ 1 := by
  intro e he
  cases ha : e.action with
  | ordinary => exact Nat.zero_le 1
  | burst a n =>
    have h : e ∈ FiniteScalarBatch.bursts es :=
      List.mem_filter.mpr ⟨he,by simp [FiniteScalarBatch.isBurst,ha]⟩
    rw [calls] at h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    rw [← hi] at ha
    cases ha
    exact le_rfl

end FiniteEvaluator.CubeScan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubePacket.lean
section

/-! # Native cube table lookup and field multiplication

The real packet reference emitter and gather inspect the assigned incident
bits. The common finite deck contains a one-word encoding of each field value,
so a second pass consumes exactly the selected words with one private call
per owned vertex, retaining a successful zero-valued entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubePacket

open VPVNP.BurstRAM RoutingISA TeamRAM TeamContraction FieldProcessor
open DiagonalTallyPacketEmit BorderVNP.Cube BorderVNP.Cube.Tally FiniteScalarLibrary
open scoped BigOperators Classical
open private noBursts from OAI.Computability.BorderVNP.RoutingISAFiniteScalarMemory

variable {n b h K s w m : ℕ} {Q : Type} {F : Type*} [Field F] [Fintype F]

/-- The fixed packet table lookup followed immediately by the actual scalar calls. -/
def code : Code := .seq producePacketIDs CubeScan.code

/-- Physical source of the selected cube entries owned by one team. -/
structure Inputs (n b h K s : ℕ) (F : Type*) where
  /-- Header addresses and owned vertex count. -/
  frame : DiagonalTallyPacketEmit.Frame
  /-- Native visit triples with their actual selectors, vertices and attached bit inputs. -/
  visits : Fin frame.count → Visit n b h K s
  /-- The fixed finite scalar of each cube table row. -/
  entry : TableEntry n b h K s → F
  /-- Start of the scalar table words in shared memory. -/
  table : ℕ
  /-- Start of the owned selected-word column. -/
  dst : ℕ
  /-- Antipodal demand offset. -/
  demand : ℕ

variable (X : Inputs n b h K s F)

/-- Actual frame, incident bits, recipes and fixed lookup words before the native
selection scan. Each entry maps to its own ordinary natural word. -/
structure WordPrepared (id : TableEntry n b h K s → ℕ) (pub : Arg → Word w) (mem : Memory w) : Prop where
  frame : X.frame.resident (readings pub) (readings mem)
  fits : X.frame.Fits (readings mem) w (pub 0).val
  recipe : X.frame.recipeAt (readings mem) n b h K s
  triples : ∀ i, (X.visits i).tripleAt (readings mem) (X.frame.triples+3*i.val)
  banks : ∀ i, VertexAt mem (X.visits i).base (X.visits i).selector (X.visits i).vertex (X.visits i).ends (X.visits i).supply
  zero : (mem X.frame.zeroAddr).val=0
  one : (mem X.frame.oneAddr).val=1
  below : ∀ i, ∀ r ∈ Cube.Tally.recipe (X.visits i).selector (X.visits i).vertex b s,
    r.address (X.visits i).base X.frame.zeroAddr X.frame.oneAddr<X.frame.descriptors
  tableWord : (mem ((pub 0).val+47)).val=X.table
  dstWord : (mem ((pub 0).val+71)).val=X.dst
  deck : ∀ k < 2^argumentWidth n b h K s, (mem (X.table+k)).val =
    idTable (selectorOrder n K h) (vertexOrder _) id k
  tableFit : X.table+2^argumentWidth n b h K s ≤ X.frame.descriptors
  separate : X.frame.refs+X.frame.count*X.frame.width ≤ X.dst
  room : X.dst+X.frame.count < 2^w

/-- The finite scalar program consumes the one-hot framing of each selected field value. -/
abbrev Prepared (pub : Arg → Word w) (mem : Memory w) :=
  WordPrepared X (fun e => CubeWord.encode (X.entry e)) pub mem

/-- Total actual work of the reference generation, lookup and scalar scan. -/
def Inputs.cost :=
  DiagonalTallyPacketEmit.setup.slots+DiagonalTallyPacket.setup.slots+4+
    X.frame.count*(2*(descStep.slots+1)+11)+(X.frame.count*X.frame.width)*(refStep.slots+1+8) +
    (CubeScan.setup.slots+5*X.frame.count+1)

/-- Native value of one visit read from its real selector and vertex arguments. -/
def Inputs.scalar (i : Fin X.frame.count) : F := X.entry ((X.visits i).entry X.demand)

/-- One genuine chronological native return on the true lookup deck, with the
exact field product of the assigned vertex entries. It consumes no private
choices, makes only one-word private calls, and is the only successful trace. -/
theorem run (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (old : Returns Q (Option Bool) F m 8) (fuel : ℕ) (bank : Bank w) (mem : Memory w)
    (prepared : Prepared X pub mem) (wide : 2*Fintype.card F<w) (clock : 2*Fintype.card F<fuel) :
    let mac := TeamSiteEvents.macros (combine F lib) fuel
    ∃ es z mz, Runs pub mac code bank mem es z mz ∧ Within X.cost 1 0 es ∧
      weight pub (combine F lib) (returns F lib old) fuel code bank es = ∏ i, X.scalar i ∧
      (∀ a < X.frame.descriptors, mz a = mem a) ∧
      ∀ fs t mt, Runs pub mac code bank mem fs t mt → fs=es ∧ t=z ∧ mt=mz := by
  intro mac
  obtain ⟨pre,t,mt,look,cost,atWord,keep,ordinary⟩ := producePacketIDs_runs pub mac bank mem X.frame X.visits
    (fun e => CubeWord.encode (X.entry e)) X.table X.dst X.demand prepared.frame prepared.fits prepared.recipe prepared.triples
    prepared.banks prepared.zero prepared.one prepared.below prepared.tableWord prepared.dstWord prepared.deck prepared.tableFit prepared.separate prepared.room
  have bounds := prepared.fits.frameBefore
  have finish := prepared.fits.room
  have outputs := prepared.fits.outputs
  have froom : (pub 0).val+71<2^w := by omega
  have num : (mt ((pub 0).val+46)).val = X.frame.count := (congrArg Fin.val (keep _ (by omega))).trans prepared.frame.1
  have ptr : (mt ((pub 0).val+71)).val = X.dst := (congrArg Fin.val (keep _ (by omega))).trans prepared.dstWord
  have read (i : Fin X.frame.count) := CubeWord.returned lib old (X.scalar i) (mt (X.dst+i.val))
    (CubeScan.event mt (X.dst+i.val)) wide (atWord i) rfl fuel clock
  obtain ⟨post,z,scan,scost,events,clean,unique⟩ := CubeScan.run pub mac t mt froom num ptr prepared.room.le
    (fun i hi => (read ⟨i,hi⟩).1)
  have fields : weight pub (combine F lib) (returns F lib old) fuel CubeScan.code t post = ∏ i, X.scalar i := by
    rw [positive_weight 1 pub _ _ fuel scan (by decide) (fun e he => (clean e he).2)]
    have flags : (burst (w := w)) = FiniteScalarBatch.isBurst := by
      funext e; rcases e with ⟨a,bs,ys,sg⟩; cases a <;> rfl
    rw [flags]
    change ((FiniteScalarBatch.bursts post).map _).prod = _
    rw [events,List.map_map]
    let out (i : ℕ) := (FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel (CubeScan.event mt (X.dst+i))).getD 0
    have col : (List.range X.frame.count).map out = List.ofFn X.scalar := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        have bi : i < X.frame.count := by simpa using hi
        simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
        have v := (read ⟨i,bi⟩).2
        change FieldProcessor.returned _ _ _ _ = some (X.scalar ⟨i,bi⟩) at v
        simp [out,v]
    change ((List.range X.frame.count).map out).prod = _
    rw [col,List.prod_ofFn]
  have neutral : weight pub (combine F lib) (returns F lib old) fuel producePacketIDs bank pre = 1 := by
    rw [positive_weight 1 pub _ _ fuel look (by decide) (fun e he => (ordinary e he).2.1)]
    have empty := noBursts look (by decide)
    have flags : (burst (w := w)) = FiniteScalarBatch.isBurst := by
      funext e; rcases e with ⟨a,bs,ys,sg⟩; cases a <;> rfl
    rw [flags]
    change ((FiniteScalarBatch.bursts pre).map _).prod = _
    rw [empty]; rfl
  refine ⟨pre++post,z,mt,look.seq scan,⟨?_,?_,?_⟩,?_,keep,?_⟩
  · exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost scost)
  · intro e he
    exact (List.mem_append.mp he).elim (fun h => (ordinary e h).2.2 ▸ Nat.zero_le 1) (CubeScan.burst_bound events e)
  · intro e he
    rcases List.mem_append.mp he with h | h
    · rw [(ordinary e h).1]; rfl
    · rw [(clean e h).1]; rfl
  · rw [code,weight_seq pub _ _ fuel look scan,neutral,one_mul,fields]
  · intro fs u mu other
    obtain ⟨v,mv,gs,ss,rfl,first,last⟩ := Runs.seq_iff.mp other
    obtain ⟨rfl,rfl,rfl⟩ := look.unique_of_deterministic (by decide : producePacketIDs.deterministic=true) first
    obtain ⟨rfl,rfl,rfl⟩ := unique ss u mu last
    exact ⟨rfl,rfl,rfl⟩

end FiniteEvaluator.CubePacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeDeck.lean
section

/-! # Native construction and lookup of the finite-field cube deck

The compiled initializer synthesizes each fixed field word from ordinary binary
instructions. A team then reads the word at the selector, vertex and incident
digits actually supplied by its packet assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeDeck

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit
open scoped Classical

variable {F : Type*} [Fintype F] {n b h K s w : ℕ}
variable (table : TableEntry n b h K s → F)

/-- Word stored at the Boolean argument of one physical cube table. -/
noncomputable def entry (e : TableEntry n b h K s) : ℕ := CubeWord.encode (table e)

/-- The common initializer depends on the chosen finite cube identity and table. -/
noncomputable def install : Code := CubeConstants.install (entry table)

variable (f : Frame) (fresh : ℕ)

local notation "frame" => CubeConstants.inArena f fresh n b h K s
local notation "ptr" => CubeConstants.idBase fresh n b h K s
local notation "stop" => CubeConstants.arenaEnd fresh (entry table)

/-- The four physical cube operands at their allocated addresses. -/
structure WordsAt (id : TableEntry n b h K s → ℕ) (mem : ℕ → ℕ) : Prop where
  recipe : Frame.recipeAt frame mem n b h K s
  words : ∀ k < 2^argumentWidth n b h K s, mem (ptr+k) =
    idTable (selectorOrder n K h) (vertexOrder _) id k
  zero : mem fresh = 0
  one : mem (fresh+1) = 1

/-- The finite deck stores the framed one-hot scalar words for its given field. -/
abbrev At (mem : ℕ → ℕ) := WordsAt f fresh (entry table) mem

private theorem word_end (id : TableEntry n b h K s → ℕ) : CubeConstants.arenaEnd fresh id = ptr+2^argumentWidth n b h K s := by
  simp only [CubeConstants.arenaEnd,CubeConstants.ids,List.length_ofFn]

private theorem recipe_addr (u : Selector n K h) (v : Vertex (n+1))
    (j : ℕ) (hj : j < (recipe u v b s).length) :
    fresh+2+((selectorOrder n K h u).val * Fintype.card (Vertex (n+1))+
      (vertexOrder _ v).val)*argumentWidth n b h K s+j < ptr := by
  let i : Fin (argumentWidth n b h K s) := ⟨j,(recipe_length u v b s) ▸ hj⟩
  have index := CubeConstants.recipeIndex_val u v i
  have room := (CubeConstants.recipeIndex u v i).isLt
  change _ = _+j at index
  simp only [CubeConstants.idBase,CubeConstants.recipes,List.length_ofFn]
  omega

/-- The deck survives any intervening computation that preserves its physical
interval. The dynamic frame may change its owned-vertex count and triple bank. -/
theorem WordsAt.preserve (id : TableEntry n b h K s → ℕ) {mem mem' : ℕ → ℕ}
    (actual : WordsAt f fresh id mem) (f' : Frame)
    (keep : ∀ a, fresh ≤ a → a < CubeConstants.arenaEnd fresh id → mem' a = mem a) : WordsAt f' fresh id mem' := by
  have ends := word_end fresh id
  have starts : fresh+2 ≤ ptr := Nat.le_add_right ..
  have leEnd : ptr ≤ CubeConstants.arenaEnd fresh id := ends.symm ▸ Nat.le_add_right _ _
  refine ⟨⟨rfl,rfl,?_⟩,?_,?_,?_⟩
  · intro u v j hj
    have bound := recipe_addr fresh u v j hj
    dsimp only [CubeConstants.inArena]
    exact (keep _ (by omega) (bound.trans_le leEnd)).trans (actual.recipe.2.2 u v j hj)
  · intro k hk
    exact (keep _ (by omega) (by omega)).trans (actual.words k hk)
  · exact (keep _ le_rfl (by omega)).trans actual.zero
  · exact (keep _ (by omega) (by omega)).trans actual.one

/-- Transport the framed finite-scalar deck over its real immutable words. -/
theorem At.preserve {mem mem' : ℕ → ℕ} (actual : At table f fresh mem) (f' : Frame)
    (keep : ∀ a, fresh ≤ a → a < stop → mem' a = mem a) : At table f' fresh mem' :=
  WordsAt.preserve f fresh (entry table) actual f' keep

/-- Four pointers and the two static recipe dimensions in the length-advice
frame. The other frame entries remain available to the other native stages. -/
noncomputable def pointers (old : Fin 81 → Word w) (fresh n b h K s : ℕ) : Fin 81 → Word w :=
  let words := Function.update (Function.update (Function.update (Function.update old 50 (Fin.ofNat _ fresh))
    51 (Fin.ofNat _ (fresh+1))) 48 (Fin.ofNat _ (fresh+2))) 16 (Fin.ofNat _ (CubeConstants.idBase fresh n b h K s))
  Function.update (Function.update words 52 (Fin.ofNat _ (argumentWidth n b h K s))) 53
    (Fin.ofNat _ (Fintype.card (Vertex (n+1))))

/-- The actual 81-word boot image supplies all four initializer pointers. -/
theorem fields_boot (old : Fin 81 → Word w) (base : ℕ) (mem : Memory w)
    (room : ptr < 2^w) :
    CubeConstants.Fields frame base ptr (readings (ExtendedFrame.installed mem base (pointers old fresh n b h K s))) := by
  have starts : fresh+2 ≤ ptr := Nat.le_add_right ..
  have atIndex (j : Fin 81) := congrArg Fin.val (ExtendedFrame.installed_at mem base (pointers old fresh n b h K s) j)
  unfold CubeConstants.Fields
  dsimp only [CubeConstants.inArena,readings]
  refine ⟨?_,?_,?_,?_⟩
  all_goals first | apply (atIndex 50).trans | apply (atIndex 51).trans | apply (atIndex 48).trans | apply (atIndex 16).trans
  all_goals simp (config := {decide := true}) [pointers,Nat.mod_eq_of_lt (show fresh<2^w by omega),
    Nat.mod_eq_of_lt (show fresh+1<2^w by omega),Nat.mod_eq_of_lt (show fresh+2<2^w by omega),Nat.mod_eq_of_lt room]

/-- The recipe dimensions supplied in the boot image agree with the actual cube. -/
theorem dimensions_boot (old : Fin 81 → Word w) (base : ℕ) (mem : Memory w)
    (room : ptr+2^argumentWidth n b h K s < 2^w) :
    let loaded := readings (ExtendedFrame.installed mem base (pointers old fresh n b h K s))
    loaded (base+83)=argumentWidth n b h K s ∧ loaded (base+84)=Fintype.card (Vertex (n+1)) := by
  intro loaded
  have length : argumentWidth n b h K s < 2^w := Nat.lt_two_pow_self.trans
    ((Nat.le_add_left _ _).trans_lt room)
  have vertex : Fintype.card (Vertex (n+1)) < 2^w :=
    (Nat.le_pow_clog (by decide) _).trans_lt ((Nat.pow_le_pow_right (by decide : 0<2)
      (show Nat.clog 2 (Fintype.card (Vertex (n+1))) ≤ argumentWidth n b h K s by unfold argumentWidth; omega)).trans_lt
      ((Nat.le_add_left _ _).trans_lt room))
  have word (j : Fin 81) := congrArg Fin.val (ExtendedFrame.installed_at mem base (pointers old fresh n b h K s) j)
  exact ⟨(word 52).trans (by simp [pointers,Nat.mod_eq_of_lt length]),
    (word 53).trans (by simpa only [pointers,Function.update_self,Fin.val_ofNat] using Nat.mod_eq_of_lt vertex)⟩

/-- A fixed width works for every assignment of field values to this cube
identity. The bound depends only on the recipe shape and the field size. -/
noncomputable def minimumWidth (F : Type*) [Fintype F] (n b h K s : ℕ) : ℕ :=
  max (CubeConstants.recipes n b h K s).sum.size (2*Fintype.card F+1)

/-- All the installer operands fit from the common width threshold and the
one-past address of the fixed deck. This includes unused Boolean table rows. -/
theorem fits (base : ℕ) (frameRoom : base+112 ≤ fresh) (address : stop < 2^w)
    (wide : minimumWidth F n b h K s ≤ w) : CubeConstants.Fits frame w base ptr (entry table) := by
  have values := max_le_iff.mp wide
  refine ⟨frameRoom,by simp [CubeConstants.inArena],by simp [CubeConstants.inArena],le_rfl,address,?_,?_⟩
  · intro x hx
    exact (List.le_sum_of_mem hx).trans_lt ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) values.1))
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    unfold idTable
    split
    · exact (CubeWord.encode_lt _).trans_le (Nat.pow_le_pow_right (by decide) values.2)
    · exact Nat.two_pow_pos _

/-- Native deterministic boot from the four delivered addresses. It constructs
the entire fixed deck in a constant tick budget and preserves the routed input
below the arena. The scalar table contents are never assumed resident. -/
theorem install_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (frameRoom : (pub 0).val+112 ≤ fresh) (address : stop < 2^w)
    (wide : minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields frame (pub 0).val ptr (readings mem)) :
    ∃ es t mt, Runs pub mac (install table) bank mem es t mt ∧ traceCost es ≤ (install table).slots ∧
      At table f fresh (readings mt) ∧ (∀ a < fresh, mt a = mem a) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus) := by
  have fit := fits table f fresh (pub 0).val frameRoom address wide
  obtain ⟨es,t,mt,run,cost,image⟩ := CubeConstants.install_run pub mac bank mem frame ptr (entry table) fit fields
  change readings mt = CubeConstants.image frame ptr (entry table) (readings mem) at image
  obtain ⟨rec,deck,zero,one⟩ := CubeConstants.image_values frame (entry table) (readings mem) fit rfl rfl
  refine ⟨es,t,mt,run,cost,?_,?_,run.unsigned_events (CubeConstants.install_unsigned _).1⟩
  · rw [image]; exact ⟨rec,deck,zero,one⟩
  · intro a ha
    apply Fin.ext
    change readings mt a = readings mem a
    rw [image,CubeConstants.image_before frame ptr (entry table) _ fit a ha]

/-- Every actual initializer run has only ordinary, positive events and has a
unique trace, bank and memory endpoint. Its contribution to any field path is one. -/
theorem install_effect [Field F] {Q Γ : Type} {m g : ℕ} (pub : Arg → Word w)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
    {bank mem es t mt} (run : Runs pub (TeamSiteEvents.macros lib fuel) (install table) bank mem es t mt)
    (cost : traceCost es ≤ (install table).slots) :
    TeamContraction.Within (install table).slots 0 0 es ∧
      weight pub lib ret fuel (install table) bank es = 1 ∧
      ∀ fs u mu, Runs pub (TeamSiteEvents.macros lib fuel) (install table) bank mem fs u mu → fs=es ∧ u=t ∧ mu=mt := by
  have unsigned := (CubeConstants.install_unsigned (entry table)).1
  have det (c : Code) (yes : c.unsigned = true) : c.deterministic = true := by
    induction c <;> simp_all [Code.unsigned,Code.deterministic]
  have deterministic := det (install table) unsigned
  have clean := run.unsigned_events unsigned
  refine ⟨⟨cost,fun e he => (run.deterministic_extra deterministic e he).le,?_⟩,?_,?_⟩
  · intro e he; rw [(clean e he).1]; rfl
  · exact FiniteDiagonal.pathProduct_ordinary_positive _ _ _ _ _ _ _ (TeamRAM.execute_spec run.execute).1
      (FiniteDiagonal.ordinary_of_deterministic run deterministic) (fun e he => (clean e he).2)
  · intro fs u mu other
    exact other.unique_of_deterministic deterministic run

private theorem relative_lt (u : Selector n K h) (v : Vertex (n+1)) {j : ℕ}
    (atDigit : Reference.packet j ∈ Tally.recipe u v b s) : j < bankWidth n b h K s := by
  simp only [Tally.recipe,List.mem_append,List.mem_reverse,List.mem_ofFn] at atDigit
  rcases atDigit with ((⟨i,hi⟩ | lit) | pad) | ⟨i,hi⟩
  · have eq := Reference.packet.inj hi
    have room : selectorWidth n K h ≤ bankWidth n b h K s := by
      unfold bankWidth supplyBase; omega
    exact eq ▸ i.isLt.trans_le room
  · obtain ⟨digit,_,bad⟩ := List.mem_map.mp lit
    cases bad
  · have bad := List.eq_of_mem_replicate pad
    cases bad
  · exact (Reference.packet.inj hi) ▸ rowOffset_lt u v _

private theorem references_below (id : TableEntry n b h K s → ℕ) (visit : Visit n b h K s)
    (endDeck : CubeConstants.arenaEnd fresh id ≤ f.descriptors)
    (bank : visit.base + bankWidth n b h K s ≤ f.descriptors) :
    ∀ r ∈ Tally.recipe visit.selector visit.vertex b s,
      r.address visit.base fresh (fresh+1) < f.descriptors := by
  have p : fresh+2 ≤ ptr := Nat.le_add_right ..
  have bounds : ptr ≤ CubeConstants.arenaEnd fresh id := (word_end fresh id).symm ▸ Nat.le_add_right _ _
  intro r hr
  cases r with
  | literal digit => cases digit <;> dsimp only [Reference.address] <;> omega
  | packet j =>
    have := relative_lt visit.selector visit.vertex hr
    change visit.base+j < _; omega

/-- Actual finite evaluator inputs with the common contiguous deck and runtime
owned-vertex columns. -/
noncomputable def inputs (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ) : CubePacket.Inputs n b h K s F :=
  ⟨frame,visits,table,ptr,dst,demand⟩

omit [Fintype F] in
/-- Assemble the full native cube lookup precondition from the installed deck,
the actual routed packet visits, and ordinary address bounds. All data-dependent
recipe offsets and selected slice bounds are derived from the triples. -/
theorem wordPrepared (id : TableEntry n b h K s → ℕ) (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ)
    (pub : Arg → Word w) (mem : Memory w) (deck : WordsAt f fresh id (readings mem))
    (loaded : Frame.resident frame (readings pub) (readings mem))
    (triples : ∀ i, (visits i).tripleAt (readings mem) (f.triples+3*i.val))
    (banks : ∀ i, VertexAt mem (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : CubeConstants.arenaEnd fresh id ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors) (banksRoom : ∀ i, (visits i).base+bankWidth n b h K s ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argumentWidth n b h K s ≤ dst)
    (room : dst+f.count < 2^w) : CubePacket.WordPrepared (inputs table f fresh visits dst demand) id pub mem := by
  let width := argumentWidth n b h K s
  change f.refs+f.count*width ≤ dst at separate
  let vertices := Fintype.card (Vertex (n+1))
  let total := Fintype.card (Selector n K h)*vertices
  have lePtr : fresh+2 ≤ ptr := Nat.le_add_right ..
  have leEnd : ptr ≤ CubeConstants.arenaEnd fresh id := (word_end fresh id).symm ▸ Nat.le_add_right _ _
  have dataRoom : ptr+2^width ≤ f.descriptors := (word_end fresh id).symm ▸ tableRoom
  have refsRoom : f.refs+f.count*width < 2^w := by omega
  have arenaRoom : f.descriptors < 2^w := by omega
  have below (i : Fin f.count) := references_below f fresh id (visits i) tableRoom (banksRoom i)
  have slice (i : Fin f.count) : (selectorOrder n K h (visits i).selector).val * vertices +
      (vertexOrder _ (visits i).vertex).val < 2^w := by
    have hi := Nat.mul_le_mul_right vertices (selectorOrder n K h (visits i).selector).isLt
    rw [Nat.succ_mul] at hi
    have hv : (vertexOrder _ (visits i).vertex).val < vertices := (vertexOrder _ _).isLt
    have bound : total ≤ 2^width := by
      dsimp only [total,vertices,width,argumentWidth,selectorWidth]
      rw [pow_add,pow_add]
      exact (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)).trans
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    change Fintype.card (Selector n K h)*vertices ≤ _ at bound
    omega
  have fits : Frame.Fits frame (readings mem) w (pub 0).val := by
    refine ⟨by dsimp [CubeConstants.inArena]; omega,tripleRoom,?_,outputs,refsRoom,?_,?_⟩
    · intro k hk j hj
      let i : Fin f.count := ⟨k,hk⟩
      obtain ⟨_,sel,vertex⟩ := triples i
      have addr := recipe_addr fresh (visits i).selector (visits i).vertex j
        (by rw [recipe_length]; exact hj)
      unfold Frame.recipeAddr
      dsimp only [CubeConstants.inArena]
      rw [sel,vertex]
      exact addr.trans_le (leEnd.trans tableRoom)
    · intro k hk
      change k < f.count*width at hk
      have pos : 0<width := by by_contra! hz; rw [show width=0 by omega,Nat.mul_zero] at hk; omega
      let i : Fin f.count := ⟨k/width,(Nat.div_lt_iff_lt_mul pos).mpr hk⟩
      let j := k%width
      have hj : j < width := Nat.mod_lt _ pos
      have eq : i.val*width+j=k := Nat.div_add_mod' ..
      have out := (visits i).generatedRef frame (readings mem) i.val deck.recipe (triples i) hj
      change Frame.refValue frame (readings mem) (i.val*width+j) = _ at out
      rw [← eq,out]
      exact (below i _ (List.getElem_mem _)).trans arenaRoom
    · intro k hk
      let i : Fin f.count := ⟨k,hk⟩
      obtain ⟨_,sel,vertex⟩ := triples i
      dsimp only [CubeConstants.inArena]
      rw [sel,vertex]
      exact slice i
  exact ⟨loaded,fits,deck.recipe,triples,banks,deck.zero,deck.one,below,tableWord,dstWord,deck.words,dataRoom,separate,room⟩

/-- The installed scalar framing is the finite evaluator specialization of the native word reader. -/
theorem prepared (visits : Fin f.count → Visit n b h K s) (dst demand : ℕ)
    (pub : Arg → Word w) (mem : Memory w) (deck : At table f fresh (readings mem))
    (loaded : Frame.resident frame (readings pub) (readings mem))
    (triples : ∀ i, (visits i).tripleAt (readings mem) (f.triples+3*i.val))
    (banks : ∀ i, VertexAt mem (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : stop ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors) (banksRoom : ∀ i, (visits i).base+bankWidth n b h K s ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argumentWidth n b h K s ≤ dst)
    (room : dst+f.count < 2^w) : CubePacket.Prepared (inputs table f fresh visits dst demand) pub mem :=
  wordPrepared table f fresh (entry table) visits dst demand pub mem deck loaded triples banks tableWord dstWord
    frameRoom tableRoom tripleRoom banksRoom outputs separate room

end FiniteEvaluator.CubeDeck

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeReadSet.lean
section

/-! # Physical memory words needed by the field cube lookup

The dynamic reference addresses and limits are reconstructed from the live
triples and fixed recipes. The frame entries used by this lookup exclude
the count word written by the owned-cell task builder.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubePacket

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {F : Type*} [Fintype F] {n b h K s w : ℕ}
variable (P : Inputs n b h K s F) {pub : Arg → Word w} {mem mt : Memory w}

/-- Indices of the primary words read by the reference and scalar programs. -/
def frameWords : List ℕ := [45,46,47,71,78,79,80,81,82,83,84]

/-- All address intervals needed by the complete cube lookup. -/
inductive ReadAt (P : Inputs n b h K s F) (pub : Arg → Word w) : ℕ → Prop
  | frame (j : ℕ) (needed : j ∈ frameWords) : ReadAt P pub ((pub 0).val+j)
  | zero : ReadAt P pub P.frame.zeroAddr
  | one : ReadAt P pub P.frame.oneAddr
  | recipe (j : ℕ) (bound : j < (CubeConstants.recipes n b h K s).length) : ReadAt P pub (P.frame.recipes+j)
  | value (j : ℕ) (bound : j < 2^argumentWidth n b h K s) : ReadAt P pub (P.table+j)
  | triple (j : ℕ) (bound : j < 3*P.frame.count) : ReadAt P pub (P.frame.triples+j)
  | bank (i : Fin P.frame.count) (j : ℕ) (bound : j < bankWidth n b h K s) : ReadAt P pub ((P.visits i).base+j)

omit [Fintype F] in
/-- Transport the dynamic lookups using the actual immutable frame, triple
words and packet banks, together with the fixed recipe and scalar tables. -/
theorem word_transfer_of_tables {id : TableEntry n b h K s → ℕ} (original : WordPrepared P id pub mem)
    (fields : ∀ j ∈ frameWords, mt ((pub 0).val+j)=mem ((pub 0).val+j))
    (records : ∀ j < 3*P.frame.count, mt (P.frame.triples+j)=mem (P.frame.triples+j))
    (bank : ∀ i, ∀ j < bankWidth n b h K s, mt ((P.visits i).base+j)=mem ((P.visits i).base+j))
    (recipes : P.frame.recipeAt (readings mt) n b h K s)
    (zero : (mt P.frame.zeroAddr).val=0) (one : (mt P.frame.oneAddr).val=1)
    (deck : ∀ k < 2^argumentWidth n b h K s, (mt (P.table+k)).val =
      idTable (selectorOrder n K h) (vertexOrder _) id k) : WordPrepared P id pub mt := by
  have field (j : ℕ) (hj : j ∈ frameWords) := congrArg Fin.val (fields j hj)
  have orig := original.frame
  dsimp only [Frame.resident,readings] at orig
  obtain ⟨ct,tr,rec,refs,desc,lit0,lit1,wd,vs⟩ := orig
  have frame' : P.frame.resident (readings pub) (readings mt) :=
    ⟨(field 46 (by decide)).trans ct,(field 78 (by decide)).trans tr,(field 79 (by decide)).trans rec,
      (field 80 (by decide)).trans refs,(field 45 (by decide)).trans desc,(field 81 (by decide)).trans lit0,
      (field 82 (by decide)).trans lit1,(field 83 (by decide)).trans wd,(field 84 (by decide)).trans vs⟩
  have triple (i : Fin P.frame.count) (j : ℕ) (hj : j<3) :
      readings mt (P.frame.triples+3*i.val+j)=readings mem (P.frame.triples+3*i.val+j) := by
    rw [Nat.add_assoc]
    exact congrArg Fin.val (records _ (by have := i.isLt; omega))
  have triples (i : Fin P.frame.count) : (P.visits i).tripleAt (readings mt) (P.frame.triples+3*i.val) := by
    obtain ⟨a,b,c⟩ := original.triples i
    exact ⟨(triple i 0 (by decide)).trans a,(triple i 1 (by decide)).trans b,(triple i 2 (by decide)).trans c⟩
  have banks (i : Fin P.frame.count) :
      VertexAt mt (P.visits i).base (P.visits i).selector (P.visits i).vertex (P.visits i).ends (P.visits i).supply := by
    have keep (j : ℕ) (hj : j < bankWidth n b h K s) :=
      congrArg Fin.val (bank i j hj)
    have lower : selectorWidth n K h ≤ bankWidth n b h K s := by unfold bankWidth supplyBase; omega
    refine ⟨fun j => (keep j.val (j.isLt.trans_le lower)).trans ((original.banks i).selector j),
      fun e attached j => (keep _ ((demandOffset_range e j).2.trans_le (Nat.le_add_right _ _))).trans ((original.banks i).demand e attached j),
      fun e incident j => (keep _ (supplyOffset_range (P.visits i).selector e j).2).trans ((original.banks i).supply e incident j)⟩
  have fit := original.fits
  have fit' : Frame.Fits P.frame (readings mt) w (pub 0).val := by
    refine ⟨fit.frameBefore,fit.triplesBefore,?_,fit.outputs,fit.room,?_,?_⟩
    · intro i hi j hj
      have a := triple ⟨i,hi⟩ 1 (by decide)
      have b := triple ⟨i,hi⟩ 2 (by decide)
      simpa only [Frame.recipeAddr,a,b] using fit.recipesBefore i hi j hj
    · intro k hk
      have positive : 0<P.frame.width := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp_all
      have i : k/P.frame.width < P.frame.count := (Nat.div_lt_iff_lt_mul positive).mpr hk
      have j := Nat.mod_lt k positive
      have split : k/P.frame.width * P.frame.width + k%P.frame.width=k := by rw [Nat.mul_comm]; exact Nat.div_add_mod ..
      let t : Fin P.frame.count := ⟨k/P.frame.width,i⟩
      have old := (P.visits t).generatedRef P.frame (readings mem) t.val original.recipe (original.triples t) j
      have new := (P.visits t).generatedRef P.frame (readings mt) t.val recipes (triples t) j
      have eq := new.trans old.symm
      change P.frame.refValue (readings mt) (k/P.frame.width*P.frame.width+k%P.frame.width) =
        P.frame.refValue (readings mem) (k/P.frame.width*P.frame.width+k%P.frame.width) at eq
      rw [split] at eq
      exact eq ▸ fit.digit k hk
    · intro i hi
      have a := triple ⟨i,hi⟩ 1 (by decide)
      have b := triple ⟨i,hi⟩ 2 (by decide)
      simpa only [a,b] using fit.slice i hi
  exact ⟨frame',fit',recipes,triples,banks,zero,one,original.below,
    (field 47 (by decide)).trans original.tableWord,(field 71 (by decide)).trans original.dstWord,
    deck,original.tableFit,original.separate,original.room⟩

/-- The same physical relocation with the finite scalar deck's framed one-hot entries. -/
theorem transfer_of_tables (original : Prepared P pub mem)
    (fields : ∀ j ∈ frameWords, mt ((pub 0).val+j)=mem ((pub 0).val+j))
    (records : ∀ j < 3*P.frame.count, mt (P.frame.triples+j)=mem (P.frame.triples+j))
    (bank : ∀ i, ∀ j < bankWidth n b h K s, mt ((P.visits i).base+j)=mem ((P.visits i).base+j))
    (recipes : P.frame.recipeAt (readings mt) n b h K s)
    (zero : (mt P.frame.zeroAddr).val=0) (one : (mt P.frame.oneAddr).val=1)
    (deck : ∀ k < 2^argumentWidth n b h K s, (mt (P.table+k)).val =
      idTable (selectorOrder n K h) (vertexOrder _) (fun e => CubeWord.encode (P.entry e)) k) : Prepared P pub mt :=
  word_transfer_of_tables P original fields records bank recipes zero one deck

omit [Fintype F] in
/-- Complete cube operands transfer across any native stage preserving their actual words. -/
theorem WordPrepared.transfer {id : TableEntry n b h K s → ℕ} (original : WordPrepared P id pub mem)
    (same : ∀ a, ReadAt P pub a → mt a=mem a) : WordPrepared P id pub mt := by
  apply word_transfer_of_tables P original (fun j h => same _ (.frame j h)) (fun j h => same _ (.triple j h))
    (fun i j h => same _ (.bank i j h))
  · obtain ⟨width,vertices,read⟩ := original.recipe
    refine ⟨width,vertices,fun u v j hj => ?_⟩
    let i : Fin (argumentWidth n b h K s) := ⟨j,(recipe_length u v b s) ▸ hj⟩
    have small : (CubeConstants.recipeIndex u v i).val < (CubeConstants.recipes n b h K s).length := by
      simpa only [CubeConstants.recipes,List.length_ofFn] using (CubeConstants.recipeIndex u v i).isLt
    have keep := congrArg Fin.val (same _ (.recipe _ small))
    have atWord := read u v j hj
    rw [vertices,width,Nat.add_assoc P.frame.recipes _ j] at atWord ⊢
    rw [CubeConstants.recipeIndex_val] at keep
    exact keep.trans atWord
  · exact (congrArg Fin.val (same _ .zero)).trans original.zero
  · exact (congrArg Fin.val (same _ .one)).trans original.one
  · exact fun k hk => (congrArg Fin.val (same _ (.value _ hk))).trans (original.deck k hk)


/-- Complete framed finite-field operands survive stages preserving their live words. -/
theorem Prepared.transfer (original : Prepared P pub mem) (same : ∀ a, ReadAt P pub a → mt a=mem a) :
    Prepared P pub mt := WordPrepared.transfer P original same

end FiniteEvaluator.CubePacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyCallReadback.lean
section

/-! # Post-private-call readback of the cube and sparse tally words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem row_memory {s m es t mt} (run : Runs pub mac body s m es t mt) : mt=m := by
  obtain ⟨u,mu,_,_,_,owner,rest⟩ := Runs.seq_iff.mp run
  obtain ⟨v,mv,_,_,_,test,advance⟩ := Runs.seq_iff.mp rest
  have beginning := owner.memory_eq_of_storeFree (by decide)
  have end_ := advance.memory_eq_of_storeFree (by decide)
  obtain ⟨_,_,branch⟩ := eq_split test
  by_cases own : u 3=u 8
  · rw [ite_eq_left own] at branch
    obtain ⟨_,_,_,_,_,args,privateCall⟩ := Runs.seq_iff.mp branch
    exact end_.trans ((private_iff.mp privateCall).2.2.1.trans ((args.memory_eq_of_storeFree (by decide)).trans beginning))
  · rw [ite_eq_right own] at branch
    exact end_.trans ((branch.memory_eq_of_storeFree (by decide)).trans beginning)

/-- The private routine reads its burst interval. No successful cell dispatch path
writes the shared memory, including when a machine-word cursor happens to wrap. -/
theorem memory_after_owned_calls {s m es t mt} (run : Runs pub mac callOwnedCells s m es t mt) : mt=m := by
  obtain ⟨_,mu,_,_,_,prepare,loop⟩ := Runs.seq_iff.mp run
  have start : mu=m := prepare.memory_eq_of_storeFree (by decide)
  exact (loop.while_invariant 6 5 body (fun _ mm => mm=m)
    (fun held _ row => (row_memory row).trans held) rfl start).1

end RoutingISA.CellDispatch

namespace FiniteEvaluator.CubePacket

open VPVNP.BurstRAM RoutingISA

variable {n b h K s w : ℕ} {F : Type*} {P : Inputs n b h K s F}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank t : Bank w} {mem mt : Memory w} {es : List (TeamRAM.Event w)}

/-- The prepared real lookup frame, deck, owned vertex triples and local packet
banks survive all possible private choices and signs of the owned cell calls. -/
theorem Prepared.after_owned_calls [Fintype F] (prepared : Prepared P pub mem)
    (calls : Runs pub mac callOwnedCells bank mem es t mt) : Prepared P pub mt :=
  (CellDispatch.memory_after_owned_calls calls) ▸ prepared

/-- Each read word after the calls retains the value proved by the actual pre-call
prefix, independently of which cell paths returned. -/
theorem readAt_after_owned_calls {orig : Memory w} (reads : ∀ a,ReadAt P pub a → mem a=orig a)
    (calls : Runs pub mac callOwnedCells bank mem es t mt) : ∀ a,ReadAt P pub a → mt a=orig a :=
  (CellDispatch.memory_after_owned_calls calls) ▸ reads

end FiniteEvaluator.CubePacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeTripleNative.lean
section

/-! # The field lookup directory returned by the complete native team traversal

The team receives the installed fixed deck above the mutable vertex arena.
The actual strict and diagonal callbacks thread the complete triple column
through every ordered role. The publication returns both its length and each
owned vertex's physical input bank in the same memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA RoutingISA.Owned
open DiagonalTallyPacketEmit (Visit Frame)
open scoped Classical

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} (A : Data n l.d blocks b h K s)
variable (owner : Fin l.d → ℕ)

local notation "vertices" => CubeVisits.teamList A.axis blocks owner l.teamID
local notation "reading" => visit A.packetBase (bankWidth n b h K s) A.select A.demand A.supply

/-- Concrete chronological visits and their actual field lookup inputs on this team. -/
noncomputable def visits (i : Fin (vertices).length) : Visit n b h K s := reading ((vertices).get i)

/-- Physical readout returned to the cube lookup and the subsequent cell routines. -/
structure Readback (power base stop : ℕ) (original mem : Memory w) : Prop where
  count : readings mem (l.frame+46)=(vertices).length
  pointer : readings mem (l.frame+78)=base
  triples : ∀ i, (visits (l := l) A owner i).tripleAt (readings mem) (base+3*i.val)
  views : ∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1=l.teamID → A.Holds mem x
  sourceWords : ∀ a ∈ source l power n, a ≠ l.frame+46 → mem a=original a
  above : ∀ a, stop ≤ a → mem a=original a

variable {A owner} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {original mem : Memory w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

include P in
/-- The real `ownedGroups` program executes on its physical length advice and
routed packet input. Its actual returned memory contains every triple in the
team's chronological list and every incident bank, and retains the fixed deck
placed above the column. -/
theorem native_run (mac : TeamOpcode.Macros w 8) (r : Bank w) :
    TraceRun pub mac (ownedGroups n b h K s) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      (4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11))
      (fun _ mt => Readback A owner power base stop original mt) := by
  let J (q : ℕ) (mu : Memory w) := Past (l := l) A owner base q mu ∧ ∀ a, stop ≤ a → mu a=original a
  have start : J 0 original := ⟨past_zero A owner base original,fun _ _ => rfl⟩
  have skip (v : Fin l.d × Fin l.d) (miss : owner v.1 ≠ l.teamID) (mu : Memory w) (old : J (key v) mu) :
      J (key v+1) mu := by
    let q := finProdFinEquiv v
    have pair : pairAt l.d q = v := finProdFinEquiv.symm_apply_apply _
    exact ⟨old.1.skip q (pair ▸ miss),old.2⟩
  have step (v : Fin l.d × Fin l.d) (own : owner v.1 = l.teamID) (u : Bank w) (mu : Memory w) (t : Bank w) (mt : Memory w)
      (old : J (key v) mu) (cursor : readings u 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
      (stages : PhysicalStages A power actual pub u mu t mt v) : J (key v+1) mt :=
    ⟨stage P v own cursor old.1 stages,fun a upper => (stage_above P v own cursor stages a upper).trans (old.2 a upper)⟩
  apply (P.physical_run_induction mac r J start skip step).mono le_rfl
  intro t mt done
  obtain ⟨pre,⟨past,above⟩,rfl⟩ := done.publication
  have ptr : readings pre (l.frame+78)=base := by
    have same := done.sourceWords _ (primary (by decide : 78<112)) (by omega)
    rw [publishVertexCount_other _ _ _ _ (by omega)] at same
    exact (congrArg Fin.val same).trans P.directory
  obtain ⟨count,here,triples⟩ := published A owner base pre t past ptr (frame_before P) done.vertex
  refine ⟨count,here,triples,done.views,done.sourceWords,?_⟩
  intro a upper
  have before := frame_before P
  have stopRoom : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  exact (publishVertexCount_other _ _ _ _ (by omega)).trans (above a upper)

/-- Every selected triple's vertex input is available at its physical local bank. -/
theorem Readback.banks (done : Readback (l := l) A owner power base stop original mem) (i : Fin (vertices).length) :
    let v := visits (l := l) A owner i
    VertexAt mem v.base v.selector v.vertex v.ends v.supply := by
  let pv := (vertices).get i
  let x : View n l.d blocks (h*b) := .vertex pv.1 pv.2
  have owns := (CubeVisits.mem_teamList A.axis blocks owner l.teamID pv).mp (List.get_mem vertices i)
  apply done.views x
  exact (View.vertex_row_owner A.axis pv.1 pv.2) ▸ owns

/-- The genuine fixed field deck survives the entire row traversal and publication.
The final frame may use its newly computed directory count. -/
theorem Readback.deck {F : Type*} [Fintype F] (done : Readback (l := l) A owner power base stop original mem)
    (table : TableEntry n b h K s → F) (before after : Frame) (fresh : ℕ) (place : stop ≤ fresh)
    (boot : CubeDeck.At table before fresh (readings original)) : CubeDeck.At table after fresh (readings mem) :=
  CubeDeck.At.preserve table before fresh boot after fun a lo _ => congrArg Fin.val (done.above a (place.trans lo))

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeTripleInverse.lean
section

/-! # Public vertex lookup column on every passing native team history

Every complete native return, with any admitted private choices, recovers
exactly the publicly selected packet, vertex and bank address at each
chronological row. Its attached private data can depend on those choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA
open scoped Classical

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

include P in
private theorem role_return (v : Fin l.d × Fin l.d) (own : owner v.1=l.teamID) (same : ∀ a ∈ source l power n, m a=original a)
    (old : Past (l := l) A owner base (key v) m) (cur : readings r 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key v) (.ofWords r m))
    (run : Runs pub mac (if v.1=v.2 then diagonalRole n b h K s else strictRole n b h K s) r m es t mt) :
    StepReturn A owner power base stop v r m t mt := by
  rcases v with ⟨x,y⟩
  change Runs pub mac (if x=y then _ else _) _ _ _ _ _ at run
  rcases lt_trichotomy x y with less | rfl | greater
  · rw [ite_eq_right less.ne] at run
    exact strict_step_sound P ⟨(x,y),less⟩ false own same old cur prep run
  · rw [ite_eq_left rfl] at run
    obtain ⟨_,vert,idx,lim,_,_,src,keep⟩ := P.diagonal_role_sound x same prep run
    let q := finProdFinEquiv (x,x)
    have pair : pairAt l.d q=(x,x) := finProdFinEquiv.symm_apply_apply _
    have baseLe : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
    exact ⟨old.diagonal q (by rw [pair]) (fun a lo _ => keep a lo),src,fun a top => keep a (baseLe.trans top),
      by simpa only [ite_true,Nat.add_zero] using vert,idx,lim⟩
  · rw [ite_eq_right greater.ne'] at run
    exact strict_step_sound P ⟨(y,x),greater⟩ true own same old cur prep run

/-- Public directory and immutable data at the output of an arbitrary successful
native traversal. Each position names a concrete entry of the assigned team list. -/
structure PublicColumn (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ) (power base stop : ℕ)
    (original mem : Memory w) : Prop where
  count : readings mem (l.frame+46)=(CubeVisits.teamList A.axis blocks owner l.teamID).length
  pointer : readings mem (l.frame+78)=base
  triples : ∀ i, (visits (l := l) A owner i).tripleAt (readings mem) (base+3*i.val)
  sourceWords : ∀ a ∈ source l power n, a ≠ l.frame+46 → mem a=original a
  above : ∀ a, stop ≤ a → mem a=original a

include P in
/-- Invert the complete native program, carrying an additional RAM invariant
through each physically owned role up to the last count publication. -/
theorem native_return_induction (J : Memory w → Prop) (initial : J original)
    (advance : ∀ (v : Fin l.d × Fin l.d) (u : Bank w) (mu : Memory w) (fs : List (TeamRAM.Event w)) (z : Bank w) (mz : Memory w),
      owner v.1=l.teamID → (∀ a ∈ source l power n, mu a=original a) →
      readings u 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key v) →
      TeamRowPrepare.ReadyRow l (readings mu) (key v) (.ofWords u mu) →
      Runs pub mac (if v.1=v.2 then diagonalRole n b h K s else strictRole n b h K s) u mu fs z mz → J mu → J mz)
    (run : Runs pub mac (ownedGroups n b h K s) r original es t mt) :
    ∃ H : OwnedReturnTrace pub mac l n b h K s r original es t mt,
      DiagonalResidueRAM.TraceOK es (H.rows.flatMap (List.flatMap TeamRAM.Event.choices)) es.length ∧
        PublicColumn (l := l) A owner power base stop original mt ∧ J H.pre ∧
        mt=publishVertexCount H.pre l.frame (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)) := by
  let I (q : ℕ) (mu : Memory w) :=
    (∀ a ∈ source l power n, mu a=original a) ∧ Past (l := l) A owner base q mu ∧
      (∀ a, stop ≤ a → mu a=original a) ∧ J mu
  have start : I 0 original := ⟨fun _ _ => rfl,past_zero A owner base original,fun _ _ => rfl,initial⟩
  have digits (q : Fin (l.d*l.d)) : wordOwner owner (q.val/l.d)=owner (pairAt l.d q).1 := by
    have lower : q.val/l.d < l.d := (pairAt l.d q).1.isLt
    simp only [wordOwner,dite_eq_left lower]; rfl
  have skip (q : ℕ) (hq : q<l.d*l.d) (miss : wordOwner owner (q/l.d)≠l.teamID)
      (mu : Memory w) (old : I q mu) : I (q+1) mu := by
    let pos : Fin (l.d*l.d) := ⟨q,hq⟩
    exact ⟨old.1,old.2.1.skip pos ((digits pos) ▸ miss),old.2.2⟩
  have step (q : ℕ) (hq : q<l.d*l.d) (own : wordOwner owner (q/l.d)=l.teamID)
      (u : Bank w) (mu : Memory w) (old : I q mu) (cur : readings u 7=base+3*vertexPrefix l (wordOwner owner) n blocks q)
      (prep : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) (fs : List (TeamRAM.Event w)) (z : Bank w) (mz : Memory w)
      (row : Runs pub mac (if q/l.d=q%l.d then diagonalRole n b h K s else strictRole n b h K s) u mu fs z mz) :
      I (q+1) mz ∧ readings z 7=readings u 7+(if q/l.d=q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
        readings z 22=q ∧ readings z 23=l.d*l.d := by
    let pos : Fin (l.d*l.d) := ⟨q,hq⟩
    let v := pairAt l.d pos
    have vk : key v=q := congrArg Fin.val (finProdFinEquiv.apply_symm_apply pos)
    have same : (q/l.d=q%l.d)=(v.1=v.2) := propext (show v.1.val=v.2.val ↔ _ from Fin.val_inj)
    have rr : Runs pub mac (if v.1=v.2 then diagonalRole n b h K s else strictRole n b h K s) u mu fs z mz := by
      by_cases hit : v.1=v.2
      · simpa only [ite_eq_left hit,ite_eq_left (same.mpr hit)] using row
      · simpa only [ite_eq_right hit,ite_eq_right (fun h => hit (same.mp h))] using row
    have ret := role_return P v ((digits pos) ▸ own) old.1 (vk.symm ▸ old.2.1) (vk.symm ▸ cur) (vk.symm ▸ prep) rr
    exact ⟨⟨fun a inSrc => (ret.sourceWords a inSrc).trans (old.1 a inSrc),vk ▸ ret.next,
      fun a top => (ret.above a top).trans (old.2.2.1 a top),
      advance v u mu fs z mz ((digits pos) ▸ own) old.1 (vk.symm ▸ cur) (vk.symm ▸ prep) rr old.2.2.2⟩,by simpa only [same] using ret.vertex,ret.cursor.trans vk,ret.bound⟩
  obtain ⟨H,_,⟨src,past,above,invariant⟩,cur,pubEq,_⟩ := ownedGroups_return_induction n blocks b h K s l (wordOwner owner) I base
    P.fits P.seed.frame start (fun _ _ hi => P.inventory hi.1) skip step run
  have ptr := (P.inventory src).2.1
  obtain ⟨count,here,triples⟩ := published A owner base H.pre t past ptr (frame_before P) cur
  refine ⟨H,H.traceOK,?_,invariant,pubEq⟩
  rw [pubEq]
  refine ⟨count,here,triples,fun a inSrc ne => (publishVertexCount_other _ _ _ _ ne).trans (src a inSrc),?_⟩
  intro a top
  have before := frame_before P
  have room : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  exact (publishVertexCount_other _ _ _ _ (by omega)).trans (above a top)

include P in
/-- Every native traversal recovers its field-46 and field-78 readback,
selector and vertex column, and exact chronological private word. -/
theorem native_return (run : Runs pub mac (ownedGroups n b h K s) r original es t mt) :
    ∃ H : OwnedReturnTrace pub mac l n b h K s r original es t mt,
      DiagonalResidueRAM.TraceOK es (H.rows.flatMap (List.flatMap TeamRAM.Event.choices)) es.length ∧
        PublicColumn (l := l) A owner power base stop original mt := by
  obtain ⟨H,ok,col,_,_⟩ := native_return_induction P (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) run
  exact ⟨H,ok,col⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeTripleBoot.lean
section

/-! # Installed finite-field cube deck followed by the genuine owned-group scan

The code first installs the entire fixed finite table beyond the true inputs
and output reservations. It then runs the native team traversal on exactly
that memory. Both directions preserve the actual lookup deck and the published
column, without a preloaded table or an assumed inter-stage transfer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally BorderVNP.Cube.Scatter
open VPVNP.BurstRAM RoutingISA RoutingISA.Owned
open DiagonalTallyPacketEmit (Frame)
open scoped Classical

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original mem : Memory w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

/-- First word following every routed input, immutable source and vertex
reservation, even if an owner, powers or view array follows the vertex column. -/
def deckStart (l : TeamRowPrepare.Layout) (power n stop : ℕ) :=
  max stop (max (l.ownerBase+l.d) (max (power+n+1) (l.viewBase+l.stride*(l.d*l.d))))

private theorem stop_before : stop ≤ deckStart l power n stop := le_max_left ..

include P in
private theorem source_before (a : ℕ) (ha : a ∈ source l power n) : a < deckStart l power n stop := by
  have before : A.packetBase ≤ stop := (Nat.le_add_right ..).trans (P.allocation.orderPackets.trans
    ((Nat.le_add_right ..).trans (P.allocation.orderSingles.trans ((Nat.le_add_right ..).trans P.capacity))))
  have hi := stop_before (l:=l) (power:=power) (n:=n) (stop:=stop)
  unfold deckStart
  rcases ha with (decl|owners)|(((frame|header)|powers)|views)
  · exact (decl.2.trans_le P.allocation.declaration).trans_le (before.trans hi)
  · exact owners.2.trans_le ((le_max_left ..).trans (le_max_right ..))
  · exact (frame.2.trans_le P.allocation.frame).trans_le (before.trans hi)
  · exact (header.2.trans_le P.allocation.header).trans_le (before.trans hi)
  · exact powers.2.trans_le ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
  · exact views.2.trans_le ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))

include P in
private theorem setup_transfer (keep : ∀ a ∈ source l power n, mem a=original a) :
    PhysicalSetup A owner power base stop actual claimed rows pub mem := by
  obtain ⟨frame,dir,owners⟩ := P.inventory keep
  have views (a : ℕ) (ha : a ∈ Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) : mem a=original a :=
    keep a (Or.inr (Or.inr ha))
  have own (g : Fin l.d) : readings mem (l.ownerBase+g.val)=owner g := by
    simpa only [wordOwner,dite_eq_left g.isLt] using owners g.val g.isLt
  exact { P with
    seed := P.seed.transfer keep
    fields := frame
    directory := dir
    owners := own
    image := P.image.transfer keep
    selectorWords := fun p h here => (P.selectorWords p h here).congr views
    crossingWords := fun p h here => (P.crossingWords p h here).congr views }

variable {F : Type*} [Fintype F] (table : TableEntry n b h K s → F) (f : Frame)
variable (fresh : ℕ)
local notation "ptr" => CubeConstants.idBase fresh n b h K s

/-- The actual two consecutive source fragments in the finite-field branch. -/
noncomputable def installGroups : Code := .seq (CubeDeck.install table) (ownedGroups n b h K s)

include P in
/-- Every physical lookup operand of the native installer is provided by the
pointer words. Its return transfers the entire routed input setup. -/
theorem install_groups_run (r : Bank w) (mac : TeamOpcode.Macros w 8)
    (place : deckStart l power n stop ≤ fresh)
    (address : CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w)
    (wide : CubeDeck.minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields (CubeConstants.inArena f fresh n b h K s) (pub 0).val ptr (readings original)) :
    TraceRun pub mac (installGroups table) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      ((CubeDeck.install table).slots+(4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11)))
      (fun _ mt => CubeDeck.At table f fresh (readings mt) ∧
        (∃ start, Readback (l := l) A owner power base stop start mt ∧ ∀ a ∈ source l power n, start a=original a)) := by
  have start := (stop_before (l := l) (power := power) (n := n) (stop := stop)).trans place
  have before : (pub 0).val+112 ≤ fresh := by
    have frame : (pub 0).val=l.frame := P.seed.frame
    have fa := P.allocation.frame
    have pack := P.allocation.orderPackets
    have single := P.allocation.orderSingles
    have vc := P.capacity
    omega
  let ready (m : Memory w) := CubeDeck.At table f fresh (readings m) ∧ ∀ a ∈ source l power n, m a=original a
  have boot : TraceRun pub mac (CubeDeck.install table) r original [] (CubeDeck.install table).slots (fun _ m => ready m) := by
    obtain ⟨xs,t,mt,run,cost,atDeck,unchanged,clean⟩ := CubeDeck.install_run table f fresh pub mac r original before address wide fields
    exact ⟨xs,t,mt,run,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (clean e he).1,fun e he => (clean e he).2⟩,
      cost,atDeck,fun a ha => unchanged a ((source_before P a ha).trans_le place)⟩
  change TraceRun pub mac (.seq _ _) _ _ ([]++_) _ _
  apply boot.seq
  intro t mt loaded
  have actual := setup_transfer P loaded.2
  exact (native_run actual mac t).mono le_rfl fun _ after ret =>
    ⟨ret.deck table f f fresh start loaded.1,mt,ret,loaded.2⟩

include P in
/-- The same fixed table and selected vertex list are present on every native
return of the linked two-stage program, with its genuinely recovered group
history and the real intermediate input memory. -/
theorem install_groups_sound {r t : Bank w} {es mt}
    (place : deckStart l power n stop ≤ fresh)
    (address : CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w)
    (wide : CubeDeck.minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields (CubeConstants.inArena f fresh n b h K s) (pub 0).val ptr (readings original))
    (run : Runs pub mac (installGroups table) r original es t mt) :
    CubeDeck.At table f fresh (readings mt) ∧ ∃ xs u start ys,
      es=xs++ys ∧ Runs pub mac (CubeDeck.install table) r original xs u start ∧
        Nonempty (OwnedReturnTrace pub mac l n b h K s u start ys t mt) ∧
        PublicColumn (l := l) A owner power base stop start mt ∧ ∀ a ∈ source l power n, start a=original a := by
  have startRoom := (stop_before (l := l) (power := power) (n := n) (stop := stop)).trans place
  have before : (pub 0).val+112 ≤ fresh := by
    have frame : (pub 0).val=l.frame := P.seed.frame
    have fa := P.allocation.frame
    have pack := P.allocation.orderPackets
    have single := P.allocation.orderSingles
    have vc := P.capacity
    omega
  obtain ⟨xs,u,start,ys,rfl,installed,groups⟩ := RoutingISA.CellDispatch.seq_split run
  obtain ⟨xs',u',m',boot,_,atDeck,keep,_⟩ := CubeDeck.install_run table f fresh pub mac r original before address wide fields
  have det (c : Code) (yes : c.unsigned=true) : c.deterministic=true := by induction c <;> simp_all [Code.unsigned,Code.deterministic]
  obtain ⟨rfl,rfl,rfl⟩ := installed.unique_of_deterministic (det _ (CubeConstants.install_unsigned _).1) boot
  have same (a : ℕ) (ha : a ∈ source l power n) : start a=original a := keep a ((source_before P a ha).trans_le place)
  obtain ⟨H,_,observed⟩ := native_return (setup_transfer P same) groups
  refine ⟨CubeDeck.At.preserve table f fresh atDeck f (fun a lo _ => congrArg Fin.val (observed.above a (startRoom.trans lo))),xs,u,start,ys,rfl,installed,⟨H⟩,observed,same⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeTraversalLow.lean
section

/-! # Original geometry through the complete native field traversal

Every actual private role trace preserves the packed words below its subtotal.
The complete owned-group program writes the physical vertex count at frame
slot 46. The preceding fixed deck installer writes above the entire input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA
open DiagonalTallyPacketEmit (Frame)
open private low_banks from OAI.Computability.BorderVNP.RoutingISAScheduleClockLocalRoles

open private detOfUnsigned from OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

include P in
/-- Every returning traversal retains all original geometry below its local
subtotal, except the genuine final store of the vertex count. -/
theorem native_return_low (run : Runs pub mac (ownedGroups n b h K s) r original es t mt) :
    ∀ a < actual, a ≠ l.frame+46 → mt a=original a := by
  let J (mem : Memory w) := ∀ a < actual, mem a=original a
  obtain ⟨H,_,_,before,finish⟩ := native_return_induction P J (fun _ _ => rfl)
    (fun v _ _ _ _ _ own same cur prep role old a low => (role_low P v own same cur prep role a low).trans (old a low)) run
  intro a low distinct
  rw [finish]
  exact (publishVertexCount_other _ _ _ _ distinct).trans (before a low)

variable {F : Type*} [Fintype F] (table : TableEntry n b h K s → F) (f : Frame) (fresh : ℕ)
local notation "ptr" => CubeConstants.idBase fresh n b h K s

include P in
/-- The original geometric word is unchanged through both the fixed table
initializer and the entire variable-length private traversal on every return. -/
theorem install_groups_low
    (place : deckStart l power n stop ≤ fresh)
    (address : CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w)
    (wide : CubeDeck.minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields (CubeConstants.inArena f fresh n b h K s) (pub 0).val ptr (readings original))
    (run : Runs pub mac (installGroups table) r original es t mt) :
    ∀ a < actual, a ≠ l.frame+46 → mt a=original a := by
  obtain ⟨_,_,u,start,_,_,installed,⟨groups⟩,_,same⟩ := install_groups_sound P table f fresh place address wide fields run
  have across := native_return_low (setup_transfer P same) groups.runs
  obtain ⟨low,pack,single⟩ := low_banks P
  have stopLe : stop ≤ fresh := (le_max_left ..).trans place
  have baseLe : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have room : (pub 0).val+112 ≤ fresh := by
    change readings pub 0+112 ≤ fresh
    rw [P.seed.frame]
    exact P.allocation.frame.trans (pack.trans (single.trans (baseLe.trans stopLe)))
  obtain ⟨_,_,_,boot,_,_,keep,_⟩ := CubeDeck.install_run table f fresh pub mac r original room address wide fields
  obtain ⟨_,_,rfl⟩ := installed.unique_of_deterministic (detOfUnsigned _ (CubeConstants.install_unsigned _).1) boot
  intro a ha ne
  exact (across a ha ne).trans (keep a (ha.trans_le (low.trans (pack.trans (single.trans (baseLe.trans stopLe))))))

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalSignedVisitOrder.lean
section

/-! # Actual owned-cube triple ranks for the signed path tally -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal Diagonal.CellEntries RoutingISA FiniteEvaluator
open BorderVNP.Cube.Tally VPVNP.BurstRAM
open scoped Classical

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
    {Cell : Type} [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
    (tags : N.Tables (Entry (Fin H) (Fin U))) (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
    (a : Path N cell n d blocks b h K s) (t : Fin T)

/-- The genuine vertex ordering of the team's native directed symbol-pair scan. The
grouping coordinate is chosen from this very path's packet selectors. -/
noncomputable def nativeVertexOrder :
    Fin (CubeVisits.teamList (chosen b s a.2.2.2.1) blocks (Fin.val ∘ team) t.val).length ≃
      {v // pathOwner label team a (.inr v)=t} :=
  (CubeVisits.teamEquiv (chosen b s a.2.2.2.1) blocks (Fin.val ∘ team) t.val).trans
    (Equiv.subtypeEquivRight fun _ => Fin.val_inj)

/-- Keep the proven cell and use orders and number the owned vertices by their
physical rank in the true generated three-word column. -/
noncomputable def Orders.withNativeVertices (o : Orders tags words label team a t) :
    Orders tags words label team a t :=
  { o with
    nVertex := (CubeVisits.teamList (chosen b s a.2.2.2.1) blocks (Fin.val ∘ team) t.val).length
    vertices := nativeVertexOrder label team a t }

/-- The packet selectors, incident words and edge assignments passed to the native
lookup are those of the same physical path. The singleton reservation is filled
from its actual singleton word at each legal lane. -/
noncomputable def pathBanks (base singles : ℕ) : Padding.Banks.Data n d blocks b h K s :=
  ⟨chosen b s a.2.2.2.1,base,singles,a.2.2.2.1,a.2.2.1,a.2.2.2.2,
    Scatter.SingleRowData.extendSlots a.2.1⟩

variable {d' : TeamRowPrepare.Layout} {NN : Network D P bits} {host : NN.Site → Cell}

omit [DecidableEq Cell] in
/-- Reading the actual triple at its finite native rank returns the table position
of that packet and vertex in the mathematical signed expansion. -/
theorem nativeVisit_id (base singles : ℕ) (owner : Fin d'.d → Fin T)
    (path : Path NN host n d'.d blocks b h K s) (labels : Cell → Label (n+1) d'.d)
    (thisTeam : Fin T) (same : d'.teamID=thisTeam.val) (id : TableEntry n b h K s → Fin U)
    (i : Fin (CubeVisits.teamList (chosen b s path.2.2.2.1) blocks (Fin.val ∘ owner) thisTeam.val).length) :
    id ((CubeTriple.visits (l:=d') (pathBanks path base singles) (Fin.val ∘ owner)
      (Fin.cast (by rw [same]; rfl) i)).entry D) =
      pathPacketID (fun _ => id) path ((nativeVertexOrder labels owner path thisTeam) i).val := by
  let line := fun v => CubeVisits.teamList (chosen b s path.2.2.2.1) blocks (Fin.val ∘ owner) v
  have get {A : Type} {xs ys : List A} (hxy : xs=ys) (j : Fin xs.length) :
      ys.get (Fin.cast (congrArg List.length hxy) j)=xs.get j := by subst ys; rfl
  have agree := get (congrArg line same.symm) i
  let atEntry := fun pv : Packet n d'.d blocks × Vertex (n+1) =>
    id (packetEntry D b s (path.2.2.2.1 pv.1) pv.2 (path.2.2.1 pv.1) (path.2.2.2.2 pv.1))
  exact congrArg atEntry agree

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorTaskReadback.lean
section

/-! # Finite cube words across the three physical task writers

The report counters follow the immutable cube deck. Report guesses occupy
the cell input banks, and supplemental descriptor patches occupy the earlier
sorted geometry. The typed task table follows the deck and publishes its
count at primary word 90. These addresses give exact readback of the earlier
cube operands after all three writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA
open CellPacket.Supplement

variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
variable (pub : Arg → Word w) (Y : CubePacket.Inputs n b h K s F)

/-- The three possible address regions of a lookup input in the actual allocation. -/
def located (frame packet cell deck stop addr : ℕ) : Prop :=
  (∃ j ∈ CubePacket.frameWords, addr=frame+j) ∨
  (packet ≤ addr ∧ addr < cell) ∨ (deck ≤ addr ∧ addr < stop)

/-- The task writers occupy the sorted geometry, received cell suffixes, and
post-deck work space at their actual source and output addresses. -/
structure Placement (pub : Arg → Word w) (Y : CubePacket.Inputs n b h K s F)
    (reports : Reports.Layout) (rows : List Reports.Row) (tasks : TypedTaskBuilder.Layout)
    (supp : ℕ → Batch.Cell) (count packet cell deck stop : ℕ) : Prop where
  frame : tasks.frame=(pub 0).val
  ordered : (pub 0).val+112 ≤ packet ∧ packet ≤ cell ∧ cell ≤ deck ∧ deck ≤ stop
  operands : ∀ a, CubePacket.ReadAt Y pub a → located (pub 0).val packet cell deck stop a
  reportCounts : stop ≤ reports.tails ∧ stop ≤ reports.counters
  reportBits : ∀ row∈rows, cell ≤ row.start ∧ row.start+row.bits.length ≤ deck
  outputs : stop ≤ tasks.calls ∧ stop ≤ tasks.tasks
  patch : ∀ i < count, (pub 0).val+112 ≤ (supp i).layout.tail ∧ (supp i).layout.tail+12 ≤ packet ∧ stop ≤ (supp i).layout.merged

variable {reports : Reports.Layout} {rows : List Reports.Row} {tasks : TypedTaskBuilder.Layout}
variable {supp : ℕ → Batch.Cell} {count packet cell deck stop : ℕ}
variable (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)

omit [Fintype F] in
include placed in
/-- Every actual input word avoids the three report counters, the guessed tail,
the task writer, and all supplemental patches. -/
theorem outside (a : ℕ) (read : CubePacket.ReadAt Y pub a) :
    (∀ row∈rows, row.Outside reports a) ∧ ¬tasks.outputAt a ∧ (∀ i < count, (supp i).Outside a) := by
  obtain ⟨frameBefore,packetBefore,cellBefore,deckBefore⟩ := placed.ordered
  obtain ⟨tails,counters⟩ := placed.reportCounts
  obtain ⟨calls,taskStart⟩ := placed.outputs
  have address := placed.operands a read
  have facts : a < stop ∧ a≠tasks.frame+90 ∧ (a < cell ∨ deck ≤ a) ∧
      (a < (pub 0).val+112 ∨ packet ≤ a) := by
    rw [placed.frame]
    rcases address with ⟨j,hj,rfl⟩|⟨lo,hi⟩|⟨lo,hi⟩
    · simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      omega
    · omega
    · omega
  refine ⟨?_,?_,?_⟩
  · intro row inRows
    obtain ⟨lo,hi⟩ := placed.reportBits row inRows
    unfold Reports.Row.Outside
    omega
  · rintro (⟨lo,_⟩|⟨i,hi,ha⟩|ha)
    · omega
    · dsimp only [TypedTaskBuilder.Layout.call] at ha
      omega
    · exact facts.2.1 ha
  · intro i hi
    obtain ⟨lo,upper,merged⟩ := placed.patch i hi
    unfold Batch.Cell.Outside Outside
    omega

include placed in
/-- The three actual output memories preserve every dynamic lookup precondition,
including selector-indexed recipes, after the native task preparations. -/
theorem prepared {m first second : Memory w} (original : CubePacket.Prepared Y pub m)
    (bits : readings first=Reports.image reports rows (readings m))
    (built : readings second=tasks.published (readings first)) :
    CubePacket.Prepared Y pub (Batch.written second supp count) := by
  apply CubePacket.Prepared.transfer Y original
  intro a read
  obtain ⟨re,ta,su⟩ := outside pub Y placed a read
  rw [Batch.preserve second supp (i:=0) (Nat.zero_le _) a (fun i _ hi => su i hi)]
  apply Fin.ext
  change readings second a=readings m a
  rw [built,TypedTaskBuilder.Layout.published,Function.update_of_ne (fun eq => ta (Or.inr (Or.inr eq))),
    tasks.image_outside _ _ le_rfl _ ta,bits,Reports.image_outside _ _ _ re]

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI

end
