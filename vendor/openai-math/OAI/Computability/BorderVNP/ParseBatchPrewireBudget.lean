-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.TeamSiteTimedSupply
import OAI.Computability.BorderVNP.TeamSiteSupply
import OAI.Computability.BorderVNP.TeamSiteSupplyBank
import OAI.Computability.BorderVNP.FiniteProcessorFrames
import OAI.Computability.BorderVNP.BranchIncidenceCount
import OAI.Computability.BorderVNP.ParseBooleanPhysical
import OAI.Computability.BorderVNP.TransmissionExteriorWire
import OAI.Computability.BorderVNP.DiagonalResidueRAM

-- OAI/Computability/BorderVNP/TeamSiteRowUnique.lean
section

/-! # Unique local instruction history from one processor's exact choices

A canonical predecessor and the complete physical guess spelling determine
the native signed events and the complete outgoing frame. The proof follows
the finite native machine on the spelled branch supply, including valid
zero-weight paths and an already halted predecessor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape RAMTape.PublicExprMachine TeamTapeHandoff TeamSiteChoices TeamSiteEvents SupplyRun
open BurstRAM (Word)
open TeamRAM (Event)

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- Decode a local physical end mode back to its canonical output frame. -/
private def resultFrame (z : TeamOpcode.State w p r) (fin : Window w) (out : Frame w r) : Verdict → Prop
  | .accepted => out = .accepted fin.elapsed
  | .handoff => out = .live (packed w z.pc.val) z.reg fin.elapsed
  | .reject => False

private theorem live_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (H limit cap : Word w)
    (word : Word w) (regs : Fin r → Word w) (elapsed : Word w) (es : List (Event w)) (f : Frame w r)
    (h : EndpointRow P pub (macros lib fuel) H limit cap (.live word regs elapsed) es f) :
    ∃ pc : Fin p, ∃ z fin verdict, word = packed w pc.val ∧
      Run P pub lib fuel ⟨pc,regs⟩ (blockWindow H limit elapsed cap) (extend (chunkBits es)) es z fin verdict ∧
      resultFrame z fin f verdict := by
  obtain ⟨_,pc,z,fin,word,chunk,stopped⟩ := h
  have hp : Prefix (extend (chunkBits es)) (chunkBits es) := prefix_extend _
  rcases stopped with ⟨ha,frame⟩ | ⟨hh,frame⟩
  · exact ⟨pc,z,fin,.accepted,word,of_chunk chunk hp (Run.accept (congrArg Prod.fst ha)),frame⟩
  · exact ⟨pc,z,fin,.handoff,word,of_chunk chunk hp (Run.handoff (congrArg Prod.fst hh)),frame⟩

/-- An accepted or propagated local row has a unique native event list and output
frame once its input frame and exact finite spelling are fixed. -/
theorem EndpointRow.determined (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (H limit cap : Word w) (fits : p ≤ 2^w)
    (f : Frame w r) {x y : List (Event w)} {out₁ out₂ : Frame w r}
    (hx : EndpointRow P pub (macros lib fuel) H limit cap f x out₁)
    (hy : EndpointRow P pub (macros lib fuel) H limit cap f y out₂)
    (bits : chunkBits x = chunkBits y) : x = y ∧ out₁ = out₂ := by
  cases f with
  | accepted elapsed => exact ⟨hx.1.trans hy.1.symm,hx.2.2.trans hy.2.2.symm⟩
  | live word regs elapsed =>
    obtain ⟨pc,z,c,v,hpc,run,out⟩ := live_run P pub lib fuel H limit cap word regs elapsed _ _ hx
    obtain ⟨pc',z',c',v',hpc',run',out'⟩ := live_run P pub lib fuel H limit cap word regs elapsed _ _ hy
    have same : pc = pc' := by
      apply Fin.ext
      have he := congrArg Fin.val (hpc.symm.trans hpc')
      simpa only [packed_val (lt_of_lt_of_le pc.isLt fits), packed_val (lt_of_lt_of_le pc'.isLt fits)] using he
    subst pc'
    obtain ⟨he,rfl,rfl,rfl⟩ := run.of_same_bits run' bits
    cases v with
    | accepted | handoff => exact ⟨he,out.trans out'.symm⟩
    | reject => exact False.elim out

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTraversalSort.lean
section

/-! # Local sorter checks and the unique decoded history of a team

A real processor's post-pass inspects its own row and possibly one empty padded
row. Its local input therefore gives exactly the verdict computed with the entire
array once the decoded predecessor timestamp is known. On a fixed link assignment
the complete physical branch spelling determines all the semantic rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteTraversal

open VPVNP RAMTape TeamTapeHandoff TeamContraction.Wires TeamSiteConsistency TeamTapeSorting
open TeamSite TeamTapeInputRoute.Verify TeamEventRecords
open BurstRAM (Word)
open RAMSerialization (WordRecord)
open TeamRAM (Event)

variable {w r k e d W p pub a m g : ℕ} {Q Γ : Type}

private theorem valid_same (hw : 2 ≤ W) (hc : 2^d*2^e < 2^W) (f : Fields d e W)
    (v : Word d) (xs ys : Word d → List (WordRecord W)) (eq : xs v = ys v) :
    valid hw hc f (rowInput e xs) v ↔ valid hw hc f (rowInput e ys) v := by
  have blocks : RAMSort.block (2+e) v.val (wire (rowInput e xs)) =
      RAMSort.block (2+e) v.val (wire (rowInput e ys)) := by
    funext i
    simp [RAMSort.block, wire, rowInput, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt i.isLt,
      Nat.mul_comm v.val, Nat.mod_eq_of_lt i.isLt, v.isLt,eq]
  simp only [valid,blocks]

/-- The actual sort predicate evaluated on the real row data and the empty secondary
row, before any data at other sites is known. -/
def sorted (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1))
    (input : Fin r → List Bool) (links : Edge r k w e (w+1) → Bool) (j : Fin r) (f : Frame w k) (es : List (Event w)) : Prop :=
  let slots := TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    TeamEventRecords.historySlots (f.elapsed.val+1) es
  let rows := fun v => if v = primary j then slots else []
  ownerValid hw hc (edgeEquiv links).2 (rowInput e rows) (primary j) (secondary j)

/-- The local memory post-pass and the complete physical sorting array agree exactly
on this owner's data. The time equality follows by counting charges along the shared
predecessor frames. -/
theorem sorted_iff_global (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1))
    (input : Fin r → List Bool) (links : Edge r k w e (w+1) → Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (f : Frame w k) (elapsed : f.elapsed.val+1 = 1+blockOffset blocks j) :
    sorted hw hc input links j f (blocks j) ↔
      ownerValid hw hc (edgeEquiv links).2 (array e input blocks) (primary j) (secondary j) := by
  let slots := TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    TeamEventRecords.historySlots (f.elapsed.val+1) (blocks j)
  let xs (v : Word (Nat.clog 2 r)) := if v = primary j then slots else []
  let ys := padRows (realRows input blocks)
  have main : xs (primary j) = ys (primary j) := by
    simp [xs,slots,ys,padRows,realRows,primary,elapsed]
  have other (u : Word (Nat.clog 2 r)) (hu : secondary j = some u) : xs u = ys u := by
    unfold secondary at hu
    split at hu <;> try contradiction
    cases hu
    have notReal : ¬ j.val+r < r := by omega
    have neq : (⟨j.val+r,by assumption⟩ : Word (Nat.clog 2 r)) ≠ primary j := by
      intro h
      have hh := congrArg Fin.val h
      change j.val+r = j.val at hh
      have := j.isLt
      omega
    simp [xs,ys,padRows,notReal,neq]
  change (valid hw hc _ (rowInput e xs) _ ∧ ∀ u, secondary j = some u → valid hw hc _ (rowInput e xs) u) ↔
    valid hw hc _ (rowInput e ys) _ ∧ ∀ u, secondary j = some u → valid hw hc _ (rowInput e ys) u
  apply and_congr (valid_same hw hc _ _ _ _ main)
  exact forall_congr' fun u => imp_congr_right fun hu => valid_same hw hc _ _ _ _ (other u hu)

/-- Two fully checked histories with the same raw interior assignment and the same
physical choice spelling coincide. The argument uses the unique incoming frame at
each receiver and the actual native decoder for every local block. -/
theorem histories_unique_fuel (cfg : Setup r w p k pub a e) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) (hlib : cfg.lib = TeamSiteEvents.macros lib fuel) (bound : max 1 (fuel-1) ≤ cfg.privateClock)
    (x y : cfg.Histories) (links : x.val.links = y.val.links)
    (bits : ∀ j, chunkBits (x.val.blocks j) = chunkBits (y.val.blocks j)) : x = y := by
  have hx := (cfg.endpointChecks_iff_fuel x.val lib fuel hlib bound).mpr x.property
  have hy := (cfg.endpointChecks_iff_fuel y.val lib fuel hlib bound).mpr y.property
  have incoming := same_inputs hx.2.2.1 (raw := (edgeEquiv x.val.links).1) (links ▸ hy.2.2.1)
  have eq (j : Fin r) : x.val.blocks j = y.val.blocks j ∧ x.val.frames j = y.val.frames j := by
    have left := hx.1 j
    have right := hy.1 j
    rw [← incoming] at right
    apply EndpointRow.determined cfg.program cfg.pub lib fuel cfg.block cfg.limit cfg.cap cfg.pcs _
      (bits := bits j)
    · simpa only [← hlib] using left
    · simpa only [← hlib] using right
  apply Subtype.ext
  obtain ⟨⟨xb,xf,xl⟩,xvalid⟩ := x
  obtain ⟨⟨yb,yf,yl⟩,yvalid⟩ := y
  exact (congrArg₂ (fun u v => RawHistory.mk u v xl) (funext fun j => (eq j).1) (funext fun j => (eq j).2)).trans
    (congrArg (RawHistory.mk yb yf) links)

/-- The same uniqueness at a native evaluator clock equal to the declared choice bound. -/
theorem histories_unique (cfg : Setup r w p k pub a e) (lib : Fin a → Macro Q Γ m g)
    (hlib : cfg.lib = TeamSiteEvents.macros lib cfg.privateClock) (fuel : 0 < cfg.privateClock)
    (x y : cfg.Histories) (links : x.val.links = y.val.links)
    (bits : ∀ j, chunkBits (x.val.blocks j) = chunkBits (y.val.blocks j)) : x = y :=
  histories_unique_fuel cfg lib cfg.privateClock hlib (by omega) x y links bits

end TeamSiteTraversal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamContractionPhysical.lean
section

/-! # From the actual row replay dictionary to the whole signed team

The real register wires are traversed in processor order. Their typed states fix the
timestamps used by each local emitted sorting row. All the validated rows together
recover a unique native execution on the original shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents TeamTapeHandoff TeamSiteTraversal
open scoped Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable (M : Setup teams w p regs pub a e) (G : Wiring R teams t d link inner n (Edge teams regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (team : Fin (R+1))

/-- The single-site dictionary on the true physical assignment. It is tested only for
a canonical predecessor already present on the incident wires, exactly as at startup. -/
def RowDictionary : Prop :=
  ∀ links j incoming, Reads (edgeEquiv links).1 M.first j incoming → ∀ (bits : List Bool) (neg : Bool),
    (bits,neg) ∈ physicalLeaves G Layout.input (Processor.code M.program lib) Processor.negative Processor.start
      36 pin ext links team j ↔
    ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap incoming es out ∧
      Writes (edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j incoming es ∧
      bits = chunkBits es ∧ chunkSign (some false) es = some neg

private theorem elapsed {blocks : Fin teams → List (TeamRAM.Event w)} {outs : Fin teams → Frame w regs}
    (row : ∀ j, EndpointRow M.program M.pub M.lib M.block M.limit M.cap (predecessor M.first outs j) (blocks j) (outs j))
    (j : Fin teams) : (predecessor M.first outs j).elapsed.val+1 = 1+blockOffset blocks j := by
  have rows := (endpointRows_iff_pointwise ..).mpr row
  have eq := rows.predecessor_elapsed j
  change (predecessor M.first outs j).elapsed.val = 0+blockOffset blocks j at eq
  omega

variable {M G lib pin ext team}

/-- Recover a complete checked history from any collection of actual local leaves on
one shared assignment. Replaying the exact finite branch bits makes this history unique. -/
theorem RowDictionary.history (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock)
    (s : SiteWitness G M.program lib pin ext team) : ∃! z : M.Histories, Spells z.val s := by
  let R' (j : Fin teams) (f : Frame w regs) (es : List (TeamRAM.Event w)) (out : Frame w regs) :=
    EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
    sorted M.width M.sorter M.input s.1 j f es ∧ chunkBits es = (s.2 j).val.1 ∧
      chunkSign (some false) es = some (s.2 j).val.2
  have find (j : Fin teams) (f : Frame w regs) (input : Reads (edgeEquiv s.1).1 M.first j f) :
      ∃ es out, R' j f es out ∧ Writes (edgeEquiv s.1).1 j out := by
    obtain ⟨es,out,row,guard,sort,bs,sign⟩ :=
      (localLaw s.1 j f input (s.2 j).val.1 (s.2 j).val.2).mp (s.2 j).property
    exact ⟨es,out,⟨row,sort,bs.symm,sign⟩,guard⟩
  obtain ⟨bs,input,out,frames,rows,last⟩ := collect (edgeEquiv s.1).1 M.first R' find
  obtain rfl : input = predecessor M.first out := (frameChecks_iff.mp frames).2
  let z : RawHistory teams regs w e := ⟨bs,out,s.1⟩
  have checks : M.EndpointChecks z := by
    refine ⟨fun j => (rows j).1,last,frames,?_⟩
    intro j
    exact (sorted_iff_global M.width M.sorter M.input s.1 bs j (predecessor M.first out j)
      (elapsed M (fun j => (rows j).1) j)).mp (rows j).2.1
  let hist : M.Histories := ⟨z,(M.endpointChecks_iff_fuel z lib fuel hlib clock).mp checks⟩
  have spelled : Spells hist.val s := ⟨rfl,fun j => (rows j).2.2.1,fun j => (rows j).2.2.2⟩
  refine ⟨hist,spelled,?_⟩
  intro other hother
  exact histories_unique_fuel M lib fuel hlib clock other hist (hother.links.symm.trans spelled.links)
    (fun j => (hother.bits j).trans (spelled.bits j).symm)

/-- Conversely, each nonzero genuine checked history contributes its prescribed raw
links, sign and script to the actual leaf set on every real processor. -/
theorem RowDictionary.witness (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock)
    (z : M.NonzeroHistories) : ∃ s : SiteWitness G M.program lib pin ext team, Spells z.val.val s := by
  apply (spells_exists_iff z.val.val z.property).mpr
  have checks := (M.endpointChecks_iff_fuel z.val.val lib fuel hlib clock).mpr z.val.property
  obtain ⟨rows,last,frames,owners⟩ := checks
  intro j
  let f := predecessor M.first z.val.val.frames j
  have both := frame_conditions (edgeEquiv z.val.val.links).1 M.first _ _ frames last j
  apply (localLaw _ j f both.1 ..).mpr
  refine ⟨_,_,rows j,both.2,(sorted_iff_global M.width M.sorter M.input _ _ j f (elapsed M rows j)).mpr (owners j),rfl,?_⟩
  have good := (rawWeight_ne_zero_iff z.val.val).mp z.property j
  cases eq : chunkSign (some false) (z.val.val.blocks j) with
  | none => simp [eq] at good
  | some b => rfl

/-- The actual local replay dictionary suffices for the global signed identification.
The native shared-memory execution, scheduler and link uniqueness all follow from
the physical endpoint, frame and sorter checks. -/
theorem RowDictionary.bijection (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock) :
    SpellingBijection M G lib pin ext team :=
  ⟨localLaw.history fuel hlib clock,localLaw.witness fuel hlib clock⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamContractionSignedSum.lean
section

/-! # Integer readout after the checked row dictionary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP TeamSite TeamSiteConsistency TeamSiteEvents UniversalMachine TeamContraction.Wires Filter
open scoped Classical

variable {p regs k a m g : ℕ} {Q Γ : Type} [Fintype Q]

/-- The fixed compiled program has the true native signed value whenever the concrete
row replay dictionary holds. Its one compilation threshold is independent of the
wire layout, geometry, team size and machine inputs. -/
theorem eventually_value_of_rows (P : TeamOpcode.Program p regs k a) (lib : Fin a → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ (R teams t d link inner e w : ℕ) (M : Setup teams w p regs k a e)
      (G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))),
      M.program = P → G.program = programPrefix (Processor.machine P lib) →
      ∀ pin ext team fuel, M.lib = macros lib fuel → max 1 (fuel-1) ≤ M.privateClock →
      RowDictionary M G lib pin ext team → G.value pin ext team = nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_processor_witnesses P lib] with n compiled
  intro R teams t d link inner e w M G program header pin ext team fuel library clock dictionary
  subst P
  have b := dictionary.bijection fuel library clock
  have signed := compiled R teams t d link inner (Edge teams regs w e (w+1)) G header pin ext team
  refine signed.trans (Eq.trans ?_ b.sum_eq_native)
  apply Finset.sum_congr
  · ext s; simp only [Finset.mem_univ]
  · intro s _; rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamContractionAllPaths.lean
section

/-! # The unique physical extension of every native team path

The signed sum only observes nonzero accepting leaves. The processor also has
an unmasked memory-check verdict before it reports its path contribution. Using
that verdict includes valid paths whose private factors multiply to zero. The
bijection below retains all physical link bits, all exact local choices and all
three possible local weights.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSite TeamSiteEvents TeamSiteConsistency TeamSiteTraversal TeamContraction.Wires
open TeamPrivateFragment TeamTapeHandoff

variable {R r t d link inner n p regs k a e w m g : ℕ} {Q Γ : Type}

/-- One concrete team assignment, with the exact choices and path factor at each site. -/
structure LocalScripts (r : ℕ) (E : Type*) where
  /-- Physically shared interior bits. -/
  links : E → Bool
  /-- Ordered native and probe choices at each site. -/
  bits : Fin r → List Bool
  /-- Signed local contribution; `none` is an absorbed zero. -/
  sign : Fin r → Option Bool

variable (M : Setup r w p regs k a e) (G : Wiring R r t d link inner n (Edge r regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (team : Fin (R+1))

/-- The physical run reaches the successful unmasked sorting terminal of the full
processor code, with no surplus binary choices. Its local coefficient can be zero. -/
def checkedSite (ext : Exterior R r link → Bool) (int : Edge r regs w e (w+1) → Bool)
    (j : Fin r) (bits : List Bool) (sign : Option Bool) : Prop :=
  ∃ h < n^36, ∃ q b, StackRuns (replay (Processor.code M.program lib)) h (Processor.start,bits)
    (StackCompiler.labeledInput Layout.input (G.input pin ext int team j)) (q,[]) b ∧ Processor.Row.Checked q sign

/-- A legitimate distributed path tests its physical output frame and all memory
messages, including after a zero private weight. -/
def FullyChecked (ext : Exterior R r link → Bool) (s : LocalScripts r (Edge r regs w e (w+1))) : Prop :=
  ∀ j, checkedSite M G lib pin team ext s.links j (s.bits j) (s.sign j)

/-- Dictionary for the unmasked physical verdict on every supplied canonical predecessor. -/
def CheckedDictionary (ext : Exterior R r link → Bool) : Prop :=
  ∀ int j f, Reads (edgeEquiv int).1 M.first j f → ∀ bits sign,
    checkedSite M G lib pin team ext int j bits sign ↔
      ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
        Writes (edgeEquiv int).1 j out ∧ sorted M.width M.sorter M.input int j f es ∧
        bits = chunkBits es ∧ chunkSign (some false) es = sign

/-- Complete physical spelling determined by the native history. -/
def scripts (z : RawHistory r regs w e) : LocalScripts r (Edge r regs w e (w+1)) :=
  ⟨z.links,fun j => chunkBits (z.blocks j),fun j => chunkSign (some false) (z.blocks j)⟩

private theorem history_elapsed (z : RawHistory r regs w e)
    (rows : ∀ j, EndpointRow M.program M.pub M.lib M.block M.limit M.cap
      (predecessor M.first z.frames j) (z.blocks j) (z.frames j)) (j : Fin r) :
    (predecessor M.first z.frames j).elapsed.val+1 = 1+blockOffset z.blocks j := by
  have hh := ((endpointRows_iff_pointwise ..).mpr rows).predecessor_elapsed j
  change _ = 0+blockOffset z.blocks j at hh
  omega

variable {M G lib pin team}
variable {extBits : Exterior R r link → Bool}

/-- Physical validity of a complete tuple is equivalent to being the exact spelling
of a native-equivalent history. The implication from a physical witness traverses
the real register wires from the public first frame. -/
theorem CheckedDictionary.checked_iff (dict : CheckedDictionary M G lib pin team extBits) (fuel : ℕ)
    (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock)
    (s : LocalScripts r (Edge r regs w e (w+1))) :
    FullyChecked M G lib pin team extBits s ↔ ∃ z : M.Histories, scripts z.val = s := by
  constructor
  · intro checked
    let row (j : Fin r) (f : Frame w regs) (es : List (TeamRAM.Event w)) (out : Frame w regs) :=
      EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
        sorted M.width M.sorter M.input s.links j f es ∧ s.bits j = chunkBits es ∧
        chunkSign (some false) es = s.sign j
    have found (j : Fin r) (f : Frame w regs) (input : Reads (edgeEquiv s.links).1 M.first j f) :
        ∃ es out, row j f es out ∧ Writes (edgeEquiv s.links).1 j out := by
      obtain ⟨es,out,h,frame,sort,bits,sign⟩ := (dict _ _ _ input ..).mp (checked j)
      exact ⟨es,out,⟨h,sort,bits,sign⟩,frame⟩
    obtain ⟨bs,ins,outs,frames,rows,last⟩ := collect _ _ row found
    obtain rfl : ins = predecessor M.first outs := (frameChecks_iff.mp frames).2
    let z : RawHistory r regs w e := ⟨bs,outs,s.links⟩
    have valid : M.EndpointChecks z := by
      refine ⟨fun j => (rows j).1,last,frames,?_⟩
      intro j
      apply (sorted_iff_global M.width M.sorter M.input s.links bs j _
        (history_elapsed M z (fun i => (rows i).1) j)).mp (rows j).2.1
    refine ⟨⟨z,(M.endpointChecks_iff_fuel z lib fuel hlib bound).mp valid⟩,?_⟩
    rcases s with ⟨links,bits,sign⟩
    exact congrArg₂ (LocalScripts.mk links) (funext fun j => (rows j).2.2.1.symm) (funext fun j => (rows j).2.2.2)
  · rintro ⟨z,rfl⟩ j
    have valid := (M.endpointChecks_iff_fuel z.val lib fuel hlib bound).mpr z.property
    obtain ⟨rows,last,frames,owners⟩ := valid
    let f := predecessor M.first z.val.frames j
    have frame := frame_conditions _ _ _ _ frames last j
    apply (dict z.val.links j f frame.1 ..).mpr
    exact ⟨z.val.blocks j,z.val.frames j,rows j,frame.2,
      (sorted_iff_global M.width M.sorter M.input z.val.links z.val.blocks j f (history_elapsed M z.val rows j)).mpr (owners j),
      rfl,rfl⟩

/-- The exact assignment and finite choice spelling form a bijection between checked
physical scripts and the semantic histories with canonical frame and sorting fields. -/
noncomputable def CheckedDictionary.scriptEquiv (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock) :
    M.Histories ≃ {s // FullyChecked M G lib pin team extBits s} := by
  let embed (z : M.Histories) : {s // FullyChecked M G lib pin team extBits s} :=
    ⟨scripts z.val,(dict.checked_iff fuel hlib bound _).mpr ⟨z,rfl⟩⟩
  apply Equiv.ofBijective embed
  constructor
  · intro x y he
    have same : scripts x.val = scripts y.val := congrArg Subtype.val he
    exact histories_unique_fuel M lib fuel hlib bound x y (congrArg LocalScripts.links same)
      (congrFun (congrArg LocalScripts.bits same))
  · intro s
    obtain ⟨z,h⟩ := (dict.checked_iff fuel hlib bound s.val).mp s.property
    exact ⟨z,Subtype.ext h⟩

/-- The native path has precisely one complete physically checked extension, even
when one of its local subroutines returns zero. -/
noncomputable def CheckedDictionary.physicalEquiv (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock) :
    {s // FullyChecked M G lib pin team extBits s} ≃ M.Paths :=
  (dict.scriptEquiv fuel hlib bound).symm.trans M.rawEquivNative

/-- The actual coefficient contributed by the local halts. -/
def LocalScripts.weight {E : Type*} (s : LocalScripts r E) : ℤ :=
  ∏ j, (TeamPrivateCall.sign (s.sign j)).value

/-- Every factor in the product of the physical site weights agrees with the native
execution, including an absorbed zero. -/
theorem CheckedDictionary.physicalEquiv_weight (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock)
    (s : {s // FullyChecked M G lib pin team extBits s}) :
    s.val.weight = pathWeight ((dict.physicalEquiv fuel hlib bound) s).val := by
  obtain ⟨z,rfl⟩ := (dict.scriptEquiv fuel hlib bound).surjective s
  simp only [physicalEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (scripts z.val).weight = _
  exact (rawWeight_prod z.val).symm.trans (M.rawEquivNative_weight z)

/-- Pathwise uniqueness and equality of the native and physical weights, independently
of whether that weight survives the signed sum. -/
theorem CheckedDictionary.existsUnique_extension (dict : CheckedDictionary M G lib pin team extBits)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (bound : max 1 (fuel-1) ≤ M.privateClock)
    (p : M.Paths) :
    ∃! s : {s // FullyChecked M G lib pin team extBits s},
      (dict.physicalEquiv fuel hlib bound) s = p ∧ s.val.weight = pathWeight p.val := by
  let E := dict.physicalEquiv fuel hlib bound
  refine ⟨E.symm p,⟨E.apply_symm_apply p,?_⟩,fun s h => E.injective (h.1.trans (E.apply_symm_apply p).symm)⟩
  have eq := dict.physicalEquiv_weight fuel hlib bound (E.symm p)
  rw [show (dict.physicalEquiv fuel hlib bound) (E.symm p) = p from E.apply_symm_apply p] at eq
  exact eq

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorTeamValue.lean
section

/-! # Reindexing the actual field processor leaves by adaptive native RAM paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape UniversalMachine TeamSite TeamContraction TeamSiteConsistency TeamSiteEvents
open TeamSiteTraversal TeamTapeHandoff Filter
open scoped BigOperators Classical
open OAI.Computability.BorderVNP.TeamContraction (elapsed)

variable {R teams t d link inner n p r k a e w m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]
variable (M : Setup teams w p r k a e) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
variable (G : Wiring R teams t d link inner n (Wires.Edge teams r w e (w+1)))
variable (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (u : Fin (R+1))

/-- Source-side field value of the initialized, charged RAM. The source state
reconstructs each routine identifier before applying its returned field element. -/
noncomputable def nativeSum (fuel : ℕ) : F :=
  letI := Fintype.ofFinite M.Paths
  ∑ z : M.Paths, pathProduct M.program M.pub lib weights fuel M.start z.val

/-- Actual field leaves for passing, nonzero-signed rows at this physical layout. -/
def RowValues (fuel : ℕ) : Prop :=
  ∀ int j f, Reads (Wires.edgeEquiv int).1 M.first j f → ∀ es out,
    EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out →
    Writes (Wires.edgeEquiv int).1 j out → sorted M.width M.sorter M.input int j f es →
    (chunkSign (some false) es).isSome = true →
    (chunkBits es,rowProduct M.program M.pub lib weights fuel f es) ∈
      FieldReplay.leaves (code M.program lib weights) (FieldStack.productOutput (factor lib weights) terminal)
        (n^36) (Processor.start,Fintype.equivFin F 1)
        (StackCompiler.labeledInput Layout.input (G.input pin ext int u j))

omit [Fintype Q] in
/-- The row values and the original physical/signed path dictionary identify each
entire team's field product with the actual finite-field RAM path sum. -/
theorem witnesses_sum (fuel : ℕ) (hlib : M.lib = macros lib fuel) (hclock : max 1 (fuel-1) ≤ M.privateClock)
    (dictionary : RowDictionary M G lib pin ext u) (values : RowValues M lib weights G pin ext u fuel) :
    (∑ s : SiteWitness G M.program lib pin ext u, ∏ j, leafValue M.program lib weights G pin ext s.1 u j (s.2 j)) =
      nativeSum M lib weights fuel := by
  let b := dictionary.bijection fuel hlib hclock
  let := Fintype.ofFinite M.Paths
  have sumNZ : nativeSum M lib weights fuel =
      ∑ z : NonzeroPath M.machine M.limit.val M.cap.val M.privateClock, pathProduct M.program M.pub lib weights fuel M.start z.val.val := by
    unfold nativeSum
    rw [← Fintype.sum_subtype_add_sum_subtype (fun z : M.Paths => pathWeight z.val ≠ 0)
      (fun z => pathProduct M.program M.pub lib weights fuel M.start z.val)]
    apply add_eq_left.mpr
    apply Finset.sum_eq_zero
    intro z _
    have zero : pathWeight z.val.val = 0 := not_ne_iff.mp z.property
    have loc := (TeamRAM.execute_spec z.val.property.1).1
    change TeamRAM.Local (M.program.fetch M.pub M.lib) M.start z.val.val at loc
    rw [hlib] at loc
    rw [pathProduct_eq _ _ _ _ _ _ _ loc,zero,Int.cast_zero,zero_mul]
  rw [sumNZ]
  apply Finset.sum_equiv b.nativeEquiv (by simp)
  intro s _
  let z := b.rawEquiv s
  have spelled := b.spells_equiv s
  let raw := z.val.val
  obtain ⟨rows,last,frames,owners⟩ := (M.endpointChecks_iff_fuel raw lib fuel hlib hclock).mpr z.val.property
  let ins := predecessor M.first raw.frames
  have site (j : Fin teams) : leafValue M.program lib weights G pin ext s.1 u j (s.2 j) =
      rowProduct M.program M.pub lib weights fuel (ins j) (raw.blocks j) := by
    have f := frame_conditions (Wires.edgeEquiv raw.links).1 M.first ins raw.frames frames last j
    have checked := (sorted_iff_global M.width M.sorter M.input raw.links raw.blocks j (ins j)
      (elapsed M rows j)).mpr (owners j)
    have good := (rawWeight_ne_zero_iff raw).mp z.property j
    have native := values raw.links j (ins j) f.1 (raw.blocks j) (raw.frames j) (rows j) f.2 checked good
    have linkEq : s.1 = raw.links := spelled.links
    have tapeEq : chunkBits (raw.blocks j) = (s.2 j).val.1 := spelled.bits j
    rw [← linkEq,tapeEq] at native
    let E := FieldStack.leafEquiv (Processor.code M.program lib) (factor lib weights) terminal Processor.negative (n^36)
      Processor.start (StackCompiler.labeledInput Layout.input (G.input pin ext s.1 u j)) 1
    exact FieldReplay.output_unique _ _ _ _ _ (s.2 j).val.1 (E (s.2 j)).property native
  have all := (endpointRows_iff_pointwise ..).mpr rows
  rw [hlib] at all
  exact (Finset.prod_congr rfl fun j _ => site j).trans (product_rows M.program M.pub lib weights fuel M.pcs
    M.block M.limit M.cap M.start raw.blocks raw.frames all)

variable {Edge : Type}

/-- The physical team sum is over the same finite set of signed-site witnesses,
with the field output supplied by each unique instrumented replay. -/
theorem eventually_witnesses (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a) :
    ∀ᶠ n : ℕ in atTop, ∀ (R teams t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R teams t d link inner n Edge), G.program = programPrefix (machine P lib weights) → ∀ pin ext u,
      FieldTeam.fieldValue G F pin ext u = ∑ s : SiteWitness G P lib pin ext u, ∏ j, leafValue P lib weights G pin ext s.1 u j (s.2 j) := by
  filter_upwards [FieldTeam.eventually_replay_value Layout.input 36 (by decide) (by decide)
    (code P lib weights) (FieldStack.productOutput (factor lib weights) terminal) (Processor.start,Fintype.equivFin F 1)] with n hn
  intro R teams t d link inner Edge _ G h pin ext u
  rw [hn _ _ _ _ _ _ _ G h]
  refine Eq.trans ?_ (Fintype.sum_sigma' (fun (int : Edge → Bool) (xs : (j : Fin teams) → ↥(physicalLeaves G
    Layout.input (Processor.code P lib) Processor.negative Processor.start 36 pin ext int u j)) =>
      ∏ j, leafValue P lib weights G pin ext int u j (xs j))).symm
  apply Finset.sum_congr rfl
  intro int _
  let E := Equiv.piCongrRight (fun j : Fin teams => FieldStack.leafEquiv (Processor.code P lib) (factor lib weights)
    terminal Processor.negative (n^36) Processor.start (StackCompiler.labeledInput Layout.input (G.input pin ext int u j)) 1)
  exact (E.sum_comp (fun xs => ∏ j, (xs j).val.2)).symm

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamContractionGeneralLeaves.lean
section

/-! # Signed contraction from a physical row dictionary with arbitrary finite leaf sets

The first public frame initiates traversal. A successful row provides the next frame on
the true shared links. This reconstructs the incoming frames even though arbitrary link
assignments, viewed independently of a successful leaf, need not encode valid frames.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency Wires TeamSite TeamSiteEvents TeamTapeHandoff TeamSiteTraversal
open scoped BigOperators Classical


variable {teams w p regs k a e m g : ℕ} {Q Γ : Type}

/-- Finite physical leaf sets indexed by the actual interior bits and the real processor. -/
abbrev SiteLeaves (teams regs w e : ℕ) :=
  (Edge teams regs w e (w+1) → Bool) → Fin teams → Finset (List Bool × Bool)

/-- Row recognition on a supplied decoded predecessor, with all register, sort and sign checks. -/
def LeafDictionary (M : Setup teams w p regs k a e) (leaves : SiteLeaves teams regs w e) : Prop :=
  ∀ links j incoming, Reads (edgeEquiv links).1 M.first j incoming → ∀ bits neg,
    (bits,neg) ∈ leaves links j ↔
      ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap incoming es out ∧
        Writes (edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j incoming es ∧
        bits = chunkBits es ∧ chunkSign (some false) es = some neg

private abbrev LeafTuple (leaves : SiteLeaves teams regs w e) :=
  Σ links, (j : Fin teams) → ↥(leaves links j)

variable (M : Setup teams w p regs k a e) (leaves : SiteLeaves teams regs w e)
variable (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (hlib : M.lib = macros lib fuel)
variable (bound : max 1 (fuel-1) ≤ M.privateClock) (law : LeafDictionary M leaves)

private theorem sign_get (z : M.NonzeroHistories) (j : Fin teams) :
    chunkSign (some false) (z.val.val.blocks j) = some ((chunkSign (some false) (z.val.val.blocks j)).getD false) := by
  have h := (rawWeight_ne_zero_iff z.val.val).mp z.property j
  cases eq : chunkSign (some false) (z.val.val.blocks j) with
  | none => simp [eq] at h
  | some b => rfl

/-- The unique script tuple of a nonzero history, reading its own register wires and signs. -/
private def spell (z : M.NonzeroHistories) : LeafTuple leaves :=
  ⟨z.val.val.links, fun j => ⟨(chunkBits (z.val.val.blocks j),(chunkSign (some false) (z.val.val.blocks j)).getD false),by
    obtain ⟨rows,last,frames,owners⟩ := (M.endpointChecks_iff_fuel z.val.val lib fuel hlib bound).mpr z.val.property
    let f := predecessor M.first z.val.val.frames j
    have both := frame_conditions (edgeEquiv z.val.val.links).1 M.first _ _ frames last j
    exact (law _ j f both.1 ..).mpr ⟨_,_,rows j,both.2,
      (sorted_iff_global M.width M.sorter M.input _ _ j f (elapsed M rows j)).mpr (owners j),rfl,sign_get M z j⟩⟩⟩

private theorem spell_injective : Function.Injective (spell M leaves lib fuel hlib bound law) := by
  intro x y eq
  apply Subtype.ext
  apply histories_unique_fuel M lib fuel hlib bound x.val y.val
  · exact congrArg Sigma.fst eq
  · intro j
    exact congrArg (fun z : LeafTuple leaves => (z.2 j).val.1) eq

private theorem spell_surjective : Function.Surjective (spell M leaves lib fuel hlib bound law) := by
  rintro ⟨links,tuple⟩
  let row (j : Fin teams) (f : Frame w regs) (es : List (TeamRAM.Event w)) (out : Frame w regs) :=
    EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
      sorted M.width M.sorter M.input links j f es ∧ chunkBits es = (tuple j).val.1 ∧
      chunkSign (some false) es = some (tuple j).val.2
  have find (j : Fin teams) (f : Frame w regs) (read : Reads (edgeEquiv links).1 M.first j f) :
      ∃ es out, row j f es out ∧ Writes (edgeEquiv links).1 j out := by
    obtain ⟨es,out,check,write,sort,bits,sign⟩ := (law links j f read ..).mp (tuple j).property
    exact ⟨es,out,⟨check,sort,bits.symm,sign⟩,write⟩
  obtain ⟨blocks,input,outs,frames,rows,last⟩ := collect (edgeEquiv links).1 M.first row find
  obtain rfl : input = predecessor M.first outs := (frameChecks_iff.mp frames).2
  let z : RawHistory teams regs w e := ⟨blocks,outs,links⟩
  have checks : M.EndpointChecks z := by
    refine ⟨fun j => (rows j).1,last,frames,fun j => ?_⟩
    exact (sorted_iff_global M.width M.sorter M.input links blocks j (predecessor M.first outs j)
      (elapsed M (fun j => (rows j).1) j)).mp (rows j).2.1
  have nz : z.weight ≠ 0 := (rawWeight_ne_zero_iff z).mpr (fun j => (rows j).2.2.2 ▸ rfl)
  let hist : M.NonzeroHistories := ⟨⟨z,(M.endpointChecks_iff_fuel z lib fuel hlib bound).mp checks⟩,nz⟩
  refine ⟨hist,congrArg (Sigma.mk links) (funext fun j => Subtype.ext (Prod.ext (rows j).2.2.1 ?_))⟩
  change (chunkSign (some false) (blocks j)).getD false = _
  rw [(rows j).2.2.2]
  rfl

include hlib bound law in
/-- The entire finite signed leaf contraction equals the native value on the true shared
memory. Only the row dictionary for a decoded predecessor is required of the physical leaves. -/
theorem nativeValue_of_leaf_dictionary :
    (∑ links, ∏ j, ∑ z : ↥(leaves links j), TeamTape.haltWeight true z.val.2) =
      nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  let weight (s : LeafTuple leaves) : ℤ := ∏ j, TeamTape.haltWeight true (s.2 j).val.2
  let bij : M.NonzeroHistories ≃ LeafTuple leaves := Equiv.ofBijective _
    ⟨spell_injective M leaves lib fuel hlib bound law,spell_surjective M leaves lib fuel hlib bound law⟩
  have wgt (z : M.NonzeroHistories) : weight (bij z) = z.val.val.weight := by
    rw [rawWeight_prod]
    apply Finset.prod_congr rfl
    intro j _
    change TeamTape.haltWeight true ((chunkSign (some false) (z.val.val.blocks j)).getD false) = _
    have h := sign_get M z j
    generalize eq : chunkSign (some false) (z.val.val.blocks j) = b at h ⊢
    rcases b with _ | (_ | _) <;> first | contradiction | rfl
  let := Fintype.ofFinite (NativePath M.machine M.limit.val M.cap.val M.privateClock)
  rw [nativeValue_nonzero]
  calc
    _ = ∑ s : LeafTuple leaves, weight s := by
      refine Eq.trans ?_ (Fintype.sum_sigma' (fun links tuple => weight ⟨links,tuple⟩)).symm
      exact Finset.sum_congr rfl fun links _ => Fintype.prod_sum (fun j (z : ↥(leaves links j)) =>
        TeamTape.haltWeight true z.val.2)
    _ = _ := by
      apply Fintype.sum_equiv (bij.symm.trans M.nonzeroEquiv)
      intro s
      exact ((congrArg weight (bij.apply_symm_apply s)).symm.trans (wgt (bij.symm s))).trans
        (M.rawEquivNative_weight (bij.symm s).val)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSiteRowContext.lean
section

/-! # The signed processor row installed on each physical contraction tape

The prepared row is obtained by executing the fixed parser and frame cutters from
the literal word, exterior pins and shared interior bits. Its primary sorting lane
contains the real time-zero records for its local portion of RAM initialization.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamTapeHandoff TeamSite TeamSite.Processor

variable {pc reg k routines m g R r w a n e : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program pc reg k routines} {lib : Fin routines → Macro Q Γ m g}

/-- Field-by-field identification of a physical processor context with the owner,
the fixed team parameters, and the interior assignment of the actual contraction. -/
structure RowInstalled (S : SiteData R r reg k w a) (u : Fin (R+1)) (j : Fin r)
    (int : Wires.Edge r reg w e (w+1) → Bool) (f : Frame w reg)
    (raw data : List Bool) (address : ℕ)
    (X : Row.Context P lib n (Nat.clog 2 r) e w) : Prop where
  rawEq : X.raw = raw
  lastEq : X.last = last j
  frameEq : X.frame = f
  pubEq : X.pub = S.publicWords u
  blockEq : X.block = S.block
  limitEq : X.limit = S.limit
  capEq : X.cap = S.burst
  primaryEq : X.primary = Wires.primary j
  secondaryEq : X.secondary = Wires.secondary j
  fieldsEq : X.fields = (Wires.edgeEquiv int).2
  initialEq : X.initial = TeamTapeInputEmit.records (w+1) address data
  outgoing : X.base .outgoing = egress int j
  dataWithin : data.length ≤ n
  preludeBound : X.preludeTicks ≤ preludeTime (entryBudget w n e data.length) reg k w (last j)

variable {S : SiteData R r reg k w a} {u : Fin (R+1)} {j : Fin r}
    {int : Wires.Edge r reg w e (w+1) → Bool} {f : Frame w reg}
    {raw data : List Bool} {address : ℕ} {X : Row.Context P lib n (Nat.clog 2 r) e w}

/-- Parser and frame extraction consume at most the prefix budget used by the uniform
row clock. -/
theorem RowInstalled.prefix_le (h : RowInstalled S u j int f raw data address X) :
    X.preludeTicks ≤ Budget.inputCost n w (2^e) data.length + Budget.prefixCost reg k w X.last := by
  rw [h.lastEq]
  have pre := h.preludeBound
  unfold preludeTime entryBudget at pre
  unfold Budget.inputCost Budget.prefixCost
  omega

/-- Bound the complete local physical path using this actual initialization length,
real owner role and runtime record count. -/
theorem RowInstalled.cost_le (h : RowInstalled S u j int f raw data address X)
    (body : ℕ) (es : List (TeamRAM.Event w)) :
    X.cost body es ≤ Budget.total reg k n (Nat.clog 2 r) e w data.length body
      (X.slots es).length (last j) := by
  have pre := h.preludeBound
  unfold preludeTime entryBudget at pre
  unfold Row.Context.cost Budget.total Budget.inputCost Budget.prefixCost
  omega

/-- The first optional padded sorter block cannot coincide with its real owner. -/
private theorem secondary_ne (j : Fin r) (v : Word (Nat.clog 2 r))
    (h : Wires.secondary j = some v) : v ≠ Wires.primary j := by
  unfold Wires.secondary at h
  split at h
  · cases h
    intro eq
    have val := congrArg Fin.val eq
    change j.val+r = j.val at val
    have bound := j.isLt
    omega
  · contradiction

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
/-- Construction of the row context from the genuine fixed input tape, including
all input registers, the signed-loop bank and both actual sorting lanes. A sender
can supply any candidate output bits. The typed incoming frame names its bits. -/
theorem siteRowContextWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg k routines)
    (lib : Fin routines → Macro Q Γ m g) (S : SiteData R r reg k w a)
    (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e)
    (hw : 0 < w) (hB : 2^e ≤ n) (hD : Nat.clog 2 r ≤ n) (hW : w+1 ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n)
    (capacity : 2^Nat.clog 2 r*2^e < 2^(w+1)) (pcs : pc ≤ 2^w)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) (f : Frame w reg) (incoming : f.bits = ingress (S.start P u) int j) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let address := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    2*(address+data.length) ≤ 2^(w+1) → 2*data.length+2*S.block.val ≤ 4*2^e →
    ∃ X : Row.Context P lib n (Nat.clog 2 r) e w, RowInstalled S u j int f raw data address X := by
  intro G F data stride address raw room space
  have initSpace : 2*data.length ≤ 4*2^e := by omega
  obtain ⟨t,bank,clock,parsed,startup,work,route,sent,payload,_⟩ :=
    sitePreludeWith physical P lib S d link n e fit hw hB u j pin ext int ibase hbase starbase room initSpace
  let X : Row.Context P lib n (Nat.clog 2 r) e w := {
    raw := raw
    base := bank
    last := last j
    preludeTicks := t
    prelude := parsed
    pub := S.publicWords u
    block := S.block
    limit := S.limit
    cap := S.burst
    frame := f
    startup := by rw [incoming]; exact startup
    payload := payload
    fields := (Wires.edgeEquiv int).2
    primary := Wires.primary j
    secondary := Wires.secondary j
    distinct := secondary_ne j
    initial := TeamTapeInputEmit.records (w+1) address data
    hw₂ := by omega
    capacity := capacity
    hd := hD
    hw := hW
    hB := hB
    hL := hL
    work := work
    space := by simpa only [TeamTapeInputEmit.length_records] using space
    fits := pcs
    route := route }
  have len := congrArg List.length (wordEqWith physical P S d link n e fit u j pin ext int ibase hbase starbase)
  change raw.length = (data ++ ownerStream int j ++ _).length at len
  have width : raw.length = n := List.length_ofFn
  simp only [List.length_append,width] at len
  exact ⟨X, rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,sent,by omega,clock⟩

variable [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 3000 in
/-- The signed physical processor instance, using its own universal program prefix. -/
theorem siteRowContext (d link n e : ℕ) (fit : Fits P lib r w a R link n e)
    (hw : 0 < w) (hB : 2^e ≤ n) (hD : Nat.clog 2 r ≤ n) (hW : w+1 ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n)
    (capacity : 2^Nat.clog 2 r*2^e < 2^(w+1)) (pcs : pc ≤ 2^w)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) (f : Frame w reg) (incoming : f.bits = ingress (S.start P u) int j) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride (Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let address := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    2*(address+data.length) ≤ 2^(w+1) → 2*data.length+2*S.block.val ≤ 4*2^e →
    ∃ X : Row.Context P lib n (Nat.clog 2 r) e w, RowInstalled S u j int f raw data address X := siteRowContextWith (Processor.machine P lib) P lib S d link n e fit hw hB hD hW hL
    capacity pcs u j pin ext int ibase hbase starbase f incoming

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSiteRowChecks.lean
section

/-! # Identifying the installed endpoint and memory checks with team traversal

The public first frame or the shared predecessor bits determine the typed input.
The final owner tests for a halt, and every other owner compares every successor
bit. The rows used by the physical sorter begin at the same addresses and clock
offsets as the traversal's chronological rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamTapeHandoff TeamSite TeamSite.Processor
open TeamSiteTraversal (Reads Writes)

variable {pc reg k routines m g R r w a n e : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program pc reg k routines} {lib : Fin routines → Macro Q Γ m g}
variable {S : SiteData R r reg k w a} {u : Fin (R+1)} {j : Fin r}
    {int : Wires.Edge r reg w e (w+1) → Bool} {f : Frame w reg}
    {raw data : List Bool} {address : ℕ} {X : Row.Context P lib n (Nat.clog 2 r) e w}

/-- The traversal predicate reads exactly the sender or public frame chosen by the
real local processor. At the first site this uses injectivity of the frame bits. -/
theorem ingress_eq_iff (start f : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) :
    f.bits = ingress start int j ↔ Reads (Wires.edgeEquiv int).1 start j f := by
  by_cases first : j.val = 0
  · simp only [ingress,Reads,first,ite_true]
    exact Frame.bits_injective.eq_iff
  · simp only [ingress,Reads,first,ite_false]

/-- The actual guard for a proposed endpoint is the traversal's full frame comparison
at an interior owner and its accepting-halt test at the last owner. -/
theorem RowInstalled.guard_iff (h : RowInstalled S u j int f raw data address X) (out : Frame w reg) :
    X.guard out = true ↔ Writes (Wires.edgeEquiv int).1 j out := by
  have bound := j.isLt
  by_cases interior : j.val+1 < r
  · have later : j.val+1 ≠ r := by omega
    simp [Row.Context.guard,h.lastEq,last,later,h.outgoing,egress,Writes,interior]
  · have final : j.val+1 = r := by omega
    simp [Row.Context.guard,h.lastEq,last,final,Writes]

/-- The two real sorting lanes read the chronological probes for exactly this owner,
starting at its global input address and at the tick of the decoded predecessor. -/
theorem RowInstalled.sorted_iff (h : RowInstalled S u j int f raw data address X)
    (rows : Fin r → List Bool) (source : data = rows j)
    (offset : address = TeamTapeInputEmit.rowStart rows j) (es : List (TeamRAM.Event w)) :
    X.sorted es ↔ TeamSiteTraversal.sorted X.hw₂ X.capacity rows int j f es := by
  have eq : X.rows es = fun v => if v = Wires.primary j then
      TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart rows j) (rows j) ++
        TeamEventRecords.historySlots (f.elapsed.val+1) es else [] := by
    funext v
    simp only [Row.Context.rows,Row.Context.slots,h.primaryEq,h.initialEq,h.frameEq,source,offset,chunkSlots]
  simp only [Row.Context.sorted,TeamSiteTraversal.sorted,eq,h.primaryEq,h.secondaryEq,h.fieldsEq]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamContractionInstalled.lean
section

/-! # The signed RAM value in a physically installed team

The fixed site-program literal is interpreted on its actual input wires. At every
sufficiently large length all accepted physical leaves correspond to the genuine
signed bounded executions on the same initialized memory. The inclusive native
private transition cap uses one extra interpreter tick to observe its halt.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape UniversalMachine TeamSite TeamSite.Processor TeamSiteEvents
open TeamSiteConsistency TeamTapeHandoff TeamSiteTraversal Filter
open scoped BigOperators Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]

/-- The concrete raw wire words realize both finite physical row dictionaries.
They retain the true accepting signs and also detect a checked zero contribution. -/
theorem eventually_installed_rows (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : Fits P lib r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiring P lib S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          RowDictionary M G lib pin ext u ∧ CheckedDictionary M G lib pin u ext := by
  filter_upwards [Row.eventually_row_clock P lib] with n rowClock
  intro R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ibase hbase starbase G F own M
  let stride := entryStride (machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link
  have offset (j : Fin r) : j.val*stride = TeamTapeInputEmit.rowStart F.row j := by
    apply Eq.trans _ (processor_rowStart F j).symm
    apply congrArg (j.val * ·)
    let lit := entryLiteral (machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a)
    change 2*lit + R*link = (lit + ((R+1)-1)*link)+lit
    rw [Nat.add_sub_cancel,Nat.two_mul]
    ac_rfl
  have lookup (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (f : Frame w reg)
      (received : Reads (Wires.edgeEquiv int).1 M.first j f) :
      ∃ X : Row.Context P lib n (Nat.clog 2 r) e w, RowInstalled S u j int f (List.ofFn (G.word pin ext int u j))
        (F.row j) (j.val*stride) X := by
    have ingressEq := (ingress_eq_iff (S.start P u) f int j).mpr received
    have room := row_input_size F.row M.header j
    rw [← offset j] at room
    have space : 2*(F.row j).length+2*S.block.val ≤ 4*2^e := by
      have hh := own j
      have hs := geo.rowCapacity
      omega
    exact siteRowContext P lib S d link n e fit (by have := geo.width; omega)
      geo.localSort (by omega) hw hL geo.sorter geo.pcs u j pin ext int ibase hbase starbase f ingressEq room space
  have localRows (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (f : Frame w reg)
      (received : Reads (Wires.edgeEquiv int).1 M.first j f) (bits : List Bool) (sg : Option Bool) :
      let observed := ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
        Writes (Wires.edgeEquiv int).1 j out ∧ sorted M.width M.sorter M.input int j f es ∧
        bits = chunkBits es ∧ chunkSign (some false) es = sg
      (checkedSite M G lib pin u ext int j bits sg ↔ observed) ∧
      (∀ neg, sg = some neg →
        ((bits,neg) ∈ physicalLeaves G Layout.input (Processor.code P lib) Processor.negative Processor.start
          36 pin ext int u j ↔ observed)) := by
    intro observed
    obtain ⟨X,installed⟩ := lookup int j f received
    have raw : X.raw = G.input pin ext int u j := installed.rawEq.trans (G.read_bits pin ext (fun _ => int) u j)
    have bound (j : Fin routines) (vs : List (Word w)) (len : vs.length ≤ X.cap.val) :
        (lib j).bounded (n^25+1) vs := bounded j vs (installed.capEq ▸ len)
    have time := rowClock X (n^25+1) (F.row j).length (installed.blockEq ▸ hH) hd installed.dataWithin le_rfl installed.prefix_le
    have rhs : X.certified (n^25+1) bits sg ↔ observed := by
      unfold Row.Context.certified
      simp only [installed.pubEq,installed.blockEq,installed.limitEq,installed.capEq,installed.frameEq,
        installed.guard_iff,installed.sorted_iff F.row rfl (offset j)]
      rfl
    constructor
    · have law := X.checked_row_iff (n^25+1) (n^36) bound time bits sg
      unfold Row.Context.checkedRun at law
      rw [raw] at law
      exact law.trans rhs
    · rintro neg rfl
      have law := X.row_iff (n^25+1) (n^36) bound time bits neg
      rw [raw] at law
      exact law.trans rhs
  exact ⟨fun int j f received bits neg => (localRows int j f received bits (some neg)).2 neg rfl,
    fun int j f received bits sg => (localRows int j f received bits sg).1⟩

/-- The signed contraction on a physically installed team equals the sum of its genuine
native RAM executions on the initialized header, with the original inclusive private
transition cutoff. The common threshold precedes all choices of dimensions and fields. -/
theorem eventually_installed_value (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : Fits P lib r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiring P lib S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          G.value pin ext u = nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_installed_rows P lib,eventually_value_of_rows P lib,eventually_ge_atTop 1]
    with n actual signed positive
  intro R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ibase hbase starbase G F own M
  have law := (actual R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ibase hbase starbase own).1
  apply signed R r _ d link _ e w M G rfl rfl pin ext u (n^25+1) rfl _ law
  change max 1 (n^25+1-1) ≤ n^25
  rw [Nat.add_sub_cancel]
  exact max_le (Nat.pow_pos positive) le_rfl

/-- Every exterior transmission is summed once, with independent native paths on each
team and true initialization of the corresponding local header. The equality concerns
the actual contraction on the installed universal processor input slots. -/
theorem eventually_installed_contraction (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : Fits P lib r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (pin : Fin d → Bool) (ibase hbase starbase : Fin (R+1) → ℕ),
        let G := wiring P lib S d link n e fit
        let F := fun (ext : Exterior R r link → Bool) (u : Fin (R+1)) =>
          G.processorFields u pin ext (ibase u) (hbase u) (starbase u)
        ∀ own : ∀ ext u j, ((F ext u).row j).length ≤ 3*S.block.val,
          Diagonal.signedContraction G.slot pin = ∑ ext, ∏ u,
            let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩
              (n^25) (F ext u).row (own ext u)
            nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_installed_value P lib] with n value
  intro R r w a d link e S fit hr geo hw hd hL hH bounded pin ibase hbase starbase G F own
  rw [G.contraction_eq]
  apply Finset.sum_congr rfl
  intro ext _
  apply Finset.prod_congr rfl
  intro u _
  exact value R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext (ibase u) (hbase u) (starbase u) (own ext u)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorInstallation.lean
section

/-! # Field-valued team simulation on its genuine physical site geometry

The universal program in every site word is the actual field-instrumented
processor. Its raw prefix length also determines every literal, pin and memory
offset used by the concrete parser and handoff/sort network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM RAMTape TeamSite TeamSiteEvents TeamContraction TeamSiteConsistency
open TeamContraction.ProcessorSlots TeamSiteTraversal TeamTapeHandoff Filter
open scoped BigOperators Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]

set_option maxHeartbeats 1000000 in
/-- For every bounded native routine and valid physical dimensions, the actual
field team sum equals its adaptive finite-field RAM execution on the initialized
header. The native private bound is n²⁵ transitions plus one halt check. -/
theorem eventually_installed (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
    (weights : Returns Q Γ F m routines) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith (machine P lib weights) reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith (machine P lib weights) P S d link n e fit
        let fields := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (fields.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) fields.row own
          FieldTeam.fieldValue G F pin ext u = nativeSum M lib weights (n^25+1) ∧
          SpellingBijection M G lib pin ext u ∧ CheckedDictionary M G lib pin u ext ∧ RowValues M lib weights G pin ext u (n^25+1) := by
  filter_upwards [Processor.Row.eventually_row_clock P lib, eventually_witnesses P lib weights, eventually_ge_atTop 1] with n rowClock readout hn
  intro R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ibase hbase starbase G fields own M
  let physical := machine P lib weights
  let fuel := n^25+1
  let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
  have offset (j : Fin r) : j.val*stride = TeamTapeInputEmit.rowStart fields.row j := by
    apply Eq.trans _ (processor_rowStart fields j).symm
    apply congrArg (j.val * ·)
    let lit := entryLiteral physical (w+1) n (prefixCapacity r k reg w n+1+a)
    change 2*lit+R*link = (lit+((R+1)-1)*link)+lit
    rw [Nat.add_sub_cancel,Nat.two_mul]
    ac_rfl
  have lookup (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (f : Frame w reg)
      (received : Reads (Wires.edgeEquiv int).1 M.first j f) :
      ∃ X : Processor.Row.Context P lib n (Nat.clog 2 r) e w,
        RowInstalled S u j int f (List.ofFn (G.word pin ext int u j)) (fields.row j) (j.val*stride) X ∧
        X.raw = G.input pin ext int u j ∧
        X.coversClock fuel (n^36) (fun es => X.cost (Processor.Row.nativeCost w m g fuel es) es) := by
    have incoming := (ingress_eq_iff (S.start P u) f int j).mpr received
    have room := row_input_size fields.row M.header j
    rw [← offset j] at room
    have space : 2*(fields.row j).length+2*S.block.val ≤ 4*2^e := by
      have h := own j
      have r := geo.rowCapacity
      omega
    obtain ⟨X,hX⟩ := siteRowContextWith physical P lib S d link n e fit (by have := geo.width; omega)
      geo.localSort (by omega) hw hL geo.sorter geo.pcs u j pin ext int ibase hbase starbase f incoming room space
    exact ⟨X,hX,hX.rawEq.trans (G.read_bits pin ext (fun _ => int) u j),rowClock X fuel (fields.row j).length
      (hX.blockEq ▸ hH) hd hX.dataWithin le_rfl hX.prefix_le⟩
  have dict : RowDictionary M G lib pin ext u := by
    intro int j f recv bits neg
    obtain ⟨X,hX,raw,clock⟩ := lookup int j f recv
    have bound (j : Fin routines) (vs : List (Word w)) (len : vs.length ≤ X.cap.val) : (lib j).bounded fuel vs := bounded j vs (hX.capEq ▸ len)
    have row := X.row_iff fuel (n^36) bound clock bits neg
    rw [raw] at row
    refine row.trans ?_
    unfold Processor.Row.Context.certified
    simp only [hX.pubEq,hX.blockEq,hX.limitEq,hX.capEq,hX.frameEq,hX.guard_iff,hX.sorted_iff fields.row rfl (offset j)]
    rfl
  have checked : CheckedDictionary M G lib pin u ext := by
    intro int j f recv bits sg
    obtain ⟨X,hX,raw,clock⟩ := lookup int j f recv
    have bound (j : Fin routines) (vs : List (Word w)) (len : vs.length ≤ X.cap.val) : (lib j).bounded fuel vs := bounded j vs (hX.capEq ▸ len)
    have row := X.checked_row_iff fuel (n^36) bound clock bits sg
    unfold Processor.Row.Context.checkedRun at row
    rw [raw] at row
    refine row.trans ?_
    unfold Processor.Row.Context.certified
    simp only [hX.pubEq,hX.blockEq,hX.limitEq,hX.capEq,hX.frameEq,hX.guard_iff,hX.sorted_iff fields.row rfl (offset j)]
    rfl
  have values : RowValues M lib weights G pin ext u fuel := by
    intro int j f recv es out cert write sort nonzero
    obtain ⟨X,hX,raw,clock⟩ := lookup int j f recv
    have pm : M.program = P := rfl
    have pubM : M.pub = S.publicWords u := rfl
    have libM : M.lib = macros lib fuel := rfl
    have hb : M.block = S.block := rfl
    have hl : M.limit = S.limit := rfl
    have hcap : M.cap = S.burst := rfl
    rw [pm,pubM,libM,hb,hl,hcap] at cert
    rw [pm,pubM]
    have hc : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out := by
      simpa only [hX.pubEq,hX.blockEq,hX.limitEq,hX.capEq,hX.frameEq] using cert
    have run := row_leaf P lib weights X fuel (n^36) es out hc ((hX.guard_iff out).mpr write)
      ((hX.sorted_iff fields.row rfl (offset j) es).mpr sort) nonzero (clock es out hc)
    simpa only [raw,hX.pubEq,hX.frameEq] using run
  have limit : max 1 (fuel-1) ≤ M.privateClock := by
    change max 1 (n^25+1-1) ≤ n^25
    have := Nat.pow_pos (by omega : 0 < n) (n := 25)
    omega
  refine ⟨?_,dict.bijection fuel rfl limit,checked,values⟩
  have sum := witnesses_sum M lib weights G pin ext u fuel rfl limit dict values
  have hm : M.program = P := rfl
  rw [hm] at sum
  have evaluated := readout R r _ d link _ (Wires.Edge r reg w e (w+1)) G rfl pin ext u
  refine evaluated.trans (Eq.trans ?_ sum)
  apply Finset.sum_congr
  · ext s; simp only [Finset.mem_univ]
  · intro s _; rfl

/-- For every bounded native routine and valid physical dimensions, the actual
field team sum equals its adaptive finite-field RAM execution on the initialized
header. The native private bound is n²⁵ transitions plus one halt check. -/
theorem eventually_installed_value (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
    (weights : Returns Q Γ F m routines) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith (machine P lib weights) reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith (machine P lib weights) P S d link n e fit
        let fields := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (fields.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) fields.row own
          FieldTeam.fieldValue G F pin ext u = nativeSum M lib weights (n^25+1) := by
  filter_upwards [eventually_installed P lib weights] with n h
  intro R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ib hb sb G fields own M
  exact (h R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ib hb sb own).1

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchPrewire.lean
section

/-! # Prewiring a team's query inputs before placing any of its vertices

The visible prefix is the literal, partner-ordered exterior and reserved pin
fields. Each following interior slot either reads its shared private variable
or is clamped to zero. Trailing padding is a constant in the Boolean verifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Prewire

open VPVNP BooleanTranscript TeamContraction
open scoped Classical

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Number of public positions per processor in literal, exterior, pin order. -/
def publicWidth := 2*(G.program.length+t) + R*link

/-- Variable or zero-clamp assigned to every original query input before
fanout is built. The public ordinal is processor-major then field-major. -/
def source (j : Fin r) (i : Fin n) : ((Fin r × Fin (publicWidth G)) ⊕ Edge) ⊕ Bool :=
  if hv : i.val < publicWidth G then .inl (.inl (j,⟨i.val,hv⟩))
  else if hi : i.val-publicWidth G < inner then
    (G.interior j ⟨i.val-publicWidth G,hi⟩).elim (.inr false) (.inl ∘ .inr)
  else .inr false

/-- The visible values of the actual physical team, including the designated pin bits. -/
def publicBits (team : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (u : Fin r × Fin (publicWidth G)) : Bool :=
  ((G.processorFields team pin ext 0 0 0).row u.1)[u.2.val]'(by
    rw [(G.processorFields team pin ext 0 0 0).row_length u.1]
    simpa [publicWidth,Wiring.pinLayout,RoutingISA.Pins.Layout.stride,RoutingISA.Pins.Layout.offset,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm, two_mul] using u.2.isLt)

/-- The rewired Boolean input recovers the signed processor word on every
combination of actual private links, global exterior links and pin. -/
theorem source_read (team : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (privateBits : Edge → Bool) (j : Fin r) (i : Fin n) :
    (source G j i).elim (Sum.elim (publicBits G team pin ext) privateBits) id =
      G.word pin ext privateBits team j i := by
  let row := (G.processorFields team pin ext 0 0 0).row j
  have len : row.length = publicWidth G := by
    change ((G.processorFields team pin ext 0 0 0).row j).length = _
    rw [(G.processorFields team pin ext 0 0 0).row_length j]
    simp [publicWidth,Wiring.pinLayout,RoutingISA.Pins.Layout.stride,RoutingISA.Pins.Layout.offset]
    omega
  have h := G.word_processorFields team j pin ext privateBits 0 0 0
  change List.ofFn (G.word pin ext privateBits team j) = row ++ _ ++ _ at h
  have hi := congrArg (fun l : List Bool => l[i.val]?) h
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn] at hi
  change some (G.word pin ext privateBits team j i) = _ at hi
  by_cases hv : i.val < publicWidth G
  · simp only [source, dite_eq_left hv, Sum.elim_inl, publicBits]
    rw [List.getElem?_append_left (by simp only [List.length_append, len, List.length_ofFn]; omega),
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at hi
    exact (Option.some.inj hi).symm
  · by_cases he : i.val-publicWidth G < inner
    · simp only [source, dite_eq_right hv, dite_eq_left he]
      rw [List.getElem?_append_left (by simp only [List.length_append, len, List.length_ofFn]; omega),
        List.getElem?_append_right (by omega), len, List.getElem?_eq_getElem (by simpa using he),
        List.getElem_ofFn] at hi
      cases heq : G.interior j ⟨i.val-publicWidth G,he⟩ <;> simpa [heq] using (Option.some.inj hi).symm
    · simp only [source, dite_eq_right hv, dite_eq_right he, Sum.elim_inr, id_eq]
      rw [List.getElem?_append_right (by simp only [List.length_append, len, List.length_ofFn]; omega),
        List.length_append, len, List.length_ofFn, List.getElem?_eq_getElem (by
          simp only [List.length_replicate]
          change i.val - (publicWidth G+inner) < n-(publicWidth G+inner)
          have := i.isLt; omega), List.getElem_replicate] at hi
      exact (Option.some.inj hi).symm

variable {X Y W I : Type} {s : ℕ}

/-- Substitute variables or Boolean constants directly at the operands. No
gate is added, including when many processor inputs use the same interior wire. -/
def gates (f : Projection Bool X Y) : {s : ℕ} → BooleanTranscript.Program X s → BooleanTranscript.Program Y s
  | _, .nil => .nil
  | _, .snoc p (.and a b) => .snoc (gates f p) (.and (a.subst f id) (b.subst f id))
  | _, .snoc p (.not a) => .snoc (gates f p) (.not (a.subst f id))

/-- Rewire the designated result by the same input substitution as the gates. -/
def circuit (f : Projection Bool X Y) (c : BooleanTranscript.Circuit X s) : BooleanTranscript.Circuit Y s :=
  ⟨gates f c.program,c.output.subst f id⟩

private theorem read_ref (f : Projection Bool X Y) (a : Y → Bool) (w : Fin s → Bool) (v : Ref Bool X s) :
    (v.subst f id).read id a w = v.read id (fun i => (f i).elim a id) w := by
  cases v with
  | var i => cases h : f i <;> simp [Ref.read,Ref.subst,h]
  | const | gate => rfl

private theorem run_gates (f : Projection Bool X Y) (p : BooleanTranscript.Program X s) (a : Y → Bool) :
    (gates f p).run a = p.run (fun i => (f i).elim a id) := by
  induction p with
  | nil => rfl
  | snoc p g ih => cases g <;> simp [gates, BooleanTranscript.Program.run, BooleanTranscript.Gate.eval, ih, read_ref]

/-- Evaluation of the physical gate table uses the actual substituted bits. -/
theorem circuit_eval (f : Projection Bool X Y) (c : BooleanTranscript.Circuit X s) (a : Y → Bool) :
    (circuit f c).eval a = c.eval (fun i => (f i).elim a id) := by
  simp [circuit,BooleanTranscript.Circuit.eval,run_gates,read_ref]

/-- Move every interior wire to the private side of the verifier while keeping
each original parse and histogram guess independently named. -/
def projection (f : X → (Y ⊕ I) ⊕ Bool) : Projection Bool (X ⊕ W) (Y ⊕ (I ⊕ W))
  | .inr w => .inl (.inr (.inr w))
  | .inl x => (f x).elim (fun yi => .inl (yi.map id Sum.inl)) Sum.inr

end ParseBatch.Prewire

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchPrewireBudget.lean
section

/-! # Bit volume of the interior-wired physical verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Prewire

open VPVNP BooleanTranscript TeamContraction
open scoped Classical

variable {X Y I W J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype W] [Fintype J] {s : ℕ}

/-- Rewiring keeps all gate and weight sites. When private edge names and public
slots fit in the original input count, the physical bit volume can only decrease. -/
theorem rewire_volume (f : X → (Y ⊕ I) ⊕ Bool) (c : BooleanTranscript.Circuit (X ⊕ W) s)
    (w : J → W) (h : Fintype.card Y + Fintype.card I ≤ Fintype.card X) :
    (BooleanLayout.layout (circuit (projection f) c) (fun j => Sum.inr (w j))).network.bitVolume ≤
      (BooleanLayout.layout c w).network.bitVolume := by
  unfold Crossing.Network.bitVolume
  rw [Layout.volume_eq,Layout.volume_eq, Layout.uses_eq, Layout.uses_eq]
  simp only [BooleanLayout.layout, Layout.ofArguments, BooleanLayout.Hidden, Fintype.card_sum]
  omega

/-- The actual frame, boundary and comparator variables of one physical team
fit in its interior slot budget. No edge is introduced for a zero clamp. -/
theorem tape_edges_le (r k w e W : ℕ) (hr : 0 < r) :
    Fintype.card (Wires.Edge r k w e W) ≤ r * Wires.innerWidth r k w e W := by
  let d := Nat.clog 2 r
  have hc := (TeamSorting.padding_lt_twice hr).le
  change 2^d ≤ 2*r at hc
  have h₁ := Nat.mul_le_mul_right (Wires.frameWidth k w) (Nat.sub_le r 1)
  have h₂ := Nat.mul_le_mul_right (5*W) ((Nat.sub_le (2^d) 1).trans hc)
  have h₃ := Nat.mul_le_mul_left (RAMLayout.layerCount d)
    (Nat.mul_le_mul_right (RAMLayout.blockBits (2^e) W) hc)
  simp only [Wires.Edge, Wires.SortEdge, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  change (r-1)*Wires.frameWidth k w +
    ((2^d-1)*(5*W) + Fintype.card (RAMLayout.Layer d)*(2^d*RAMLayout.blockBits (2^e) W)) ≤ _
  rw [Fintype.card_congr (RAMLayout.layerEquiv d), Fintype.card_fin]
  refine (Nat.add_le_add h₁ (Nat.add_le_add h₂ h₃)).trans ?_
  change r*Wires.frameWidth k w + (2*r*(5*W) + RAMLayout.layerCount d*(2*r*RAMLayout.blockBits (2^e) W)) ≤
    r*(2*Wires.frameWidth k w + 2*(10*W + TeamTapeInputRoute.comparisonSize d e W))
  simp only [RAMLayout.layerCount, RAMLayout.blockBits, TeamTapeInputRoute.comparisonSize]
  nlinarith [Nat.zero_le (r * Wires.frameWidth k w),
    Nat.zero_le ((d+1).choose 2 * r * 2^e * W), Nat.zero_le (r * W)]

/-- The original slot count covers the active public leaves and all shared
private variables before any routing, with the actual padded input width. -/
theorem card_public_private_le {R r t d link inner n : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t d link inner n Edge) (he : Fintype.card Edge ≤ r*inner) :
    Fintype.card (Fin r × Fin (publicWidth G)) + Fintype.card Edge ≤ Fintype.card (Fin r × Fin n) := by
  simp only [Fintype.card_prod,Fintype.card_fin]
  exact (Nat.add_le_add_left he _).trans ((Nat.mul_add ..).symm.le.trans
    (Nat.mul_le_mul_left r G.fits))

end ParseBatch.Prewire

end BorderVNP
end Computability
end OAI

end
