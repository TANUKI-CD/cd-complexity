-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeTeamRawDeclaration
import OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalReadback
import OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan
import OAI.Computability.BorderVNP.RoutingISACallInversion
import OAI.Computability.BorderVNP.CubeScatterRawCopy
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.RoutingISALoops
import OAI.Computability.BorderVNP.CubeScatterPaddingBanksOutside

-- OAI/Computability/BorderVNP/CubeTeamVertexDirectoryFrame.lean
section

/-! # Retention of earlier native vertex triples at strict and diagonal visits

The packet and singleton stores lie below the directory's starting address.
The subsequent checker touches only its local subtotal and descriptor regions.
At a strict visit the vertex append begins at the current cursor, so every
previous record remains available without including it in the routed source set.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages Physical Physical.Owned Scatter Padding.Banks Tally VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ}

/-- The concrete packet scatter and the two oriented singleton scatters all leave
addresses past the singleton allocation alone. -/
theorem scattered_after_singletons (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    (m : Memory w) (x : ℕ) (stride : bankWidth n b h K s ≤ D.stride)
    (pack : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank)
    (singles : A.bank+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ x) : scattered D A m x = m x := by
  let st := D.before m (packetTrials n d blocks)
  let lo := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank st.sel st.cross A.value
  let next := lo.before st.mem (singlePairTrials n d)
  let hi := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank st.sel next.1 A.value
  change (hi.before next.2 _).2 x = _
  rw [hi.final_outside _ _ x (.inr singles)]
  change (lo.before st.mem _).2 x = _
  rw [lo.final_outside _ _ x (.inr singles)]
  apply D.before_invariant m (fun u => u x = m x) rfl _ _ le_rfl
  intro p _ z old
  apply (D.visit_outside p z x (.inr ?_)).trans old
  have endBound := Nat.mul_le_mul_right D.stride (LocalRow.index_lt p)
  rw [Nat.succ_mul] at endBound
  have upper := pack.trans ((Nat.le_add_right ..).trans singles)
  change D.base + packetIndex p*D.stride + bankWidth n b h K s ≤ x
  omega

/-- A word of an already emitted triple survives both the actual strict-side
scatter/append and the subsequent native declaration check. -/
theorem StrictReturn.directory_word {D : PacketRowData n d blocks b h K s} {A : SideData n d blocks b h}
    {pub : Arg → Word w} {src : Set ℕ} {actual : ℕ} {r t : Bank w} {m mt : Memory w}
    (ready : SideReady D A pub src r m) (ret : StrictReturn D A src actual r m t mt) (x : ℕ)
    (singles : A.bank+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ x) (old : x < A.out)
    (subtotal : actual+(n+1) ≤ x) (scratch : LocalRow.head (layout D A.power A.header) n b h K s+8+h ≤ x) :
    mt x = m x := by
  obtain ⟨u,mu,side,check⟩ := ret.stages
  have eqCheck := check.outside x ⟨.inr subtotal,.inr scratch⟩
  have eqAppend := (OwnedVertex.rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base D.stride
    (selectorWidth n K h) A.out (readings (scattered D A m)) (packetTrials n d blocks)).2 x old
  have eqScatter := scattered_after_singletons D A m x ready.stride.ge ready.packetsBeforeSingletons singles
  exact Fin.ext (eqCheck.trans (((congrFun side.image x).trans eqAppend).trans (congrArg Fin.val eqScatter)))

/-- On the allocated team frame every past triple is protected. The bound follows
from the native allocation and checker layout even for addresses outside the input source set. -/
theorem PhysicalSetup.strict_directory_word {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
    {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
    {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {original m mt : Memory w}
    {r t : Bank w} {src : Set ℕ} (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (pair : Symbols l.d) (high : Bool) (sel cross out : ℕ)
    (ready : SideReady (A.packet pair high sel cross) (A.side power l.header out) pub src r m)
    (ret : StrictReturn (A.packet pair high sel cross) (A.side power l.header out) src actual r m t mt)
    {x : ℕ} (past : base ≤ x) (below : x < out) : mt x = m x := by
  have highBank := P.allocation.orderSingles.trans past
  have scratch := P.afterScratch.trans ((Nat.le_add_right ..).trans highBank)
  have subtotal : actual+(n+1) ≤ A.packetBase :=
    P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)
  have packet : A.packetBase ≤ LocalRow.head (TeamRowSources.rowLayout A l power) n b h K s :=
    LocalRow.bank_le_head (TeamRowSources.rowLayout A l power) n b h K s
  exact ret.directory_word ready x highBank below
    (subtotal.trans (packet.trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans scratch)))) scratch

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedDiagonalSound.lean
section

/-! # Reading the actual private choices of an arbitrary returned diagonal role

Only the singleton scatter can draw private bits. Its actual chronological event
word determines the scattered bank even if it differs from the supplied witness.
The unsigned checker reads the declaration and preserves the recovered bank,
previous vertex records and the source words of later roles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages Physical Physical.Owned Scatter Padding.Banks
open TeamRowSources VPVNP.BurstRAM DiagonalResidueRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

/-- The complete return has precisely its recovered private singleton word. Its checker
proves the claimed row, retains the true bank and leaves every previous vertex address alone.
The argument uses only the decoded declaration and native readiness conditions. -/
theorem diagonal_role_recover (g : Fin l.d)
    (ready : DiagonalReady A l power g pub r m)
    (protection : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n))
    (input : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows m)
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : l.d^(n+1) ≤ 2^w) (capFit : declarationCap n l.d blocks b h s < 2^w)
    (afterScratch : LocalRow.head (rowLayout A l power) n b h K s+8+h ≤ A.singleBase)
    (afterSingles : A.singleBase+l.d^(n+1)*l.d^(n+1)*(blocks*(h*b)) ≤ base)
    (checkSafe : ∀ x ∈ source l power n, LocalRow.Protected n h actual
      (LocalRow.head (rowLayout A l power) n b h K s) x)
    (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧
      readings t 7 = readings r 7 ∧ readings t 22 = readings r 22 ∧ readings t 23 = readings r 23 ∧
      (∀ j, subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g) j = rows (Sym2.mk g g) j) ∧
      (∀ x, A.BankWord x → mt x = (E.before m (singlePairTrials n l.d)).2 x) ∧
      (∀ x ∈ source l power n, mt x = m x) ∧ ∀ x ≥ base, mt x = m x := by
  intro q D E
  obtain ⟨gs,u,mu,hs,rfl,stage,checker⟩ := CellDispatch.seq_split run
  have unsigned := checker.unsigned_events (LocalRow.diagonalChecked_unsigned n b h K s)
  have quiet : TraceOK hs [] hs.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (unsigned e he).1,fun e he => (unsigned e he).2⟩
  have tape : (gs++hs).flatMap TeamRAM.Event.choices = gs.flatMap TeamRAM.Event.choices := by
    simp only [List.flatMap_append,quiet.2.1,List.append_nil]
  let L := rowLayout A l power
  let rowBits := gs.flatMap TeamRAM.Event.choices
  let recovered := D.withTape (ChoiceTape.extend rowBits)
  have identified : E = recovered := congrArg (fun bits => D.withTape (ChoiceTape.extend bits)) tape
  obtain ⟨trace,_,held,_,_,image⟩ := singleStage_recover pub mac L D (source l power n) r m
    ready.entry ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room.frameFit ready.room.keys ready.room.allocation stage
  change mu = (recovered.before m (singlePairTrials n l.d)).2 at image
  have prep : recovered.PreparedRow (source l power n) m := D.prepared_withTape _ m ready.prepared
  have keep x (hx : x ∈ source l power n) : mu x = m x :=
    (congrFun image x).trans (recovered.before_source m prep _ x hx)
  have im := input.transfer keep
  have en := ready.entry.keep held
  have checked := (LocalRow.diagonalChecked_run pub mac u mu L A.axis g b h K s actual claimed A.select rows
    (protection.loaded ready.loaded keep) im.actualAt im.claimedAt im.table space rfl labelsFit capFit
    en.zero en.one en.axis en.left en.right).sound checker
  obtain ⟨truth,ret⟩ := checked
  rw [identified]
  refine ⟨?_,ret.vertex.trans (congrArg Fin.val (held 7 (by decide))),
    ret.cursor.trans (congrArg Fin.val (held 22 (by decide))),
    ret.bound.trans (congrArg Fin.val (held 23 (by decide))),truth,?_,?_,?_⟩
  · have joined := trace.append quiet
    rw [List.append_nil] at joined
    refine ⟨rfl,joined.2.1.trans ?_,joined.2.2⟩
    congr! 1
  · intro x word
    exact (Fin.ext (ret.outside x (checker_bank_protected A power l.header actual claimed (readings pub 0)
      space afterScratch x word))).trans (congrFun image x)
  · intro x hx
    exact (Fin.ext (ret.outside x (checkSafe x hx))).trans (keep x hx)
  · intro x hx
    have above := afterSingles.trans hx
    have single : A.singleBase ≤ x := (Nat.le_add_right ..).trans above
    have low : actual+(n+1) ≤ L.bank :=
      space.beforeClaim.trans ((Nat.le_add_right ..).trans space.beforeBank)
    have head := LocalRow.bank_le_head L n b h K s
    have hi : LocalRow.head L n b h K s+8+h ≤ x := afterScratch.trans single
    have check := ret.outside x ⟨.inr (by omega),.inr hi⟩
    exact (Fin.ext check).trans ((congrFun image x).trans (recovered.final_outside m _ x (.inr above)))

/-- The physical setup and actual outer prepare supply all the operands for inverting
an arbitrary normal return, including the true grouping coordinate and public owner cursor. -/
theorem PhysicalSetup.diagonal_role_sound (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (g : Fin l.d) (same : ∀ x ∈ source l power n, m x = original x)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m))
    (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧
      readings t 7 = readings r 7 ∧ readings t 22 = q ∧ readings t 23 = l.d*l.d ∧
      (∀ j, subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g) j = rows (Sym2.mk g g) j) ∧
      (∀ x, A.BankWord x → mt x = (E.before m (singlePairTrials n l.d)).2 x) ∧
      (∀ x ∈ source l power n, mt x = m x) ∧ ∀ x ≥ base, mt x = m x := by
  have before : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have ready := diagonal_ready P.seed P.allocation g r before same prep
  have protect : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n) := by
    change OwnedStages.Protected _ _ (readings pub 0) _
    rw [P.seed.frame]
    exact frame_protected
  obtain ⟨trace,vert,cur,bound,rest⟩ := diagonal_role_recover g ready protect (P.image.transfer same) P.checker
    P.labelsFit P.capFit P.afterScratch P.allocation.orderSingles P.checkSafe run
  exact ⟨trace,vert,cur.trans prep.cursor,bound.trans prep.bound,rest⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeGroupLow.lean
section

/-! # Survival of the original packed geometry in each native owner callback

The genuine packet and singleton scatter starts above the geometry. The
vertex append follows both banks, and the local checker touches its subtotal
and descriptor arrays. Consequently any returning row preserves every word
below the subtotal base even for private choices different from a supplied witness.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA RoutingISA.OwnedStages
open scoped Classical

private theorem scattered_low {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s) (S : SideData n d blocks b h)
    (m : Memory w) (x : ℕ) (packet : x < D.base) (single : x < S.bank) : scattered D S m x = m x := by
  let st := D.before m (packetTrials n d blocks)
  let lo := D.singletonRow D.pair.val.1 D.pair.val.2 S.bank st.sel st.cross S.value
  let next := lo.before st.mem (singlePairTrials n d)
  let hi := D.singletonRow D.pair.val.2 D.pair.val.1 S.bank st.sel next.1 S.value
  change (hi.before next.2 _).2 x = _
  rw [hi.final_outside _ _ x (.inl single)]
  change (lo.before st.mem _).2 x = _
  rw [lo.final_outside _ _ x (.inl single)]
  exact D.before_invariant m (fun u => u x=m x) rfl (fun p _ z old =>
    (D.visit_outside p z x (.inl (packet.trans_le (Nat.le_add_right ..)))).trans old) _ le_rfl

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original m mt : Memory w} {r t : Bank w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

include P in
private theorem low_banks : actual ≤ A.packetBase ∧ A.packetBase ≤ A.singleBase ∧ A.singleBase ≤ base := by
  exact ⟨(Nat.le_add_right ..).trans (P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)),
    (Nat.le_add_right ..).trans P.allocation.orderPackets,(Nat.le_add_right ..).trans P.allocation.orderSingles⟩

include P in
private theorem strict_low (p : Symbols l.d) (high : Bool) (own : owner (oriented p high).1=l.teamID)
    (same : ∀ a ∈ source l power n, m a=original a)
    (cursor : readings r 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key (oriented p high)))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m))
    {es} (run : Runs pub mac (strictRole n b h K s) r m es t mt) : ∀ x < actual, mt x=m x := by
  let q := key (oriented p high)
  let out := base+3*vertexPrefix l (wordOwner owner) n blocks q
  let D := A.packet p high (l.view q) (l.crossing q)
  let S := A.side power l.header out
  obtain ⟨subtotal,packet,single⟩ := low_banks P
  have before : base ≤ out := Nat.le_add_right ..
  have room := P.strictRoom p high own
  have ready := strict_ready P.seed P.allocation p high r out cursor before room same prep (P.selectorWords p high own) (P.crossingWords p high own)
  have sep (a : ℕ) (ha : a ∈ source l power n) : a < out ∨ out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ a :=
    (P.allocation.outside ha).elim (fun lo => .inl (lo.trans_le (packet.trans (single.trans before)))) (fun hi => .inr (room.trans hi))
  obtain ⟨dem,sup,_,_,ret,_⟩ := strict_return_sound D S ready actual claimed rows (P.image.transfer same) P.checker
    P.labelsFit P.packetFit P.capFit sep P.checkSafe run
  let E := D.withWords dem sup
  obtain ⟨u,mu,side,check⟩ := ret.stages
  intro x lower
  have lo := lower.trans_le subtotal
  have head : A.packetBase ≤ LocalRow.head (layout E S.power S.header) n b h K s := LocalRow.bank_le_head (layout E S.power S.header) n b h K s
  have vertex := (OwnedVertex.rowImage_frame (blocks := blocks) E.axis E.pair E.high E.base E.stride (selectorWidth n K h)
    S.out (readings (scattered E S m)) (packetTrials n l.d blocks)).2 x (lo.trans_le (packet.trans (single.trans before)))
  exact Fin.ext ((check.outside x ⟨.inl lower,.inl (lo.trans_le head)⟩).trans
    ((congrFun side.image x).trans (vertex.trans (congrArg Fin.val (scattered_low E S m x lo (lo.trans_le packet))))))

include P in
private theorem diagonal_low (g : Fin l.d) (same : ∀ a ∈ source l power n, m a=original a)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m))
    {es} (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) : ∀ x < actual, mt x=m x := by
  let L := rowLayout A l power
  let q := key (g,g)
  let D := A.single g g (l.view q) (l.crossing q)
  have ready := diagonal_ready P.seed P.allocation g r ((Nat.le_add_right ..).trans P.capacity) same prep
  have protect : OwnedStages.Protected L n (pub 0).val (source l power n) := by
    change OwnedStages.Protected _ _ (readings pub 0) _
    rw [P.seed.frame]
    exact frame_protected
  obtain ⟨gs,u,mu,hs,rfl,stage,checker⟩ := CellDispatch.seq_split run
  let E := D.withTape (ChoiceTape.extend (gs.flatMap TeamRAM.Event.choices))
  obtain ⟨_,_,held,_,_,image⟩ := singleStage_recover pub mac L D (source l power n) r m ready.entry
    ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2 ready.labels
    ready.bank ready.room.frameFit ready.room.keys ready.room.allocation stage
  change mu = (E.before m (singlePairTrials n l.d)).2 at image
  have keep x (hx : x ∈ source l power n) : mu x=m x :=
    (congrFun image x).trans (E.before_source m (D.prepared_withTape _ m ready.prepared) _ x hx)
  have input := (P.image.transfer same).transfer keep
  have en := ready.entry.keep held
  have checked := (LocalRow.diagonalChecked_run pub mac u mu L A.axis g b h K s actual claimed A.select rows
    (protect.loaded ready.loaded keep) input.actualAt input.claimedAt input.table P.checker rfl P.labelsFit P.capFit
    en.zero en.one en.axis en.left en.right).sound checker
  obtain ⟨subtotal,packet,_⟩ := low_banks P
  have head : A.packetBase ≤ LocalRow.head L n b h K s := LocalRow.bank_le_head L n b h K s
  intro x lower
  exact (Fin.ext (checked.2.outside x ⟨.inl lower,.inl (lower.trans_le (subtotal.trans head))⟩)).trans
    ((congrFun image x).trans (E.final_outside _ _ x (.inl (lower.trans_le (subtotal.trans packet)))))

include P in
/-- The complete strict or diagonal callback preserves the packed geometry below
the local subtotal, on every actual return with the publicly assigned owner. -/
theorem role_low (v : Fin l.d × Fin l.d) (own : owner v.1=l.teamID)
    (same : ∀ a ∈ source l power n, m a=original a)
    (cursor : readings r 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key v) (.ofWords r m))
    {es} (run : Runs pub mac (if v.1=v.2 then diagonalRole n b h K s else strictRole n b h K s) r m es t mt) :
    ∀ x < actual, mt x=m x := by
  rcases v with ⟨u,z⟩
  change Runs pub mac (if u=z then _ else _) _ _ _ _ _ at run
  rcases lt_trichotomy u z with less|rfl|greater
  · rw [ite_eq_right less.ne] at run
    exact strict_low P ⟨(u,z),less⟩ false own same cursor prep run
  · rw [ite_eq_left rfl] at run
    exact diagonal_low P u same prep run
  · rw [ite_eq_right greater.ne'] at run
    exact strict_low P ⟨(z,u),greater⟩ true own same cursor prep run

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterRawPacket.lean
section

/-! # A returning packet validates its raw selector independently of the crossing data -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA RoutingISA.OwnedVertex Physical Physical.VertexIndex VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem body_noSelector (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) :
    Mode.selector ∉ bodyModes b s u i owner := by
  intro member
  obtain ⟨pos,mem,eqn⟩ := List.mem_map.mp member
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp mem
  change (ownedPosition u i owner (fun _ _ => false) (fun _ _ => false) ((bodyOrder n b h s).symm k)).digit.mode = .selector at eqn
  generalize hc : (bodyOrder n b h s).symm k = slot at eqn
  cases slot with
  | inl q => rcases q with ⟨e,j⟩; simp only [ownedPosition] at eqn; split_ifs at eqn <;> cases eqn
  | inr q => rcases q with ⟨e,j⟩; simp only [ownedPosition] at eqn; split_ifs at eqn <;> cases eqn

private theorem decodeOwner_valid (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (r : Bank w) (m : Memory w) (base : ℕ) (owner : OwnerInput (K := K) (h := h) p i high r)
    (addr : readings r 24 = base) (two : 2 < 2^w) (room : base+selectorWidth n K h ≤ 2^w)
    {es t mt} (run : Runs pub mac decodeOwner r m es t mt) :
    SelectorRead.Valid (readings m) base (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
  obtain ⟨y,my,_,_,_,setup,rest⟩ := Runs.seq_iff.mp run
  obtain ⟨_,_,_,_,_,read,_⟩ := Runs.seq_iff.mp rest
  have prim := effect_runs pub mac false r m selectorShape (by decide)
  obtain ⟨_,eqR,eqM⟩ := setup.unique_of_deterministic (by decide) prim
  subst y
  subst my
  have count : Fintype.card (Selector n K h) ≤ 2^w := owner.count.symm.le.trans (r 9).isLt.le
  have fit := Nat.clog_le_of_le_pow count
  let first := effect false r m selectorShape
  have p24 : readings first.bank 24 = base := addr
  have p41 : readings first.bank 41 = selectorWidth n K h := owner.bits
  have p42 : readings first.bank 42 = Fintype.card (Selector n K h) := owner.count
  exact ((SelectorRead.reader_run first.bank m base _ _ p24 p41 p42 two fit room).sound read).1

/-- Every return of the complete packet callback accepts the actual raw
selector chunk, advances exactly that selector cursor, and stores the recovered
selector rank. The body may copy arbitrary words from any crossing pointer. -/
theorem rawPacket_return (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (bs : List Bool) (len : bs.length = selectorWidth n K h) (sel base : ℕ)
    (r : Bank w) (m : Memory w) (owner : OwnerInput (K := K) (h := h) p i high r)
    (rsel : r 36 = word w sel) (addr : readings r 24 = base)
    (keys : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : base+bankWidth n b h K s ≤ 2^w) (input : Resident src m sel bs)
    (off : ∀ j < bs.length, base+j ∉ src) {es t mt}
    (run : Runs pub mac (ownedPacket n b h K s) r m es t mt) :
    ∃ u : Selector n K h, bs = selectorStream u ∧ SelectorRead.Stored (readings mt) base u ∧
      t 36 = word w (sel+selectorWidth n K h) ∧ (∀ j : Reg, j.val < 36 → t j = r j) ∧
      ∀ x, x < base ∨ base+bankWidth n b h K s ≤ x → mt x = m x := by
  have span : selectorWidth n K h+bodyWidth n b h s = bankWidth n b h K s := by
    simp only [bodyWidth,bankWidth,supplyBase,Nat.add_assoc]
  have prefixRoom : base+selectorWidth n K h ≤ 2^w := by omega
  have one := (Nat.one_le_pow (n+1) 2 (by decide)).trans_lt ((le_max_right ..).trans_lt keys)
  have two : 2 < 2^w := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n+1)).trans_lt
    ((le_max_right ..).trans_lt keys)
  let c : Cursor := ⟨sel,(r 37).val,base⟩
  obtain ⟨a,fs,copied,hcursor,low⟩ := rawCopy_run (pub := pub) (mac := mac) src c bs len r m rsel
    (Fin.ext (word_val _ _ (r 37).isLt).symm)
    (Fin.ext (addr.trans (word_val _ _ (addr ▸ (r 24).isLt)).symm))
    input (fun j hj => ⟨off j hj,by change base+j < _; omega⟩)
  let img := rawImage bs base m
  obtain ⟨y,my,_,_,_,head,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨v,mv,_,_,_,copy,decode⟩ := Runs.seq_iff.mp head
  have det : (copySelectors n K h).deterministic = true := (Bool.and_eq_true_iff.mp ownedPrefix_deterministic).1
  obtain ⟨_,eqR,eqM⟩ := copy.unique_of_deterministic det copied
  subst v
  subst mv
  have stable (j : Reg) (hj : j.val < 36) : a j = r j :=
    low j ((by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,59,60] : List Reg)) j hj)
  have en : OwnerInput (K := K) (h := h) p i high a := by
    obtain ⟨hu,ho,hg,hi,hn,hb,hk⟩ := owner
    constructor <;> apply Eq.trans (congrArg Fin.val (stable _ (by decide))) <;> assumption
  have a24 := (congrArg Fin.val (stable 24 (by decide))).trans addr
  have valid := decodeOwner_valid p i high a img base en a24 two prefixRoom decode
  obtain ⟨u,spelled,stored⟩ := rawImage_selector len one valid
  obtain ⟨z,gs,canonical,_,_,key,place,side,keep⟩ := decodeOwner_run (pub := pub) (mac := mac)
    p i high u a img base en a24 stored keys prefixRoom
  obtain ⟨_,eqR,eqM⟩ := decode.unique_of_deterministic (by decide) canonical
  subst y
  subst my
  have preserved (j : Reg) (hj : j.val < 39 ∨ j=59) :=
    keep j ((by decide : ∀ j : Reg, j.val < 39 ∨ j=59 → j ∉ decodeScratch) j hj)
  have d1 := (preserved 59 (by decide)).trans hcursor.2.2.2
  obtain ⟨ds,modes,_,endReg,endMem⟩ := (scatterPacket_iff u i (ownerBit i p.1.2 high) z img d1 key place side keys).mp tail
  let init := Function.update z (58 : Reg) 0
  have count : ds.length = bodyWidth n b h s := by
    simpa only [bodyModes,bodyPositions,List.length_map,List.length_ofFn] using congrArg List.length modes
  have frame := result_frame ds init img (base+bs.length) d1
    ((preserved 38 (by decide)).trans hcursor.2.2.1) (by omega)
  have none := modes ▸ body_noSelector (b := b) (s := s) u i (ownerBit i p.1.2 high)
  refine ⟨u,spelled,?_,?_,?_,?_⟩
  · intro j
    have hbefore : base+j.val < base+bs.length := by rw [len]; exact Nat.add_lt_add_left j.isLt _
    exact (congrArg Fin.val ((congrFun endMem _).trans (frame.2.2.1 _ (.inl hbefore)))).trans (stored j)
  · rw [endReg,frame.2.2.2 none]
    exact len ▸ (preserved 36 (by decide)).trans hcursor.1
  · intro j hj
    have held := (by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,60] : List Reg) ∧ j ≠ 58) j hj
    exact (congrFun endReg j).trans ((frame.2.1 j held.1).trans
      ((Function.update_of_ne held.2 ..).trans ((preserved j (.inl (by omega))).trans (stable j hj))))
  · intro x hx
    apply (congrFun endMem x).trans
    apply (frame.2.2.1 x (by omega)).trans
    apply image_outside
    rw [List.length_map]
    omega

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedRawPacketLoop.lean
section

/-! # Recovering every copied selector chunk from a returning native packet scan

The induction follows the actual cursor and all its valid and skipped trials.
The shared selector prefix and all previously decoded physical packet cells
survive later writes to disjoint packet rectangles. No crossing input appears
in this induction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned OwnedVertex
open CellDispatch Physical.VertexIndex

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem foreign_slot (p q : Packet n d blocks) (ne : p ≠ q) (base : ℕ)
    (j : Fin (selectorWidth n K h)) :
    let stride := bankWidth n b h K s
    let x := bankAt base stride p+j.val
    x < bankAt base stride q ∨ bankAt base stride q+stride ≤ x := by
  intro stride x
  have width : selectorWidth n K h ≤ stride := by dsimp [stride,bankWidth,supplyBase]; omega
  have diff := (fun he => ne (packetIndex_injective he) : packetIndex p ≠ packetIndex q)
  rcases lt_or_gt_of_ne diff with lo | hi
  · have step := Nat.mul_le_mul_right stride lo
    rw [Nat.succ_mul] at step
    exact .inl (by dsimp only [x,bankAt]; have := j.isLt; omega)
  · have step := Nat.mul_le_mul_right stride hi
    rw [Nat.succ_mul] at step
    exact .inr (by dsimp only [x,bankAt]; omega)

private def Seen (i : Fin (n+1)) (p : Symbols d) (base : ℕ) (chunks : Fin (packetTrials n d blocks) → List Bool)
    (k : ℕ) (m : Memory w) : Prop :=
  ∀ t : Fin (packetTrials n d blocks), ∀ ht : packetTrialValid t, t.val < k →
    ∃ u : Selector n K h, chunks t = selectorStream u ∧
      SelectorRead.Stored (readings m) (bankAt base (bankWidth n b h K s) (packetRowEquiv i p ⟨t,ht⟩).val) u

/-- A real returning local packet loop validates every selected raw prefix chunk,
places the same selector in its packet rectangle, and consumes the whole selector
prefix. All exterior source cells and outer low registers survive. -/
theorem rawPacketLoop_return (src : Set ℕ) (i : Fin (n+1)) (pair : Symbols d) (high : Bool)
    (base sel : ℕ) (chunks : Fin (packetTrials n d blocks) → List Bool) (orig : Bank w) (old : Memory w)
    (ready : packetReady (blocks := blocks) i pair (bankWidth n b h K s) base 0 (.ofWords orig old))
    (group : readings orig 3 = (if high then pair.val.2 else pair.val.1).val)
    (axis : readings orig 4 = i.val) (dim : readings orig 5 = n)
    (width : readings orig 8 = selectorWidth n K h) (count : readings orig 9 = Fintype.card (Selector n K h))
    (start : orig 36 = word w sel)
    (positive : 0 < bankWidth n b h K s) (keys : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : base+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ 2^w)
    (source : ∀ p : Packet n d blocks, p.1.1 i = pair → ∀ x ∈ src,
      x < bankAt base (bankWidth n b h K s) p ∨ bankAt base (bankWidth n b h K s) p+bankWidth n b h K s ≤ x)
    (length : ∀ t, packetTrialValid t → (chunks t).length = selectorWidth n K h)
    (bits : ∀ t, packetTrialValid t → Resident src old
      (sel+selectedPrefix (blocks := blocks) i pair t.val*selectorWidth n K h) (chunks t))
    {es t mt} (path : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) orig old es t mt) :
    (∀ j : Reg, j.val < 24 → j ≠ 18 → t j = orig j) ∧
      t 36 = word w (sel+(2*blocks*(d.choose 2)^n)*selectorWidth n K h) ∧ (∀ x ∈ src, mt x = old x) ∧
      ∀ k : Fin (packetTrials n d blocks), ∀ hk : packetTrialValid k,
        ∃ u : Selector n K h, chunks k = selectorStream u ∧ SelectorRead.Stored (readings mt)
          (bankAt base (bankWidth n b h K s) (packetRowEquiv i pair ⟨k,hk⟩).val) u := by
  let N := packetTrials n d blocks
  let stride := bankWidth n b h K s
  let offset (k : ℕ) := sel+selectedPrefix (blocks := blocks) i pair k*selectorWidth n K h
  let I (r : Bank w) (m : Memory w) := readings r 18 ≤ N ∧
    (∀ j : Reg, j.val < 24 → j ≠ 18 → r j = orig j) ∧ r 36 = word w (offset (readings r 18)) ∧
    (∀ x ∈ src, m x = old x) ∧ Seen (b := b) (h := h) (K := K) (s := s) i pair base chunks (readings r 18) m
  let body := Code.seq (packetCandidate n) (.seq (.ifEq 40 1 (ownedPacket n b h K s) .nop) (.binary .add 18 18 1))
  obtain ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19⟩ := ready
  have cap : N < 2^w := r19.symm.le.trans_lt (orig 19).isLt
  have step {r : Bank w} {m : Memory w} {gs z mz} (inv : I r m) (lt : r 18 < r 19)
      (run : Runs pub mac body r m gs z mz) : I z mz := by
    obtain ⟨_,persistent,selector,oldWords,seen⟩ := inv
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (persistent j hj hn)
    have bound : readings r 19 = N := (low _ (by decide) (by decide)).trans r19
    let k : Fin N := ⟨readings r 18,bound ▸ lt⟩
    let dest := base+trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val k.val*stride
    have space : dest+stride ≤ 2^w := by
      have hb := Nat.mul_le_mul_right stride (trialPacketIndex_lt i pair k)
      rw [Nat.succ_mul] at hb
      dsimp only [dest]
      change base+(d*d)^(n+1)*2*blocks*stride ≤ 2^w at room
      omega
    obtain ⟨_,v,mv,_,_,candidate,tail⟩ := seq_split run
    obtain ⟨_,y,my,_,_,branch,inc⟩ := seq_split tail
    have tested := (packetCandidate_run pub mac r m i pair k
      ((low _ (by decide) (by decide)).trans r0) ((low _ (by decide) (by decide)).trans r1)
      ((low _ (by decide) (by decide)).trans r2) ((low _ (by decide) (by decide)).trans r10)
      ((low _ (by decide) (by decide)).trans r11) ((low _ (by decide) (by decide)).trans r12)
      ((low _ (by decide) (by decide)).trans r13) ((low _ (by decide) (by decide)).trans r14)
      ((low _ (by decide) (by decide)).trans r15) ((low _ (by decide) (by decide)).trans r16)
      ((low _ (by decide) (by decide)).trans r17) rfl positive ((Nat.lt_add_of_pos_right positive).trans_le space)).asTest
        (packetCandidate_deterministic n)
    obtain ⟨addr,ori,_,flag,hold,same⟩ := (tested.sound candidate).2
    have keepV (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := (Fin.ext (hold j hj)).trans (persistent j hj hn)
    have srcV x hx := (Fin.ext (congrFun same x)).trans (oldWords x hx)
    have vsel := (candidate.keepsReg (packetCandidate_frame n).2.1).trans selector
    have unit : readings v 1 = 1 := (congrArg Fin.val (keepV _ (by decide) (by decide))).trans r1
    have eqFlag : v 40 = v 1 ↔ packetTrialValid k := by
      rw [Fin.ext_iff]
      change readings v 40 = readings v 1 ↔ _
      have fl : readings v 40 = if packetTrialValid k then 1 else 0 := flag
      by_cases ok : packetTrialValid k <;> simp [fl,unit,ok]
    have bump : Runs pub mac (.binary .add 18 18 1) y my [tick w] (bumpBank y 18) my := Runs.localStep _ rfl rfl
    obtain ⟨_,hz,hmz⟩ := inc.unique_of_deterministic (by decide) bump
    subst z
    subst mz
    obtain ⟨_,_,chosen⟩ := eq_split branch
    have advance (keep : ∀ j : Reg, j.val < 24 → y j = v j) :
        readings (bumpBank y 18) 18 = k.val+1 ∧
        ∀ j : Reg, j.val < 24 → j ≠ 18 → bumpBank y 18 j = orig j := by
      have h18 : readings y 18 = k.val := (congrArg Fin.val (keep 18 (by decide))).trans (hold 18 (by decide))
      have h1 : readings y 1 = 1 := (congrArg Fin.val (keep 1 (by decide))).trans unit
      refine ⟨?_,fun j hj hn => (Function.update_of_ne hn ..).trans ((keep j hj).trans (keepV j hj hn))⟩
      change ((bumpBank y 18) 18).val = k.val+1
      simp only [bumpBank,Function.update_self,Fin.val_add]
      change (y 18).val = k.val at h18
      change (y 1).val = 1 at h1
      rw [h18,h1,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt k.isLt cap)]
    by_cases ok : packetTrialValid k
    · rw [ite_eq_left (eqFlag.mpr ok)] at chosen
      let p := (packetRowEquiv i pair ⟨k,ok⟩).val
      have pr : p.1.1 i = pair := (packetRowEquiv i pair ⟨k,ok⟩).property
      have position : dest = bankAt base stride p := by dsimp only [dest,bankAt,p]; rw [trialPacketIndex_eq i pair ⟨k,ok⟩]
      have owner : OwnerInput (K := K) (h := h) p i high v := by
        refine ⟨pr ▸ (congrArg Fin.val (keepV 15 (by decide) (by decide))).trans r15,?_,?_,
          (congrArg Fin.val (keepV 4 (by decide) (by decide))).trans axis,
          (congrArg Fin.val (keepV 5 (by decide) (by decide))).trans dim,
          (congrArg Fin.val (keepV 8 (by decide) (by decide))).trans width,
          (congrArg Fin.val (keepV 9 (by decide) (by decide))).trans count⟩
        · exact ori.trans (selected_fields i pair k ok).2.2.1.symm
        · rw [groupSymbol,pr]
          exact (congrArg Fin.val (keepV 3 (by decide) (by decide))).trans group
      have wfit : selectorWidth n K h ≤ stride := by dsimp [stride,bankWidth,supplyBase]; omega
      obtain ⟨u,spelling,stored,next,keep,away⟩ := rawPacket_return src p i high (chunks k) (length k ok)
        (offset k.val) (bankAt base stride p) v mv owner vsel (position ▸ addr) keys (position ▸ space)
        ((bits k ok).congr srcV) (fun j hj he => by
          have side := source p pr _ he
          rw [length k ok] at hj
          change _ < bankAt base stride p ∨ bankAt base stride p+stride ≤ _ at side
          omega) chosen
      obtain ⟨adv,persist⟩ := advance (fun j hj => keep j (by omega))
      refine ⟨adv ▸ k.isLt,persist,?_,fun x hx => (away x (source p pr x hx)).trans (srcV x hx),?_⟩
      · change y 36 = word w (offset (readings (bumpBank y 18) 18))
        rw [adv]
        simpa only [offset,selectedPrefix_next,ite_eq_left ok,Nat.succ_mul,Nat.add_assoc] using next
      · intro a ha prev
        change a.val < readings (bumpBank y 18) 18 at prev
        rw [adv] at prev
        by_cases eqn : a=k
        · subst a; exact ⟨u,spelling,stored⟩
        have lt : a.val < k.val := by have := (Fin.val_ne_of_ne eqn); omega
        obtain ⟨prior,word,held⟩ := seen a ha lt
        refine ⟨prior,word,fun j => ?_⟩
        let a' := (packetRowEquiv i pair ⟨a,ha⟩).val
        have diff : a' ≠ p := fun eqn' => eqn (congrArg Subtype.val ((packetRowEquiv i pair).injective (Subtype.ext eqn')))
        exact (congrArg Fin.val (away _ (foreign_slot a' p diff base j))).trans ((congrFun same _).trans (held j))
    · rw [ite_eq_right (eqFlag.not.mpr ok)] at chosen
      have nop : Runs pub mac .nop v mv [tick w] v mv := Runs.localStep _ rfl rfl
      obtain ⟨_,eqR,eqM⟩ := chosen.unique_of_deterministic (by decide) nop
      subst y
      subst my
      obtain ⟨adv,persist⟩ := advance (fun _ _ => rfl)
      refine ⟨adv ▸ k.isLt,persist,?_,srcV,?_⟩
      · change v 36 = word w (offset (readings (bumpBank v 18) 18))
        rw [adv]
        simpa only [offset,selectedPrefix_next,ite_eq_right ok,Nat.add_zero] using vsel
      · intro a ha prev
        change a.val < readings (bumpBank v 18) 18 at prev
        rw [adv] at prev
        have ne : a ≠ k := fun eqn => ok (eqn ▸ ha)
        have lt : a.val < k.val := by have := Fin.val_ne_of_ne ne; omega
        obtain ⟨prior,word,held⟩ := seen a ha lt
        exact ⟨prior,word,fun j => (congrFun same _).trans (held j)⟩
  have initial : I orig old := by
    refine ⟨by rw [show readings orig 18 = 0 from r18]; exact Nat.zero_le _,
      fun _ _ _ => rfl,?_,fun _ _ => rfl,?_⟩
    · simpa [offset,show readings orig 18 = 0 from r18,selectedPrefix] using start
    · intro k _ hk
      change k.val < readings orig 18 at hk
      rw [show readings orig 18 = 0 from r18] at hk
      exact (Nat.not_lt_zero _ hk).elim
  obtain ⟨result,done⟩ := path.while_invariant 18 19 body I step rfl initial
  obtain ⟨bound,keep,cursor,words,seen⟩ := result
  have end19 : (t 19).val = N := (congrArg Fin.val (keep 19 (by decide) (by decide))).trans r19
  have final : readings t 18 = N := bound.antisymm (end19.symm.le.trans (le_of_not_gt done))
  exact ⟨keep,by simpa only [offset,final,N,selectedPrefix_end] using cursor,words,fun k hk => seen k hk (final ▸ k.isLt)⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedRawPacketStage.lean
section

/-! # Raw selector observations from the actual packet-stage entry frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned OwnedVertex

variable {w n b h K s : ℕ}

/-- The real setup and the returning packet scan reveal each native selector
chunk. The observations do not presuppose any selector tuple. -/
theorem rawPacketStage_chunks (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (src : Set ℕ) (i : Fin (n+1)) (pair : Symbols l.d) (high : Bool)
    (sel : ℕ) (chunks : Fin (packetTrials n l.d l.blocks) → List Bool) (r : Bank w) (m : Memory w)
    (entry : Entry i pair.val.1 pair.val.2 r) (group : readings r 3 = (if high then pair.val.2 else pair.val.1).val)
    (start : r 36 = word w sel) (loaded : l.Loaded n (readings pub) (readings m))
    (fit : PacketRoom l w n b h K s (pub 0).val)
    (source : ∀ p : Packet n l.d l.blocks, p.1.1 i = pair → ∀ x ∈ src,
      x < bankAt l.bank (bankWidth n b h K s) p ∨ bankAt l.bank (bankWidth n b h K s) p+bankWidth n b h K s ≤ x)
    (length : ∀ t, packetTrialValid t → (chunks t).length = selectorWidth n K h)
    (bits : ∀ t, packetTrialValid t → Resident src m
      (sel+selectedPrefix (blocks := l.blocks) i pair t.val*selectorWidth n K h) (chunks t))
    {es t mt} (path : Runs pub mac (packetStage n b h K s) r m es t mt) :
    Keeps r t ∧ t 36 = word w (sel+(2*l.blocks*(l.d.choose 2)^n)*selectorWidth n K h) ∧
      (∀ x ∈ src, mt x = m x) ∧
      ∀ k : Fin (packetTrials n l.d l.blocks), ∀ hk : packetTrialValid k,
        ∃ u : Selector n K h, chunks k = selectorStream u ∧ SelectorRead.Stored (readings mt)
          (bankAt l.bank (bankWidth n b h K s) (packetRowEquiv i pair ⟨k,hk⟩).val) u := by
  obtain ⟨v,mv,_,_,_,setup,scan⟩ := Runs.seq_iff.mp path
  have count : Fintype.card (Selector n K h) < 2^w := (le_max_left ..).trans_lt fit.keys
  have width : selectorWidth n K h < 2^w := (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)).trans_lt count
  have first := (OwnedRowSetup.packet_run pub mac r m l i pair b h K s loaded fit.layout
    fit.trials width count fit.stride entry.zero entry.one entry.axis entry.left entry.right).asTest
    (OwnedRowSetup.packet_deterministic ..)
  obtain ⟨ready,dim,bitsAt,countAt,keep,mem⟩ := (first.sound setup).2
  have hm : mv = m := funext fun j => Fin.ext (congrFun mem j)
  subst mv
  obtain ⟨low,rest⟩ := rawPacketLoop_return src i pair high l.bank sel chunks v m ready
    ((keep 3 (by decide)).trans group) ((keep 4 (by decide)).trans entry.axis) dim bitsAt countAt
    ((Fin.ext (keep 36 (by decide))).trans start) fit.positive fit.keys fit.bank source length bits scan
  exact ⟨keeps_setup_loop keep low,rest⟩

/-- The raw selector prefix at the directed physical address is the exact encoding
of a recovered packet tuple on this row. This follows from an arbitrary returning
packet stage even if its declared crossing length or crossing words are wrong. -/
theorem rawPacketStage_return (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (src : Set ℕ) (i : Fin (n+1)) (pair : Symbols l.d) (high : Bool)
    (sel : ℕ) (raw : List Bool) (r : Bank w) (m : Memory w)
    (entry : Entry i pair.val.1 pair.val.2 r) (group : readings r 3 = (if high then pair.val.2 else pair.val.1).val)
    (start : r 36 = word w sel) (loaded : l.Loaded n (readings pub) (readings m))
    (fit : PacketRoom l w n b h K s (pub 0).val)
    (source : ∀ p : Packet n l.d l.blocks, p.1.1 i = pair → ∀ x ∈ src,
      x < bankAt l.bank (bankWidth n b h K s) p ∨ bankAt l.bank (bankWidth n b h K s) p+bankWidth n b h K s ≤ x)
    (len : raw.length = 2*l.blocks*(l.d.choose 2)^n*selectorWidth n K h) (bits : Resident src m sel raw)
    {es t mt} (path : Runs pub mac (packetStage n b h K s) r m es t mt) :
    Keeps r t ∧ t 36 = word w (sel+raw.length) ∧ (∀ x ∈ src, mt x = m x) ∧
      ∃ S : Packet n l.d l.blocks → Selector n K h, raw = commonSelectors S i pair ∧
        ∀ p : Packet n l.d l.blocks, p.1.1 i = pair →
          SelectorRead.Stored (readings mt) (bankAt l.bank (bankWidth n b h K s) p) (S p) := by
  let offset (t : Fin (packetTrials n l.d l.blocks)) := selectedPrefix (blocks := l.blocks) i pair t.val*selectorWidth n K h
  have size := selectorChunk_fits K h raw i pair len
  obtain ⟨control,endSel,keep,checked⟩ := rawPacketStage_chunks pub mac l src i pair high sel
    (selectorChunk K h raw i pair) r m entry group start loaded fit source
    (fun t ht => rawChunk_length raw (offset t) _ (size t ht))
    (fun t ht => bits.chunk (offset t) _ ((Nat.le_add_right ..).trans (size t ht))) path
  obtain ⟨S,encoded,stored⟩ := exists_selectors_of_chunks i pair raw len
    (fun p u => SelectorRead.Stored (readings mt) (bankAt l.bank (bankWidth n b h K s) p) u) checked
  exact ⟨control,len.symm ▸ endSel,keep,S,encoded,fun p hp => stored ⟨p,hp⟩⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRawStrictReturn.lean
section

/-! # Reading a canonical declaration row from its real strict-side execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch RoutingISA.OwnedStages RoutingISA.OwnedVertex
open Physical Physical.Owned Tally Scatter VPVNP.BurstRAM DiagonalResidueRAM

/-- Every real strict-side return observes its own selector words in the incoming prefix.
Both singleton passes and the vertex writer leave precisely those selector fields available
to the subsequent checker, regardless of the incoming crossing words. -/
theorem rawStrict_return {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (v : CheckAddresses) (decl : LengthDeclaration n d) (pair : Symbols d) (high : Bool)
    (single sel out : ℕ) (src : Set ℕ) (raw : List Bool) {r : Bank w} {m : Memory w} {es t mt}
    (entry : Entry decl.1 pair.val.1 pair.val.2 r) (group : readings r 3 = (if high then pair.val.2 else pair.val.1).val)
    (selAt : r 36 = word w sel) (outAt : readings r 7 = out)
    (loaded : (v.layout d blocks b h).Loaded n (readings pub) (readings m))
    (image : CheckImage (v.layout d blocks b h) src n v.actual v.claimed decl.2 m)
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (singleAt : readings m ((pub 0).val+88) = single)
    (space : RawSideSpace blocks b h K s v single out decl.1 pair pub src)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h) (bits : Resident src m sel raw)
    (run : Runs pub mac (strictSide n b h K s) r m es t mt) :
    CheckWords blocks b h K s v pub decl pair.val.1 pair.val.2 t mt ∧
      (∀ x ∈ src, mt x = m x) ∧ (∀ j, Control j → j ≠ 7 → t j = r j) ∧
      t 36 = word w (sel+raw.length) ∧ readings t 7 = out+(2*blocks*(d.choose 2)^n)*(3*2^n) ∧
      ∃ S : Packet n d blocks → Selector n K h, raw = commonSelectors S decl.1 pair ∧
        ∀ p : {p : Packet n d blocks // p.1.1 decl.1 = pair}, SelectorRead.Stored (readings mt)
          (v.bank+packetIndex p.val*bankWidth n b h K s) (S p.val) := by
  obtain ⟨_,y,my,_,_,scatter,vertices⟩ := seq_split run
  obtain ⟨_,u,mu,_,_,pack,doubled⟩ := seq_split scatter
  let L := v.layout d blocks b h
  obtain ⟨control1,sel1,source1,S,observed,stored⟩ := rawPacketStage_return pub mac L src decl.1 pair high
    sel raw r m entry group selAt loaded space.packet space.packetSource len bits pack
  -- Only geometry and the recovered selectors are used by the singleton/vertex suffix.
  let D : PacketRowData n d blocks b h K s := ⟨decl.1,pair,high,v.bank,bankWidth n b h K s,sel,0,S,
    fun _ _ _ => false,fun _ _ _ => false⟩
  let A : SideData n d blocks b h := ⟨v.powers,v.header,single,out,fun _ _ => false⟩
  have room : RawTailRoom D A pub src := ⟨rfl,space.packet,space.singleton,space.frame,space.fields,
    space.singleSource,space.beforeSingle,space.beforeVertex,space.directory,space.source⟩
  have z := (congrArg Fin.val (source1 _ space.fields.1)).trans zAt
  have bank := (congrArg Fin.val (source1 _ space.fields.2)).trans singleAt
  obtain ⟨control2,sel2,cursor,source2,final⟩ := rawTail_return D A src (entry.keep control1)
    ((congrArg Fin.val (control1 _ (by decide))).trans group) ((congrArg Fin.val (control1 _ (by decide))).trans outAt)
    (space.frame.loaded loaded source1) z bank room stored doubled vertices
  have keep (j : Reg) (hj : Control j) (h7 : j ≠ 7) := (control2 j hj h7).trans (control1 j hj)
  have old (x : ℕ) (hx : x ∈ src) := (source2 x hx).trans (source1 x hx)
  have im := image.transfer old
  have k (j : Reg) (hj : Control j) (h7 : j ≠ 7) := congrArg Fin.val (keep j hj h7)
  refine ⟨⟨space.frame.loaded loaded old,im.actualAt,im.claimedAt,im.table,space.checker,?_⟩,old,keep,
    sel2.trans sel1,cursor,S,observed,fun p => final p.val p.property⟩
  exact ⟨(k _ (by decide) (by decide)).trans entry.zero,(k _ (by decide) (by decide)).trans entry.one,
    (k _ (by decide) (by decide)).trans entry.axis,(k _ (by decide) (by decide)).trans entry.left,
    (k _ (by decide) (by decide)).trans entry.right⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedRoleCosts.lean
section

/-! # Charging the row programs at their actual dispatch keys

The quotient and remainder of the native counter select an ordered endpoint
view. Its physical role allowance is exactly the sum used by the scatter,
vertex emission and declaration check on that side. The same keys occur in
the linear team clock and in its sum over ordered symbol pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages Physical Scatter Padding.Banks TeamRowSources TeamRowClock

variable {n d blocks b h K s : ℕ}

/-- Physical role allowance for the native outer row cursor, with zero outside
the allocated table of ordered pairs. -/
def physicalCostAt (l : TeamRowPrepare.Layout) (blocks b h K s : ℕ) (axis : Fin (n+1)) (q : ℕ) :=
  roleAt (physicalRoleTicks blocks b h K s axis : Fin l.d → Fin l.d → ℕ) q

/-- A valid outer cursor retrieves the two symbols of its finite product index. -/
theorem physicalCostAt_pair (l : TeamRowPrepare.Layout) (blocks b h K s : ℕ) (axis : Fin (n+1))
    (q : Fin (l.d*l.d)) :
    physicalCostAt l blocks b h K s axis q.val =
      physicalRoleTicks blocks b h K s axis (pairAt l.d q).1 (pairAt l.d q).2 := by
  simp only [physicalCostAt,roleAt,dite_eq_left q.isLt,Fin.eta,pairAt]

/-- The key of an oriented pair addresses its exact charged role. -/
theorem physicalCostAt_key (l : TeamRowPrepare.Layout) (blocks b h K s : ℕ) (axis : Fin (n+1))
    (alphabet : l.d = d) (p : Fin d × Fin d) :
    physicalCostAt l blocks b h K s axis (key p) = physicalRoleTicks blocks b h K s axis p.1 p.2 := by
  subst d
  exact roleAt_pair _ p.1 p.2

private theorem strict_check (i : Fin (n+1)) (pair : Symbols d) :
    strictCheckTicks i pair blocks b h K s = LocalRow.strictTicks n b h K s blocks i pair := by
  simp only [strictCheckTicks,LocalRow.strictTicks,show LocalRow.finish.slots = 5 from rfl,Nat.add_assoc]

private theorem diagonal_check (i : Fin (n+1)) (g : Fin d) :
    diagonalCheckTicks i g blocks b h K s = LocalRow.diagonalTicks n b h K s blocks i g := by
  simp only [diagonalCheckTicks,LocalRow.diagonalTicks,show LocalRow.finish.slots = 5 from rfl,Nat.add_assoc]

/-- Both possible endpoint orders of a strict row charge the physical packet,
the two singleton orientations, the directory pass and the strict checker. -/
theorem strictRole_ticks (D : PacketRowData n d blocks b h K s) (S : SideData n d blocks b h) :
    physicalRoleTicks blocks b h K s D.axis (oriented D.pair D.high).1 (oriented D.pair D.high).2 =
      sideCost D S + LocalRow.strictTicks n b h K s blocks D.axis D.pair := by
  let first := D.singletonRow D.pair.val.1 D.pair.val.2 S.bank 0 0 S.value
  let second := D.singletonRow D.pair.val.2 D.pair.val.1 S.bank 0 0 S.value
  have cost := strict_stage_cost (K := K) (s := s) D.axis D.pair first second
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  dsimp only at cost
  rw [strict_check] at cost
  cases high : D.high
  · exact cost.1
  · exact cost.2

/-- On the actual directed key, the physical cost equals the allowance of
`strictRole_run` for the real packet and singleton bank data. -/
theorem physicalCostAt_strict (l : TeamRowPrepare.Layout) (A : Data n d blocks b h K s)
    (alphabet : l.d = d) (pair : Symbols d) (high : Bool) (sel cross power header out : ℕ) :
    physicalCostAt l blocks b h K s A.axis (key (oriented pair high)) =
      sideCost (A.packet pair high sel cross) (A.side power header out) +
        LocalRow.strictTicks n b h K s blocks A.axis pair := by
  rw [physicalCostAt_key l blocks b h K s A.axis alphabet]
  exact strictRole_ticks (A.packet pair high sel cross) (A.side power header out)

/-- A repeated-symbol dispatch key pays exactly one singleton pass and the
actual diagonal declaration checker. -/
theorem physicalCostAt_diagonal (l : TeamRowPrepare.Layout) (A : Data n d blocks b h K s)
    (alphabet : l.d = d) (g : Fin d) (sel cross : ℕ) :
    physicalCostAt l blocks b h K s A.axis (key (g,g)) =
      singleStageCost (A.single g g sel cross) + LocalRow.diagonalTicks n b h K s blocks A.axis g := by
  rw [physicalCostAt_key l blocks b h K s A.axis alphabet,← diagonal_check]
  exact diagonal_stage_cost _ _ _ rfl rfl rfl

/-- The linear native scan charges each role exactly when the physical owner
table assigns its first symbol to the team. Setup and the final guard occur once. -/
theorem ticks_physicalCostAt (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ)
    (blocks b h K s : ℕ) (axis : Fin (n+1)) :
    ticks l owner (physicalCostAt l blocks b h K s axis) =
      TeamRowPrepare.setup.slots + teamClock (fun u : Fin l.d => owner u.val) l.teamID
        (TeamRowPrepare.prepare.slots+5) (physicalRoleTicks blocks b h K s axis) + 1 := by
  rw [ticks,linear_teamClock]
  simp only [physicalCostAt,roleAt_pair]

/-- Changing from the dispatch alphabet to the schedule's equal alphabet gives
the exact clock used by `checkedTeamTicks_le_sq` and its eventual exterior bound. -/
theorem ticks_at_scheduled_alphabet (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ)
    (blocks b h K s : ℕ) (axis : Fin (n+1)) (alphabet : l.d = d) :
    ticks l owner (physicalCostAt l blocks b h K s axis) =
      ticks l owner (roleAt (physicalRoleTicks blocks b h K s axis : Fin d → Fin d → ℕ)) := by
  subst d
  rfl

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedPhysicalRoles.lean
section

/-! # Genuine native role histories for every physical row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.Owned Scatter Padding.Banks TeamRowSources Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}

/-- The two possible verified native role histories on a directed symbol row. -/
inductive PhysicalStages (A : Data n l.d blocks b h K s) (power actual : ℕ)
    (pub : Arg → Word w) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) :
    Fin l.d × Fin l.d → Prop
  | strict (p : Symbols l.d) (high : Bool) (out : ℕ)
      (ready : SideReady (A.packet p high (l.view (key (oriented p high))) (l.crossing (key (oriented p high))))
        (A.side power l.header out) pub (source l power n) r m)
      (result : StrictReturn (A.packet p high (l.view (key (oriented p high))) (l.crossing (key (oriented p high))))
        (A.side power l.header out) (source l power n) actual r m t mt) : PhysicalStages A power actual pub r m t mt
        (oriented p high)
  | diagonal (g : Fin l.d)
      (verified : LocalRow.Return h actual (LocalRow.head (rowLayout A l power) n b h K s)
        (readings r) (readings (A.rowMem g g (l.view (key (g,g))) (l.crossing (key (g,g))) m))
        (subtotals itemRow (crossCount b s A.select) A.axis (Sym2.mk g g)) (.ofWords t mt)) :
        PhysicalStages A power actual pub r m t mt (g,g)

/-- The native return carries the real bank writes, source preservation, all
three loop cursors, and the concrete scatter/checker stages. -/
structure PhysicalReturn (A : Data n l.d blocks b h K s) (power actual : ℕ)
    (pub : Arg → Word w) (v : Fin l.d × Fin l.d) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  vertex : readings t 7 = readings r 7 + (if v.1 = v.2 then 0 else 3*strictVertices n l.d blocks)
  cursor : readings t 22 = key v
  bound : readings t 23 = l.d*l.d
  sourceWords : ∀ x ∈ source l power n, mt x = m x
  bankWords : ∀ x, A.BankWord x → mt x = A.rowMem v.1 v.2 (l.view (key v)) (l.crossing (key v)) m x
  stages : PhysicalStages A power actual pub r m t mt v

variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {original m : Memory w}

private theorem strict_ne (p : Symbols l.d) (high : Bool) : (oriented p high).1 ≠ (oriented p high).2 := by
  cases high
  · exact p.property.ne
  · exact p.property.ne'

private theorem strictTape (A : Data n l.d blocks b h K s) (p : Symbols l.d) (high : Bool) :
    let v := oriented p high
    let q := key v
    A.privateTapeAt l q = rowChoices packetTrialValid (A.packet p high (l.view q) (l.crossing q)).choices := by
  intro v q
  have hq : q < l.d*l.d := (finProdFinEquiv v).isLt
  have pair : pairAt l.d ⟨q,hq⟩ = v := finProdFinEquiv.symm_apply_apply v
  rw [Data.privateTapeAt,dite_eq_left hq,pair,Data.privateRowBits]
  cases high
  · exact dite_eq_left p.property
  · simp only [v,oriented,ite_true,Prod.fst_swap,Prod.snd_swap,Prod.swap_swap,
      dite_eq_right (not_lt_of_ge p.property.le),dite_eq_left p.property]

private theorem strictBank (A : Data n l.d blocks b h K s) (p : Symbols l.d) (high : Bool)
    (sel cross : ℕ) (m : Memory w) :
    A.rowMem (oriented p high).1 (oriented p high).2 sel cross m = A.strictMem p high sel cross m := by
  cases high
  · exact dite_eq_left p.property
  · simp only [Data.rowMem,oriented,ite_true,Prod.fst_swap,Prod.snd_swap,
      dite_eq_right (not_lt_of_ge p.property.le),dite_eq_left p.property]

/-- Execute an authentic strict row starting from the actual prepared registers and resident delivered streams. -/
theorem PhysicalSetup.strictRun (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (p : Symbols l.d) (high : Bool) (owned : owner (oriented p high).1 = l.teamID)
    (r : Bank w) (same : ∀ x ∈ source l power n, m x = original x)
    (output : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key (oriented p high)))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m)) :
    let v := oriented p high
    let q := key v
    TraceRun pub mac (strictRole n b h K s) r m (A.privateTapeAt l q) (physicalCostAt l blocks b h K s A.axis q)
      (PhysicalReturn A power actual pub v r m) := by
  intro v q
  let out := base+3*vertexPrefix l (wordOwner owner) n blocks q
  have before : base ≤ out := Nat.le_add_right ..
  have room := P.strictRoom p high owned
  have ready := strict_ready P.seed P.allocation p high r out output before room same prep
    (P.selectorWords p high owned) (P.crossingWords p high owned)
  have dir (x : ℕ) (hx : x ∈ source l power n) : x < out ∨ out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ x := by
    rcases P.allocation.outside hx with low | hi
    · have packet : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
      have single : A.singleBase ≤ base := (Nat.le_add_right ..).trans P.allocation.orderSingles
      exact Or.inl (low.trans_le (packet.trans (single.trans before)))
    · exact Or.inr (room.trans hi)
  have run := strictRole_run (mac := mac) (A.packet p high (l.view q) (l.crossing q)) (A.side power l.header out) r m ready
    actual claimed rows (P.image.transfer same) P.checker P.labelsFit P.packetFit P.capFit P.authentic dir P.checkSafe
  rw [strictTape A p high,physicalCostAt_strict l A rfl p high (l.view q) (l.crossing q) power l.header out]
  apply run.mono le_rfl
  intro t mt ht
  have vertex : readings t 7 = out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) := ht.vertex
  obtain ⟨u,mu,side,verified⟩ := ht.stages
  refine ⟨?_,ht.cursors.1.trans prep.cursor,ht.cursors.2.trans prep.bound,ht.source,?_,.strict p high out ready ht⟩
  · rw [ite_eq_right (strict_ne p high),output,vertex]
    simp only [strictVertices,out,q,v,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  · intro x hx
    rw [strictBank A p high]
    exact (Fin.ext (verified.outside x (checker_bank_protected A power l.header actual claimed _
      P.checker P.afterScratch x hx))).trans (A.strictSide_words p high _ _ power l.header out ready side x hx)

/-- Execute the one-family diagonal callback, using the empty common crossing stream and the local private bits. -/
theorem PhysicalSetup.diagonalRun (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (g : Fin l.d) (r : Bank w) (same : ∀ x ∈ source l power n, m x = original x)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m)) :
    let q := key (g,g)
    TraceRun pub mac (diagonalRole n b h K s) r m (A.privateTapeAt l q) (physicalCostAt l blocks b h K s A.axis q)
      (PhysicalReturn A power actual pub (g,g) r m) := by
  intro q
  have room : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have run := diagonalRole_dispatch_framed mac P.seed P.allocation g r room same prep P.image P.authentic
    P.checker P.labelsFit P.capFit P.afterScratch P.checkSafe
  rw [physicalCostAt_diagonal l A rfl g (l.view q) (l.crossing q)]
  apply run.mono le_rfl
  rintro t mt ⟨⟨vertex,cursor,bound,_,bank,src⟩,checked⟩
  exact ⟨by simpa only [ite_true,Nat.add_zero] using vertex,cursor,bound,src,bank,.diagonal g checked⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedPhysicalRun.lean
section

/-! # Native execution of every owned row and publication of the verified banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.Owned Scatter Padding.Banks TeamRowSources Tally
open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
variable {A : Data n l.d blocks b h K s} {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
variable {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {pub : Arg → Word w} {original m : Memory w}

/-- Choose the physical role by the two actual symbols returned by the native preparation. -/
theorem PhysicalSetup.roleRun (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (v : Fin l.d × Fin l.d) (owned : owner v.1 = l.teamID)
    (r : Bank w) (same : ∀ x ∈ source l power n, m x = original x)
    (output : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key v) (.ofWords r m)) :
    TraceRun pub mac (if v.1 = v.2 then diagonalRole n b h K s else strictRole n b h K s) r m
      (A.privateTapeAt l (key v)) (physicalCostAt l blocks b h K s A.axis (key v))
      (PhysicalReturn A power actual pub v r m) := by
  rcases v with ⟨a,e⟩
  change TraceRun pub mac (if a = e then _ else _) _ _ _ _ _
  rcases lt_trichotomy a e with lo | eq | hi
  · rw [ite_eq_right lo.ne]
    exact P.strictRun mac ⟨(a,e),lo⟩ false owned r same output prep
  · subst e
    rw [ite_eq_left rfl]
    exact P.diagonalRun mac a r same prep
  · rw [ite_eq_right hi.ne']
    exact P.strictRun mac ⟨(e,a),hi⟩ true owned r same output prep

/-- Native completion carries the real vertex count, every local packet and singleton read,
and the preserved source words. The pre-publication memory is the genuine return of the row scan. -/
structure PhysicalCompletion (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ)
    (power base : ℕ) (original : Memory w) (J : ℕ → Memory w → Prop) (t : Bank w) (mt : Memory w) : Prop where
  vertex : readings t 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)
  views : ∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1 = l.teamID → A.Holds mt x
  count : readings mt (l.frame+46) = vertexPrefix l (wordOwner owner) n blocks (l.d*l.d)
  sourceWords : ∀ a ∈ source l power n, a ≠ l.frame+46 → mt a = original a
  publication : ∃ pre : Memory w, J (l.d*l.d) pre ∧ mt = publishVertexCount pre l.frame
    (vertexPrefix l (wordOwner owner) n blocks (l.d*l.d))

/-- Execute the complete native program. An additional property of the returned memory
can be propagated by inspecting its genuine scatter and checker histories on each owned row. -/
theorem PhysicalSetup.physical_run_induction (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (J : ℕ → Memory w → Prop) (start : J 0 original)
    (skip : ∀ v : Fin l.d × Fin l.d, owner v.1 ≠ l.teamID → ∀ mu, J (key v) mu → J (key v+1) mu)
    (step : ∀ v : Fin l.d × Fin l.d, owner v.1 = l.teamID → ∀ u mu t mt,
      J (key v) mu → readings u 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v) →
      PhysicalStages A power actual pub u mu t mt v → J (key v+1) mt) :
    TraceRun pub mac (ownedGroups n b h K s) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      (4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11))
      (PhysicalCompletion A owner power base original J) := by
  let I (q : ℕ) (mu : Memory w) := (∀ a ∈ source l power n, mu a = original a) ∧ A.Past (l := l) owner q mu ∧ J q mu
  have first : I 0 original := ⟨fun _ _ => rfl,A.past_zero owner original,start⟩
  have inventory (q : ℕ) (mu : Memory w) (hi : I q mu) := P.inventory hi.1
  have pairKey (q : Fin (l.d*l.d)) : key (pairAt l.d q) = q.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
  have ownerEq (q : Fin (l.d*l.d)) : wordOwner owner (q.val/l.d) = owner (pairAt l.d q).1 := by
    have digit := (key_digits (pairAt l.d q)).1
    rw [pairKey q] at digit
    rw [digit,wordOwner,dite_eq_left (pairAt l.d q).1.isLt]
  have miss (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) ≠ l.teamID)
      (mu : Memory w) (hi : I q mu) : I (q+1) mu := by
    let f : Fin (l.d*l.d) := ⟨q,hq⟩
    have foreign : owner (pairAt l.d f).1 ≠ l.teamID := (ownerEq f) ▸ ho
    have old : J (key (pairAt l.d f)) mu := (pairKey f).symm ▸ hi.2.2
    have vk : key (pairAt l.d f) = q := pairKey f
    exact ⟨hi.1,Data.Past.skip f hi.2.1 foreign,by simpa only [vk] using skip _ foreign mu old⟩
  have visit (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) = l.teamID)
      (u : Bank w) (mu : Memory w) (hi : I q mu)
      (output : readings u 7 = base+3*vertexPrefix l (wordOwner owner) n blocks q)
      (prep : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) :
      TraceRun pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s) u mu
        (A.privateTapeAt l q) (physicalCostAt l blocks b h K s A.axis q) (fun t mt =>
          I (q+1) mt ∧ readings t 7 = readings u 7+(if q/l.d = q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
          readings t 22 = q ∧ readings t 23 = l.d*l.d) := by
    let f : Fin (l.d*l.d) := ⟨q,hq⟩
    let v := pairAt l.d f
    have vk : key v = q := pairKey f
    have owned : owner v.1 = l.teamID := (ownerEq f) ▸ ho
    have digits := key_digits v
    rw [vk] at digits
    have eq : (q/l.d = q%l.d) ↔ (v.1 = v.2) := by rw [digits.1,digits.2]; exact ⟨Fin.ext,congrArg Fin.val⟩
    have branch {α : Type} (x y : α) : (if q/l.d = q%l.d then x else y) = (if v.1 = v.2 then x else y) := by
      by_cases hd : q/l.d = q%l.d
      · simp only [ite_eq_left hd,ite_eq_left (eq.mp hd)]
      · simp only [ite_eq_right hd,ite_eq_right (fun hv => hd (eq.mpr hv))]
    have output' : readings u 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v) := vk.symm ▸ output
    have run := P.roleRun mac v owned u hi.1 output' (vk.symm ▸ prep)
    rw [branch,branch]
    rw [vk] at run
    apply run.mono le_rfl
    intro t mt ret
    have next : A.Past (l := l) owner (q+1) mt := P.past_step f hi.2.1 (by simpa only [vk] using ret.bankWords)
    exact ⟨⟨fun x hx => (ret.sourceWords x hx).trans (hi.1 x hx),next,
      by simpa only [vk] using step v owned u mu t mt (vk.symm ▸ hi.2.2) output' ret.stages⟩,
      ret.vertex,ret.cursor.trans vk,ret.bound⟩
  have run := ownedGroups_run pub mac n blocks b h K s l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)
    (A.privateTapeAt l) I base r original P.fits P.seed.frame first inventory miss visit
  apply run.mono le_rfl
  rintro t mt ⟨vertex,pre,hi,published⟩
  obtain ⟨views,count,src⟩ := P.publish_readback hi.2.1 hi.1 published
  exact ⟨vertex,views,count,src,pre,hi.2.2,published⟩

/-- All owned row inputs are correct in the final returned memory of the assembled native evaluator. -/
theorem ownedGroups_physical_run (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) :
    TraceRun pub mac (ownedGroups n b h K s) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      (4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11))
      (PhysicalCompletion A owner power base original (fun _ _ => True)) :=
  P.physical_run_induction mac r (fun _ _ => True) trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeTripleStages.lean
section

/-! # Directory progress at the genuine allocated row endpoints -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA RoutingISA.OwnedStages

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {original m mt : Memory w} {r t : Bank w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)
include P

/-- Each concrete callback of the allocated scanner extends the full chronological
triple column. Separation from previous triples follows from the actual bank,
checker and cursor allocation and does not require them in the immutable inputs. -/
theorem stage (v : Fin l.d × Fin l.d) (owned : owner v.1 = l.teamID)
    (cursor : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (old : Past (l := l) A owner base (key v) m)
    (done : PhysicalStages A power actual pub r m t mt v) : Past (l := l) A owner base (key v+1) mt := by
  cases done with
  | strict p high out ready result =>
    let q := finProdFinEquiv (oriented p high)
    have atPair : pairAt l.d q = oriented p high := finProdFinEquiv.symm_apply_apply _
    have actualCursor : out = base+3*vertexPrefix l (wordOwner owner) n blocks q.val :=
      ready.output.symm.trans cursor
    let D := A.packet p high (l.view q.val) (l.crossing q.val)
    let S := A.side power l.header out
    have subtotal : actual+(n+1) ≤ A.packetBase := P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)
    have packets : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
    have singles : A.singleBase ≤ base := (Nat.le_add_right ..).trans P.allocation.orderSingles
    have room : base ≤ out := actualCursor ▸ Nat.le_add_right ..
    apply old.strict q p high atPair (atPair ▸ owned)
    · intro x lo hi
      exact P.strict_directory_word p high _ _ out ready result lo (hi.trans_eq actualCursor.symm)
    · rw [← actualCursor]
      exact strict_stored D S ready result (subtotal.trans (packets.trans (singles.trans room)))
        (P.afterScratch.trans (singles.trans room))
  | diagonal g verified =>
    let q := finProdFinEquiv (g,g)
    have atPair : pairAt l.d q = (g,g) := finProdFinEquiv.symm_apply_apply _
    apply old.diagonal q (by rw [atPair])
    intro x lo _
    exact diagonalRole_directory g (l.view q.val) (l.crossing q.val) P.allocation P.checker P.afterScratch verified lo

/-- Every actual strict or diagonal callback keeps all words beyond the reserved
vertex column. A fixed deck placed there survives both scatters and the two
temporary arrays of the local declaration verifier. -/
theorem stage_above (v : Fin l.d × Fin l.d) (owned : owner v.1 = l.teamID)
    (cursor : readings r 7 = base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
    (done : PhysicalStages A power actual pub r m t mt v) (a : ℕ) (upper : stop ≤ a) : mt a=m a := by
  have finalRoom : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have singleRoom := P.allocation.orderSingles.trans (finalRoom.trans upper)
  have singles : A.singleBase ≤ a := (Nat.le_add_right ..).trans singleRoom
  have subtotal : actual+(n+1) ≤ A.packetBase := P.checker.beforeClaim.trans ((Nat.le_add_right ..).trans P.checker.beforeBank)
  have packets : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
  cases done with
  | strict p high out ready ret =>
    let q := key (oriented p high)
    let D := A.packet p high (l.view q) (l.crossing q)
    let S := A.side power l.header out
    have outEq : out=base+3*vertexPrefix l (wordOwner owner) n blocks q := ready.output.symm.trans cursor
    have ends : out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ a := by
      rw [outEq]
      exact (P.strictRoom p high owned).trans upper
    obtain ⟨u,mu,side,check⟩ := ret.stages
    have above := OwnedVertex.rowImage_above (blocks := blocks) A.axis p high A.packetBase
      (bankWidth n b h K s) (selectorWidth n K h) out (readings (scattered D S m)) (Physical.Owned.packetTrials n l.d blocks)
    dsimp only at above
    rw [OwnedVertex.rowImage_cursor,OwnedVertex.selectedPrefix_end] at above
    have unchanged := scattered_after_singletons D S m a ready.stride.ge ready.packetsBeforeSingletons singleRoom
    exact Fin.ext ((check.outside a ⟨.inr (subtotal.trans (packets.trans singles)),.inr (P.afterScratch.trans singles)⟩).trans
      ((congrFun side.image a).trans ((above a ends).trans (congrArg Fin.val unchanged))))
  | diagonal g verified =>
    exact diagonalRole_directory g _ _ P.allocation P.checker P.afterScratch verified (finalRoom.trans upper)

/-- The machine-word count slot precedes the whole vertex directory in this
actual physical setup. -/
theorem frame_before : l.frame+46 < base := by
  have h₁ := P.allocation.frame
  have h₂ := P.allocation.orderPackets
  have h₃ := P.allocation.orderSingles
  omega

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeTripleStrictInverse.lean
section

/-! # Chronological directory and memory effects of every returning strict role -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA RoutingISA.OwnedStages
open scoped Classical

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original m mt : Memory w} {r t : Bank w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

/-- The actual per-row postcondition needed to invert the complete program's
native loop. Its ordinal, limit, and triple cursor are all true register words. -/
structure StepReturn (A : Data n l.d blocks b h K s) (owner : Fin l.d → ℕ) (power base stop : ℕ)
    (v : Fin l.d × Fin l.d) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  next : Past (l := l) A owner base (key v+1) mt
  sourceWords : ∀ a ∈ source l power n, mt a=m a
  above : ∀ a, stop ≤ a → mt a=m a
  vertex : readings t 7=readings r 7+(if v.1=v.2 then 0 else 3*strictVertices n l.d blocks)
  cursor : readings t 22=key v
  bound : readings t 23=l.d*l.d

include P in
/-- Any successful strict role reads the public selector of the input packet
and appends precisely its owned vertices. The field deck and all previous
triple records survive arbitrary successful private choices. -/
theorem strict_step_sound (p : Symbols l.d) (high : Bool) (own : owner (oriented p high).1=l.teamID)
    (same : ∀ a ∈ source l power n, m a=original a)
    (old : Past (l := l) A owner base (key (oriented p high)) m)
    (cursor : readings r 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key (oriented p high)))
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m))
    {es} (run : Runs pub mac (strictRole n b h K s) r m es t mt) :
    StepReturn A owner power base stop (oriented p high) r m t mt := by
  let q := finProdFinEquiv (oriented p high)
  let out := base+3*vertexPrefix l (wordOwner owner) n blocks q.val
  let D := A.packet p high (l.view q.val) (l.crossing q.val)
  let S := A.side power l.header out
  have before : base ≤ out := Nat.le_add_right ..
  have room := P.strictRoom p high own
  have ready := strict_ready P.seed P.allocation p high r out cursor before room same prep (P.selectorWords p high own) (P.crossingWords p high own)
  have singleEnd := P.allocation.orderSingles
  have singles : A.singleBase ≤ base := (Nat.le_add_right ..).trans singleEnd
  have packets : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans P.allocation.orderPackets
  have subtotal : actual+(n+1) ≤ base := P.checker.beforeClaim.trans
    ((Nat.le_add_right ..).trans (P.checker.beforeBank.trans (packets.trans singles)))
  have scratch := P.afterScratch.trans singles
  have separated (a : ℕ) (ha : a ∈ source l power n) : a < out ∨ out+(2*blocks*(l.d.choose 2)^n)*(3*2^n) ≤ a := by
    exact (P.allocation.outside ha).elim (fun lo => .inl (lo.trans_le (packets.trans (singles.trans before))))
      (fun hi => .inr (room.trans hi))
  obtain ⟨x,z,_,entered,ret,_⟩ := strict_return_sound D S ready actual claimed rows (P.image.transfer same)
    P.checker P.labelsFit P.packetFit P.capFit separated P.checkSafe run
  let E := D.withWords x z
  have atRole : pairAt l.d q=oriented p high := finProdFinEquiv.symm_apply_apply _
  have records := strict_stored E S entered ret (subtotal.trans before) (scratch.trans before)
  have more : Past (l := l) A owner base (q.val+1) mt := by
    apply old.strict q p high atRole (atRole ▸ own)
    · intro a lo hi
      exact ret.directory_word entered a (singleEnd.trans lo) hi (subtotal.trans lo) (scratch.trans lo)
    · intro j
      have hit := records ⟨j.val,by simpa only [List.length_map,E,PacketRowData.withWords,D,Data.packet] using j.isLt⟩
      simp only [List.getElem_map] at hit ⊢
      exact hit
  have diff : (oriented p high).1≠(oriented p high).2 := by cases high <;> first | exact p.property.ne | exact p.property.ne'
  refine ⟨more,ret.source,?_,?_,ret.cursors.1.trans prep.cursor,ret.cursors.2.trans prep.bound⟩
  · intro a top
    have baseLe : base≤a := (before.trans ((Nat.le_add_right ..).trans room)).trans top
    obtain ⟨u,mu,side,check⟩ := ret.stages
    have upper := OwnedVertex.rowImage_above (blocks := blocks) A.axis p high A.packetBase
      (bankWidth n b h K s) (selectorWidth n K h) out (readings (scattered E S m)) (packetTrials n l.d blocks)
    dsimp only at upper
    rw [OwnedVertex.rowImage_cursor,OwnedVertex.selectedPrefix_end] at upper
    have scatter := scattered_after_singletons E S m a entered.stride.ge entered.packetsBeforeSingletons (singleEnd.trans baseLe)
    exact Fin.ext ((check.outside a ⟨.inr (subtotal.trans baseLe),.inr (scratch.trans baseLe)⟩).trans
      ((congrFun side.image a).trans ((upper a (room.trans top)).trans (congrArg Fin.val scatter))))
  · rw [ite_eq_right diff,cursor,ret.vertex]
    change out+(2*blocks*(l.d.choose 2)^n)*(3*2^n)=out+3*strictVertices n l.d blocks
    unfold strictVertices
    ring

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockLocalRoles.lean
section

/-! # The native clock of arbitrary local row returns

A different team may reject its own row. The local bound follows from
the actual scatter trace and this row's checked words alone.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube BorderVNP.Cube.Tally Physical Physical.Owned Scatter TeamRows TeamRowClock
open Padding.Banks TeamRowSources RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM DiagonalResidueRAM

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem returning_test_cost {c : Code} {regs m es t mt} {ticks : ℕ} {ok : Prop} {P : NatState → Prop}
    (checked : TestRun pub mac c regs m ticks ok P) (det : c.deterministic=true)
    (run : Runs pub mac c regs m es t mt) : traceCost es ≤ ticks := by
  obtain ⟨fs,u,mu,other,bound,_⟩ := checked.complete (checked.sound run).1
  rw [(run.unique_of_deterministic det other).1]
  exact bound

/-- Arbitrary returned strict role, including both differently owned
endpoint views. No assumption is made on any unvisited declaration row. -/
theorem strictRole_return_cost (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    {r m es t mt} {src : Set ℕ} (ready : SideReady D A pub src r m) (actual claimed : ℕ)
    (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    (input : CheckImage (OwnedStages.layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (OwnedStages.layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w)
    (separate : ∀ x ∈ src, x<A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ x)
    (run : Runs pub mac (strictRole n b h K s) r m es t mt) :
    traceCost es ≤ physicalRoleTicks blocks b h K s D.axis
      (TeamRowSources.oriented D.pair D.high).1 (TeamRowSources.oriented D.pair D.high).2 := by
  obtain ⟨gs,u,mu,hs,rfl,side,check⟩ := CellDispatch.seq_split run
  obtain ⟨_,_,_,_,_,sideCap,_⟩ := strictSide_recover D A pub mac src r m ready side
  obtain ⟨v,z,stored⟩ := strict_check_words D A actual claimed rows ready input space separate side
  have test := LocalRow.strictChecked_run pub mac u mu (v.layout d blocks b h) D.axis D.pair b h K s
    v.actual v.claimed D.select rows z.loaded z.actual z.claimed z.table z.space rfl labels packets cap
    stored z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right
  have cost := returning_test_cost test (LocalRow.strictChecked_deterministic ..) check
  rw [strictRole_ticks D A]
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add sideCap cost)

/-- Returning repeated-symbol role, using only the actual singleton bank
and the checker's own computed subtotals. -/
theorem diagonalRole_return_cost {l : TeamRowPrepare.Layout} (A : Padding.Banks.Data n l.d blocks b h K s)
    (power actual claimed : ℕ) (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ) (g : Fin l.d) {r m es t mt}
    (ready : DiagonalReady A l power g pub r m)
    (protection : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n))
    (input : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows m)
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (labels : l.d^(n+1) ≤ 2^w) (cap : declarationCap n l.d blocks b h s < 2^w)
    (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) :
    traceCost es ≤ physicalRoleTicks blocks b h K s A.axis g g := by
  let key := TeamRowSources.key (g,g)
  let D := A.single g g (l.view key) (l.crossing key)
  let L := rowLayout A l power
  obtain ⟨gs,u,mu,hs,rfl,stage,checker⟩ := CellDispatch.seq_split run
  have hist := singleStage_recover pub mac L D (source l power n) r m
    ready.entry ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room.frameFit ready.room.keys ready.room.allocation stage
  let recovered := D.withTape (ChoiceTape.extend (gs.flatMap TeamRAM.Event.choices))
  have after : mu=(recovered.before m (singlePairTrials n l.d)).2 := hist.2.2.2.2.2
  have prepared := D.prepared_withTape (ChoiceTape.extend (gs.flatMap TeamRAM.Event.choices)) m ready.prepared
  have same x (hx : x ∈ source l power n) : mu x=m x :=
    (congrFun after x).trans (recovered.before_source m prepared _ x hx)
  have im := input.transfer same
  have en := ready.entry.keep hist.2.2.1
  have test := LocalRow.diagonalChecked_run pub mac u mu L A.axis g b h K s actual claimed A.select rows
    (protection.loaded ready.loaded same) im.actualAt im.claimedAt im.table space rfl labels cap
    en.zero en.one en.axis en.left en.right
  have cost := returning_test_cost test (LocalRow.diagonalChecked_deterministic ..) checker
  have eq := TeamRows.physicalCostAt_diagonal l A rfl g (l.view key) (l.crossing key)
  rw [TeamRows.physicalCostAt_key l blocks b h K s A.axis rfl (g,g)] at eq
  rw [eq]
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hist.2.1 cost)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
