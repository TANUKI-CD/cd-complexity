-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeISAOwnedScan
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.PrivatePlacementProof

-- OAI/Computability/BorderVNP/CubeISAHeaderInstall.lean
section

/-! # Native installation of the static cube header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Retain the coordinate width and initialize the row-width computation. -/
def nextWidth : Code := .block [.copy 31 46,.binary .add 45 33 1]

/-- The fixed installation fragment reads the primary frame, calculates both
binary widths and the packet volume, then writes the thirteen consecutive cells. -/
def install (n bits : ℕ) : Code := .seq setup (.seq (volumeCode n bits)
  (.seq HeaderInstall.width (.seq nextWidth (.seq HeaderInstall.width
  (.seq (.copy 32 46) (pushWords columns))))))

/-- Opcode tick allowance, including every loop test in both binary-width computations. -/
def Inputs.cost (l : Inputs) (n bits : ℕ) : ℕ :=
  95+n+bits+4*Nat.clog 2 l.a+4*Nat.clog 2 (l.cap+1)

/-- Static installation has a unique physical execution. -/
theorem install_deterministic (n bits : ℕ) : (install n bits).deterministic = true := by
  simp only [install,volumeCode,Code.deterministic,repeatOp_deterministic,HeaderInstall.width_deterministic,
    show setup.deterministic = true by decide,show nextWidth.deterministic = true by decide,
    show (pushWords columns).deterministic = true by decide,Bool.and_true]

private theorem outsideWidth (r : Reg) (h : r.val ≤ 33) : r.val < 45 ∨ 50 < r.val := Or.inl (by omega)

/-- The unique native initializer installs exactly the specified memory image on every
fitting input, regardless of the initial register bank or initial header contents. -/
theorem install_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (loaded : l.Loaded (readings pub) (readings m))
    (fit : l.Fits w n bits (readings pub 0)) :
    BoundedRun pub mac (install n bits) s m (l.cost n bits) (fun z => z.mem = l.image n bits (readings m)) := by
  have hw : 2 < 2^w := by have h := fit.primary; omega
  let cw := Nat.clog 2 l.a
  let rw := Nat.clog 2 (l.cap+1)
  have cost : l.cost n bits = setup.slots + (((n+1)+(bits+1)) + ((12+4*cw) +
      (2 + ((12+4*rw) + (1+27))))) := by
    change 95+n+bits+4*cw+4*rw = 39+_
    omega
  rw [cost]
  apply (setup_run pub mac s m l loaded fit).seq
  rintro t mt ⟨st,h40,h36,h27,h45,m0⟩
  apply (volumeCode_run pub mac t mt l fit h40 h36 h27).seq
  rintro u mu ⟨vol,keep,m1⟩
  have su := st.congr (fun j hj j27 _ _ => keep j j27 (by intro h; subst j; contradiction))
  have a : readings u 45 = l.a := (keep 45 (by decide) (by decide)).trans h45
  have run := HeaderInstall.width_run pub mac u mu hw
  rw [a] at run
  apply run.seq
  rintro v mv ⟨width1,keepMem,keepRegs⟩
  have sv := su.congr (fun j hj _ _ _ => keepRegs j (outsideWidth _ hj))
  have v27 := (keepRegs 27 (by decide)).trans vol
  have v46 : readings v 46 = cw := width1
  have vc : readings v 33 = l.cap := sv.cap
  have vone : readings v 1 = 1 := sv.one
  have room : nextWidth.fixedSafe w (readings pub) (.ofWords v mv) := by
    simpa (config := {decide := true}) [nextWidth,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOpFits,NatState.ofWords,vc,vone] using fit.cap
  apply (Code.runFixed nextWidth pub mac v mv room).seq
  rintro aBank aMem he
  let vv := (nextWidth.fixedEval (readings pub) (.ofWords v mv)).reg
  have ha : readings aBank = vv := congrArg NatState.reg he
  have am : readings aMem = readings mv := congrArg NatState.mem he
  have k (j : Reg) (h31 : j ≠ 31) (h45 : j ≠ 45) : readings aBank j = readings v j := by
    simp [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,h31,h45]
  have sa := sv.congr (fun j hj _ h31 _ => k j h31 (by intro h; subst j; contradiction))
  have a27 := (k 27 (by decide) (by decide)).trans v27
  have a31 : readings aBank 31 = cw := by
    simp (config := {decide := true}) [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,v46]
  have a45 : readings aBank 45 = l.cap+1 := by
    simp (config := {decide := true}) [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,vc,vone]
  have w2 := HeaderInstall.width_run pub mac aBank aMem hw
  rw [a45] at w2
  apply w2.seq
  rintro b mb ⟨width2,km,kr⟩
  have sb := sa.congr (fun j hj _ _ _ => kr j (outsideWidth _ hj))
  have b27 := (kr 27 (by decide)).trans a27
  have b31 := (kr 31 (by decide)).trans a31
  apply (Code.runFixed (.copy 32 46) pub mac b mb trivial).seq
  rintro c mc hc
  have cr : readings c = Function.update (readings b) 32 (readings b 46) := congrArg NatState.reg hc
  have cm : readings mc = readings mb := congrArg NatState.mem hc
  have kc (j : Reg) (j32 : j ≠ 32) : readings c j = readings b j := by simp [cr,j32]
  have sc := sb.congr (fun j _ _ _ j32 => kc j j32)
  have c32 : readings c 32 = rw := by rw [cr,Function.update_self]; exact width2
  have final := write_run pub mac c mc l fit sc ((kc 27 (by decide)).trans b27)
    ((kc 31 (by decide)).trans b31) c32
  have eq : readings mc = readings m := cm.trans (km.trans (am.trans (keepMem.trans (m1.trans m0))))
  simpa only [eq] using final

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PrivatePlacementBank.lean
section

/-! # Separation of supplied inputs and staged private metadata in each cell

The original description records follow the complete supplied region. Their order inside
a cell is the order of the public original-site indices. No metadata bit has to be
interpreted as a live algebraic input to obtain its physical address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Function
open scoped Classical

variable {A : Type*} [Fintype A] {entries cells M : ℕ}

/-- Concatenated public numbering, with the bounded IDs of genuine supplied words
before every original private metadata row. -/
def numbered (id : A ↪ Fin M) : (A ⊕ Fin entries) ↪ ℕ where
  toFun := Sum.elim (fun a => (id a).val) (fun j => M+j.val)
  inj' := by
    rintro (a|i) (b|j) h
    · exact congrArg Sum.inl (id.injective (Fin.ext h))
    · change (id a).val = M+j.val at h; have := (id a).isLt; omega
    · change M+i.val = (id b).val at h; have := (id b).isLt; omega
    · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))

omit [Fintype A] in
private theorem numbered_left (id : A ↪ Fin M) (a : A) :
    numbered (entries := entries) id (.inl a) = (id a).val := rfl

omit [Fintype A] in
private theorem numbered_right (id : A ↪ Fin M) (j : Fin entries) :
    numbered id (.inr j) = M+j.val := rfl

variable (supplyCell : A → Fin cells) (originalCell : Fin entries → Fin cells)
    (id : A ↪ Fin M) (width : A → ℕ) (desc : ℕ)

/-- Supplied bit displacements are identical after appending the metadata suffix. -/
theorem base_supplied (a : A) :
    DataSlabs.base (Sum.elim supplyCell originalCell) (numbered id) (Sum.elim width (fun _ => desc)) (.inl a) =
      DataSlabs.base supplyCell (id.trans Fin.valEmbedding) width a := by
  simp only [DataSlabs.base,CellSlabs.start,Fintype.sum_sum_type,numbered_left,numbered_right,
    Sum.elim_inl,Sum.elim_inr,Embedding.trans_apply,Fin.valEmbedding_apply]
  have no (j : Fin entries) : ¬M+j.val < (id a).val := by have := (id a).isLt; omega
  simp only [no,ite_false,Finset.sum_const_zero,Nat.add_zero]
  apply Finset.sum_congr rfl
  intro x _; by_cases h : supplyCell x = supplyCell a <;> split_ifs <;> simp_all

/-- The starting offset of a private metadata row is the complete supplied width
plus exactly the increments written by the native per-cell counter. -/
theorem base_private (old : ℕ → ℕ) (owners : ∀ i : Fin entries, old i.val = (originalCell i).val)
    (i : Fin entries) :
    DataSlabs.base (Sum.elim supplyCell originalCell) (numbered id) (Sum.elim width (fun _ => desc)) (.inr i) =
      DataSlabs.size supplyCell width (originalCell i) +
        RoutingISA.PrivatePlacement.prefixCounts old desc i.val (originalCell i).val := by
  simp only [DataSlabs.base,CellSlabs.start,Fintype.sum_sum_type,numbered_left,numbered_right,
    Sum.elim_inl,Sum.elim_inr, Nat.add_lt_add_iff_left,DataSlabs.size]
  have first (a : A) : (id a).val < M+i.val := by have := (id a).isLt; omega
  simp only [first,ite_true]
  apply congrArg (_ + ·)
  have owner (j : Fin entries) : originalCell j = originalCell i ↔ old j.val = (originalCell i).val :=
    (Fin.ext_iff).trans (by rw [owners])
  simp only [owner,RoutingISA.PrivatePlacement.prefixCounts]
  let f := fun j : ℕ => if j < i.val then (if old j = (originalCell i).val then desc else 0) else 0
  change (∑ j : Fin entries, f j.val) = _
  rw [Fin.sum_univ_eq_sum_range f]
  calc
    _ = ∑ j ∈ Finset.range i.val, f j := (Finset.sum_subset (Finset.range_mono i.isLt.le) (by
      intro j _ hj
      simp only [Finset.mem_range] at hj
      simp [f,hj])).symm
    _ = _ := Finset.sum_congr rfl fun j hj => by simp [f, Finset.mem_range.mp hj]

/-- The metadata table produced by the native prefix pass and the live supplied-slot
table together realize an injective compact placement in the combined physical cell bank. -/
def placement {d : Layout} (pp lp : ℕ → ℕ × ℕ)
    (oldCell : Fin d.entries → Fin cells) (old : ℕ → ℕ)
    (owners : ∀ j : Fin d.entries, old j.val = (oldCell j).val)
    (live : (Fin d.teams × Fin d.sites) ↪ A) (liveWidth : ∀ k, width (live k) = d.block)
    (privateRows : ∀ j : Fin d.entries, pp j.val = ((oldCell j).val,
      DataSlabs.size supplyCell width (oldCell j) +
        RoutingISA.PrivatePlacement.prefixCounts old d.description j.val (oldCell j).val))
    (liveRows : ∀ k : Fin d.teams × Fin d.sites, lp (k.1.val*d.sites+k.2.val) =
      ((supplyCell (live k)).val,DataSlabs.base supplyCell (id.trans Fin.valEmbedding) width (live k))) :
    BankPlacement d pp lp (A ⊕ Fin d.entries) (Sum.elim supplyCell oldCell) (numbered id)
      (Sum.elim width fun _ => d.description) where
  key := { toFun := Sum.elim Sum.inr (Sum.inl ∘ live)
           inj' := by
             rintro (a|b) (c|e) h
             · exact congrArg Sum.inl (Sum.inr.inj h)
             · cases h
             · cases h
             · exact congrArg Sum.inr (live.injective (Sum.inl.inj h)) }
  width_eq k := by cases k with | inl j => rfl | inr t => exact liveWidth t
  entry k := by
    cases k with
    | inl j => exact (privateRows j).trans (congrArg (Prod.mk (oldCell j).val)
        (base_private supplyCell oldCell id width d.description old owners j).symm)
    | inr t => exact (liveRows t).trans (congrArg (Prod.mk (supplyCell (live t)).val)
        (base_supplied supplyCell oldCell id width d.description (live t)).symm)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PrivatePlacementAddressed.lean
section

/-! # The populated native frame supplies the separated cell-bank placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Function RoutingISA
open scoped Classical

/-- The first placement table is the actual output of the per-cell native prefix
pass. Its second word follows the entire supplied-input region. The live placement
table stays verbatim in the protected suffix and addresses the supplied words. -/
def ofNativeImage {d : Layout} {w cells M : ℕ} {A : Type*} [Fintype A]
    (supplyCell : A → Fin cells) (id : A ↪ Fin M) (width : A → ℕ)
    (oldCell : Fin d.entries → Fin cells) (live : (Fin d.teams × Fin d.sites) ↪ A)
    (liveWidth : ∀ k, width (live k) = d.block)
    (l : PrivatePlacement.Layout) (before after : ℕ → ℕ)
    (image : l.Image before l.entries after) (fit : l.Fits w before)
    (entries : l.entries = d.entries) (desc : l.desc = d.description)
    (owners : ∀ j : Fin d.entries, l.owner before j.val = (oldCell j).val)
    (counts : ∀ c : Fin cells, before (l.supplied+c.val)+l.gap = DataSlabs.size supplyCell width c)
    (liveBase : ℕ) (separateRaw : l.raw+2*l.entries ≤ liveBase)
    (separateCounters : l.scratch+l.cells ≤ liveBase)
    (liveRows : ∀ k : Fin d.teams × Fin d.sites, ISA.placement before liveBase (k.1.val*d.sites+k.2.val) =
      ((supplyCell (live k)).val, DataSlabs.base supplyCell (id.trans Fin.valEmbedding) width (live k))) :
    BankPlacement d (ISA.placement after l.raw) (ISA.placement after liveBase) (A ⊕ Fin d.entries)
      (Sum.elim supplyCell oldCell) (numbered id) (Sum.elim width fun _ => d.description) := by
  apply placement supplyCell id width _ _ oldCell (l.owner before) owners live liveWidth
  · intro j
    have hj : j.val < l.entries := by simpa only [entries] using j.isLt
    have first := image.owner_eq fit hj
    have second := image.slots j.val hj
    simp only [owners j,counts,desc] at second
    exact Prod.ext (by simpa only [ISA.placement,Nat.mul_comm j.val 2] using first.trans (owners j))
      (by simpa only [ISA.placement,Nat.mul_comm j.val 2] using second)
  · intro k
    have unchanged (x : ℕ) (hx : liveBase ≤ x) : after x = before x :=
      image.outside x (fun j hj => by omega) (Or.inr (separateCounters.trans hx))
    rw [← liveRows k]
    apply Prod.ext
    · exact unchanged _ (Nat.le_add_right ..)
    · exact unchanged _ (by omega)

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PrivatePlacementNetwork.lean
section

/-! # Native placement for the packed network with private report-tail capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.PrivateBank

open Crossing CellAddresses RoutingISA Function
open scoped Classical

/-- Extend bounded supplied IDs by one reserved report region per cell. -/
def reserveID {A : Type*} {M C : ℕ} (id : A ↪ Fin M) : (A ⊕ Fin C) ↪ Fin (M+C) where
  toFun a := ⟨numbered id a, by
    cases a with
    | inl a => change (id a).val < M+C; have := (id a).isLt; omega
    | inr c => change M+c.val < M+C; exact Nat.add_lt_add_left c.isLt _⟩
  inj' := fun _ _ e => (numbered id).injective (congrArg Fin.val e)

private theorem reserve_val {A : Type*} {M C : ℕ} (id : A ↪ Fin M) :
    ((reserveID (C := C) id).trans Fin.valEmbedding) = numbered id := by ext x; rfl

/-- One fixed reserved interval follows the true supplied words of each cell. It is
used only for address capacity; the machine never guesses or scans its unused suffix. -/
theorem reservedSize {A : Type*} [Fintype A] {C : ℕ} (sc : A → Fin C) (sw : A → ℕ) (gap : ℕ) (c : Fin C) :
    DataSlabs.size (Sum.elim sc id) (Sum.elim sw (fun _ : Fin C => gap)) c = DataSlabs.size sc sw c + gap := by
  simp only [DataSlabs.size, Fintype.sum_sum_type, Sum.elim_inl,Sum.elim_inr,id_eq]
  congr 1
  rw [Finset.sum_eq_single c]
  · exact ite_eq_left rfl
  · intro a _ h; exact ite_eq_right h
  · simp

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The actual frame64 image from the native prefix pass, together with frame65's true
network-port offsets, gives separated absolute addresses for every private or live
data lane. This includes the complete crossing-incidence prefix and the fixed report
capacity before any private description. -/
noncomputable def networkPlacement (d : Layout) {w : ℕ} (l : PrivatePlacement.Layout)
    (before after : ℕ → ℕ) (image : l.Image before l.entries after) (fit : l.Fits w before)
    (entries : l.entries = d.entries) (desc : l.desc = d.description)
    (oldCell : Fin d.entries → Fin C) (owners : ∀ j : Fin d.entries, l.owner before j.val = (oldCell j).val)
    (live : (Fin d.teams × Fin d.sites) ↪ P) (liveWidth : ∀ k, bits (live k) = d.block)
    (counts : ∀ c : Fin C, before (l.supplied+c.val) = suppliedSize N cell c)
    (liveBase : ℕ) (separateRaw : l.raw+2*l.entries ≤ liveBase) (separateCounters : l.scratch+l.cells ≤ liveBase)
    (liveRows : ∀ k : Fin d.teams × Fin d.sites,
      let p := live k
      let c := cell (N.attach p)
      ISA.placement before liveBase (k.1.val*d.sites+k.2.val) =
        (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p,rfl⟩))) :
    let genuine := SuppliedWord N cell
    let sc := Sum.elim (fun x : genuine => x.1) (id : Fin C → Fin C)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin C => l.gap)
    let si := reserveID (C := C) (suppliedID N cell edgeID portID)
    BankPlacement d (ISA.placement after l.raw) (ISA.placement after liveBase) ((genuine ⊕ Fin C) ⊕ Fin d.entries)
      (Sum.elim sc oldCell) (numbered si) (Sum.elim sw fun _ => d.description) := by
  intro genuine sc sw si
  let keys : (Fin d.teams × Fin d.sites) ↪ genuine ⊕ Fin C :=
    (live.trans (suppliedPort N cell)).trans Embedding.inl
  apply ofNativeImage sc si sw oldCell keys liveWidth l before after image fit entries desc owners _ liveBase
    separateRaw separateCounters
  · intro k
    rw [liveRows k]
    congr 1
    change _ = DataSlabs.base (Sum.elim (fun x : genuine => x.1) id)
      ((reserveID (C := C) (suppliedID N cell edgeID portID)).trans Fin.valEmbedding)
      (Sum.elim (supplyWidth N cell) (fun _ => l.gap)) (.inl (suppliedPort N cell (live k)))
    rw [reserve_val,base_supplied]
    exact (dataSlabs_base N cell edgeID portID _ (.inr ⟨live k,rfl⟩)).symm
  · intro c
    rw [counts, reservedSize, dataSlabs_size]

end Packing.Directory.PrivateBank

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedGeometryWords.lean
section

/-! # Word room for the real intercell traffic and the checked group thresholds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open TeamScales Filter

/-- Both scaled capacity thresholds and the label optimizer's full score envelope
fit the paper's word width. The incoming literal rows and the crossing wires use
the same processor count and the same exterior scale. -/
theorem eventually_publication_words {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (nonneg : 0 ≤ ξ) (gap : ξ < α/3) :
    ∀ᶠ k : ℕ in atTop, ∀ (D : Packing.Directory.Layout) (w wires : ℕ),
      let X := exterior ξ D.processors k
      D.DestinationBounds → D.literal = literal α k → D.teams ≤ k → logWidth D.processors k^2 ≤ w →
      wires ≤ 2*D.teams*X →
      1000000 < 2^w ∧ 1000000*X*D.teams < 2^w ∧
        wordEnvelope (labelCount α a k) (wires+D.teams*((D.fields+1)*(D.processors*D.literal))) < 2^w := by
  filter_upwards [eventually_envelope hα a small nonneg 1000000 0, eventually_literals_le gap 3] with k room lanes
  intro D w wires X bounds lit teamCount wide cables
  let maxVolume := 1000000*(X*D.teams+1)
  have fit : wordEnvelope (labelCount α a k) maxVolume < 2^w := by
    simpa only [Nat.zero_add] using room D.processors D.teams w 0 maxVolume bounds.processors teamCount wide
      (Nat.zero_le _) le_rfl
  have few : D.fields+1 ≤ 3 := by have := bounds.fields; omega
  have data : (D.fields+1)*(D.processors*D.literal) ≤ X :=
    (Nat.mul_le_mul_right _ few).trans (by simpa only [←Nat.mul_assoc,lit] using lanes D.processors)
  have widthBound : wires+D.teams*((D.fields+1)*(D.processors*D.literal)) ≤ maxVolume := by
    have h := Nat.mul_le_mul_left D.teams data
    have hc : wires ≤ 2*(X*D.teams) := by simpa only [Nat.mul_assoc,Nat.mul_comm D.teams X] using cables
    rw [Nat.mul_comm D.teams X] at h
    dsimp only [maxVolume]
    omega
  have less : maxVolume ≤ wordEnvelope (labelCount α a k) maxVolume := by
    unfold wordEnvelope
    have base : maxVolume ≤ (maxVolume+1)^2 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
    have pos : 0 < (labelCount α a k+1)^6 := pow_pos (by omega) _
    exact base.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (Nat.le_mul_of_pos_right _ pos))
  have limit := less.trans_lt fit
  refine ⟨?_,?_,lt_of_le_of_lt ?_ fit⟩
  · dsimp only [maxVolume] at limit
    omega
  · dsimp only [maxVolume] at limit
    rw [Nat.mul_assoc]
    omega
  · unfold wordEnvelope
    gcongr

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end
