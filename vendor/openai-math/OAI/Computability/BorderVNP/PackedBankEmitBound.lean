-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.BranchChartIndependent
import OAI.Computability.BorderVNP.ShortenStaticOldRows
import OAI.Computability.BorderVNP.CoverDeckPackRunData
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.PackedBankPacket
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.ShortenPublicRelative

-- OAI/Computability/BorderVNP/PackedBankBoxWords.lean
section

/-! # Emitting the address words of repeated paid boxes

The finite one-copy identity fixes the row and lane order. Each nonconstant
operand of a staging or box record is an affine function of its term's public
histogram word. A shared Boolean frame supplies the operands for every seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open Crossing Crossing.CellBox CellSparse Word ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Copy count, box base, or one source/destination base of a strided equality. -/
abbrev Operand (d : ℕ) := Option (Option (Fin d × Bool))

variable {n : ℕ} (w : Fin n → ℕ)

private def affine : Operand (∑ r, w r) → Option (ℕ × ℕ)
  | none => none
  | some none => some (∑ r, w r, 0)
  | some (some (k,false)) =>
    let b := (finSigmaFinEquiv (n := w)).symm k
    some (start w b.1, b.2.val)
  | some (some (k,true)) => some (∑ r, w r, k.val)

/-- Natural values serialized into one site's public record operands. -/
def header (copies : ℕ) (h : Operand (∑ r, w r)) : ℕ :=
  match affine w h with
  | none => copies
  | some (s,k) => s*copies+k

/-- Dynamic base and count words, including the inert operands for a zero-copy
box, are bounded by the one-copy arity and the physical repeated width. -/
theorem header_le (copies : ℕ) (h : Operand (∑ r,w r)) :
    header w copies h ≤ copies + copies*(∑ r,w r) + ∑ r,w r := by
  rcases h with _ | (_ | ⟨k,b⟩)
  · simp only [header,affine]; omega
  · simp [header,affine,Nat.mul_comm copies]; omega
  · let z := (finSigmaFinEquiv (n := w)).symm k
    have hz : start w z.1 + z.2.val = k.val :=
      (finSigmaFinEquiv_apply (n := w) z).symm.trans
        (congrArg Fin.val ((finSigmaFinEquiv (n := w)).apply_symm_apply k))
    have hk := k.isLt
    cases b with
    | false =>
      change start w z.1 * copies + z.2.val ≤ _
      have hp := Nat.mul_le_mul_right copies (show start w z.1 ≤ ∑ r,w r by omega)
      rw [Nat.mul_comm (∑ r,w r)] at hp
      omega
    | true =>
      change (∑ r,w r)*copies + k.val ≤ _
      rw [Nat.mul_comm (∑ r,w r)]
      omega

/-- Decode emitted fields to the public records. All remaining operands come from
the fixed one-copy site, including the local directory ID and the two strides. -/
def decode (get : Operand (∑ r, w r) → ℕ) : List Record :=
  (List.ofFn (fun k : Fin (∑ r, w r) =>
    let b := (finSigmaFinEquiv (n := w)).symm k
    Record.equal (get none) 1 ⟨get (some (some (k,false))),w b.1,1⟩
      ⟨get (some (some (k,true))),∑ r, w r,1⟩)) ++
    [.box 0 (get (some none)) (get none) (∑ r, w r)]

variable {K : Type*} [Field K] {D m : ℕ} (e : PaidIdentity K D m)

/-- The emitted operands recover the entire public record list of the paid-term site. -/
theorem decode_header (pos : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) (copies : ℕ) :
    let w := widths (e.net a) v
    decode w (header w copies) = (siteDirectory e pos a v copies).records := by
  dsimp only
  simp only [decode,header,affine,siteDirectory,stageRecords,src,stagePort,arity]
  simp only [Nat.mul_comm copies, Nat.add_zero]

private def code (h : Operand (∑ r, w r)) : WidthExpr Unit :=
  match affine w h with
  | none => .field ()
  | some (s,k) => .binary .add (PoolCircuit.scaleExpr () s) (.const k)

private theorem code_eval (x : Unit → ℕ) (h : Operand (∑ r, w r)) :
    (code w h).eval x = header w (x ()) h := by
  cases ha : affine w h with
  | none => simp [code,header,ha,WidthExpr.eval]
  | some sk => rcases sk with ⟨s,k⟩; simp [code,header,ha,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply]

private theorem code_fits (B : ℕ) (x : Unit → ℕ) (h : Operand (∑ r, w r))
    (hx : x () < 2^B) (hh : header w (x ()) h < 2^B) : (code w h).Fits B x := by
  cases ha : affine w h with
  | none => simpa only [code,ha,WidthExpr.Fits] using hx
  | some sk =>
    rcases sk with ⟨s,k⟩
    simp only [header,ha] at hh
    simp only [code,ha,WidthExpr.Fits]
    refine ⟨PoolCircuit.scale_fits _ _ _ _ hx (by omega), by omega, ?_⟩
    simpa only [Op.apply,PoolCircuit.scale_eval,WidthExpr.eval] using hh

/-- The fixed site/operand pins for a single seed. -/
abbrev Pin := Σ a : Fin e.count, Σ v : (e.net a).Site, Operand (arity e a v)

private noncomputable def pinCode (u : Pin e) : WidthExpr Unit := code (widths (e.net u.1) u.2.1) u.2.2

/-- Total expression size per seed, determined by the fixed one-copy identity alone. -/
noncomputable def nodeBound := ∑ u : Pin e, (pinCode e u).nodes

/-- One Boolean frame writes all dynamic operands of the internal paid sites.
The gate bound is linear in the number of seeds and quadratic in the word width. -/
theorem exists_frame {S σ : Type*} [Fintype S] [Fintype σ] (B : ℕ)
    (source : Frame σ (S × Fin e.count × Fin B)) :
    ∃ f : Frame σ (S × Pin e × Fin B),
      f.size ≤ source.size + 1 + Fintype.card S * (nodeBound e * (100*(B+1)^2)) ∧
      ∀ x s (u : Pin e),
        let c := value (fun j => source.eval x (s,u.1,j))
        let h := header (widths (e.net u.1) u.2.1) c u.2.2
        h < 2^B → value (fun j => f.eval x (s,u,j)) = h := by
  classical
  let leaf (t : S × Pin e) := ((pinCode e t.2).frame B).subst
    (Frame.initial fun i : Unit × Fin B => (t.1,t.2.1,i.2))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames leaf
  let pins (i : S × Pin e × Fin B) : Σ _ : S × Pin e, Fin B := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (p : S × Pin e) : (leaf p).size ≤ (pinCode e p.2).nodes * (100*(B+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (pinCode e p.2).frame_size B
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    have htotal : (∑ p : S × Pin e, (pinCode e p.2).nodes * (100*(B+1)^2)) =
        Fintype.card S * (nodeBound e * (100*(B+1)^2)) := by
      simp [Fintype.sum_prod_type,nodeBound,Finset.sum_mul]
    rw [htotal] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x s u
    dsimp only
    intro hfit
    let z := fun i : Unit × Fin B => source.eval x (s,u.1,i.2)
    have hv : (fun j => ((joint.select pins).subst source).eval x (s,u,j)) =
        ((pinCode e u).frame B).eval z := by
      funext j
      simp [Frame.subst_eval,pins,he,leaf,z]
      congr 1
      funext k
      simp
    rw [hv]
    exact ((pinCode e u).frame_value B z
      (code_fits _ _ _ u.2.2 (value_lt _) hfit)).trans (code_eval _ _ _)

end Packing.PaidBox

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankCharges.lean
section

/-! # Charging the concrete seed-site directories to physical tile records

The spoke at an origin pays for its rectangular staging area. At a terminal the
incoming spoke and the outgoing compact feeders pay for the whole padded
assignment, including the original input area. A paid-term site is charged at
its own multiplicity. All charges stay at the site being tested, even for a
nonlocal cable with its other end in a different tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing Crossing.Profile.Cell Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows Finset
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Local sparse rows, including fixed ties to physical incident words. For a
paid site there is one staging equality per lane and one whole-cable tie per
incident bundle, including a zero-width bundle. Variable terminal hook rows are separate. -/
noncomputable def sparse : TemplateSite e → ℕ
  | .inl _ => 1 + 3*Fintype.card (Fin D × Bool)
  | .inr (.inl _) => (e.count+3) + (e.count+1)
  | .inr (.inr ⟨i,v⟩) =>
    let d := PaidBox.arity e i v
    d + 1 + Fintype.card (PaidBox.Bundle (e.net i) v)

/-- Bits of the actual padded origin/terminal assignment, or all allocated bits
and private factor visits of a repeated paid-term site. -/
noncomputable def volume (j : ℕ) (h : Fin e.count → ℕ) : TemplateSite e → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * (originLayout (Fin D × Bool) j e.count).stride
  | .inr (.inl _) => Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) * (terminalLayout j m h).stride
  | .inr (.inr ⟨i,v⟩) => h i * (1 + 2*PaidBox.arity e i v)

private noncomputable def multiplier : TemplateSite e → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * Fintype.card (Fin D × Bool)
  | .inr (.inl _) => 2 * Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)
  | .inr (.inr ⟨i,v⟩) => 1 + 2*PaidBox.arity e i v

/-- A common multiplier fixed by the paid identity, before any public branch
or tested output tile. -/
noncomputable def bound := (∑ v : TemplateSite e, sparse e v) + ∑ v : TemplateSite e, multiplier e v

private theorem sparse_le (v : TemplateSite e) : sparse e v ≤ bound e :=
  (single_le_sum (fun z _ => Nat.zero_le (sparse e z)) (mem_univ v)).trans (Nat.le_add_right _ _)

private theorem multiplier_le (v : TemplateSite e) : multiplier e v ≤ bound e :=
  (single_le_sum (fun z _ => Nat.zero_le (multiplier e z)) (mem_univ v)).trans (Nat.le_add_left _ _)

/-- Physical cost summed at just one end of each incident cable. -/
private noncomputable def endAt {E V : Type*} [Fintype E] (w : E → ℕ) (endSite : E → V) (v : V) :=
  ∑ z, if endSite z = v then w z else 0

private theorem endAt_sum {E V : Type*} [Fintype E] [Fintype V] (w : E → ℕ)
    (endSite : E → V) (test : V → Prop) :
    testedWidth (endAt w endSite) test = testedWidth w (fun z => test (endSite z)) := by
  unfold testedWidth endAt
  calc
    _ = ∑ v, ∑ z, if endSite z = v then (if test v then w z else 0) else 0 := by
      apply sum_congr rfl
      intro v _
      by_cases h : test v <;> simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      simp

private theorem tested_add {E : Type*} [Fintype E] (f g : E → ℕ) (p : E → Prop) :
    testedWidth (fun x => f x + g x) p = testedWidth f p + testedWidth g p := by
  unfold testedWidth
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

private theorem tested_mul {E : Type*} [Fintype E] (c : ℕ) (f : E → ℕ) (p : E → Prop) :
    testedWidth (fun x => c * f x) p = c * testedWidth f p := by
  unfold testedWidth
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

private theorem sub_sum {I E : Type*} [Fintype I] [Fintype E] (f : I ↪ E) (w : E → ℕ) :
    ∑ i, w (f i) ≤ ∑ z, w z := by
  rw [← sum_map univ f w]
  exact sum_le_sum_of_subset (subset_univ _)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev L := (output e p bin perm positive first q).layout
private noncomputable abbrev matched := blocks p.layout bin perm m

/-- Physical charge of the newly emitted sites alone. All variable hook ranges
and any retained input directories may be charged separately. -/
noncomputable def charge (ex : Bool) : (L e p bin perm positive first q).Site → ℕ
  | .inl _ => 0
  | .inr ⟨a,v⟩ => sparse e v + if ex then volume e (matched (m := m) p bin perm a) (q a).val v else 0

omit [Fintype P] in
private theorem spoke_le (a : A) (u : Fin D × Bool) :
    let G := L e p bin perm positive first q
    matched (m := m) p bin perm a * Nat.clog 2 e.count ≤ endAt (fun z => recordCost true (G.width z))
      G.src (.inr ⟨a,.inl ()⟩) ∧
    matched (m := m) p bin perm a * Nat.clog 2 e.count ≤ endAt (fun z => recordCost true (G.width z))
      G.dst (.inr ⟨a,.inr (.inl u)⟩) := by
  let G := L e p bin perm positive first q
  let z : G.Edge := .inr (.inr ⟨a,.inl u⟩)
  have atEnd (get : G.Edge → G.Site) : G.width z ≤ endAt (fun z => recordCost true (G.width z)) get (get z) := by
    have h := single_le_sum (fun x _ => Nat.zero_le
      (if get x = get z then recordCost true (G.width x) else 0)) (mem_univ z)
    exact (Nat.le_add_left _ 1).trans (by simpa only [endAt,ite_true,recordCost] using h)
  exact ⟨atEnd G.src,atEnd G.dst⟩

omit [Fintype P] in
private theorem feeders_le (a : A) (u : Fin D × Bool) :
    let G := L e p bin perm positive first q
    matched (m := m) p bin perm a * m ≤ endAt (fun z => recordCost true (G.width z))
      G.src (.inr ⟨a,.inr (.inl u)⟩) := by
  let G := L e p bin perm positive first q
  let v : G.Site := .inr ⟨a,.inr (.inl u)⟩
  let f : Fin e.count ↪ G.Edge := ⟨fun i => .inr (.inr ⟨a,.inr (.inl (i,u))⟩), by
    intro i k h
    have hk := congrArg (fun z : G.Edge => match z with
      | .inr (.inr ⟨_,.inr (.inl (t,_))⟩) => some t | _ => none) h
    exact Option.some.inj hk⟩
  let cost (z : G.Edge) := if G.src z = v then recordCost true (G.width z) else 0
  have hval (i : Fin e.count) : (q a).val i * m ≤ cost (f i) := by
    change _ ≤ if v = v then 1 + (q a).val i * m else 0
    simp
  rw [← profileCounts_total e (matched (m := m) p bin perm) q a, sum_mul]
  exact (sum_le_sum (s := univ) fun i _ => hval i).trans (sub_sum f cost)

omit [Fintype P] in
private theorem volume_le (a : A) (v : TemplateSite e) :
    let G := L e p bin perm positive first q
    let u : G.Site := .inr ⟨a,v⟩
    volume e (matched (m := m) p bin perm a) (q a).val v ≤ bound e *
      (bankUses e (matched (m := m) p bin perm a) (q a).val v +
        endAt (fun z => recordCost true (G.width z)) G.src u +
        endAt (fun z => recordCost true (G.width z)) G.dst u) := by
  dsimp only
  let G := L e p bin perm positive first q
  let j := matched (m := m) p bin perm a
  let C := bound e
  rcases v with o | u | ⟨i,v⟩
  · cases o
    have hs := (spoke_le e p bin perm positive first q a first).1
    have hc := multiplier_le e (.inl ())
    rw [volume, originStride, ← Nat.mul_assoc (Fintype.card (Fin D × Bool)) (Fintype.card (Fin D × Bool))]
    apply Nat.mul_le_mul hc
    apply hs.trans
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  · let R := Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)
    let s := endAt (fun z => recordCost true (G.width z)) G.src (.inr ⟨a,.inr (.inl u)⟩)
    let d := endAt (fun z => recordCost true (G.width z)) G.dst (.inr ⟨a,.inr (.inl u)⟩)
    have hs : j*m ≤ s := feeders_le e p bin perm positive first q a u
    have hd : j*Nat.clog 2 e.count ≤ d := (spoke_le e p bin perm positive first q a u).2
    have hc : 2*R ≤ C := multiplier_le e (.inr (.inl u))
    change R * (terminalLayout j m (q a).val).stride ≤ C*(0+s+d)
    rw [terminalStride _ _ _ (profileCounts_total e _ q a), zero_add]
    have hslots : j*(Nat.clog 2 e.count + 2*m) ≤ 2*(s+d) := by
      rw [Nat.mul_add, Nat.mul_left_comm j 2]
      omega
    exact (Nat.mul_le_mul_left R hslots).trans
      ((by rw [← Nat.mul_assoc, Nat.mul_comm R 2] : R*(2*(s+d)) = (2*R)*(s+d)).le.trans
        (Nat.mul_le_mul_right _ hc))
  · have hc := multiplier_le e (.inr (.inr ⟨i,v⟩))
    rw [volume,Nat.mul_comm ((q a).val i)]
    exact Nat.mul_le_mul hc (by dsimp only [bankUses]; omega)

/-- For any tile test, the actual new record and bit budgets are bounded by a fixed
multiple of the corresponding physical local record count of the sewn output.
The expanded mode charges every box visit and its two allocated bit regions. -/
theorem tile_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (test : (L e p bin perm positive first q).Site → Prop) :
    let G := L e p bin perm positive first q
    let hist := Sum.elim prior (fun _ => 0)
    let pay := Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2)
    testedWidth (charge e p bin perm positive first q ex) test ≤ bound e * localRecords G ex hist pay test := by
  let G := L e p bin perm positive first q
  let hist : G.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : G.Site → ℕ := Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2)
  let boxes (v : G.Site) := boxCost ex (hist v) (pay v)
  let wc (z : G.Edge) := recordCost ex (G.width z)
  let mass (v : G.Site) := boxes v + endAt wc G.src v + endAt wc G.dst v
  have h (v : SiteShape e p A) : charge e p bin perm positive first q ex v ≤ bound e * mass v := by
    rcases v with old | ⟨a,v⟩
    · exact Nat.zero_le _
    · cases ex with
      | false =>
        simp only [charge, Bool.false_eq_true, ite_false, add_zero]
        apply (sparse_le e v).trans
        change bound e ≤ bound e * (1 + _ + _)
        exact Nat.le_mul_of_pos_right _ (by omega)
      | true =>
        have hvol := volume_le e p bin perm positive first q a v
        have hs := sparse_le e v
        let payloadHere := bankUses e (matched (m := m) p bin perm a) (q a).val v
        let c := fun z : G.Edge => recordCost true (G.width z)
        let s := endAt c G.src (.inr ⟨a,v⟩)
        let d := endAt c G.dst (.inr ⟨a,v⟩)
        refine (Nat.add_le_add hs hvol).trans_eq ?_
        change bound e + bound e*(payloadHere+s+d) = bound e*((0+(1+payloadHere))+s+d)
        ring
  have hm : testedWidth (charge e p bin perm positive first q ex) test ≤
      testedWidth (fun v => bound e * mass v) test := by
    apply sum_le_sum
    intro v _
    by_cases hv : test v <;> simp [hv,h v]
  rw [tested_mul] at hm
  apply hm.trans (Nat.mul_le_mul_left _ ?_)
  change testedWidth (fun v => boxes v + endAt wc G.src v + endAt wc G.dst v) test ≤ localRecords G ex hist pay test
  rw [tested_add,tested_add,endAt_sum,endAt_sum]
  exact Nat.le_add_right _ _

/-- Any metadata fixed by one template site can be charged to that site's compulsory
physical box record. The same bound applies to any set of tiles and either mode. -/
theorem static_tile_le (cost : TemplateSite e → ℕ) (ex : Bool)
    (prior payload : (L e p bin perm positive first q).Site → ℕ)
    (test : (L e p bin perm positive first q).Site → Prop) :
    let G := L e p bin perm positive first q
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0) (fun z : Σ _ : A, TemplateSite e => cost z.2)) test ≤
      (∑ v : TemplateSite e, cost v) * localRecords G ex prior payload test := by
  let G := L e p bin perm positive first q
  let bo (v : G.Site) := boxCost ex (prior v) (payload v)
  let C := ∑ v : TemplateSite e, cost v
  have h (v : SiteShape e p A) : Sum.elim (fun _ => 0) (fun z : Σ _ : A, TemplateSite e => cost z.2) v
      ≤ C * bo v := by
    rcases v with v | ⟨a,v⟩
    · exact Nat.zero_le _
    · have hc : cost v ≤ C := single_le_sum (fun x _ => Nat.zero_le (cost x)) (mem_univ v)
      exact hc.trans (Nat.le_mul_of_pos_right _ (by dsimp [bo,boxCost,recordCost]; omega))
  have htest : testedWidth (Sum.elim (fun _ : p.layout.Site => 0) (fun z : Σ _ : A, TemplateSite e => cost z.2)) test ≤ testedWidth (fun v => C * bo v) test := by
    apply sum_le_sum
    intro v _
    by_cases hv : test v <;> simp [hv,h v]
  rw [tested_mul] at htest
  refine htest.trans (Nat.mul_le_mul_left _ ?_)
  change testedWidth bo test ≤ testedWidth bo test + _ + _ + _
  omega

/-- An individual seed site's complete expanded charge is bounded by the
uniform tile cap at its own location. -/
theorem site_le {T : Type*} (tile : (L e p bin perm positive first q).Site → T)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : ∀ t, localRecords (L e p bin perm positive first q) true
      (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)
    (a : A) (v : TemplateSite e) :
    sparse e v + volume e (matched (m := m) p bin perm a) (q a).val v ≤ bound e * M := by
  let G := L e p bin perm positive first q
  let u : G.Site := .inr ⟨a,v⟩
  let c := charge e p bin perm positive first q true
  have ht := tile_le e p bin perm positive first q true prior payload (fun z => tile z = tile u)
  have hu := single_le_sum (fun z _ => Nat.zero_le (if tile z = tile u then c z else 0)) (mem_univ u)
  exact (by simpa only [testedWidth,ite_true] using hu : c u ≤ testedWidth c (fun z => tile z = tile u)).trans
    (ht.trans (Nat.mul_le_mul_left _ (cap (tile u))))

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankHeaderCapacity.lean
section

/-! # Word magnitudes in a bounded seed-site bank

The per-tile estimate bounds every computed paid-box operand and every
origin/terminal header. Even when there are zero selector lanes, a matched
copy count fits because its seed also has a terminal with positive original
width. This uses the cap common to all physical tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing Crossing.Profile.Cell Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows BankCircuit Finset
open scoped Classical

private theorem slice_le {R : Type*} [Fintype R] (L : BankLayout R) (r : R) (c : SliceColumn) :
    sliceRead L r c ≤ Fintype.card R * L.stride := by
  let d := L.stride
  let rank := (Fintype.equivFin R r).val
  have hr : rank + 1 ≤ Fintype.card R := (Fintype.equivFin R r).isLt
  have hroom := Nat.mul_le_mul_right d hr
  rw [Nat.add_mul,Nat.one_mul] at hroom
  have hbits : active L r ≤ d :=
    single_le_sum (f := fun u => L.copies u * L.lanes u) (fun _ _ => Nat.zero_le _) (mem_univ r)
  cases c with
  | base => change rank*d+0 ≤ Fintype.card R*d; omega
  | padBase => change rank*d+active L r ≤ Fintype.card R*d; omega
  | padWidth => change d-active L r ≤ Fintype.card R*d; omega

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- The same uniform physical capacity bounds all numerical headers, including
both kinds of profile bank and all paid-site bases and multiplicities. -/
theorem header_le_of_tile_cap {T : Type*} (hm : 0 < m)
    (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : ∀ t, localRecords (output e p bin perm positive first q).layout true
      (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)
    (a : A) :
    let j := blocks p.layout bin perm m a
    let h := (q a).val
    (∀ i : Header D e.count, headerWord m (fun k => k.elim j h) i ≤ bound e * M) ∧
      ∀ (i : Fin e.count) (v : (e.net i).Site) (k : PaidBox.Operand (PaidBox.arity e i v)),
        PaidBox.header (PaidBox.widths (e.net i) v) (h i) k ≤ bound e * M := by
  let j := blocks p.layout bin perm m a
  let h := (q a).val
  let B := bound e * M
  have hsite (v : TemplateSite e) : sparse e v + volume e j h v ≤ B :=
    site_le e p bin perm positive first q tile prior payload M cap a v
  have hvol (v : TemplateSite e) : volume e j h v ≤ B := (Nat.le_add_left _ _).trans (hsite v)
  have hsum : ∑ i, h i = j := profileCounts_total e _ q a
  have hterm := hvol (.inr (.inl first))
  change Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) * (terminalLayout j m h).stride ≤ B at hterm
  have hj : j ≤ B := by
    apply le_trans _ hterm
    rw [terminalStride _ _ _ hsum]
    have ha : 0 < Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) := Fintype.card_pos
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_left _ ha)
  refine ⟨?_, ?_⟩
  · intro i
    rcases i with (_ | i) | ⟨(u | r),c⟩
    · exact hj
    · exact ((single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum).trans hj
    · rw [origin_word]
      exact (slice_le _ _ _).trans (hvol (.inl ()))
    · rw [terminal_word _ _ _ hsum]
      exact (slice_le _ _ _).trans hterm
  · intro i v k
    have h₁ := hsite (.inr (.inr ⟨i,v⟩))
    let d := PaidBox.arity e i v
    let b := Fintype.card (PaidBox.Bundle (e.net i) v)
    change d+1+b + h i * (1+2*d) ≤ B at h₁
    apply (PaidBox.header_le _ _ k).trans
    change h i + h i*d + d ≤ B
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (h i) 2] at h₁
    omega

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPacketBox.lean
section

/-! # Serialized repeated paid-site boxes

The site contributes one strided tie per fixed incident physical bundle, one
staging equality per one-copy lane, and one box. The box ID is its actual
slot in the merged cell directory. All addresses include the cell-local
site offset and all numerical fields are emitted by public word expressions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Paid

open BankPacket PaidBox CellSparse Word
open scoped Classical

/-- Site prefix, merged box ID, compiled paid-box operands and canonical cable bases. -/
abbrev Input (n d : ℕ) := Unit ⊕ Unit ⊕ Operand d ⊕ Fin n

variable {n : ℕ} (w : Fin n → ℕ)

private abbrev I := Input n (∑ r, w r)

private def off : WidthExpr (I w) := .field (.inl ())

private def field (k : Operand (∑ r,w r)) : WidthExpr (I w) := .field (.inr (.inr (.inl k)))

private def relative (k : Operand (∑ r,w r)) : WidthExpr (I w) := .binary .add (off w) (field w k)

private def port (base : WidthExpr (I w)) (stride : ℕ) : PortCode (I w) := ⟨base,.const stride,.const 1⟩

private def tie (r : Fin n) : RecordCode (I w) :=
  let base := .binary .add (off w) (PoolCircuit.scaleExpr (.inr (.inr (.inl none))) (start w r))
  .equal (field w none) (.const (w r)) (port w (.field (.inr (.inr (.inr r)))) (w r)) (port w base (w r))

/-- Complete fixed public record shape of one repeated paid-term bank site. -/
def rows : List (RecordCode (I w)) :=
  (List.ofFn (fun k : Fin (∑ r,w r) =>
    let r := (finSigmaFinEquiv (n := w)).symm k
    .equal (field w none) (.const 1) (port w (relative w (some (some (k,false)))) (w r.1))
      (port w (relative w (some (some (k,true)))) (∑ r,w r))) ++
    [.box (.field (.inr (.inl ()))) (relative w (some none)) (field w none) (.const (∑ r,w r))]) ++
    List.ofFn (tie w)

/-- Bind the local repeated table to its slot in the merged one-copy directory. -/
def withBoxID (id : ℕ) : Record → Record
  | .box _ base copies stride => .box id base copies stride
  | r => r

variable (x : I w → ℕ)

/-- Numeric tie between a physical canonical cable and its consecutive site-input slice. -/
def bundleTie (r : Fin n) : Record :=
  let copies := x (.inr (.inr (.inl none)))
  .equal copies (w r) ⟨x (.inr (.inr (.inr r))),w r,1⟩
    ⟨x (.inl ()) + start w r * copies,w r,1⟩

private theorem tie_read (r : Fin n) : (tie w r).read x = bundleTie w x r := by
  simp [tie,bundleTie,RecordCode.read,field,port,PortCode.read,WidthExpr.eval,Op.apply,off,PoolCircuit.scale_eval]

/-- The emitted packet materializes the relocated actual staged records and the fixed
physical bundle ties. The incoming operands may be any values; on a genuine branch
the paid-box operand compiler provides exactly the actual multiplicity-dependent header. -/
theorem read_rows :
    (rows w).map (RecordCode.read x) =
      ((decode w (fun i => x (.inr (.inr (.inl i))))).map (fun r => withBoxID (x (.inr (.inl ()))) (r.shift (x (.inl ()))))) ++
        List.ofFn (bundleTie w x) := by
  simp only [rows,PaidBox.decode,List.map_append,List.map_ofFn,Function.comp_def,List.map_cons,List.map_nil,tie_read]
  rfl

/-- Substituting the genuine count header yields the actual sparse records of the paid
site with its cell-local addresses and merged directory ID. -/
theorem physical_rows {K : Type*} [Field K] {D m : ℕ} (e : Crossing.PaidIdentity K D m)
    (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) (copies : ℕ)
    (x : I (widths (e.net a) v) → ℕ)
    (hx : ∀ i, x (.inr (.inr (.inl i))) = header (widths (e.net a) v) copies i) :
    (rows (widths (e.net a) v)).map (RecordCode.read x) =
      ((siteDirectory e position a v copies).records.map
        (fun r => withBoxID (x (.inr (.inl ()))) (r.shift (x (.inl ()))))) ++
        List.ofFn (bundleTie (widths (e.net a) v) x) := by
  rw [read_rows, funext hx, decode_header e position a v copies]

end Packing.BankPacket.Paid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankPacketCharges.lean
section

/-! # Static word counts of the emitted seed-site packets

The shapes used here are the actual frozen record emitters. Their operand
values may vary with the history, multiplicity, and relocation, while their
numbers of words are fixed. A paid site's private factor explicitly includes
all entries of its little-endian truth-table directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket BankCircuit Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The concrete record-emitting tape and its operand type at each seed site. -/
noncomputable def format (first : Fin D × Bool) : TemplateSite e → Σ I : Type, List (RecordCode I)
  | .inl _ => ⟨SiteInput D e.count,origin m first⟩
  | .inr (.inl _) => ⟨SiteInput D e.count,terminal m⟩
  | .inr (.inr ⟨i,v⟩) =>
    let w := PaidBox.widths (e.net i) v
    ⟨Paid.Input (Fintype.card (PaidBox.Bundle (e.net i) v)) (∑ r,w r), Paid.rows w⟩

/-- Actual one-copy private box-directory fragment. -/
noncomputable def metadata (position : e.Entry → ℕ) : TemplateSite e → List (List Factor)
  | .inl _ | .inr (.inl _) => []
  | .inr (.inr ⟨i,v⟩) => [[PaidBox.tableFactor e position i v]]

/-- The single factor contains its tag, two lengths, the lane addresses, and all
two-to-the-arity gadget positions. Its length is independent of the IDs' values. -/
theorem factor_length (position : e.Entry → ℕ) (i : Fin e.count) (v : (e.net i).Site) :
    (Packet.factor (PaidBox.tableFactor e position i v)).length =
      3 + PaidBox.arity e i v + 2^(PaidBox.arity e i v) := by
  simp [PaidBox.tableFactor,CellBox.factor,CellBox.rows,Packet.factor,Packet.vector,PaidBox.arity]
  omega

private noncomputable def metadataSize : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr ⟨i,v⟩) => 2 + (3 + PaidBox.arity e i v + 2^(PaidBox.arity e i v))

/-- Length-prefixed public records and one-copy box metadata at a single site. -/
noncomputable def wordCount (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  (tape (format e first v).2).length + metadataSize e v

/-- Equality with the two length-prefixed parts of the private packet wire format,
for every possible setting of the public arithmetic operands. -/
theorem encoded_words (position : e.Entry → ℕ) (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) :
    (Packet.fieldList Packet.record ((format e first v).2.map (RecordCode.read x))).length +
      (Packet.fieldList (Packet.fieldList Packet.factor) (metadata e position v)).length =
        wordCount e first v := by
  rw [← tape_eval, List.length_map,wordCount]
  congr 1
  rcases v with _ | _ | ⟨i,v⟩
  · rfl
  · rfl
  · simp [metadata,metadataSize,Packet.fieldList,factor_length]
    omega

/-- The three frozen record emitters have the exact counts used by the sparse
per-tile estimate, including one whole-cable tie for each fixed incident bundle. -/
theorem row_count (first : Fin D × Bool) (v : TemplateSite e) :
    (format e first v).2.length = sparse e v := by
  rcases v with _ | u | ⟨i,v⟩
  · let x : SiteInput D e.count → ℕ := fun _ => 0
    have h := congrArg List.length (origin_read m x first)
    simpa [format,sparse,allRows,originList_length] using h.trans (by
      simp [allRows,originList_length]; omega)
  · let x : SiteInput D e.count → ℕ := fun _ => 0
    have h := congrArg List.length (terminal_read m x)
    simpa [format,sparse,terminalList_length] using h
  · simp [format,sparse,Paid.rows,PaidBox.arity]
    omega

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- In any physical output tile, the complete frozen public packets and their
full private one-copy gadget tables use at most a fixed number of words per
physical public record, with no factor from the matched multiplicities. -/
theorem packet_tile_le (prior payload : (output e p bin perm positive first q).layout.Site → ℕ)
    (test : (output e p bin perm positive first q).layout.Site → Prop) :
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0)
      (fun z : Σ _ : A, TemplateSite e => wordCount e first z.2)) test ≤
      (∑ v, wordCount e first v) * localRecords (output e p bin perm positive first q).layout
        false prior payload test :=
  static_tile_le e p bin perm positive first q (wordCount e first) false prior payload test

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankBoxBinding.lean
section

/-! # Binding paid-site staging to the shared cable bank

The relocated equality records tie each input bundle to its canonical physical
word and each staged lane to the corresponding input bit. Their valid
assignments are exactly the one canonical two-region bit string, regardless
of which directory slot contains the site's private matrix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBinding

open OAI.Computability.BorderVNP.Packing.PaidBox (affine)
open BankPacket BankPacket.Paid PaidBox CellSparse Crossing.CellBox

variable {n : ℕ} (w : Fin n → ℕ) (copies off id : ℕ) (physical : Fin n → ℕ)

/-- The complete actual operands of the merged paid-site emitter. -/
def fields : Input n (∑ r,w r) → ℕ :=
  Sum.elim (fun _ => off) (Sum.elim (fun _ => id) (Sum.elim (PaidBox.header w copies) physical))

/-- Physical cable-major bits in the shared cell bank, reindexed to single-copy
lane order, prior to the staging guesses. -/
def data (bank : ℕ → Bool) (i : Fin copies) (k : Fin (∑ r,w r)) : Bool :=
  let b := (finSigmaFinEquiv (n := w)).symm k
  bank (physical b.1 + i.val*w b.1 + b.2.val)

/-- The unique canonical bit string in this site's auxiliary slab. -/
def canonical (bank : ℕ → Bool) : ℕ → Bool :=
  stageBank (copies := copies) (inputBank w (data w copies physical bank)) (copies*∑ r,w r) (src w copies)

private theorem decode_shape :
    decode w (PaidBox.header w copies) =
      stageRecords copies (copies * ∑ r,w r) (src w copies) ++ [.box 0 (copies*∑ r,w r) copies (∑ r,w r)] := by
  unfold decode
  simp only [PaidBox.header,affine,stageRecords,stagePort,src,Nat.mul_comm copies,Nat.add_zero]

private theorem rows_shape :
    (rows w).map (RecordCode.read (fields w copies off id physical)) =
      ((stageRecords copies (copies * ∑ r,w r) (src w copies)).map (fun r => r.shift off) ++
        [.box id (off + copies*∑ r,w r) copies (∑ r,w r)]) ++
      List.ofFn (bundleTie w (fields w copies off id physical)) := by
  rw [read_rows]
  change ((decode w (PaidBox.header w copies)).map (fun r => withBoxID id (r.shift off))) ++ _ = _
  rw [decode_shape,List.map_append]
  congr 2
  simp [stageRecords,List.map_ofFn,Record.shift,withBoxID,Function.comp_def]

private theorem tie_iff (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r, (bundleTie w (fields w copies off id physical) r).Valid boxes bank) ↔
    ∀ (i : Fin copies) (k : Fin (∑ r,w r)), bank (off + (src w copies k).atBit i.val 0) =
      data w copies physical bank i k := by
  constructor
  · intro h i k
    let b := (finSigmaFinEquiv (n := w)).symm k
    have hv := h b.1 i.val i.isLt b.2.val b.2.isLt
    change bank (physical b.1 + i.val*w b.1 + b.2.val*1) =
      bank (off+start w b.1 * copies+i.val*w b.1+b.2.val*1) at hv
    change bank (off+(copies*start w b.1+b.2.val+i.val*w b.1+0*1)) = _
    dsimp only [data]
    simpa only [Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.mul_comm copies,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,b] using hv.symm
  · intro h r i hi l hl
    let k := finSigmaFinEquiv (n := w) ⟨r,⟨l,hl⟩⟩
    have hv := h ⟨i,hi⟩ k
    change bank (off + (copies*start w ((finSigmaFinEquiv (n := w)).symm k).1 +
      ((finSigmaFinEquiv (n := w)).symm k).2.val + i*w ((finSigmaFinEquiv (n := w)).symm k).1 + 0*1)) =
      bank (physical ((finSigmaFinEquiv (n := w)).symm k).1 + i*w ((finSigmaFinEquiv (n := w)).symm k).1 +
        ((finSigmaFinEquiv (n := w)).symm k).2.val) at hv
    have hback : (finSigmaFinEquiv (n := w)).symm k = ⟨r,⟨l,hl⟩⟩ :=
      (finSigmaFinEquiv (n := w)).symm_apply_apply _
    rw [hback] at hv
    simp only [Nat.zero_mul,Nat.add_zero] at hv
    change bank (physical r+i*w r+l*1) = bank (off+start w r*copies+i*w r+l*1)
    simpa only [Nat.mul_one,Nat.mul_comm copies,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hv.symm

private theorem stage_lt {d c : ℕ} (i : Fin c) (k : Fin d) : i.val*d+k.val < c*d := by
  simpa only [finProdFinEquiv_apply_val,Nat.mul_comm,Nat.add_comm] using
    (finProdFinEquiv (i,k)).isLt

/-- Validity of the merged paid-site rows, expressed solely in terms of the box
ID's presence and the unique allocation of auxiliary bits. Canonical wire
addresses may refer to internal or supplied storage. -/
theorem valid_iff (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ (rows w).map (RecordCode.read (fields w copies off id physical)), r.Valid boxes bank) ↔
      id < boxes.length ∧ ∀ t < copies*(∑ r,w r) + copies*(∑ r,w r),
        bank (off+t) = canonical w copies physical bank t := by
  let base := copies*(∑ r,w r)
  let source := src w copies
  let old := inputBank w (data w copies physical bank)
  let localBank := fun t => bank (off+t)
  have hsrc (i : Fin copies) (k : Fin (∑ r,w r)) := src_lt w i k
  have hcanonical := stageBank_valid old base source hsrc boxes
  rw [rows_shape]
  simp only [List.forall_mem_append,List.forall_mem_map,List.forall_mem_singleton,List.forall_mem_ofFn_iff,
    Record.valid_shift]
  constructor
  · rintro ⟨⟨hs,hid⟩,ht⟩
    have hi := (tie_iff w copies off id physical boxes bank).mp ht
    refine ⟨hid, stageBank_unique old localBank base source hsrc (fun t h => ?_) boxes hs⟩
    obtain ⟨i,k,rfl⟩ := src_cover w h
    exact (hi i k).trans (inputBank_read w _ i k).symm
  · rintro ⟨hid,he⟩
    refine ⟨⟨(stageRecords_valid_iff _ _ _ _).2 ?_,hid⟩,(tie_iff w copies off id physical boxes bank).2 ?_⟩
    · intro i k
      have hlt := stage_lt i k
      have hp : base + (i.val*(∑ r,w r)+k.val) < base+base := Nat.add_lt_add_left hlt base
      have hr := (hsrc i k).trans_le (Nat.le_add_right base base)
      rw [he _ hp, he _ hr]
      exact (stageRecords_valid_iff _ _ _ _).1 hcanonical.2 i k
    · intro i k
      rw [he _ ((hsrc i k).trans_le (Nat.le_add_right base base))]
      exact (hcanonical.1 _ (hsrc i k)).trans (inputBank_read w _ i k)

end Packing.PaidBinding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankBoxMerged.lean
section

/-! # Paid-site observations from a merged private box directory

The emitted row points at a specified slot in the owning cell's directory.
Resolving that slot in the actual occurrence traversal produces one genuine
paid-entry address per copy, even when distinct entries have equal scalars.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBinding

open BankPacket BankPacket.Paid PaidBox Crossing Crossing.CellBox CellSparse
open scoped Classical


variable {n : ℕ} (w : Fin n → ℕ) (copies off id : ℕ) (physical : Fin n → ℕ)

/-- A site's record segment resolved against the full cell's private box list. -/
def fragment (boxes : List (List Factor)) : Directory :=
  ⟨boxes,(rows w).map (RecordCode.read (fields w copies off id physical)),[]⟩

private theorem fragment_occurrences (boxes : List (List Factor)) (f : Factor) (hbox : boxes.getD id [] = [f]) :
    (fragment w copies off id physical boxes).occurrences = List.ofFn fun i : Fin copies =>
      (⟨f,(off+copies*(∑ r,w r))+i.val*(∑ r,w r),i.val⟩ : Occurrence) := by
  simp only [fragment,Directory.occurrences,rows_shape,List.flatMap_append]
  rw [show ((stageRecords copies (copies*∑ r,w r) (src w copies)).map (fun r => r.shift off)).flatMap _ =
      ([] : List Occurrence) from List.flatMap_eq_nil_iff.mpr (fun r hr => by
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hq
        rfl)]
  rw [show (List.ofFn (bundleTie w (fields w copies off id physical))).flatMap _ =
      ([] : List Occurrence) from List.flatMap_eq_nil_iff.mpr (fun r hr => by
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
        rfl)]
  simp only [List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,hbox,List.map_cons,List.map_nil]
  rw [← List.map_eq_flatMap]
  apply List.ext_getElem <;> simp

/-- The copy-major region of the canonical slab reads precisely the physical source lane. -/
theorem canonical_read (bank : ℕ → Bool) (i : Fin copies) (k : Fin (∑ r,w r)) :
    canonical w copies physical bank (copies*(∑ r,w r)+(i.val*(∑ r,w r)+k.val)) =
      data w copies physical bank i k := by
  simp [canonical,stageBank,packedBank_read,inputBank_read]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
  (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

/-- Genuine local table address recovered from a copy of the wired physical incident lanes. -/
noncomputable def entryAt (physical : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)
    (bank : ℕ → Bool) (i : Fin copies) : e.Entry :=
  let bit (l : Lane (e.net a) v) := data (widths (e.net a) v) copies physical bank i ((laneOrder (e.net a) v) l)
  ⟨a,v,(fun u k => bit (.inl ⟨u,k⟩)),(fun u k => bit (.inr ⟨u,k⟩))⟩

/-- On a valid physical bank, the merged site's actual occurrence traversal selects
exactly the table positions of its incident wires, with its supplied box ID and cell offset. -/
theorem observations (physical : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)
    (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hbox : boxes.getD id [] = [tableFactor e position a v])
    (hvalid : ∀ r ∈ (fragment (widths (e.net a) v) copies off id physical boxes).records, r.Valid boxes bank) :
    (fragment (widths (e.net a) v) copies off id physical boxes).observations bank =
      some (List.ofFn (fun i => (false,some (position (entryAt copies e a v physical bank i))))) := by
  let w := widths (e.net a) v
  let d := arity e a v
  have he := ((valid_iff w copies off id physical boxes bank).mp hvalid).2
  let result (i : Fin copies) := (false,some (position (entryAt copies e a v physical bank i)))
  have h (i : Fin copies) : (tableFactor e position a v).observe bank (off+copies*d+i.val*d) i.val = some (result i) := by
    rw [tableFactor,observe_factor]
    let z₁ := fun l => bank (off+copies*d+i.val*d+((laneOrder (e.net a) v) l).val)
    let z₂ := fun l => data w copies physical bank i ((laneOrder (e.net a) v) l)
    change some (false,some (localRow (e.net a) (ids e position a) v z₁)) =
      some (false,some (localRow (e.net a) (ids e position a) v z₂))
    apply congrArg (fun z => some (false,some (localRow (e.net a) (ids e position a) v z)))
    funext l
    let k := laneOrder (e.net a) v l
    change bank (off+copies*d+i.val*d+k.val) = data w copies physical bank i k
    have hlt := stage_lt i k
    rw [show off+copies*d+i.val*d+k.val = off+(copies*d+(i.val*d+k.val)) by omega,
      he _ (Nat.add_lt_add_left hlt _)]
    exact canonical_read w copies physical bank i k
  rw [Directory.observations,fragment_occurrences _ _ _ _ _ boxes _ hbox,List.ofFn_eq_map,List.mapM_map,List.ofFn_eq_map]
  change (List.finRange copies).mapM (fun i => (tableFactor e position a v).observe bank
    (off+copies*d+i.val*d) i.val) = some _
  rw [funext h]
  exact List.mapM_pure (m := Option) (f := result)

end Packing.PaidBinding

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankJoint.lean
section

/-! # Shared preparation of all sparse packets in one seed bank

The public location columns are the site prefixes, merged box IDs and the bases
of the canonical physical cable words. The matched size and histogram compute
the remaining operands. All sites of a seed share those arithmetic gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open BankCircuit Shortening.StaticRows Crossing ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Actual number of incident physical bundles in a paid site. -/
noncomputable abbrev bundles (a : Fin e.count) (v : (e.net a).Site) :=
  Fintype.card (PaidBox.Bundle (e.net a) v)

/-- Physical bundle-base references needed at a fixed site. -/
noncomputable def Bases : TemplateSite e → Type
  | .inl _ | .inr (.inl _) => Slice D e.count
  | .inr (.inr ⟨a,v⟩) => Fin (bundles e a v)

noncomputable instance (v : TemplateSite e) : Fintype (Bases e v) := by
  rcases v with _ | _ | ⟨a,v⟩ <;> dsimp [Bases] <;> infer_instance

/-- The absent field is the site offset, the second absent field is its merged box ID.
A present physical reference supplies the base of a canonical cable. -/
abbrev Location (v : TemplateSite e) := Option (Option (Bases e v))

/-- Counts and concrete physical addresses supplied by earlier public passes. -/
abbrev Raw := Option (Fin e.count) ⊕ Σ v : TemplateSite e, Location e v

/-- Shared, computed header and paid-box pins, together with the original addresses. -/
abbrev Prepared := Header D e.count ⊕ PaidBox.Pin e ⊕ Σ v : TemplateSite e, Location e v

/-- Numeric semantics of each shared preparation pin. -/
noncomputable def word (raw : Raw e → ℕ) : Prepared e → ℕ
  | .inl h => headerWord m (fun i => raw (.inl i)) h
  | .inr (.inl ⟨a,v,h⟩) => PaidBox.header (PaidBox.widths (e.net a) v) (raw (.inl (some a))) h
  | .inr (.inr z) => raw (.inr z)

/-- The preparation passes use only the physical origin/terminal bank sizes and the
affine input/staging addresses of a one-copy paid table. -/
def Fits (w : ℕ) (raw : Raw e → ℕ) : Prop :=
  HeaderFits (D := D) m w (fun i => raw (.inl i)) ∧
    ∀ u : PaidBox.Pin e, word e raw (.inr (.inl u)) < 2^w

/-- Evaluate all shared preparation gates from the actual source frame, retaining
the address columns without additional gates. -/
theorem exists_prepare {S σ : Type*} [Fintype S] [Fintype σ] (w : ℕ)
    (source : Frame σ (S × Raw e × Fin w)) :
    ∃ f : Frame σ (S × Prepared e × Fin w),
      f.size ≤ source.size + 2 + Fintype.card S *
        ((headerNodes D e.count m + PaidBox.nodeBound e) * (100*(w+1)^2)) ∧
      ∀ x s, let raw := fun r => value (fun j => source.eval x (s,r,j))
        Fits e w raw → ∀ r, value (fun j => f.eval x (s,r,j)) = word e raw r := by
  classical
  let C : Frame (S × Raw e × Fin w) (S × Option (Fin e.count) × Fin w) :=
    Frame.initial (fun i => (i.1,.inl i.2.1,i.2.2))
  let P : Frame (S × Raw e × Fin w) (S × Fin e.count × Fin w) :=
    Frame.initial (fun i => (i.1,.inl (some i.2.1),i.2.2))
  let L : Frame (S × Raw e × Fin w) (S × (Σ v : TemplateSite e, Location e v) × Fin w) :=
    Frame.initial (fun i => (i.1,.inr i.2.1,i.2.2))
  obtain ⟨head,hh,he⟩ := exists_headerFrame D e.count m w C
  obtain ⟨paid,hp,pe⟩ := PaidBox.exists_frame e w P
  let joined := Crossing.parallelFrame head (Crossing.parallelFrame paid L)
  let select (i : S × Prepared e × Fin w) := match i.2.1 with
    | .inl h => Sum.inl (i.1,h,i.2.2)
    | .inr (.inl p) => Sum.inr (Sum.inl (i.1,p,i.2.2))
    | .inr (.inr l) => Sum.inr (Sum.inr (i.1,l,i.2.2))
  refine ⟨(joined.select select).subst source, ?_, ?_⟩
  · simp only [Frame.subst_size,Frame.select_size,joined,Crossing.parallelFrame_size,L,Frame.initial_size,add_zero]
    simp only [C,P,Frame.initial_size,zero_add] at hh hp
    rw [Nat.add_mul,Nat.mul_add]
    omega
  · intro x s raw hfit r
    let input := source.eval x
    have hraw : (fun i => value (fun j => C.eval input (s,i,j))) = (fun i => raw (.inl i)) := by
      funext i
      simp [C,input,raw]
    rcases r with h | u | v
    · have hv : (fun j => ((joined.select select).subst source).eval x (s,.inl h,j)) =
          (fun j => head.eval input (s,h,j)) := by funext j; simp [joined,select,input]
      rw [hv]
      have h := he input s (hraw.symm ▸ hfit.1) h
      rw [hraw] at h
      exact h
    · have hv : (fun j => ((joined.select select).subst source).eval x (s,.inr (.inl u),j)) =
          (fun j => paid.eval input (s,u,j)) := by funext j; simp [joined,select,input]
      rw [hv]
      have hpin : value (fun j => P.eval input (s,u.1,j)) = raw (.inl (some u.1)) := by simp [P,input,raw]
      have h := pe input s u
      dsimp only at h
      rw [hpin] at h
      exact h (hfit.2 u)
    · simp [joined,select,L,word,raw]

/-- Operand type of a physical site's sparse packet. -/
noncomputable def Operands : TemplateSite e → Type
  | .inl _ | .inr (.inl _) => BankPacket.SiteInput D e.count
  | .inr (.inr ⟨a,v⟩) => BankPacket.Paid.Input (bundles e a v) (PaidBox.arity e a v)

noncomputable instance (v : TemplateSite e) : Fintype (Operands e v) := by
  rcases v with _ | _ | ⟨a,v⟩ <;> dsimp [Operands] <;> infer_instance

/-- Static word tape shape selected by the actual site tag of a paid seed bank. -/
noncomputable def rows (first : Fin D × Bool) : (v : TemplateSite e) → List (BankPacket.RecordCode (Operands e v))
  | .inl _ => BankPacket.origin m first
  | .inr (.inl _) => BankPacket.terminal m
  | .inr (.inr ⟨a,v⟩) => BankPacket.Paid.rows (PaidBox.widths (e.net a) v)

private def profilePin (v : TemplateSite e) (p : Slice D e.count → Bases e v) :
    BankPacket.SiteInput D e.count → Prepared e
  | none => .inr (.inr ⟨v,none⟩)
  | some (.inl h) => .inl h
  | some (.inr b) => .inr (.inr ⟨v,some (some (p b))⟩)

/-- Input pin wiring of the particular site template. It involves no query or search
over a histogram branch. -/
noncomputable def pin : (v : TemplateSite e) → Operands e v → Prepared e
  | .inl u => profilePin e (.inl u) id
  | .inr (.inl u) => profilePin e (.inr (.inl u)) id
  | .inr (.inr ⟨a,v⟩) => fun i => match i with
    | .inl _ => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),none⟩)
    | .inr (.inl _) => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),some none⟩)
    | .inr (.inr (.inl h)) => .inr (.inl ⟨a,v,h⟩)
    | .inr (.inr (.inr z)) => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),some (some z)⟩)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankEmit.lean
section

/-! # Joint word output of the complete fixed seed-bank packet collection

One frame prepares the shared arithmetic, then emits each site's tagged record
sequence. The gate budget is linear in the seed count, quadratic in word width,
and independent of the matched multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open CellSparse Word Crossing Shortening.StaticRows ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- One actual packet word of one fixed seed site. -/
noncomputable abbrev Output := Σ v : TemplateSite e, Fin (BankPacket.tape (rows e first v)).length

/-- Arithmetic expression for an emitted packet word. -/
noncomputable def expr (z : Output e first) : WidthExpr (Operands e z.1) :=
  (BankPacket.tape (rows e first z.1))[z.2]

/-- Number of arithmetic expression nodes of the final serialization phase. -/
noncomputable def nodes := ∑ z : Output e first, (expr e first z).nodes

/-- The actual merged-ID, relocated records of a single seed site at these public fields. -/
noncomputable def emitted (raw : Raw e → ℕ) (v : TemplateSite e) : List Record :=
  (rows e first v).map (BankPacket.RecordCode.read (fun i => word e raw (pin e v i)))

/-- The tagged numerical word is exactly its word in the serialized sparse record list. -/
theorem expr_packet (raw : Raw e → ℕ) (z : Output e first) :
    (expr e first z).eval (fun i => word e raw (pin e z.1 i)) =
      (Packet.fieldList Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  unfold emitted
  rw [← BankPacket.tape_eval]
  simp [expr]

/-- One shared Boolean circuit produces every flat tagged packet word at every
paid seed site. The input consists of the matched size and guessed histogram
together with the earlier pass's concrete address columns. -/
theorem exists_packetFrame {S σ : Type*} [Fintype S] [Fintype σ] (w : ℕ)
    (source : Frame σ (S × Raw e × Fin w)) :
    ∃ f : Frame σ (S × Output e first × Fin w),
      f.size ≤ source.size + 3 + Fintype.card S *
        ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      ∀ x s, let raw := fun i => value (fun j => source.eval x (s,i,j))
        Fits e w raw → ∀ z : Output e first,
          (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) →
          value (fun j => f.eval x (s,z,j)) =
            (Packet.fieldList Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  classical
  obtain ⟨pre,hpre,pe⟩ := exists_prepare e w source
  let leaf (t : S × Output e first) := ((expr e first t.2).frame w).subst
    (Frame.initial (fun i : Operands e t.2.1 × Fin w => (t.1,pin e t.2.1 i.1,i.2)))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames leaf
  let select (i : S × Output e first × Fin w) : Σ _ : S × Output e first, Fin w := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select select).subst pre, ?_, ?_⟩
  · have hl (t : S × Output e first) : (leaf t).size ≤ (expr e first t.2).nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (expr e first t.2).frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
    have htotal : (∑ i : S × Output e first, (expr e first i.2).nodes * (100*(w+1)^2)) =
        Fintype.card S * (nodes e first * (100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
        nodes,← Finset.sum_mul,Nat.mul_assoc]
    rw [htotal] at hsum
    simp only [Frame.subst_size,Frame.select_size,Nat.add_mul,Nat.mul_add] at hpre ⊢
    omega
  · intro x s raw hfit z hword
    let input := fun i : Operands e z.1 × Fin w => pre.eval x (s,pin e z.1 i.1,i.2)
    have hinput : (fun i => value (fun j => input (i,j))) = (fun i => word e raw (pin e z.1 i)) :=
      funext fun i => pe x s hfit (pin e z.1 i)
    have hvalue : (fun j => ((joint.select select).subst pre).eval x (s,z,j)) =
        ((expr e first z).frame w).eval input := by
      funext j
      simp [select,he,leaf,input]
      congr 1
      funext k
      simp
    have hsafe : (expr e first z).Fits w (fun i => value (fun j => input (i,j))) := hinput.symm ▸ hword
    rw [hvalue,(expr e first z).frame_value w input hsafe,hinput,expr_packet]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankReferences.lean
section

/-! # Physical site and cable addresses of the seed packet operands

Selectors and feeders refer to the fixed bank rectangles of the actual sewn
network. An internal paid-site bundle is either one of its one-copy edges or
an attached terminal feeder. The same static endpoint choice works on every
histogram branch, including self-loops.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

private noncomputable def paidReference (a : Fin e.count) (v : (e.net a).Site) :
    PaidBox.Bundle (e.net a) v → Option (TemplateEdge e × Bool)
  | .inl z => some (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v))
  | .inr u => some (.inr (.inl (a,u.val)),false)

/-- Canonical cable and end required by one physical site input. False selects
the destination end, true the source. Unused rectangular pins carry zero. -/
noncomputable def reference : (v : TemplateSite e) → Bases e v → Option (TemplateEdge e × Bool)
  | .inl _, .inl u => some (.inl u,true)
  | .inl _, .inr _ => none
  | .inr (.inl u), .inr (.inl _) => some (.inl u,false)
  | .inr (.inl u), .inr (.inr (.inr a)) => some (.inr (.inl (a,u)),true)
  | .inr (.inl _), _ => none
  | .inr (.inr ⟨a,v⟩), r =>
    paidReference e a v ((Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r)

/-- Every physical reference picks an actual endpoint at its own template site. -/
theorem reference_at (v : TemplateSite e) (r : Bases e v) (u : TemplateEdge e) (source : Bool)
    (h : reference e v r = some (u,source)) :
    (if source then templateSrc e u else templateDst e u) = v := by
  rcases v with o | z | ⟨a,v⟩
  · rcases o with ⟨⟩
    rcases r with s | r
    · cases h; rfl
    · cases h
  · rcases r with s | (_ | _ | t)
    · cases h
    · cases h; rfl
    · cases h
    · cases h; rfl
  · change paidReference e a v ((Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r) = _ at h
    generalize hz : (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r = z at h
    cases z with
    | inl z =>
      change some (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v)) = some (u,source) at h
      cases h
      by_cases hs : (e.net a).src z.val = v
      · simp [hs,templateSrc]
      · have hd := z.property.resolve_left hs
        simp [hs,hd,templateDst]
    | inr z =>
      change some (.inr (.inl (a,z.val)),false) = some (u,source) at h
      cases h
      simp [templateDst,z.property]

/-- Absolute site slot in the bank rectangle, independent of the input pack. -/
noncomputable def siteSlot {n : ℕ} (old : ℕ) (seed : Fin n) (v : TemplateSite e) :
    Fin (siteCapacity e old n) :=
  finSumFinEquiv (.inr (finProdFinEquiv (seed,Fintype.equivFin (TemplateSite e) v)))

/-- Absolute edge slot after the two hook rectangles and the retained-band rectangle. -/
noncomputable def edgeSlot {n : ℕ} (old : ℕ) (seed : Fin n) (u : TemplateEdge e) :
    Fin (edgeCapacity e old n) :=
  finSumFinEquiv (.inr (finSumFinEquiv (.inr (finProdFinEquiv (seed,Fintype.equivFin (TemplateEdge e) u)))))

/-- The slot read by the public address pass is exactly the seed site's actual stable row. -/
theorem siteSlot_actual {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} {s n : ℕ} (old : p.layout.Site ↪ Fin s) (seed : A ↪ Fin n)
    (a : A) (v : TemplateSite e) : siteSlot e s (seed a) v = siteRows e p old seed (.inr ⟨a,v⟩) := rfl

/-- The slot queried for a selector, feeder or internal cable is its true physical
row in every branch, regardless of the count vector. -/
theorem edgeSlot_actual [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {k n : ℕ} (old : p.layout.Edge ↪ Fin k) (seed : A ↪ Fin n) (a : A) (u : TemplateEdge e) :
    edgeSlot e k (seed a) u = outputRows e p bin perm positive first q old seed (.inr (.inr ⟨a,u⟩)) := rfl

/-- The actual owner site of the selected end of the sewn edge. -/
theorem reference_site [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (a : A) (v : TemplateSite e) (r : Bases e v) (u : TemplateEdge e) (source : Bool)
    (h : reference e v r = some (u,source)) :
    let L := (output e p bin perm positive first q).layout
    let edge : L.Edge := .inr (.inr ⟨a,u⟩)
    (if source then L.src edge else L.dst edge) = .inr ⟨a,v⟩ := by
  have he := reference_at e v r u source h
  have hf := bank_fields e p bin perm positive first q a u
  cases source
  · change templateDst e u = v at he
    exact hf.2.1.trans (congrArg (fun z => (Sum.inr ⟨a,z⟩ : SiteShape e p A)) he)
  · change templateSrc e u = v at he
    exact hf.1.trans (congrArg (fun z => (Sum.inr ⟨a,z⟩ : SiteShape e p A)) he)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankEmitBound.lean
section

/-! # Word-width sufficiency for the complete packet emitter

A fixed static coefficient bounds every intermediate address expression, including
relocation of canonical ports. The physical local-record cap controls the count
headers even for a zero-width selector. Together with the actual cell address
bound this removes individual word-fit premises from the packet theorem.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Word Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals
open ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

private def coefficient {I : Type*} : WidthExpr I → ℕ
  | .const n => n + 1
  | .field _ => 1
  | .binary _ a b => coefficient a + coefficient b

private theorem op_bound (op : Op) (a b : ℕ) : op.apply a b ≤ a+b := by
  cases op <;> simp [Op.apply]
  omega

private theorem eval_bound {I : Type*} (e : WidthExpr I) (x : I → ℕ) (B : ℕ) (h : ∀ i, x i ≤ B) :
    e.eval x ≤ coefficient e * (B+1) := by
  induction e with
  | field i => simpa only [WidthExpr.eval,coefficient,one_mul] using (h i).trans (Nat.le_succ B)
  | const n =>
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos B))
  | binary op a b ia ib =>
    exact (op_bound _ _ _).trans ((Nat.add_le_add ia ib).trans_eq (Nat.add_mul _ _ _).symm)

private theorem fits_bound {I : Type*} (e : WidthExpr I) (x : I → ℕ) (B w : ℕ) (h : ∀ i, x i ≤ B)
    (room : coefficient e * (B+1) < 2^w) : e.Fits w x := by
  induction e with
  | field i => exact (eval_bound (.field i) x B h).trans_lt room
  | const n => exact (eval_bound (.const n) x B h).trans_lt room
  | binary op a b ia ib =>
    change (coefficient a + coefficient b)*(B+1) < 2^w at room
    rw [Nat.add_mul] at room
    exact ⟨ia (by omega),ib (by omega),(eval_bound (.binary op a b) x B h).trans_lt
      (by simpa only [coefficient,Nat.add_mul] using room)⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- Static coefficient sufficient for all intermediate addresses of every seed site. -/
noncomputable def addressCoefficient : ℕ := 1 + ∑ z : Output e first, coefficient (expr e first z)

/-- Simultaneous output width sufficiency from one bound on the prepared public values. -/
theorem fits_all {w B : ℕ} (raw : Raw e → ℕ) (h : ∀ r, word e raw r ≤ B)
    (room : addressCoefficient e first * (B+1) < 2^w) (z : Output e first) :
    (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) := by
  have hz : coefficient (expr e first z) ≤ addressCoefficient e first :=
    (Finset.single_le_sum (f := fun t => coefficient (expr e first t)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ z)).trans (Nat.le_add_left _ _)
  exact fits_bound _ _ B w (fun _ => h _) ((Nat.mul_le_mul_right _ hz).trans_lt room)

/-- A genuine physical branch supplies all the arithmetic fit obligations, with
location fields bounded by the cell's actual finite bank and directory sizes. -/
theorem fits_physical [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (q : Counts e p bin perm) {T : Type*} (hm : 0 < m)
    (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : ∀ t, localRecords (output e p bin perm positive first q).layout true
      (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)
    (s : S) {w addressMax : ℕ} (raw : Raw e → ℕ)
    (counts : ∀ i, raw (.inl i) = i.elim (blocks p.layout bin perm m s) (q s).val)
    (loc : ∀ z, raw (.inr z) ≤ addressMax)
    (room : addressCoefficient e first * (max (BankCharges.bound e * M) addressMax + 1) < 2^w) :
    Fits e w raw ∧ ∀ z : Output e first, (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) := by
  let j := blocks p.layout bin perm m s
  let p' := (q s).val
  let B := max (BankCharges.bound e * M) addressMax
  have hcounts : (fun i => raw (.inl i)) = (fun i => i.elim j p') := funext counts
  obtain ⟨hh,hb⟩ := BankCharges.header_le_of_tile_cap e p bin perm positive first q hm tile prior payload M cap s
  have hhead : ∀ r, word e raw r ≤ B := by
    intro r
    rcases r with h | ⟨a,v,h⟩ | z
    · change BankCircuit.headerWord m (fun i => raw (.inl i)) h ≤ B
      rw [hcounts]
      exact (hh h).trans (le_max_left _ _)
    · change PaidBox.header (PaidBox.widths (e.net a) v) (raw (.inl (some a))) h ≤ B
      rw [counts]; exact (hb a v h).trans (le_max_left _ _)
    · exact (loc z).trans (le_max_right _ _)
  have hpos : 0 < addressCoefficient e first := by unfold addressCoefficient; omega
  have hsmall : B < 2^w := (Nat.le_succ B).trans_lt ((Nat.le_mul_of_pos_left _ hpos).trans_lt room)
  refine ⟨⟨?_, fun u => (hhead (.inr (.inl u))).trans_lt hsmall⟩,fits_all e first raw hhead room⟩
  rw [hcounts]
  have site (v : TemplateSite e) : BankCharges.volume e j p' v ≤ B :=
    (Nat.le_add_left _ _).trans ((BankCharges.site_le e p bin perm positive first q tile prior payload M cap s v).trans
      (le_max_left _ _))
  exact BankCircuit.headerFits_of_capacity m w j p' (profileCounts_total e _ q s)
    ((site (.inl ())).trans_lt hsmall) ((site (.inr (.inl first))).trans_lt hsmall)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end
