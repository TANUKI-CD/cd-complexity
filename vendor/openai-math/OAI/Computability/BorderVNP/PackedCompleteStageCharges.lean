-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedHistogram
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog
import OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
import OAI.Computability.BorderVNP.ShortenPreparedMean
import OAI.Computability.BorderVNP.ShortenPublicRelative
import OAI.Computability.BorderVNP.PackedSelectedRecordRanges
import OAI.Computability.BorderVNP.PackedHistoryRectangleRange
import OAI.Computability.BorderVNP.DiagonalExternalSewVolume
import OAI.Computability.BorderVNP.ShortenPublicEndpoint
import OAI.Computability.BorderVNP.PackedRetainedFields
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.ShortenEnrichedNamedProgram

-- OAI/Computability/BorderVNP/PackedTerminalMoveFrame.lean
section

/-!
# Computing the first aligned final site move

Each candidate multiplies the source coordinates on the right by a fixed
product deck element. Comparing with the destination uses one gate row per
candidate. The old charge bit and the identity test yield the new charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Epoch Crossing Shortening StackFrame RationalHitting
open ParseBatchVerifier
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

/-- Old charge and the two product deck words. True selects the source end. -/
abbrev CableIn (q l : ℕ) := Unit ⊕ (Bool × ProductSlots q l)

/-- The physical inputs to the move-name circuit. -/
def cableInput {q l : ℕ} (charge : Bool) (src dst : Fin q → Deck l) : CableIn q l → Bool :=
  Sum.elim (fun _ => charge) (fun j => productWires l (if j.1 then src else dst) j.2)

private def bitEqual {X : Type*} (a b : X) : Expr X :=
  .or (.and (.input a) (.input b)) (.and (.not (.input a)) (.not (.input b)))

private theorem bitEqual_eval {X : Type*} (a b : X) (x : X → Bool) :
    (bitEqual a b).eval x = true ↔ x a = x b := by
  cases ha : x a <;> cases hb : x b <;> simp [bitEqual,Expr.eval,ha,hb]

/-- One shared equality bit comparing all product-coordinate wires. -/
private noncomputable def equalWords (q l : ℕ) : Frame (ProductSlots q l ⊕ ProductSlots q l) Unit :=
  (Frame.initial id).step fun _ => every fun i : Fin (Fintype.card (ProductSlots q l)) =>
    let t := (Fintype.equivFin (ProductSlots q l)).symm i
    bitEqual (.inl t) (.inr t)

private theorem equalWords_size (q l : ℕ) :
    (equalWords q l).size ≤ 900*q*(l+1)+1 := by
  have h := Frame.step_size_le (Frame.initial (id : ProductSlots q l ⊕ ProductSlots q l → _))
    (fun _ : Unit => every fun i : Fin (Fintype.card (ProductSlots q l)) =>
      let t := (Fintype.equivFin (ProductSlots q l)).symm i
      bitEqual (.inl t) (.inr t)) (10*Fintype.card (ProductSlots q l)+1)
    (fun _ => every_size _ 9 (fun _ => le_rfl))
  simpa [equalWords,ProductSlots,Slots,Cover.AddressCircuit.width,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

private theorem equalWords_eval (q l : ℕ) (x y : Fin q → Deck l) :
    (equalWords q l).eval (Sum.elim (productWires l x) (productWires l y)) () = true ↔ x=y := by
  let z := Sum.elim (productWires l x) (productWires l y)
  have hi : (Frame.initial id).eval z = z := funext (Frame.initial_eval id z)
  change (equalWords q l).eval z () = true ↔ _
  simp only [equalWords,Frame.step_eval,hi,every_eval,bitEqual_eval,z,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h
    funext i
    apply deckWires_injective l
    funext j
    simpa only [Equiv.symm_apply_apply,productWires] using h (Fintype.equivFin _ (i,j))
  · rintro rfl; exact fun _ => rfl

/-- Test a single right multiplication against the other end. The cost is
uniform over all fixed displacements in the current quotient. -/
theorem aligned_frames (q : ℕ) : ∃ C k : ℕ, ∀ l (step : Fin q → Deck l),
    ∃ f : Frame (CableIn q l) Unit, f.size ≤ C*(l+1)^k ∧ ∀ charge src dst,
      f.eval (cableInput charge src dst) () = true ↔ dst = src*step := by
  obtain ⟨M,m,hM⟩ := deckMul_frames
  let B : TimeBound := 2 + .const q * (.const 180 * TimeBound.variable + .const M*TimeBound.variable^m) +
    .const (900*q)*TimeBound.variable
  obtain ⟨C,k,_,_,hc⟩ := B.growth
  refine ⟨C,k,?_⟩
  intro l step
  obtain ⟨mul,hs,hmul⟩ := hM l
  let src (i : Fin q) := (Frame.initial (id : CableIn q l → _)).step
    (Sum.elim (fun j : Slots (width l) => Expr.input (.inr (true,i,j)))
      (fun j => Expr.const (deckWires l (step i) j)))
  let lane (i : Fin q) := mul.subst (src i)
  obtain ⟨bank,hbank,he⟩ := exists_parallelFrames (out := fun _ : Fin q => Slots (width l)) lane
  let pair := parallelFrame (bank.select (fun j : ProductSlots q l => ⟨j.1,j.2⟩))
    (Frame.initial fun j : ProductSlots q l => (.inr (false,j) : CableIn q l))
  refine ⟨(equalWords q l).subst pair,?_,?_⟩
  · have hsrc (i : Fin q) : (src i).size ≤ 180*(l+1) := by
      have h := Frame.step_size_le (Frame.initial (id : CableIn q l → _))
        (Sum.elim (fun j : Slots (width l) => Expr.input (.inr (true,i,j)))
          (fun j => Expr.const (deckWires l (step i) j))) 1 (by rintro (j|j) <;> rfl)
      apply h.trans
      simp [Slots,Cover.AddressCircuit.width]
      ring_nf
      rfl
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show (lane i).size ≤ 180*(l+1)+M*(l+1)^m by rw [show lane i = _ from rfl,Frame.subst_size]; exact Nat.add_le_add (hsrc i) hs)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    have hout := equalWords_size q l
    simp only [Frame.subst_size,pair,parallelFrame_size,Frame.select_size,Frame.initial_size,add_zero]
    apply le_trans (b := B.eval (l+1)) _ (hc (l+1) (by omega))
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_numeral,
      TimeBound.eval_pow,TimeBound.eval_variable]
    omega
  · intro ch x y
    let z := cableInput ch x y
    have hr (i : Fin q) : (src i).eval z = Sum.elim (deckWires l (x i)) (deckWires l (step i)) := by
      funext j
      cases j <;> simp [src,z,cableInput,Expr.eval,productWires]
    have hp : pair.eval z = Sum.elim (productWires l (x*step)) (productWires l y) := by
      funext j
      cases j with
      | inl j =>
        simp only [pair,parallelFrame_eval_inl,Frame.select_eval,he,lane,Frame.subst_eval,hr,hmul,Sum.elim_inl]
        rfl
      | inr j => simp [pair,z,cableInput,Frame.initial_eval]
    change ((equalWords q l).subst pair).eval z () = true ↔ _
    rw [Frame.subst_eval,hp,equalWords_eval,eq_comm]

variable {I : Type} [Fintype I] {q : ℕ} (enum : Fin q ≃ I) (L : ℝ)

/-- Exact charge and first-move semantics at canonical deck addresses. -/
structure MoveSemantics (d : ℕ) (f : Frame (CableIn q (d+1)) (Unit ⊕ ↥(allowedMoves I L))) : Prop where
  /-- The old charge survives precisely when the addresses differ. -/
  charge : ∀ b (x y : I → Deck (d+1)),
    f.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inl ()) = (b && decide (x ≠ y))
  /-- The move index is one-hot at the first alignment. -/
  first : ∀ b (x y : I → Deck (d+1)) t, f.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inr t) = true ↔
    y = x * reduceMove d t.val ∧ ∀ j ∈ SiteRoutes.alignedIndices L d x y, Fintype.equivFin _ t ≤ j

set_option maxHeartbeats 1000000 in
/-- Scan the fixed move list once, including the identity used by the charge mask. -/
theorem move_frames : ∃ C k : ℕ, ∀ d, ∃ f, MoveSemantics enum L d f ∧ f.size ≤ C*(d+2)^k := by
  obtain ⟨M,m,hM⟩ := aligned_frames q
  let Move := ↥(allowedMoves I L)
  let n := Fintype.card Move
  let B : TimeBound := 1 + .const (n+1)*(.const M*TimeBound.variable^m) + .const ((n+1)*(3*n+4))
  obtain ⟨C,k,_,_,hc⟩ := B.growth
  refine ⟨C,k,?_⟩
  intro d
  let disp : Option Move → I → gamma 1 := Option.elim' 1 Subtype.val
  choose test ht he using fun s => hM (d+1) (reduceMove d (disp s) ∘ enum)
  obtain ⟨bank,hbank,hb⟩ := exists_parallelFrames (out := fun _ : Option Move => Unit) test
  let finish : Unit ⊕ Move → Expr (CableIn q (d+1) ⊕ (Σ _ : Option Move, Unit)) := Sum.elim
    (fun _ => .and (.input (.inl (.inl ()))) (.not (.input (.inr ⟨none,()⟩))))
    (fun t => .and (.input (.inr ⟨some t,()⟩))
      (every fun j : Fin n => if j < Fintype.equivFin Move t
        then .not (.input (.inr ⟨some ((Fintype.equivFin Move).symm j),()⟩)) else .const true))
  let f := bank.withInput.step finish
  have hit (b) (x y : I → Deck (d+1)) (s : Option Move) :
      bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inr ⟨s,()⟩) = true ↔
        y = x * reduceMove d (disp s) := by
    rw [Frame.withInput_eval_inr,hb,he]
    constructor
    · intro h; funext i; simpa [Function.comp_def] using congrFun h (enum.symm i)
    · intro h; subst y; rfl
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro b x y
    apply Bool.eq_iff_iff.mpr
    simp only [f,Frame.step_eval,finish,Sum.elim_inl,Expr.eval,Bool.and_eq_true,Frame.withInput_eval_inl,
      Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq]
    change (b = true ∧ ¬ bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inr ⟨none,()⟩) = true) ↔ _
    rw [hit]
    have h : reduceMove d (disp none) = 1 := funext fun _ => rfl
    rw [h,mul_one]; exact and_congr_right fun _ => ne_comm
  · intro b x y t
    simp only [f,Frame.step_eval,finish,Sum.elim_inr,Expr.eval,Bool.and_eq_true,every_eval,hit]
    apply and_congr_right
    intro _
    constructor
    · intro h j hj
      apply le_of_not_gt
      intro hlt
      have hl : j < Fintype.equivFin Move t := hlt
      have hno := h j
      rw [ite_eq_left hl] at hno
      change (! bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum))
        (.inr ⟨some ((Fintype.equivFin Move).symm j),()⟩)) = true at hno
      have hy := (hit b x y (some ((Fintype.equivFin Move).symm j))).mpr (Finset.mem_filter.mp hj).2
      rw [hy] at hno; contradiction
    · intro h j
      by_cases hj : j < Fintype.equivFin Move t
      · rw [ite_eq_left hj]
        change (! bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum))
          (.inr ⟨some ((Fintype.equivFin Move).symm j),()⟩)) = true
        rw [Bool.not_eq_true',Bool.eq_false_iff]
        intro heq
        let t' : Move := (Fintype.equivFin Move).symm j
        have hs : y = x * reduceMove d t'.val := (hit b x y (some t')).mp heq
        have hm : j ∈ SiteRoutes.alignedIndices L d x y := Finset.mem_filter.mpr ⟨Finset.mem_univ j,hs⟩
        exact hj.not_ge (h j hm)
      · simp [hj,Expr.eval]
  · have hn : Fintype.card (Unit ⊕ Move) = n+1 := by simp [n,Nat.add_comm]
    have hbnd := Frame.step_size_le bank.withInput finish (3*n+4) (by
      rintro (u|t)
      · change 4 ≤ _; omega
      · change 1 + _ + 1 ≤ _
        have h := every_size (fun j : Fin n => if j < Fintype.equivFin Move t
          then Expr.not (Expr.input (Sum.inr (⟨some ((Fintype.equivFin Move).symm j),()⟩ : Σ _ : Option Move,Unit)))
          else (Expr.const true : Expr (CableIn q (d+1) ⊕ (Σ _ : Option Move,Unit)))) 2
          (fun j => by split <;> simp [Expr.size])
        omega)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,nsmul_eq_mul] at hsum
    rw [Frame.withInput_size,hn] at hbnd
    have h := hc (d+2) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_numeral,
      TimeBound.eval_pow,TimeBound.eval_variable] at h
    change (bank.withInput.step finish).size ≤ _
    apply hbnd.trans
    have hs' : bank.size ≤ 1+(n+1)*(M*(d+2)^m) := hbank.trans (Nat.add_le_add_left hsum 1)
    omega

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSiteFrame.lean
section

/-!
# Computing a moved terminal site's tile from its stored row

The input is a relative catalog index and the product deck coordinates. Deep
levels use modular quaternion arithmetic. The finitely many shallow levels
use finite residue tables with the same geometric semantics.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Shortening.Catalog Shortening.PublicRelative Epoch
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {I : Type} [Fintype I] {q a : ℕ} (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I))

/-- Stored relative catalog tag and tile coordinates at a lifted site. -/
noncomputable def liftRow (l : ℕ) (x : HyperbolicHost I) (hx : normalize x ∈ S) :
    ↥S ⊕ ProductSlots q l → Bool :=
  Sum.elim (fun t => decide (t=(⟨normalize x,hx⟩ : ↥S))) (tileWord enum l x)

/-- Geometric interpretation of the modular output on all attained rows. -/
def MovesSite {g : I → Cover.Frame.SL} (l : ℕ)
    (f : Frame (↥S ⊕ ProductSlots q (l+2*a)) (ProductSlots q l)) : Prop :=
  ∀ x (hx : normalize x ∈ S), f.eval (liftRow enum S (l+2*a) x hx) =
    tileWord enum l (motion (Equiv.refl I) g x)

private theorem deep_frames {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, MovesSite (a := a) enum S (g := g) (d+2*a) f ∧
      f.size ≤ C*(d+1)^k := by
  let rel (t : ↥S) (i : Fin q) := (t.val (enum i)).toSL2R
  obtain ⟨C,k,h⟩ := geometricPackRow_frames (T := ↥S) (I := Empty) (fun i : Fin q => hg (enum i))
  refine ⟨C+90*q*(6*a+2)+S.card, max 1 k,?_⟩
  intro d hd
  let l := d+2*a
  let X := ↥S ⊕ ProductSlots q (l+2*a)
  obtain ⟨f,hsize,he⟩ := h d hd (Equiv.refl _) rel (fun _ _ j => j.elim)
  let pins : ↥S ⊕ (ProductSlots q l ⊕ ProductSlots q (l+2*a)) → Expr X := Sum.elim
    (fun t => .input (.inl t)) (Sum.elim (fun s => .const (productWires l (fun _ : Fin q => 1) s))
      (fun s => .input (.inr s)))
  let read := (Frame.initial id).step pins
  refine ⟨(f.select Sum.inl).subst read,?_,?_⟩
  · intro x hx
    let t : ↥S := ⟨normalize x,hx⟩
    let one (i : Fin q) : gamma 1 := 1
    let old i := carry x (enum i)
    have hr : read.eval (liftRow enum S _ x hx) =
        rowInput t (fun i => (one i : Deck l)) (fun i => (old i : Deck (l+2*a))) := by
      funext j
      rcases j with u | s | s <;> simp [read,pins,liftRow,rowInput,Expr.eval,one,old,t,tileWord]
    funext j
    rw [Frame.subst_eval,hr,Frame.select_eval,he t one old]
    change deckWires l (Cover.Frame.frameCarry (gammaSL 1 1 * (g (enum j.1) *
      (gammaSL 1 (carry x (enum j.1)) * (normalize x (enum j.1)).toSL2R))) : Deck l) j.2 = _
    rw [map_one,one_mul]
    unfold Cover.Frame.frameCarry
    rw [mul_smul,mul_smul,UpperHalfPlane.toSL2R_smul_I,carry_smul_normalize]
    rfl
  · have hr := Frame.step_size_le (Frame.initial (id : X → X)) pins 1 (by
        rintro (t | s | s) <;> rfl)
    have hout : read.size ≤ S.card + 90*q*(l+1)+90*q*(l+2*a+1) := by
      simpa [read,ProductSlots,StackFrame.Slots,width,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,
        Nat.mul_assoc,Nat.add_assoc] using hr
    have hu : (d+1)^k ≤ (d+1)^max 1 k := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hlin : d+1 ≤ (d+1)^max 1 k := (pow_one (d+1)).symm.le.trans
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    rw [Frame.subst_size,Frame.select_size]
    -- Wiring the fixed unit shift uses one gate per field.
    have h1 : S.card ≤ S.card*(d+1)^max 1 k := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    have hl : (l+1)+(l+2*a+1) ≤ (6*a+2)*(d+1)^max 1 k :=
      (show (l+1)+(l+2*a+1) ≤ (6*a+2)*(d+1) by dsimp [l]; nlinarith).trans
        (Nat.mul_le_mul_left _ hlin)
    have h₂ := Nat.mul_le_mul_left (90*q) hl
    have h₃ := Nat.mul_le_mul_left C hu
    rw [Nat.mul_add] at h₂
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
    omega

/-- The quotient point represented by a tile and a relative position. -/
private noncomputable def pointFromTile (l : ℕ) (z : UpperHalfPlane) : Deck l → Surface l :=
  Quotient.lift (fun b : gamma 1 => projectPoint l (gammaSL 1 b • z)) (by
    intro a b h
    have h' := QuotientGroup.leftRel_apply.mp h
    have hc : b.val * a.val⁻¹ ∈ gamma l := (gammaNormal _).mem_comm h'
    let c : gamma l := ⟨_,hc⟩
    apply Quotient.sound
    refine ⟨c,?_⟩
    change gammaSL 1 (b*a⁻¹) • (gammaSL 1 a • z) = _
    simp [mul_smul])

private theorem small_frame {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) (d : ℕ) :
    ∃ f, MovesSite (a := a) enum S (g := g) (d+2) f := by
  let l := d+2
  let z := l+2*a
  let A := ↥S × (Fin q → Deck z)
  let enc (v : A) : ↥S ⊕ ProductSlots q z → Bool :=
    Sum.elim (fun t => decide (t=v.1)) (productWires z v.2)
  let point (v : A) : SurfaceHost I z :=
    WithLp.toLp 2 fun i => pointFromTile z (v.1.val i) (v.2 (enum.symm i))
  let table (v : A) := productWires l fun i => productAddress (d+1)
    (productMotion l (Equiv.refl _) hg (point v)) (enum i)
  have inj : Function.Injective enc := by
    intro x y eqn
    apply Prod.ext
    · have hh := congrFun eqn (.inl x.1)
      simpa [enc] using hh
    · funext i
      apply deckWires_injective z
      exact funext fun j => congrFun eqn (.inr (i,j))
  obtain ⟨f,_,hf⟩ := lookupFrame enc inj table
  refine ⟨f,?_⟩
  intro x hx
  let key : A := (⟨normalize x,hx⟩,fun i => (carry x (enum i) : Deck z))
  have hp : point key = productProjection z x := by
    ext1 i
    change pointFromTile z (normalize x i) (carry x (enum (enum.symm i)) : Deck z) = _
    rw [Equiv.apply_symm_apply]
    change projectPoint z (gammaSL 1 (carry x i) • normalize x i) = _
    rw [carry_smul_normalize]; rfl
  have he : liftRow enum S z x hx = enc key := rfl
  rw [he,hf]
  change productWires l (fun i => productAddress (d+1) (productMotion l (Equiv.refl _) hg (point key)) (enum i)) = _
  rw [hp]; rfl

/-- For every output level at least two the actual rounded site address is
read by a polynomial-size shared circuit. The constants depend only on the
fixed motion and catalog. -/
theorem site_frames {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C k : ℕ, ∀ d, ∃ f, MovesSite (a := a) enum S (g := g) (d+2) f ∧ f.size ≤ C*(d+3)^k := by
  obtain ⟨C,k,hdeep⟩ := deep_frames enum S hg
  choose f hf using fun i : Fin (2*a) => small_frame enum S hg i.val
  let M := Finset.univ.sup (fun i => (f i).size)
  refine ⟨C+M,k,?_⟩
  intro d
  by_cases hd : d+1 < 2*a
  · let i : Fin (2*a) := ⟨d,by omega⟩
    refine ⟨f i,hf i,(Finset.le_sup (f := fun i => (f i).size) (Finset.mem_univ i)).trans ?_⟩
    exact (Nat.le_add_left M C).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 2*a ≤ d+1 by omega)
    have hz : d+2 = (u+1)+2*a := by omega
    obtain ⟨y,hy,hs⟩ := hdeep (u+1) (by omega)
    rw [hz]
    refine ⟨y,hy,hs.trans ?_⟩
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left (by omega) _)

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalCandidate.lean
section

/-!
# Stable route rows for a candidate terminal motion

One parallel bank moves the physical sites. A sparse join retrieves the two
moved addresses at every cable. The resulting tests determine its new charge
and canonical move. Site numbers, port attachments, widths and occupied
zero-width cables continue to have their original public names.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Catalog PublicRelative PublicSegments PublicEndpoints Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Terminal input columns in the public history circuit's ordinary wire order. -/
abbrev Input (Data : Type*) (V E w : ℕ) := Fin E ⊕ Raw Data V E w w

variable {D q lev V E w a : ℕ} {Data P : Type} [Fintype Data] {R : Type*} {bits : P → ℕ}
  (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))

/-- The relative tag and product address are read from the shared geometry column. -/
private def fromField {l : ℕ} (hl : lev+1=l) :
    ↥S ⊕ ProductSlots q l → FieldBit (↥S) (Cube D) (lev+1) :=
  Sum.elim Sum.inl (fun j => .inr (enum j.1, cast (congrArg (fun n => StackFrame.Slots (width n)) hl.symm) j.2))

private theorem fromField_projection {l : ℕ} (hl : lev+1=l) (u : HyperbolicHost (Cube D))
    (h : relative lev (productProjection (lev+1) u) ∈ S) :
    siteBits (productProjection (lev+1) u) h ∘ fromField enum S hl = liftRow enum S l u h := by
  subst l
  funext j
  cases j <;> rfl

private theorem projection_cast {I : Type} {n l : ℕ} (h : n=l) (u : HyperbolicHost I) :
    levelCast h (productProjection n u) = productProjection l u := by cases h; rfl

variable {d : ℕ} (hl : lev+1=d+2+2*a)
  (field : FieldBit (↥S) (Cube D) (lev+1) → Data) {g : Cube D → Cover.Frame.SL}
  (hg : ∀ i, Cover.Frame.Clears (g i) a)

/-- The moved quotient address used by the terminal width objective. -/
noncomputable def addressAfter (v : SurfaceHost (Cube D) (lev+1)) : Cube D → Deck (d+2) :=
  productAddress (d+1) (productMotion (d+2) (Equiv.refl _) hg (levelCast hl v))

variable {p : PlacedPack D P bits R (Cube D) lev} (dir : Normalized.Directory p V E)

/-- Exact low coordinates on each occupied site in its original row. -/
theorem movedSiteBank (one : Frame (↥S ⊕ ProductSlots q (d+2+2*a)) (ProductSlots q (d+2)))
    (ho : MovesSite enum S (g := g) (d+2) one) :
    ∃ f : Frame (Input Data V E w) (Fin V × ProductSlots q (d+2)), f.size ≤ 1+V*one.size ∧
      ∀ {P : Type} {R : Type*} {bits : P → ℕ} {p : PlacedPack D P bits R (Cube D) lev}
        (dir : Normalized.Directory p V E) (x : Input Data V E w → Bool), dir.Reads S field x →
        ∀ v j, f.eval x (dir.sites v,j) = productWires (d+2) (addressAfter hl hg (p.site v) ∘ enum) j := by
  let pin (i : Fin V) j : Input Data V E w := .inr (.inr (.inl (i,field (fromField enum S hl j))))
  let lane i := one.subst (Frame.initial (pin i))
  obtain ⟨bank,hb,he⟩ := exists_parallelFrames (out := fun _ : Fin V => ProductSlots q (d+2)) lane
  refine ⟨bank.select (fun j => ⟨j.1,j.2⟩),?_,?_⟩
  · simpa [lane] using hb
  · intro P R bits p dir x h v j
    obtain ⟨u,hu⟩ := Framed.exists_site_lift (lev+1) (p.site v)
    have hc := h.geometry.valid v
    rw [← hu] at hc
    have hr : (Frame.initial (pin (dir.sites v))).eval x = liftRow enum S (d+2+2*a) u hc := by
      rw [← fromField_projection enum S hl u hc]
      funext t
      rw [Frame.initial_eval]
      change x (.inr (.inr (.inl (dir.sites v,field (fromField enum S hl t))))) = _
      have hz := h.geometry.payload v (fromField enum S hl t)
      simpa only [Function.comp_apply,← hu] using hz
    rw [Frame.select_eval,he,show lane (dir.sites v) = one.subst (Frame.initial (pin (dir.sites v))) from rfl,
      Frame.subst_eval,hr,ho u hc]
    rw [addressAfter,← hu,projection_cast]; rfl

/-- Exact wires of a full candidate, prior to the global comparison of scores. -/
structure CandidateRows (L : ℝ) (y : RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w → Bool) : Prop where
  /-- The same stored addresses and widths, including holes. -/
  names : PublicEndpoints.Represents p.pack.layout dir.sites dir.cables dir.dummy (fun j => y (.inr (.inr j)))
  /-- Candidate tile coordinates at every physical vertex. -/
  origins : ∀ v j, y (.inr (.inr (.inl (dir.sites v,j)))) =
    productWires (d+2) (addressAfter hl hg (p.site v) ∘ enum) j
  /-- Stable occupancy of all physical cable names. -/
  present : ∀ i, y (.inl (i,.inl ())) = true ↔ i ∈ Set.range dir.cables
  /-- Charge mask after the endpoint test. -/
  active : ∀ e, y (.inr (.inl (dir.cables e))) = (p.charged e && decide
    (addressAfter hl hg (p.site (p.pack.layout.src e)) ≠ addressAfter hl hg (p.site (p.pack.layout.dst e))))
  /-- Padding is never charged. -/
  hole : ∀ i, i ∉ Set.range dir.cables → y (.inr (.inl i)) = false
  /-- Move selection agrees with the exact product group equality and fixed list order. -/
  moves : ∀ e t, let src := addressAfter hl hg (p.site (p.pack.layout.src e))
                 let dst := addressAfter hl hg (p.site (p.pack.layout.dst e))
                 y (.inl (dir.cables e,.inr t)) = true ↔
                   dst = src * reduceMove (d+1) t.val ∧
                     ∀ j ∈ SiteRoutes.alignedIndices L (d+1) src dst, Fintype.equivFin _ t ≤ j

set_option maxHeartbeats 1800000 in
/-- One sparse join of the candidate's moved site coordinates handles all
endpoint queries. Its two remaining gate terms are one site frame per site
and one move test per cable. -/
theorem candidate_frames (L : ℝ) (fit : V ≤ 2^w)
    (one : Frame (↥S ⊕ ProductSlots q (d+2+2*a)) (ProductSlots q (d+2)))
    (ho : MovesSite enum S (g := g) (d+2) one)
    (move : Frame (CableIn q (d+2)) (Unit ⊕ ↥(allowedMoves (Cube D) L)))
    (hm : MoveSemantics enum L (d+1) move) :
    ∃ f : Frame (Input Data V E w) (RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w),
      f.size ≤ (1+V*one.size) + 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+Fintype.card (ProductSlots q (d+2))+1)^3 +
        (1+E*move.size) ∧
      ∀ {P : Type} {R : Type*} {bits : P → ℕ} {p : PlacedPack D P bits R (Cube D) lev}
        (dir : Normalized.Directory p V E) (x : Input Data V E w → Bool), dir.Reads S field x →
        CandidateRows enum hl hg dir L (f.eval x) := by
  let T := ProductSlots q (d+2)
  let X := Input Data V E w
  obtain ⟨sites,hsites,horigin⟩ := movedSiteBank (V := V) (E := E) (w := w) enum S hl field hg one ho
  let old := Frame.initial (fun j : Fin E × (Fin w ⊕ Bool × Fin w) => (.inr (.inr (.inr j)) : X))
  let place := parallelFrame sites old
  let join := PublicEndpoints.join T w fit (cables := E)
  let both := (join.subst place).withInput
  let Aug := X ⊕ PublicEndpoints.Outputs T V E w w
  let read (e : Fin E) : CableIn q (d+2) → Aug :=
    Sum.elim (fun _ => .inl (.inr (.inl e))) (fun j => .inr (.inr ((e,j.1),j.2)))
  let lane (i : Fin E) := move.subst (Frame.initial (read i))
  obtain ⟨bank,hbank,heval⟩ := exists_parallelFrames (out := fun _ : Fin E => Unit ⊕ ↥(allowedMoves (Cube D) L)) lane
  let pin : RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w → Aug ⊕ (Σ _ : Fin E, Unit ⊕ ↥(allowedMoves (Cube D) L)) :=
    Sum.elim (fun j => j.2.elim (fun _ => .inl (.inl (.inl j.1))) (fun t => .inr ⟨j.1,.inr t⟩))
      (Sum.elim (fun e => .inr ⟨e,.inl ()⟩) (fun j => .inl (.inr (.inl j))))
  let f := (bank.withInput.subst both).select pin
  refine ⟨f,?_,?_⟩
  · have hj := PublicEndpoints.join_size (cables := E) T w fit
    have hb : bank.size ≤ 1+E*move.size := by simpa [lane] using hbank
    have htotal : f.size = (sites.size+join.size)+bank.size := by
      change (bank.withInput.subst both).size = _
      rw [Frame.subst_size]
      change (join.subst place).size+bank.size = _
      rw [Frame.subst_size]
      change (parallelFrame sites old).size+join.size+bank.size = _
      rw [parallelFrame_size,show old.size = 0 from rfl,add_zero]
    rw [htotal]
    exact Nat.add_le_add (Nat.add_le_add hsites hj) hb
  · intro P R bits p dir x hx
    have names : PublicEndpoints.Represents p.pack.layout dir.sites dir.cables dir.dummy (place.eval x) := by
      constructor
      · intro i side
        simpa [address,place,old] using hx.geometry.names.addresses i side
      · intro i
        simpa [place,old] using hx.geometry.names.widths i
    have copied (j : PublicEndpoints.Inputs T V E w w) : f.eval x (.inr (.inr j)) = place.eval x j := by
      simp only [f,pin,Frame.select_eval,Sum.elim_inr,Frame.subst_eval,Frame.withInput_eval_inl]
      change (join.subst place).withInput.eval x (.inr (.inl j)) = _
      rw [Frame.withInput_eval_inr,Frame.subst_eval]
      exact join_input fit _ _
    have org (v : p.pack.layout.Site) (j : T) : place.eval x (.inl (dir.sites v,j)) =
        productWires (d+2) (addressAfter hl hg (p.site v) ∘ enum) j := by
      rw [show place = parallelFrame sites old from rfl,parallelFrame_eval_inl]
      exact horigin dir x hx v j
    have present (i : Fin E) : f.eval x (.inl (i,.inl ())) = x (.inl i) := by
      simp only [f,pin,Frame.select_eval,Sum.elim_inl,Frame.subst_eval,Frame.withInput_eval_inl]
      exact Frame.withInput_eval_inl _ _ _
    have test (i : Fin E) (j : Unit ⊕ ↥(allowedMoves (Cube D) L)) :
        f.eval x (j.elim (fun _ => .inr (.inl i)) (fun t => .inl (i,.inr t))) =
          move.eval ((Frame.initial (read i)).eval (both.eval x)) j := by
      cases j with
      | inl u => cases u; simp [f,pin,Frame.subst_eval,heval,lane]
      | inr t => simp [f,pin,Frame.subst_eval,heval,lane]
    have read_pair (i : Fin E) (v u : p.pack.layout.Site) (z : ℕ)
        (hj : JoinedRow fit (place.eval x) i (dir.sites v) (dir.sites u) z) :
        (Frame.initial (read i)).eval (both.eval x) = cableInput (x (.inr (.inl i)))
          (addressAfter hl hg (p.site v) ∘ enum) (addressAfter hl hg (p.site u) ∘ enum) := by
      funext j
      rcases j with t | ⟨b,j⟩
      · simp [read,both,cableInput]
      · cases b
        · simp only [Frame.initial_eval,read,Sum.elim_inr,both,Frame.withInput_eval_inr,Frame.subst_eval]
          exact (hj.2.1 j).trans (org u j)
        · simp only [Frame.initial_eval,read,Sum.elim_inr,both,Frame.withInput_eval_inr,Frame.subst_eval]
          exact (hj.1 j).trans (org v j)
    have pair (e : p.pack.layout.Edge) := read_pair (dir.cables e) (p.pack.layout.src e) (p.pack.layout.dst e)
      (p.pack.layout.width e) (join_occupied p.pack.layout dir.sites dir.cables dir.dummy fit names e)
    refine ⟨?_,fun v j => (copied _).trans (org v j),fun i => (present i).symm ▸ hx.present i,?_,?_,?_⟩
    · have h := funext copied
      exact h.symm ▸ names
    · intro e
      apply (test (dir.cables e) (.inl ())).trans
      rw [pair,hm.charge]
      exact congrArg (fun b => b && _) (hx.geometry.charge e)
    · intro i hi
      let v := dir.dummy (Packing.Names.rowSlot i)
      have h := read_pair i v v 0 (join_unused p.pack.layout dir.sites dir.cables dir.dummy fit names i hi)
      apply (test i (.inl ())).trans
      rw [h,hm.charge]
      simp
    · intro e t
      have ht := test (dir.cables e) (.inr t)
      change f.eval x (.inl (dir.cables e,.inr t)) = _ at ht
      rw [ht,pair]
      exact hm.first _ _ _ _

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalPhysical.lean
section

/-!
# Terminal score and selected routes on the physical pack

The sum over padded cable slots counts each physical width once. Distinct
moved addresses imply that the original charged wire had positive length.
The compiled least alignment agrees with the move carried by the calibrated
site output, even when two integral moves coincide at the current level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Epoch.Round Catalog PublicRelative PublicSegments
open PublicEndpoints PublicCapacity Crossing
open scoped Classical

variable {D q d lev V E w a : ℕ} {P : Type} {R : Type*} {bits : P → ℕ}
  {enum : Fin q ≃ Cube D} {hl : lev+1=d+2+2*a}
  {g : Cube D → Cover.Frame.SL} {hg : ∀ i, Cover.Frame.Clears (g i) a}
  {p : PlacedPack D P bits R (Cube D) lev} {dir : Normalized.Directory p V E} {L : ℝ}
  {y : RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w → Bool}

/-- Rounding a coincident pair never separates its addresses. Consequently
the old charge field gives the same test as the positive-length mask. -/
private theorem charge_iff (e : p.pack.layout.Edge) :
    (p.charged e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e))) ↔
    (p.active e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e))) := by
  rw [p.active_iff]
  constructor
  · rintro ⟨hc,hn⟩; exact ⟨⟨hc,fun h => hn (congrArg (addressAfter hl hg) h)⟩,hn⟩
  · exact fun h => ⟨h.1.1,h.2⟩

/-- Exact physical integer width represented by the word-sum of this candidate. -/
theorem CandidateRows.score (h : CandidateRows enum hl hg dir L y) :
    (∑ i, if y (.inr (.inl i)) then ParseBatchSort.value (fun j => y (.inr (.inr (.inr (i,.inl j))))) else 0) =
      terminalScore p.pack (fun v => productMotion (d+2) (Equiv.refl _) hg (levelCast hl (p.site v))) p.active := by
  unfold terminalScore
  symm
  apply Fintype.sum_of_injective dir.cables dir.cables.injective
  · intro i hi
    simp [h.hole i hi]
  · intro e
    rw [h.active,h.names.widths]
    change (if p.active e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e)) then p.pack.layout.width e else 0) =
      if p.charged e && decide _ then storedWidth p.pack.layout dir.cables dir.dummy (dir.cables e) else 0
    have hw := Packing.Names.width_slot p.pack.layout dir.cables dir.dummy e
    change storedWidth p.pack.layout dir.cables dir.dummy (dir.cables e) = p.pack.layout.width e at hw
    rw [hw]
    simp only [Bool.and_eq_true,decide_eq_true_eq,charge_iff (hl := hl) (hg := hg)]

/-- The same reserved sparse rows, now interpreted as rows of the site pack. -/
def boundaryRows (dir : Normalized.Directory p V E) : Rows ⟨V,E⟩ p.pack.layout :=
  ⟨dir.sites,dir.cables⟩

set_option maxHeartbeats 1200000 in
/-- The returned data form the next subdivision's public route-row input. -/
theorem CandidateRows.ready (h : CandidateRows enum hl hg dir L y) (r : SiteRoutes p.pack (Cube D) (d+1) L)
    (hs : ∀ v, reduceMove (d+1) (r.origin v) = addressAfter hl hg (p.site v))
    (ha : ∀ e, r.active e ↔ p.active e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e))) (hm : r.FirstAligned) :
    RouteRows.Ready enum p.pack r (boundaryRows dir) dir.dummy y := by
  refine ⟨h.names,?_,h.present,?_,h.hole,?_⟩
  · intro v j
    change y (.inr (.inr (.inl (dir.sites v,j)))) = _
    rw [h.origins v j,← hs]
    rfl
  · intro e
    change y (.inr (.inl (dir.cables e))) = _
    rw [h.active]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact (charge_iff e).trans (ha e).symm
  · intro e he t
    apply Bool.eq_iff_iff.mpr
    let src := addressAfter hl hg (p.site (p.pack.layout.src e))
    let dst := addressAfter hl hg (p.site (p.pack.layout.dst e))
    have hx := h.moves e t
    change y (.inl (dir.cables e,.inr t)) = true ↔ dst = src * reduceMove (d+1) t.val ∧ _ at hx
    change y (.inl (dir.cables e,.inr t)) = true ↔ decide _ = true
    rw [hx,decide_eq_true_eq]
    let τ := r.step e he
    let ord := Fintype.equivFin ↥(allowedMoves (Cube D) L)
    have hit : dst = src * reduceMove (d+1) τ.val := by
      change addressAfter hl hg (p.site (p.pack.layout.dst e)) =
        addressAfter hl hg (p.site (p.pack.layout.src e)) * _
      rw [← hs,← hs]; exact r.aligned e he
    have min (j : Fin (Fintype.card ↥(allowedMoves (Cube D) L))) (hj : j ∈ SiteRoutes.alignedIndices L (d+1) src dst) :
        ord τ ≤ j := hm e he j (by rw [hs,hs]; exact hj)
    have mem (v : ↥(allowedMoves (Cube D) L)) (hv : dst = src*reduceMove (d+1) v.val) :
        ord v ∈ SiteRoutes.alignedIndices L (d+1) src dst := by
      simpa only [SiteRoutes.alignedIndices,Finset.mem_filter,Finset.mem_univ,true_and,ord,Equiv.symm_apply_apply] using hv
    constructor
    · rintro ⟨ht,hmin⟩
      exact ord.injective (le_antisymm (hmin (ord τ) (mem τ hit)) (min (ord t) (mem t ht)))
    · rintro rfl; exact ⟨hit,min⟩

end PackedHistoryCircuit.Terminal

namespace PackedHistoryCircuit.RouteRows

open Cover Cover.AddressCircuit Shortening Shortening.Adaptive Shortening.PublicCapacity
open scoped Classical

/-- Relabelling the external ports at an epoch boundary keeps the exact stored
site and cable rows. Each flattened port is still attached to its original site. -/
theorem Ready.flatten {I P : Type} [Fintype I] {K : Type*} {q d D k b w : ℕ} {L : ℝ}
    {enum : Fin q ≃ I} {bits : P → ℕ} {p : Pack D (Port k P b) (width bits k b) K}
    {r : SiteRoutes p I d L} {s : Shape} {rows : Rows s p.layout} {dummy : Fin s.edges → p.layout.Site}
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (h : Ready enum p r rows dummy x) :
    Ready enum (flattenPack b p) r.flatten rows.flatten dummy x :=
  ⟨⟨h.names.addresses,h.names.widths⟩,h.origins,h.present,h.active,h.hole,h.move⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSelection.lean
section

/-!
# A complete public Boolean pass for the terminal site motion

All motion candidates act on the same stored site and cable rows. A single
minimizer supplies the output motion field, all lower tile addresses, and
the move and charge columns of the site pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Epoch.Round Catalog PublicRelative PublicSegments
open PublicEndpoints Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q a m : ℕ} (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))
  (L : ℝ) {u : Fin m → Cover.Frame.SL} (hu : ∀ i, Cover.Frame.Clears (u i) a)

include hu in
private theorem uniformSiteFrames :
    ∃ C k : ℕ, ∀ d (σ : Cube D → Fin m), ∃ f, MovesSite (a := a) enum S (g := u ∘ σ) (d+2) f ∧
      f.size ≤ C*(d+3)^k := by
  choose M b h using fun σ : Cube D → Fin m => site_frames enum S (fun i => hu (σ i))
  refine ⟨Finset.univ.sup M,Finset.univ.sup b,?_⟩
  intro d σ
  obtain ⟨f,hf,hs⟩ := h σ d
  exact ⟨f,hf,hs.trans (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ σ))
    (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ σ))))⟩

/-- A terminal pass returns the selected motion's one-hot name and the whole route table. -/
abbrev Selected (D m : ℕ) (Move : Type*) (q l V E w : ℕ) :=
  (Cube D → Fin m) ⊕ RouteRows.Pins Move q l V E w

/-- Explicit gate bound before absorbing the fixed motion and move lists into the constant. -/
def selectionCost (Move : Type*) [Fintype Move] (n q Cs ks Cm km d V E w : ℕ) : ℕ :=
  1 + n * (1+V*Cs*(d+3)^ks + 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
    (1+E*Cm*(d+3)^km)) + TerminalArgmin.cost Move n q (d+2) V E w

set_option maxHeartbeats 1800000 in
/-- The terminal pass chooses and executes a common minimizing physical motion
using only the prior public descriptor rows. It also returns a readable one-hot
choice for the geometric history, uniformly over all packs and fields. -/
theorem selected_frames (hn : Nonempty (Cube D → Fin m)) :
    ∃ Cs ks Cm km : ℕ, ∀ {Data : Type} [Fintype Data] (d lev : ℕ) (hl : lev+1=d+2+2*a)
      (field : FieldBit (↥S) (Cube D) (lev+1) → Data) (V E w : ℕ), V ≤ 2^w →
      ∃ f : Frame (Input Data V E w) (Selected D m ↥(allowedMoves (Cube D) L) q (d+2) V E w),
        f.size ≤ selectionCost ↥(allowedMoves (Cube D) L) (Fintype.card (Cube D → Fin m)) q Cs ks Cm km d V E w ∧
        ∀ {P : Type} {R : Type*} {bits : P → ℕ} {p : PlacedPack D P bits R (Cube D) lev}
          (dir : Normalized.Directory p V E) (x : Input Data V E w → Bool), dir.Reads S field x →
        let moved (σ : Cube D → Fin m) (v : p.pack.layout.Site) :=
          productMotion (d+2) (Equiv.refl _) (fun i => hu (σ i)) (levelCast hl (p.site v))
        ∃ σ, (∀ τ, terminalScore p.pack (moved σ) p.active ≤ terminalScore p.pack (moved τ) p.active) ∧
          (∀ τ, f.eval x (.inl τ) = decide (τ=σ)) ∧
          CandidateRows enum hl (fun i => hu (σ i)) dir L (f.eval x ∘ Sum.inr) := by
  let Choice := Cube D → Fin m
  let n := Fintype.card Choice
  let order := Fintype.equivFin Choice
  let Move := ↥(allowedMoves (Cube D) L)
  obtain ⟨Cs,ks,hsite⟩ := uniformSiteFrames enum S hu
  obtain ⟨Cm,km,hmove⟩ := move_frames enum L
  refine ⟨Cs,ks,Cm,km,?_⟩
  intro Data _ d lev hl field V E w fit
  let Y := RouteRows.Pins Move q (d+2) V E w
  choose site hsem hsize using fun i : Fin n => hsite d (order.symm i)
  obtain ⟨move,hm,hms⟩ := hmove (d+1)
  choose lane hs hrow using fun i : Fin n =>
    candidate_frames (E := E) enum S hl field (fun k => hu (order.symm i k)) L fit (site i) (hsem i) move hm
  obtain ⟨bank,hbank,he⟩ := exists_parallelFrames (out := fun _ : Fin n => Y) lane
  let table := bank.select (fun j : Fin n × Y => ⟨j.1,j.2⟩)
  obtain ⟨pick,hpick,hbest⟩ := TerminalArgmin.exists_frame Move n q (d+2) V E w
  let f := (pick.subst table).select (Sum.map order id)
  refine ⟨f,?_,?_⟩
  · let M := 1+V*Cs*(d+3)^ks + 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
      (1+E*Cm*(d+3)^km)
    have hc : Fintype.card (ProductSlots q (d+2)) = 90*q*(d+3) := by
      simp [ProductSlots,StackFrame.Slots,Cover.AddressCircuit.width]
      ring
    have hLane (i : Fin n) : (lane i).size ≤ M := by
      apply (hs i).trans
      rw [hc]
      have h₁ := Nat.mul_le_mul_left V (hsize i)
      have h₂ := Nat.mul_le_mul_left E hms
      dsimp only [M]
      rw [Nat.mul_assoc V,Nat.mul_assoc E]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left h₁ 1) _) (Nat.add_le_add_left h₂ 1)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hLane i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    change (pick.subst table).size ≤ _
    rw [Frame.subst_size,show table.size=bank.size from rfl]
    exact Nat.add_le_add (hbank.trans (Nat.add_le_add_left hsum 1)) hpick
  · intro P R bits p dir x hx moved
    let b := table.eval x
    have hr (i : Fin n) : (fun j => b (i,j)) = (lane i).eval x := by
      funext j; exact (Frame.select_eval _ _ _ _).trans (he _ _ _)
    have hz (i : Fin n) : CandidateRows enum hl (fun j => hu (order.symm i j)) dir L (fun j => b (i,j)) :=
      (hr i).symm ▸ hrow i dir x hx
    have hscore (i : Fin n) : TerminalArgmin.score (fun j => b (i,j)) =
        terminalScore p.pack (moved (order.symm i)) p.active := (hz i).score
    have hN : 0 < n := Fintype.card_pos_iff.mpr hn
    obtain ⟨i,hi,hmin⟩ := TerminalArgmin.exists_minimum hN b
    obtain ⟨hflag,hemit⟩ := hbest b
    have row : f.eval x ∘ Sum.inr = fun j => b (i,j) := by
      funext j
      change f.eval x (.inr j) = _
      rw [show f = (pick.subst table).select (Sum.map order id) from rfl,Frame.select_eval,Sum.map_inr,Frame.subst_eval]
      exact hemit i hi j
    refine ⟨order.symm i,?_,?_,row.symm ▸ hz i⟩
    · intro τ
      have h := hmin (order τ)
      simpa only [hscore,Equiv.symm_apply_apply] using h
    · intro τ
      apply Bool.eq_iff_iff.mpr
      rw [show f = (pick.subst table).select (Sum.map order id) from rfl,Frame.select_eval,Sum.map_inl,Frame.subst_eval]
      change pick.eval b (.inl (order τ)) = true ↔ _
      rw [hflag,hi]
      simp [Equiv.eq_symm_apply,eq_comm]

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCompleteRoutes.lean
section

/-! # Accounting for every cable that crosses a physical cell boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

open Cover Crossing Epoch Shortening
open scoped Classical BigOperators

variable {D d : ℕ} {P I : Type} [Fintype I] {K : Type*} {bits : P → ℕ} {L : ℝ}

/-- Every cable with different reduced endpoint addresses is active on this route. -/
def Cover.SiteRoutes.CoversCrossings {p : Pack D P bits K} (s : SiteRoutes p I d L) : Prop :=
  ∀ c, reduceMove d (s.origin (p.layout.src c)) ≠ reduceMove d (s.origin (p.layout.dst c)) → s.active c

/-- The active mask is precisely the set of cables between different reduced endpoint addresses. -/
def Cover.SiteRoutes.ExactCrossings {p : Pack D P bits K} (s : SiteRoutes p I d L) : Prop :=
  ∀ c, s.active c ↔ reduceMove d (s.origin (p.layout.src c)) ≠ reduceMove d (s.origin (p.layout.dst c))

/-- All cables with distinct surface endpoints belong to the physical charge mask. -/
def Shortening.PlacedPack.CoversCrossings (p : PlacedPack D P bits K I d) : Prop :=
  ∀ c, p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c) → p.charged c

/-- For an exact boundary the sum of all crossing cable widths is precisely the measured nonlocal width. -/
theorem Cover.SiteRoutes.intercellWidth_eq {p : Pack D P bits K} (s : SiteRoutes p I d L)
    (mask : s.ExactCrossings) :
    (Diagonal.ExternalSew.intercellWidth p.layout (fun v => reduceMove d (s.origin v)) : ℝ) = s.nonlocalWidth := by
  unfold Diagonal.ExternalSew.intercellWidth testedWidth SiteRoutes.nonlocalWidth
  push_cast
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : s.active c
  · simp [h,(mask c).mp h]
  · simp [h,mt (mask c).mpr h]

/-- On a complete route the measured active width pays for all actual cables that cross its cells. -/
theorem Cover.SiteRoutes.intercellWidth_le {p : Pack D P bits K} (s : SiteRoutes p I d L)
    (complete : s.CoversCrossings) :
    (Diagonal.ExternalSew.intercellWidth p.layout (fun v => reduceMove d (s.origin v)) : ℝ) ≤ s.nonlocalWidth := by
  unfold Diagonal.ExternalSew.intercellWidth testedWidth SiteRoutes.nonlocalWidth
  push_cast
  apply Finset.sum_le_sum
  intro c _
  by_cases h : reduceMove d (s.origin (p.layout.src c)) ≠ reduceMove d (s.origin (p.layout.dst c))
  · simp [h,complete c h]
  · simp only [h,ite_false]
    split_ifs <;> positivity

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCompleteRouteSubdivision.lean
section

/-! # Complete charge masks through physical site subdivision and level reindexing -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open Crossing Shortening Shortening.Adaptive
open scoped Classical

variable {D d : ℕ} {P I : Type} [Fintype I] {K : Type*} {bits : P → ℕ} {L h : ℝ}
    {p : Pack D P bits K} (s : SiteRoutes p I d L)

/-- Equal reduced site coordinates give the same quotient point in every factor. -/
private theorem site_eq_of_reduction (u v : p.layout.Site)
    (hv : reduceMove d (s.origin u) = reduceMove d (s.origin v)) : s.site u = s.site v := by
  apply PiLp.ext
  intro i
  exact congrArg (deckSite d) (congrFun hv i)

/-- A physically uncharged input cable has no equality vertices, and both original
endpoints have the same surface position. Every hop of an active cable is charged. -/
theorem initialPlaced_coversCrossings [CommSemiring K] (hh : 0 < h) (complete : s.CoversCrossings) :
    (s.initialPlacedPack hh).CoversCrossings := by
  rintro ⟨c,j⟩ hne
  change s.active c = true
  by_contra hn
  have hzero : (s.routes h).interior c = 0 := by simp [routes,hn]
  have j0 : j = 0 := Fin.ext (by have := j.isLt; omega)
  have jlast : j = Fin.last ((s.routes h).interior c) := Fin.ext (by simp [hzero,j0])
  apply hne
  change s.physical h ((p.layout.subdivide (s.routes h)).src ⟨c,j⟩) =
    s.physical h ((p.layout.subdivide (s.routes h)).dst ⟨c,j⟩)
  conv_lhs => rw [j0]
  conv_rhs => rw [jlast]
  simp only [Network.subdivide,Fin.cases_zero,Fin.lastCases_last,physical,Sum.elim_inl]
  exact s.site_eq_of_reduction _ _ (not_ne_iff.mp fun h => hn (complete c h))

/-- Relabeling a depth carries the completeness of the original route. -/
theorem CoversCrossings.reindex {d' : ℕ} (complete : s.CoversCrossings) (eqn : d = d') :
    (reindexRoutes eqn s).CoversCrossings := by subst d'; exact complete

/-- A complete input remains complete under identification of its stored dependent pack and route. -/
theorem CoversCrossings.of_heq {d' : ℕ} {p' : Pack D P bits K} (s' : SiteRoutes p' I d' L) (hd : d' = d)
    (hp : p' = p) (hs : HEq s' s) (complete : s.CoversCrossings) : s'.CoversCrossings := by
  subst d'
  subst p'
  cases eq_of_heq hs
  exact complete

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSchedule.lean
section

/-!
# Executable terminal rounding on a calibrated dense epoch

The schedule supplies the finite terminal catalog, motions and level drop.
The same Boolean frame works on every terminal histogram. Its selected
motion realizes the calibrated site expansion and its returned sparse rows
are exactly the input format of the next epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Shortening Shortening.Adaptive Epoch Cover Crossing Terminal Shortening.PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] BorderVNP.Epoch.Round.portFintype

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
  (S : SiteSchedule e) (enum : Fin q ≃ Cube D)

/-- All columns of a public terminal pass are certified on every occupied
input assignment of the schedule's last catalog. -/
def TerminalFrame {Data : Type} [Fintype Data] (d V E w : ℕ)
    (field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data)
    (f : Frame (Terminal.Input Data V E w) (Selected D S.motions ↥(allowedMoves (Cube D) S.budget) q (d+2) V E w)) : Prop :=
  ∀ {P : Type} {bits : P → ℕ} {p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)}
    (dir : Directory p V E) (x : Terminal.Input Data V E w → Bool), dir.Reads (S.source.catalog S.rounds) field x →
    ∃ σ, S.Minimizes p σ ∧ (∀ τ, f.eval x (.inl τ) = decide (τ=σ)) ∧
      CandidateRows enum (S.finish_level d) (fun i => S.clears (σ i)) dir S.budget (f.eval x ∘ Sum.inr)

/-- A single nearly linear gate bound covers all terminal packs in all epochs
of the fixed schedule, including the full occupied and move rows. -/
theorem terminal_frames : ∃ G k : ℕ, ∀ {Data : Type} [Fintype Data] (d V E w : ℕ)
    (field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data), V ≤ 2^w →
    ∃ f, S.TerminalFrame enum d V E w field f ∧ f.size ≤ (V+E+1)*G*(d+w+Nat.clog 2 (V+2*E+1)+3)^k := by
  obtain ⟨Cs,ks,Cm,km,h⟩ := selected_frames enum (S.source.catalog S.rounds) S.budget S.clears S.hasMotion
  obtain ⟨G,k,hbound⟩ := TerminalArgmin.whole_cost_le ↥(allowedMoves (Cube D) S.budget)
    (Fintype.card (Cube D → Fin S.motions)) q Cs ks Cm km
  refine ⟨G,k,?_⟩
  intro Data _ d V E w field fit
  obtain ⟨f,hf,hr⟩ := h d (S.level d S.rounds) (S.finish_level d) field V E w fit
  exact ⟨f,fun dir x hx => hr dir x hx,hf.trans (hbound d V E w)⟩

variable {S enum} {d V E w : ℕ} {Data : Type} [Fintype Data]
  {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data}
  {f : Frame (Terminal.Input Data V E w) (Selected D S.motions ↥(allowedMoves (Cube D) S.budget) q (d+2) V E w)}
  {P : Type} [Fintype P] {bits : P → ℕ} {M : SiteMachine S d P bits}

/-- The selected rows on the actual enumerated output, after flattening its
external port labels, satisfy the complete next-epoch input contract. -/
theorem TerminalFrame.returnedRows (cert : S.TerminalFrame enum d V E w field f)
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : SiteExecution S M input route)
    (j : Fin run.expansion.terms) (dir : Directory (M.F.terminal run.flat (run.enum j)) V E)
    (x : Terminal.Input Data V E w → Bool) (reads : dir.Reads (S.source.catalog S.rounds) field x)
    (selected : f.eval x (.inl (run.selected (run.enum j))) = true) :
    RouteRows.Ready enum (run.expansion.pack j) (run.expansion.routes j)
      (boundaryRows dir).flatten dir.dummy (f.eval x ∘ Sum.inr) := by
  obtain ⟨σ,_,flags,rows⟩ := cert dir x reads
  have heq : run.selected (run.enum j) = σ := of_decide_eq_true ((flags _).symm.trans selected)
  subst σ
  apply RouteRows.Ready.flatten
  exact rows.ready (run.out (run.enum j)).routes (run.origins (run.enum j))
    (run.charges (run.enum j)) (run.first (run.enum j))

end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalEnriched.lean
section

/-!
# Compiled terminal rounding on the complete stored state

The input directory may be part of an enriched state whose history includes
data beyond its placed tensor network. The motion computed on each such
histogram supplies both the calibrated physical output and the exact
flattened route rows used by the next epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Shortening Shortening.Adaptive Shortening.Catalog Epoch Epoch.Round Cover Crossing Terminal Shortening.PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u v

variable {D m q : ℕ} [NeZero D] {K : Type v} [Field K] {e : PaidIdentity K D m}
    {S : SiteSchedule e} {enum : Fin q ≃ Cube D} {d V E w : ℕ} {Data : Type} [Fintype Data]
    {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data}
    {f : Frame (Terminal.Input Data V E w)
      (Selected D S.motions ↥(allowedMoves (Cube D) S.budget) q (d+2) V E w)}
    {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u}
    {view : S.GeometricView d P bits states} {F : S.EnrichedProgram d view}

/-- The public frame on the actual enriched terminal data chooses the common
motion for each complete histogram. The same enriched physical output meets
the calibrated potential and exact tensor bounds, and realizes every public
route row after flattening the exterior ports. -/
theorem RunsEnriched.withReturnedRows (runs : S.RunsEnriched.{u,v} d)
    (cert : S.TerminalFrame enum d V E w field f)
    (placed : ∀ z, PlacedAt (S.source.catalog S.rounds) S.radius (view S.rounds z))
    (measure : ∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
      (S.source.pattern i).mean (S.source.pattern i).motion)) (save : F.SaveNames)
    (flat : Fin (S.fanIn^S.rounds) → states 0)
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    (dir : ∀ i : F.Hist flat, Directory (F.terminal flat i) V E)
    (x : F.Hist flat → Terminal.Input Data V E w → Bool)
    (reads : ∀ i, (dir i).Reads (S.source.catalog S.rounds) field (x i)) :
    ∃ (σ : F.Hist flat → Cube D → Fin S.motions) (out : EnrichedOutput F flat initial σ),
      (∀ i, S.Minimizes (F.terminal flat i) (σ i)) ∧ ∀ i,
      (∀ τ, f.eval (x i) (.inl τ) = decide (τ=σ i)) ∧
      RouteRows.Ready enum (flattenPack S.rounds (F.terminal flat i).pack) (out.out i).routes.flatten
        (boundaryRows (dir i)).flatten (dir i).dummy (f.eval (x i) ∘ Sum.inr) := by
  choose σ hm flags row using fun i => cert (dir i) (x i) (reads i)
  obtain ⟨out⟩ := runs view F placed measure save flat initial σ hm
  refine ⟨σ,out,hm,fun i => ⟨flags i,?_⟩⟩
  exact ((row i).ready (out.out i).routes (out.origins i) (out.charges i) (out.first i)).flatten

/-- The public rows of a prescribed enriched execution at the ordinary
expansion ordinal, with all exterior attachments in row-major order. -/
theorem TerminalFrame.enrichedReturnedRows (cert : S.TerminalFrame enum d V E w field f)
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : EnrichedExecution F input route)
    (j : Fin run.expansion.terms) (dir : Directory (F.terminal run.flat (run.enum j)) V E)
    (x : Terminal.Input Data V E w → Bool) (reads : dir.Reads (S.source.catalog S.rounds) field x)
    (selected : f.eval x (.inl (run.selected (run.enum j))) = true) :
    RouteRows.Ready enum (run.expansion.pack j) (run.expansion.routes j)
      (boundaryRows dir).flatten dir.dummy (f.eval x ∘ Sum.inr) := by
  obtain ⟨σ,_,flags,row⟩ := cert dir x reads
  have heq : run.selected (run.enum j) = σ := of_decide_eq_true ((flags _).symm.trans selected)
  subst σ
  exact (row.ready (run.output.out (run.enum j)).routes (run.output.origins (run.enum j))
    (run.output.charges (run.enum j)) (run.output.first (run.enum j))).flatten

end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedReturn.lean
section

/-! # The compiled terminal frame on the attained outer successor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u v

section Frame

variable {Move X Y Z : Type} [Fintype Move] [Fintype X] [Fintype Y] [Fintype Z] {q w a b : ℕ} {outer inner : Shape}
    (hlev : a=b) (hshape : outer=inner)
    (f : Frame Y (Z ⊕ RouteRows.Pins Move q (a+1) inner.sites inner.edges w))

/-- Use the attained inner state as the terminal frame's input and return all route columns
at their prescribed outer indices. -/
noncomputable def terminalPost : Frame (X ⊕ Y) (RouteRows.Pins Move q (b+1) outer.sites outer.edges w) :=
  (f.subst (Frame.initial Sum.inr)).select (Sum.inr ∘ returnedPin hlev hshape)

/-- Reindexing the output and retaining the terminal inputs adds no gates. -/
theorem terminalPost_size : (terminalPost (X := X) hlev hshape f).size = f.size := by
  simp [terminalPost]

/-- Every computed outer wire is the corresponding wire of the selected terminal frame. -/
theorem terminalPost_eval (x : X → Bool) (y : Y → Bool) :
    (terminalPost hlev hshape f).eval (Sum.elim x y) = f.eval y ∘ Sum.inr ∘ returnedPin hlev hshape := by
  have stored : (Frame.initial (Sum.inr : Y → X ⊕ Y)).eval (Sum.elim x y) = y := funext fun j => by simp
  funext i
  simp [terminalPost,stored]

end Frame

variable {D m : ℕ} [NeZero D] {K : Type v} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t V E w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    {A : ℕ → Type u} {view : S.GeometricView (offset S start t) (Port (fan S) P t) (width bits (fan S) t) A}
    {F : S.EnrichedProgram (offset S start t) view}
    {Data : Type} [Fintype Data]
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (flat : Fin (fan S) → A 0) (words : A S.rounds → Terminal.Input Data V E w → Bool)

/-- The calibrated terminal pass, including its one-hot motion output. -/
noncomputable abbrev TerminalCircuit (S : SiteSchedule e) (Data : Type) [Fintype Data] (d V E w : ℕ) :=
  Frame (Terminal.Input Data V E w) (Terminal.Selected D S.motions ↥(allowedMoves (Cube D) S.budget)
    (Fintype.card (Cube D)) (d+2) V E w)

/-- The native execution and the exact assigned successor on each of its actual histories. -/
structure Returned
    (post : Frame ((Fin (fan S) × Pins S start shape w t) ⊕ Terminal.Input Data V E w)
      (Pins S start shape w (t+1)))
    (dir : ∀ a, Directory (view S.rounds a) V E) (hshape : shape (t+1) = ⟨V,E⟩) where
  /-- The enriched execution on the supplied child packs with their routes at the starting inner level. -/
  run : SiteSchedule.EnrichedExecution F (fun i => (c i).val.pack) (routes deep ht c)
  leaves : run.flat = flat
  /-- Site and cable row numbers of the flattened terminal pack for each attained histogram. -/
  rows : ∀ q : F.Hist run.flat, Rows (shape (t+1)) (flattenPack S.rounds (F.terminal run.flat q).pack).layout
  /-- Endpoint used for the dummy loop at each vacant cable row of the returned pack. -/
  dummy : ∀ q : F.Hist run.flat, Fin (shape (t+1)).edges → (flattenPack S.rounds (F.terminal run.flat q).pack).layout.Site
  rows_eq : ∀ q : F.Hist run.flat, rows q = returnedRows hshape
    (Terminal.boundaryRows (dir (run.root q))).flatten
  dummy_eq : ∀ q : F.Hist run.flat, dummy q = returnedDummy
    (p := flattenPack S.rounds (F.terminal run.flat q).pack) hshape (dir (run.root q)).dummy
  closed : ∀ q : F.Hist run.flat, Good budget (t+1) (State.mk
    (flattenPack S.rounds (F.terminal run.flat q).pack)
    (reindexRoutes (levels S deep ht).2.1 (run.output.out q).routes.flatten) (rows q) (dummy q)
    (post.eval (Sum.elim (childWords c) (words (run.root q)))))

private theorem returnedRows_site {D : ℕ} {K : Type*} {P : Type} {bits : P → ℕ} {p : Pack D P bits K}
    {inner outer : Shape} (hshape : outer = inner) (row : Rows inner p.layout) (v : p.layout.Site) :
    ((returnedRows (p := p) hshape row).site v).val = (row.site v).val := by
  subst outer
  rfl

section Attachment

variable {deep ht c flat words} {post} {dir} {hshape}

/-- The returned site number of each flat external port is the terminal state's stored
site number for the corresponding nested port. -/
theorem Returned.rows_attach (R : Returned (F := F) deep ht c flat words post dir hshape)
    (q : F.Hist R.run.flat) (z : Fin (fan S) × Port (fan S) P t) :
    ((R.rows q).site ((flattenPack S.rounds (F.terminal R.run.flat q).pack).layout.attach z)).val =
      ((dir (R.run.root q)).sites ((F.terminal R.run.flat q).pack.layout.attach
        ((portEquiv S.fanIn (Port (fan S) P t) S.rounds).symm z))).val := by
  rw [R.rows_eq q]
  exact returnedRows_site (p := flattenPack S.rounds (F.terminal R.run.flat q).pack) hshape
    (Terminal.boundaryRows (dir (R.run.root q))).flatten _

end Attachment

variable {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level (offset S start t) S.rounds+1) → Data}

set_option maxHeartbeats 1500000 in
/-- Execute the calibrated terminal motion on the stored named words. Both the physical row
certificate and the expanded record budget refer to the output of this very histogram. -/
theorem returned_execution (hshape : shape (t+1) = ⟨V,E⟩)
    (f : TerminalCircuit S Data (offset S start t) V E w)
    (runs : S.RunsEnriched.{u,v} (offset S start t))
    (cert : S.TerminalFrame (factorEnum D) (offset S start t) V E w field f)
    (placed : ∀ a, PlacedAt (S.source.catalog S.rounds) S.radius (view S.rounds a))
    (measure : ∀ i a, Nonempty (Stage.Measurements (F.stage i a) S.positiveFanIn S.saving S.tolerance
      (S.source.pattern i).mean (S.source.pattern i).motion))
    (save : F.SaveNames) (records : ∀ i a, (F.stage i a).RecordFactor e (S.source.pattern i).record)
    (dir : ∀ a, Directory (view S.rounds a) V E)
    (reads : ∀ a, (dir a).Reads (S.source.catalog S.rounds) field (words a))
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    (originalPack : ∀ i, (initial i).pack = (c i).val.pack)
    (originalRoutes : ∀ i, HEq (initial i).routes (routes deep ht c i))
    (originalPotential : ∀ i, (initial i).routes.potential S.weight = (routes deep ht c i).potential S.weight)
    (nextCap : S.recordFactor*(1+budget t) ≤ 1+budget (t+1)) :
    ∃ R : Returned (F := F) deep ht c flat words (terminalPost (levels S deep ht).2.1 hshape f) dir hshape,
      ∀ q τ, f.eval (words (R.run.root q)) (.inl τ) = decide (τ = R.run.selected q) := by
  let root := (flatChoice F.system flat).term
  obtain ⟨motion,out,minimum,returned⟩ := runs.withReturnedRows cert placed measure save flat initial
    (fun q => dir (root q)) (fun q => words (root q)) (fun q => reads (root q))
  let run : SiteSchedule.EnrichedExecution F (fun i => (c i).val.pack) (routes deep ht c) :=
    ⟨flat,initial,originalPack,originalRoutes,originalPotential,motion,minimum,out⟩
  let nativeRows (q : F.Hist flat) := (Terminal.boundaryRows (dir (root q))).flatten
  let nativeDummy (q : F.Hist flat) := (dir (root q)).dummy
  refine ⟨⟨run,rfl,fun q => returnedRows hshape (nativeRows q),
    fun q => returnedDummy (p := flattenPack S.rounds (F.terminal flat q).pack) hshape (nativeDummy q),
    fun _ => rfl,fun _ => rfl,?_⟩,fun q => (returned q).1⟩
  intro q
  refine ⟨?_,?_⟩
  · have ready := returnedReady (factorEnum D) (levels S deep ht).2.1 hshape (returned q).2
    rw [terminalPost_eval]
    exact ready
  · obtain ⟨fields,within⟩ := inputFields deep ht c
    let data := run.recordFields fields save q
    refine ⟨data,?_⟩
    have hcap := run.recordCertificate fields save records true (budget t) within q
    let route := (run.output.out q).routes.flatten
    change ∀ tile, @localRecords D _ (portFintype (k := fan S) (P := P) (b := t+1)) _
      (flattenPack S.rounds (F.terminal run.flat q).pack).layout true data.prior data.payload
      (fun v => reduceMove (depth S start (t+1)) ((reindexRoutes (levels S deep ht).2.1 route).origin v) = tile) ≤ budget (t+1)
    rw [show portFintype (k := fan S) (P := P) (b := t+1) = instFintypeProd (Fin (fan S)) (Port (fan S) P t)
      from Subsingleton.elim _ _]
    apply RecordData.transfer_site_cap (levels S deep ht).2.1.symm rfl
      (reindexRoutes_heq (levels S deep ht).2.1 route) data true (budget (t+1))
    intro tile
    have h := (hcap tile).trans nextCap
    exact Nat.le_of_add_le_add_left h

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalHistoryRows.lean
section

/-! # The route directory of the actual accepted outer history

The transcript checked by the public geometry circuit fixes the stored
terminal state. Its flattened network, sparse row embeddings and reduced
site origins are therefore read at those very wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {P : Type} [Fintype P] {bits : P → ℕ} {start T w : ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {iw : ℕ → ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start}

local notation "Bgood" => Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=bits) budget
local notation "G" => Guess S start iw
variable (M : Machine deep (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=bits) budget) V iw) (leaf : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=shape) (w:=w) (bits:=bits) budget) 0)
    {σ : Type} [Fintype σ] (bottom : Frame σ (Boundary.Pins S start shape w 0))
    (x : σ → Bool) (base : bottom.eval x = leaf.val.words)
local notation "leaves" => repeatLeaf (fan S) leaf T
local notation "tree" => repeatLeaf (fan S) bottom T

include base in
/-- The exact output and guard of the outer compiled circuit at an arbitrary
assigned profile. Its finite index is the true native dependent history. -/
theorem checked_words (g : Slot (fan S) G T → Bool) :
    (flag M.steps T le_rfl tree x g = true ↔ ∃ q, g = encode M.codec T le_rfl leaves q) ∧
    ∀ q, g = encode M.codec T le_rfl leaves q →
      output M.steps T le_rfl tree x g = (state (S:=M.system) T le_rfl leaves q).val.words := by
  have rep (n : ℕ) : LeafState (represents (good := Bgood)) x n (repeatLeaf (fan S) leaf n)
      (repeatLeaf (fan S) bottom n) := by
    induction n with
    | zero => exact base
    | succ n ih => exact fun _ => ih
  exact semantics M.codec (represents (good := Bgood)) M.steps M.correct T le_rfl leaves tree x (rep T) g

include base in
/-- Reading the flattened physical directory at the geometry-circuit output
for this native histogram, including true zero-width edges and empty rows. -/
theorem checked_routes (q : (M.system.histories T le_rfl leaves).Index) (g : Slot (fan S) G T → Bool)
    (selected : g = encode M.codec T le_rfl leaves q) :
    let s := (state (S:=M.system) T le_rfl leaves q).val
    flag M.steps T le_rfl tree x g = true ∧
      RouteRows.Ready (factorEnum D) (flattenPack T s.pack) s.route.flatten s.rows.flatten s.dummy
        (output M.steps T le_rfl tree x g) := by
  intro s
  have check := checked_words M leaf bottom x base g
  refine ⟨check.1.mpr ⟨q,selected⟩,?_⟩
  rw [check.2 q selected]
  exact (state (S:=M.system) T le_rfl leaves q).property.ready.flatten

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedCompleteStageCharges.lean
section

/-! # Complete physical charge masks in a measured stable-order stage -/

namespace OAI
namespace Computability
namespace BorderVNP

open Cover Crossing Epoch Epoch.Round Shortening Packing Shortening.PreparedBins
open Shortening.Framed PackedHistoryCircuit.Normalized Shortening.Adaptive
open scoped Classical BorderVNP.Epoch.Cube

variable {D m k d old : ℕ} [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*} [Field K]
    {e : PaidIdentity K D m} {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ}

omit [NeZero D] [Field K] in
/-- Sorting occupied cable names preserves the charge and both physical endpoint sites. -/
theorem Shortening.PlacedPack.CoversCrossings.dense {I : Type} [Fintype I] {rows : ℕ}
    {p : PlacedPack D P bits K I d} (complete : p.CoversCrossings) (slot : p.pack.layout.Edge ↪ Fin rows) :
    (p.dense slot).CoversCrossings := by
  intro c
  obtain ⟨a,rfl⟩ := (Names.denseSlot p.pack.layout slot).surjective c
  rw [(p.dense_endpoints slot a).1,(p.dense_endpoints slot a).2,(p.dense_marks slot a).1]
  exact complete a

/-- Hooks and inserted cables are charged. Each retained band uses the bin of its own
original sorted cable, whose moved endpoints coincide whenever that bin is absent. -/
theorem PackedHistoryCircuit.Normalized.Stage.coversCrossings_result {I B : Type} [Fintype I] [Fintype B]
    {child : Fin k → PlacedPack D P bits K I old} (s : Stage m B d child)
    (labeled : ∀ c, s.placed.old (s.input.layout.src c) ≠ s.placed.old (s.input.layout.dst c) → (s.label c).isSome)
    (q : s.Index e) : (s.result e q).CoversCrossings := by
  intro c hn
  rcases c with c | (c | c)
  · rfl
  · exact labeled c.val.1 hn
  · rfl

/-- The physical receipt covers each crossing in the installed sorted input. If two old
endpoints coincide, applying their child's single sampled motion keeps them together. -/
theorem PackedHistoryCircuit.Normalized.SourceTemplate.receiptAt_coversCrossings (src : SourceTemplate e h H ν S)
    {he : old = d+2*src.word} {child : Fin k → PlacedPack D P bits K (Cube D) old} {hk : 0 < k}
    {sel : src.SelectionAt he child hk} {dir : CableSlots (raw child)} {s : Stage m src.bins.Bin d child}
    (receipt : src.ReceiptAt he child hk sel dir s) (complete : ∀ i, (child i).CoversCrossings)
    (q : s.Index e) : (s.result e q).CoversCrossings := by
  subst old
  obtain ⟨r⟩ := receipt
  apply s.coversCrossings_result
  intro c
  obtain ⟨z,rfl⟩ := (Names.denseSlot (raw child).layout s.slot).surjective c
  have hs : s.input.layout.src (Names.denseSlot (raw child).layout s.slot z) = (raw child).layout.src z :=
    Names.src_slot _ _ _ z
  have hd : s.input.layout.dst (Names.denseSlot (raw child).layout s.slot z) = (raw child).layout.dst z :=
    Names.dst_slot _ _ _ z
  rw [hs,hd]
  have label : s.label (Names.denseSlot (raw child).layout s.slot z) = s.bin z :=
    congrArg s.bin ((Names.denseSlot (raw child).layout s.slot).symm_apply_apply z)
  rw [label]
  obtain ⟨i,a⟩ := z
  let pick : src.Selection child hk := sel
  have moved : s.placed.old = movedOld (fun i => (child i).pack) pick.sample (childSites child) := by
    rw [r.trace.realizes]
    exact r.trace.moved
  have bin : s.bin = src.bins.publicBin child pick.labels pick.sample := by rw [r.trace.realizes]; rfl
  rw [moved,bin]
  intro ne
  have distinct : (child i).site ((child i).pack.layout.src a) ≠ (child i).site ((child i).pack.layout.dst a) := by
    intro eq
    exact ne (congrArg (fun z => sampleMove (pick.sample i) (levelCast (Nat.add_right_comm d (2*src.word) 1) z)) eq)
  have ha := ((child i).active_iff a).mpr ⟨complete i a distinct,distinct⟩
  change (if ht : (child i).active a then some _ else none).isSome = true
  rw [dite_eq_left ha]
  rfl

end BorderVNP
end Computability
end OAI

end
