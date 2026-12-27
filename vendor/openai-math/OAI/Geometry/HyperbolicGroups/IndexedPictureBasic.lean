-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.DipoleStepChain
import OAI.Geometry.HyperbolicGroups.WalkClasses
import OAI.Geometry.HyperbolicGroups.BoundaryRotation

-- OAI/Geometry/HyperbolicGroups/QuotientSum.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv
attribute [local instance] Classical.propDecidable
variable {D A : Type*}

/-- Exact class decomposition under an invariant predicate. -/
def quotientSplitEquiv (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) :
    Quotient (s.comap (Subtype.val : Subtype P → D)) ⊕
      Quotient (s.comap (Subtype.val : {x : D // ¬ P x} → D)) ≃ Quotient s := by
  classical
  let qP : Quotient s → Prop := Quotient.lift P (fun _ _ h => propext (hP h))
  let e₁ := Equiv.subtypeQuotientEquivQuotientSubtype P (s₁ := s)
    (s₂ := s.comap Subtype.val) qP (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  let e₂ := Equiv.subtypeQuotientEquivQuotientSubtype (fun x => ¬ P x) (s₁ := s)
    (s₂ := s.comap Subtype.val) (fun q => ¬ qP q) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  exact (e₁.symm.sumCongr e₂.symm).trans (Equiv.sumCompl qP)

@[simp] lemma quotientSplitEquiv_inl (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) (x : Subtype P) :
    quotientSplitEquiv s P hP (Sum.inl (Quotient.mk _ x)) = Quotient.mk s x.val := rfl

@[simp] lemma quotientSplitEquiv_inr (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) (x : {x : D // ¬ P x}) :
    quotientSplitEquiv s P hP (Sum.inr (Quotient.mk _ x)) = Quotient.mk s x.val := rfl

variable [Fintype D] [AddCommMonoid A]

/-- Sum of a weight ONCE per actual equivalence class. -/
def classSum (s : Setoid D) (w : D → A) (hw : s ≤ Setoid.ker w) : A := by
  classical
  exact ∑ q : Quotient s, Quotient.lift w (fun _ _ h => hw h) q

/-- Restriction partitions the exact sum of class weights. -/
theorem classSum_split (s : Setoid D) (w : D → A) (hw : s ≤ Setoid.ker w)
    (P : D → Prop) (hP : ∀ {x y}, s x y → (P x ↔ P y)) :
    classSum s w hw =
      classSum (s.comap (Subtype.val : Subtype P → D)) (w ∘ Subtype.val) (fun _ _ h => hw h) +
      classSum (s.comap (Subtype.val : {x : D // ¬ P x} → D)) (w ∘ Subtype.val) (fun _ _ h => hw h) := by
  classical
  let e := quotientSplitEquiv s P hP
  let v : Quotient s → A := Quotient.lift w (fun _ _ h => hw h)
  let v₁ : Quotient (s.comap (Subtype.val : Subtype P → D)) → A :=
    Quotient.lift (w ∘ Subtype.val) (fun _ _ h => hw h)
  let v₂ : Quotient (s.comap (Subtype.val : {x : D // ¬ P x} → D)) → A :=
    Quotient.lift (w ∘ Subtype.val) (fun _ _ h => hw h)
  have he : ∀ x, Sum.elim v₁ v₂ x = v (e x) := by
    intro x
    cases x with
    | inl x => induction x using Quotient.inductionOn; rfl
    | inr x => induction x using Quotient.inductionOn; rfl
  have hh := Fintype.sum_equiv e (Sum.elim v₁ v₂) v he
  rw [Fintype.sum_sum_type] at hh
  exact hh.symm

end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/DipoleChain.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D A : Type*} [DecidableEq D] [Fintype D] [AddCommMonoid A]

/-- The total lifted cellular chain (or any additive face statistic). A face
is counted once, independent of its number of independently indexed sides. -/
def faceChain (f : Perm D) (w : D → A) (hw : ∀ x, w (f x) = w x) : A :=
  classSum (SameCycle.setoid f) w (sameCycle_le_of_apply (s := Setoid.ker w) (fun x => (hw x).symm))

omit [DecidableEq D] in
lemma faceChain_subtype (f : Perm D) (w : D → A) (hw : ∀ x, w (f x) = w x)
    (P : D → Prop) (hp : ∀ x, P (f x) ↔ P x) :
    faceChain (f.subtypePerm hp) (w ∘ Subtype.val) (fun x => hw x.val) =
      classSum ((SameCycle.setoid f).comap (Subtype.val : Subtype P → D)) (w ∘ Subtype.val)
        (fun _ _ h => (sameCycle_le_of_apply (s := Setoid.ker w) (fun x => (hw x).symm)) h) := by
  have hs : SameCycle.setoid (f.subtypePerm hp) =
      (SameCycle.setoid f).comap (Subtype.val : Subtype P → D) := by
    ext x y; exact sameCycle_subtypePerm_iff f hp x y
  unfold faceChain
  congr 1

omit [DecidableEq D] in
lemma faceChain_split (f : Perm D) (w : D → A) (hw : ∀ x, w (f x) = w x)
    (P : D → Prop) (hp : ∀ x, P (f x) ↔ P x) :
    faceChain f w hw =
      faceChain (f.subtypePerm hp) (w ∘ Subtype.val) (fun x => hw x.val) +
      faceChain (f.subtypePerm (p := fun x => ¬ P x) (fun x => not_congr (hp x)))
        (w ∘ Subtype.val) (fun x => hw x.val) := by
  classical
  convert classSum_split (SameCycle.setoid f) w
    (sameCycle_le_of_apply (s := Setoid.ker w) (fun x => (hw x).symm))
    P (invariant_of_sameCycle f hp) using 1
  · rfl
  · rw [faceChain_subtype]
    congr 1
    convert faceChain_subtype f w hw (fun x => ¬ P x) (fun x => not_congr (hp x)) using 1 <;> congr 1 <;> exact Subsingleton.elim _ _

namespace PictureMap
variable {I : Type*} [DecidableEq I] [Fintype I] {q : Perm I} {a b : I → D}

omit [DecidableEq D] [DecidableEq I] in
lemma OppositeFaces.faceChain_dipole {f : Perm D} (hF : OppositeFaces f q a b) (i₀ : I)
    (w : D → A) (hw : ∀ x, w (f x) = w x) :
    faceChain (f.subtypePerm hF.inDipole_face) (w ∘ Subtype.val) (fun x => hw x.val) =
      w (a i₀) + w (b i₀) := by
  classical
  rw [faceChain_subtype]
  let hs : (SameCycle.setoid f).comap (Subtype.val : {x // InDipole a b x} → D) ≤
      Setoid.ker (w ∘ Subtype.val) := fun _ _ h =>
    (sameCycle_le_of_apply (s := Setoid.ker w) (fun x => (hw x).symm)) h
  let v := Quotient.lift (w ∘ (Subtype.val : {x // InDipole a b x} → D)) (fun _ _ h => hs h)
  have hh := Fintype.sum_equiv (hF.dipoleClassesEquiv i₀)
    (fun t : Bool => if t then w (b i₀) else w (a i₀)) v (by intro t; cases t <;> rfl)
  rw [Fintype.sum_bool] at hh
  simp only [Bool.false_eq_true,ite_false,ite_true] at hh
  exact hh.symm.trans (add_comm _ _)

variable (M : PictureMap D)
omit [DecidableEq D] [DecidableEq I] in
/-- Cancellation preserves the exact signed chain in an arbitrary additive
coefficient group, not just its homology class or its unsigned face count. -/
theorem removeDipole_chain (hF : OppositeFaces M.face q a b) (hp : ∀ i, M.edge (a i) = b i)
    (i₀ : I) (w : D → A) (hw : ∀ x, w (M.face x) = w x)
    (hc : w (a i₀) + w (b i₀) = 0) :
    faceChain (M.removeDipole hF hp).face (w ∘ Subtype.val) (fun x => hw x.val) =
      faceChain M.face w hw := by
  have hh := faceChain_split M.face w hw (InDipole a b) hF.inDipole_face
  rw [hF.faceChain_dipole i₀ w hw,hc,zero_add] at hh
  exact hh.symm

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/MappedCancellation.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D I L V A : Type*} [DecidableEq D] [Fintype D] [Fintype I]
  [AddCommMonoid A]
namespace PictureMap

/-- Two opposite
face occurrences sharing one indexed side are removed. The number of faces
falls by exactly two, genus zero is retained, the target map on every surviving
side is unchanged, and the exact lifted cellular chain is unchanged. -/
theorem cancel_mapped_dipole (M : PictureMap D) {q : Perm I} {a b : I → D}
    (hF : OppositeFaces M.face q a b) (i₀ : I) (hseed : M.edge (a i₀) = b i₀)
    {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) (hG : M.GenusZero)
    (hinv : ∀ l, rev (rev l) = l) (hop : ∀ i, label (b i) = rev (label (a i)))
    (w : D → A) (hw : ∀ x, w (M.face x) = w x) (hchain : w (a i₀) + w (b i₀) = 0) :
    ∃ R : PictureMap {x : D // ¬ InDipole a b x},
      R.GenusZero ∧ R.Respects (label ∘ Subtype.val) start rev ∧
      (∀ x, (R.face x).val = M.face x.val) ∧
      cycles R.face = cycles M.face - 2 ∧
      ∃ hR : ∀ x, (w ∘ Subtype.val) (R.face x) = (w ∘ Subtype.val) x,
        faceChain R.face (w ∘ Subtype.val) hR = faceChain M.face w hw := by
  classical
  obtain ⟨N,hf,hn,hng,_,hp⟩ := M.isolate_dipole hF i₀ hseed hM hG hinv hop
  have hfn : OppositeFaces N.face q a b := by rw [hf]; exact hF
  have hwn : ∀ x, w (N.face x) = w x := by rw [hf]; exact hw
  let R := N.removeDipole hfn hp
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · convert N.removeDipole_genusZero hfn hp hng using 1
  · exact N.restrict_respects hn _ _ _
  · intro x
    change N.face x.val = M.face x.val
    rw [hf]
  · convert N.removeDipole_faces hfn hp i₀ using 1
    rw [hf]
  · refine ⟨fun x => hwn x.val,?_⟩
    have hh := N.removeDipole_chain hfn hp i₀ w hwn hchain
    convert hh using 1
    simp only [hf]

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/NormalCell.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k

/-- Oriented, individually indexed polygon boundaries in a target cell
complex. In a lifted target, `S` includes the lift of the cell. Opposite
orientations have disjoint side cycles; the same indexed side is retained
when reversing. These data contain no diagram or normal-form assertion. -/
structure CellTarget (S : Type v) (L : Type w) (V : Type z) (A : Type k)
    [AddCommMonoid A] where
  next : Perm S
  opposite : Perm S
  opposite_sq : opposite * opposite = 1
  reverse_next : ∀ s, opposite (next s) = next⁻¹ (opposite s)
  opposite_cycle : ∀ s, ¬ next.SameCycle s (opposite s)
  edge : S → L
  start : L → V
  rev : L → L
  rev_rev : ∀ l, rev (rev l) = l
  edge_opposite : ∀ s, edge (opposite s) = rev (edge s)
  next_start : ∀ s, start (edge (next s)) = start (rev (edge s))
  apex : V → Bool
  radial : ∀ s, apex (start (edge s)) = true → apex (start (rev (edge s))) = false
  weight : S → A
  weight_next : ∀ s, weight (next s) = weight s
  weight_opposite : ∀ s, weight s + weight (opposite s) = 0

variable {S : Type v} {L : Type w} {V : Type z} {A : Type k} [AddCommMonoid A]

/-- A finite genus-zero side pairing with actual indexed cellular face maps.
This describes a raw picture, without any reducedness or link bounds. -/
structure CellPicture (T : CellTarget S L V A) where
  Dart : Type u
  [finite : Fintype Dart]
  [decEq : DecidableEq Dart]
  pairing : PictureMap Dart
  index : Dart → S
  mapped : IndexedFaceMap pairing.face T.next index
  respects : pairing.Respects (T.edge ∘ index) T.start T.rev
  genusZero : pairing.GenusZero

attribute [instance] CellPicture.finite CellPicture.decEq

namespace CellPicture
variable {T : CellTarget S L V A} (P : CellPicture.{u} T)

def chain : A := faceChain P.pairing.face (T.weight ∘ P.index)
  (fun x => by change T.weight (P.index (P.pairing.face x)) = _; rw [P.mapped.commute,T.weight_next]; rfl)

def Reduced : Prop := ∀ x, P.index (P.pairing.edge x) ≠ T.opposite (P.index x)

def RadialInjective : Prop := ∀ a b,
  T.apex (T.start (T.edge (P.index a))) = true → P.pairing.vertex.SameCycle a b →
    T.edge (P.index a) = T.edge (P.index b) → a = b

/-- Retention maps leave every retained face and its individual side indices
unchanged. They may discard whole faces; switches only change side pairings. -/
structure Retains (Q : CellPicture.{u} T) where
  map : Q.Dart → P.Dart
  injective : Function.Injective map
  face : ∀ x, map (Q.pairing.face x) = P.pairing.face (map x)
  index : ∀ x, Q.index x = P.index (map x)

/-- Finite normalization producing BOTH forbidden-adjacency cancellation and
radial-label injectivity, while preserving the EXACT signed cellular chain.
After every cancellation there are fewer darts, so re-normalizing radial links
cannot cause an infinite cancel/switch loop. No minimal-picture conclusion is
assumed. The initial picture existence/realization theorem is separate. -/
theorem normalize : ∃ Q : CellPicture.{u} T,
    Nonempty (P.Retains Q) ∧ Q.Reduced ∧ Q.RadialInjective ∧ Q.chain = P.chain := by
  classical
  have produce : ∀ n, ∀ P : CellPicture.{u} T, Fintype.card P.Dart = n →
      ∃ Q : CellPicture.{u} T,
        Nonempty (P.Retains Q) ∧ Q.Reduced ∧ Q.RadialInjective ∧ Q.chain = P.chain := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hcard
      obtain ⟨N,hf,hN,hG,hinj⟩ := PictureMap.normalize_radial T.apex P.respects P.genusZero
        (fun d => T.radial (P.index d))
      let P' : CellPicture.{u} T := {
        Dart := P.Dart
        pairing := N
        index := P.index
        mapped := by rw [hf]; exact P.mapped
        respects := hN
        genusZero := hG }
      have hc : P'.chain = P.chain := by simp only [chain,P',hf]
      by_cases hred : P'.Reduced
      · refine ⟨P',⟨⟨id,Function.injective_id,?_,fun _ => rfl⟩⟩,hred,hinj,hc⟩
        intro x
        exact congrArg (fun p : Perm P.Dart => p x) hf
      · obtain ⟨a,ha⟩ := not_forall.mp hred
        have ha : P'.index (N.edge a) = T.opposite (P'.index a) := of_not_not ha
        obtain ⟨q,b,hF,hb,hmap⟩ := P'.mapped.opposite_faces T.opposite T.opposite_sq
          T.reverse_next T.opposite_cycle a (N.edge a) ha
        let i₀ : {x : P.Dart // N.face.SameCycle a x} := ⟨a,SameCycle.rfl⟩
        have wnext : ∀ x, (T.weight ∘ P'.index) (N.face x) = (T.weight ∘ P'.index) x := by
          intro x
          change T.weight (P'.index (N.face x)) = _
          rw [P'.mapped.commute,T.weight_next]
          rfl
        have hw : (T.weight ∘ P'.index) (Subtype.val i₀) +
            (T.weight ∘ P'.index) (b i₀) = 0 := by
          change T.weight (P'.index i₀.val) + T.weight (P'.index (b i₀)) = 0
          rw [hmap]
          exact T.weight_opposite _
        obtain ⟨R,hRG,hRM,hRF,hRC,hRW,hRchain⟩ := N.cancel_mapped_dipole hF i₀ hb.symm
          P'.respects P'.genusZero T.rev_rev
          (fun i => by change T.edge (P'.index (b i)) = _; rw [hmap,T.edge_opposite]; rfl)
          (T.weight ∘ P'.index) wnext hw
        let Q₀ : CellPicture.{u} T := {
          Dart := {x : P.Dart // ¬ PictureMap.InDipole Subtype.val b x}
          pairing := R
          index := P'.index ∘ Subtype.val
          mapped := {
            commute := fun x => by
              change P'.index (R.face x).val = _
              rw [hRF]
              exact P'.mapped.commute x.val
            injective := fun {x y} hxy he => Subtype.ext
              (P'.mapped.injective (semiconj_perm_sameCycle hRF hxy) he) }
          respects := hRM
          genusZero := hRG }
        have hsmall : Fintype.card Q₀.Dart < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (x := a) (by
            intro h
            exact h (Or.inl ⟨i₀,rfl⟩))
        obtain ⟨Q,hret,hred,hrad,hchain⟩ := ih (Fintype.card Q₀.Dart) hsmall Q₀ rfl
        obtain ⟨ret⟩ := hret
        refine ⟨Q,⟨⟨Subtype.val ∘ ret.map,Subtype.val_injective.comp ret.injective,?_,?_⟩⟩,
          hred,hrad,?_⟩
        · intro x
          change (ret.map (Q.pairing.face x)).val = P.pairing.face (ret.map x).val
          rw [ret.face]
          exact (hRF _).trans (congrArg (fun p : Perm P.Dart => p (ret.map x).val) hf)
        · intro x
          exact ret.index x
        · have hzero : Q₀.chain = P'.chain := by exact hRchain
          exact hchain.trans (hzero.trans hc)
  exact produce (Fintype.card P.Dart) P rfl

end CellPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PolygonTarget.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

namespace PolygonTarget
variable {C L V A : Type*} [AddCommGroup A]

/-- An actual finite closed edge boundary for each cell, with indexed sides.
The cell type may be infinite (as in the universal cover); every cell boundary
is finite. Orientation reversal is constructed, not postulated. -/
structure Boundary (C : Type*) (L : Type*) (V : Type*) where
  size : C → ℕ
  positive : ∀ c, 0 < size c
  label : (c : C) → Fin (size c) → L
  start : L → V
  rev : L → L
  inv : ∀ l, rev (rev l) = l
  closed : ∀ c i, start (label c (finRotate (size c) i)) = start (rev (label c i))

namespace Boundary
variable (B : Boundary C L V)
abbrev Side := Σ c : C, Bool × Fin (B.size c)

def next : Perm B.Side where
  toFun s := ⟨s.1,s.2.1,if s.2.1 then finRotate (B.size s.1) s.2.2 else (finRotate (B.size s.1))⁻¹ s.2.2⟩
  invFun s := ⟨s.1,s.2.1,if s.2.1 then (finRotate (B.size s.1))⁻¹ s.2.2 else finRotate (B.size s.1) s.2.2⟩
  left_inv := by rintro ⟨c,b,i⟩; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Perm.inv_def,apply_symm_apply,symm_apply_apply]
  right_inv := by rintro ⟨c,b,i⟩; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Perm.inv_def,apply_symm_apply,symm_apply_apply]

def opposite : Perm B.Side where
  toFun s := ⟨s.1,!s.2.1,s.2.2⟩
  invFun s := ⟨s.1,!s.2.1,s.2.2⟩
  left_inv := by rintro ⟨c,b,i⟩; cases b <;> rfl
  right_inv := by rintro ⟨c,b,i⟩; cases b <;> rfl

def sideLabel (s : B.Side) : L := if s.2.1 then B.label s.1 s.2.2 else B.rev (B.label s.1 s.2.2)

def weight (w : C → A) (s : B.Side) : A := if s.2.1 then w s.1 else -(w s.1)

lemma opposite_sq : B.opposite * B.opposite = 1 := by
  apply Equiv.ext
  rintro ⟨c,b,i⟩; cases b <;> rfl

lemma reverse_next (s : B.Side) : B.opposite (B.next s) = B.next⁻¹ (B.opposite s) := by
  rcases s with ⟨c,b,i⟩; cases b <;> rfl

lemma orientation_next (s : B.Side) : (B.next s).2.1 = s.2.1 := rfl

lemma orientation_cycle {s t : B.Side} (h : B.next.SameCycle s t) : s.2.1 = t.2.1 := by
  exact sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm Bool)) (j := fun s : B.Side => s.2.1) B.orientation_next h)

lemma opposite_cycle (s : B.Side) : ¬ B.next.SameCycle s (B.opposite s) := by
  intro h
  have hh := B.orientation_cycle h
  rcases s with ⟨c,b,i⟩; cases b <;> cases hh

lemma edge_opposite (s : B.Side) : B.sideLabel (B.opposite s) = B.rev (B.sideLabel s) := by
  rcases s with ⟨c,b,i⟩; cases b <;> simp [sideLabel,opposite,B.inv]

lemma next_start (s : B.Side) : B.start (B.sideLabel (B.next s)) = B.start (B.rev (B.sideLabel s)) := by
  rcases s with ⟨c,b,i⟩
  let : NeZero (B.size c) := ⟨Nat.ne_of_gt (B.positive c)⟩
  cases b with
  | false =>
    simpa [sideLabel,next,B.inv] using (B.closed c ((finRotate (B.size c))⁻¹ i)).symm
  | true => exact B.closed c i

lemma weight_next (w : C → A) (s : B.Side) : B.weight w (B.next s) = B.weight w s := rfl

lemma weight_opposite (w : C → A) (s : B.Side) : B.weight w s + B.weight w (B.opposite s) = 0 := by
  rcases s with ⟨c,b,i⟩; cases b <;> simp [weight,opposite]

/-- The exact indexed oriented cell target constructed from ordinary polygon
boundaries, suitable for `CellPicture.normalize`. -/
def target (w : C → A) (apex : V → Bool)
    (hr : ∀ l, apex (B.start l) = true → apex (B.start (B.rev l)) = false) :
    CellTarget B.Side L V A where
  next := B.next
  opposite := B.opposite
  opposite_sq := B.opposite_sq
  reverse_next := B.reverse_next
  opposite_cycle := B.opposite_cycle
  edge := B.sideLabel
  start := B.start
  rev := B.rev
  rev_rev := B.inv
  edge_opposite := B.edge_opposite
  next_start := B.next_start
  apex := apex
  radial := fun s => hr (B.sideLabel s)
  weight := B.weight w
  weight_next := B.weight_next w
  weight_opposite := B.weight_opposite w

end Boundary
end PolygonTarget

namespace CellTarget
variable {S L V A D : Type*} [AddCommMonoid A]
variable (T : CellTarget S L V A)

/-- For genuine closed target cell boundaries, vertex-map compatibility
follows from indexed face maps and the literal opposite-edge labels. -/
theorem respects_of_edge (M : PictureMap D) (j : D → S)
    (hj : IndexedFaceMap M.face T.next j)
    (he : ∀ x, T.edge (j (M.edge x)) = T.rev (T.edge (j x))) :
    M.Respects (T.edge ∘ j) T.start T.rev := by
  constructor
  · intro x
    change T.start (T.edge (j (M.face (M.edge x)))) = T.start (T.edge (j x))
    rw [hj.commute,T.next_start,he,T.rev_rev]
  · exact he

end CellTarget
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/PolygonBoundaryList.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C L V : Type*} (B : PolygonTarget.Boundary C L V)

/-- The literal positive indexed attaching word, with no quotienting of
repeated labels or cyclic starting positions. -/
def positiveSides (c : C) : List B.Side :=
  (List.finRange (B.size c)).map (fun i => ⟨c,true,i⟩)

def attachingWord (c : C) : List L := List.ofFn (B.label c)

lemma positiveSides_boundary (c : C) : IsBoundary B.next (B.positiveSides c) := by
  change IsBoundary B.next ((List.finRange (B.size c)).map (fun i => (⟨c,true,i⟩ : B.Side)))
  apply (finRange_boundary (B.size c)).map (fun i : Fin (B.size c) => (⟨c,true,i⟩ : B.Side))
  · intro x y h
    exact Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2) |>.2
  · intro x
    rfl

lemma positiveSides_label (c : C) : (B.positiveSides c).map B.sideLabel = B.attachingWord c := by
  simp only [positiveSides,List.map_map,sideLabel,Function.comp_def,ite_true]
  exact List.ofFn_eq_map.symm

lemma positiveSides_mem (c : C) {s : B.Side} (hs : s ∈ B.positiveSides c) :
    s.1 = c ∧ s.2.1 = true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  exact ⟨rfl,rfl⟩

variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → L)
  (closed : ∀ i, B.start (word (finRotate ell i)) = B.start (B.rev (word i)))

/-- A single additional outside polygon, with a separate cell index. -/
def withOutside : PolygonTarget.Boundary (C ⊕ Unit) L V where
  size := Sum.elim B.size (fun _ => ell)
  positive := by rintro (c | c); exact B.positive c; exact hell
  label := fun c => match c with | .inl c => B.label c | .inr _ => word
  start := B.start
  rev := B.rev
  inv := B.inv
  closed := by rintro (c | c) i; exact B.closed c i; exact closed i

/-- `none` marks every genuine target cell, while the two exterior
orientations remain separately identifiable. -/
def outsideTag : (B.withOutside ell hell word closed).Side → Option Bool :=
  fun s => match s.1 with | .inl _ => none | .inr _ => some s.2.1

lemma positive_inside_tag (c : C) (s : (B.withOutside ell hell word closed).Side)
    (hs : s ∈ (B.withOutside ell hell word closed).positiveSides (.inl c)) :
    B.outsideTag ell hell word closed s = none ∧
    B.outsideTag ell hell word closed ((B.withOutside ell hell word closed).opposite s) = none := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  exact ⟨rfl,rfl⟩

lemma positive_outside_tag (s : (B.withOutside ell hell word closed).Side)
    (hs : s ∈ (B.withOutside ell hell word closed).positiveSides (.inr ())) :
    B.outsideTag ell hell word closed s = some true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  rfl

end HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/IndexedWordPicture.lean
section

namespace OAI

/-! Persistent cell identities on word pictures. Unlike a bare relator witness,
this marking remembers which actual cell each interior face uses. -/
noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*}
  {R : Set (Word E)} {w : Word E}
  (B : PolygonTarget.Boundary C (E × Bool) V) (P : WordPicture R w)

structure Indexing where
  index : P.Dart → Option B.Side
  outside : ∀ x, index x = none ↔ x ∈ P.outside
  commute : ∀ x, index (P.pairing.face x) = (index x).map B.next
  injective : ∀ {x y : P.Dart}, P.pairing.face.SameCycle x y →
    ∀ s, index x = some s → index y = some s → x = y
  label : ∀ x s, index x = some s → P.label x = B.sideLabel s

namespace Indexing
variable {B P} (I : Indexing B P)

include I in
lemma outside_face (x : P.Dart) : P.pairing.face x ∈ P.outside ↔ x ∈ P.outside := by
  rw [← I.outside, I.commute, Option.map_eq_none_iff, I.outside]

lemma commute_inv (x : P.Dart) :
    I.index (P.pairing.face⁻¹ x) = (I.index x).map B.next.symm := by
  have hh := I.commute (P.pairing.face⁻¹ x)
  simp only [Perm.inv_def,Equiv.apply_symm_apply] at hh
  rw [hh,Option.map_map]
  simp only [Function.comp_def,Perm.inv_def,Equiv.symm_apply_apply]
  cases I.index (P.pairing.face.symm x) <;> rfl

lemma reverse_prev (s : B.Side) : B.opposite (B.next⁻¹ s) = B.next (B.opposite s) := by
  have hh := congrArg B.next (B.reverse_next (B.next⁻¹ s))
  simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hh.symm

def mirror (hrev : B.rev = invLetter) : Indexing B P.mirror where
  index x := (I.index x).map B.opposite
  outside x := by
    change P.Dart at x
    change (I.index x).map B.opposite = none ↔ x ∈ P.outside.reverse
    rw [Option.map_eq_none_iff,I.outside,List.mem_reverse]
  commute x := by
    change P.Dart at x
    change (I.index (P.pairing.face⁻¹ x)).map B.opposite = _
    rw [I.commute_inv,Option.map_map,Option.map_map]
    congr 1
    funext s
    exact reverse_prev s
  injective hxy s hx hy := by
    obtain ⟨a,ha,has⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨b,hb,hbs⟩ := Option.map_eq_some_iff.mp hy
    have he : a = b := B.opposite.injective (has.trans hbs.symm)
    exact I.injective (sameCycle_inv.mp hxy) a ha (he ▸ hb)
  label x s hx := by
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hx
    change invLetter (P.label x) = _
    rw [I.label x a ha,B.edge_opposite,hrev]

variable {A : Type*} [AddCommGroup A]

/-- Count one marked corner of every interior face. Exterior corners contribute
zero. This uses independent cell coefficients, not the word image. -/
def cornerWeight (weight : C → A) (s : Option B.Side) : A :=
  match s with
  | none => 0
  | some s => if s.2.2.val = 0 then B.weight weight s else 0

def chain (weight : C → A) : A := ∑ x : P.Dart, cornerWeight weight (I.index x)

lemma cornerWeight_opposite (weight : C → A) (s : Option B.Side) :
    cornerWeight weight (s.map B.opposite) = - cornerWeight weight s := by
  cases s with
  | none => exact (neg_zero).symm
  | some s =>
    rcases s with ⟨c,b,i⟩
    by_cases hi : i.val = 0 <;> cases b <;>
      simp [cornerWeight,PolygonTarget.Boundary.opposite,PolygonTarget.Boundary.weight,hi]

lemma mirror_chain (hrev : B.rev = invLetter) (weight : C → A) :
    (I.mirror hrev).chain weight = - I.chain weight := by
  change (∑ x : P.Dart, cornerWeight weight ((I.index x).map B.opposite)) = _
  simp only [cornerWeight_opposite,Finset.sum_neg_distrib,chain]

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/IndexedPictureAppend.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*} {R : Set (Word E)} {u v : Word E}
  {B : PolygonTarget.Boundary C (E × Bool) V}
  {P : WordPicture R u} {Q : WordPicture R v}
namespace Indexing
variable (I : Indexing B P) (J : Indexing B Q)
  (hp : P.outside ≠ []) (hq : Q.outside ≠ [])

lemma append_left_boundary {x : P.Dart} (hx : x ∉ P.outside) :
    ∃ xs : List P.Dart, IsBoundary P.pairing.face xs ∧ x ∈ xs ∧
      IsBoundary (P.appendNonempty Q hp hq).pairing.face (xs.map Sum.inl) := by
  obtain ⟨xs,hs,hxm,_⟩ := P.interior x hx
  have hdis : ∀ a ∈ xs, a ∉ P.outside := by
    intro a ha hoa
    exact hx (P.boundary.mem_of_sameCycle hoa (hs.sameCycle ha hxm))
  refine ⟨xs,hs,hxm,?_⟩
  exact (hs.map (Sum.inl (β := Q.Dart)) Sum.inl_injective (fun _ => rfl)).splice_away
    (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩
        exact hdis y hy (Sum.inl.inj he ▸ List.getLast_mem hp))
    (by simp)

lemma append_right_boundary {x : Q.Dart} (hx : x ∉ Q.outside) :
    ∃ xs : List Q.Dart, IsBoundary Q.pairing.face xs ∧ x ∈ xs ∧
      IsBoundary (P.appendNonempty Q hp hq).pairing.face (xs.map Sum.inr) := by
  obtain ⟨xs,hs,hxm,_⟩ := Q.interior x hx
  have hdis : ∀ a ∈ xs, a ∉ Q.outside := by
    intro a ha hoa
    exact hx (Q.boundary.mem_of_sameCycle hoa (hs.sameCycle ha hxm))
  refine ⟨xs,hs,hxm,?_⟩
  exact (hs.map (Sum.inr (α := P.Dart)) Sum.inr_injective (fun _ => rfl)).splice_away
    (by simp)
    (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩
        exact hdis y hy (Sum.inr.inj he ▸ List.getLast_mem hq))

def appendNonempty : Indexing B (P.appendNonempty Q hp hq) where
  index := Sum.elim I.index J.index
  outside x := by
    change P.Dart ⊕ Q.Dart at x
    change Sum.elim I.index J.index x = none ↔
      x ∈ P.outside.map Sum.inl ++ Q.outside.map Sum.inr
    have hmem {α β : Type} (xs : List α) (ys : List β) (z : α ⊕ β) :
        Sum.elim (fun x => x ∈ xs) (fun y => y ∈ ys) z ↔
          z ∈ xs.map Sum.inl ++ ys.map Sum.inr := by
      cases z <;> simp
    cases x with
    | inl x => exact (I.outside x).trans (hmem P.outside Q.outside (.inl x))
    | inr x => exact (J.outside x).trans (hmem P.outside Q.outside (.inr x))
  commute x := by
    change P.Dart ⊕ Q.Dart at x
    let j := Sum.elim I.index J.index
    let a : P.Dart ⊕ Q.Dart := .inl (P.outside.getLast hp)
    let b : P.Dart ⊕ Q.Dart := .inr (Q.outside.getLast hq)
    have ha : j a = none := (I.outside _).mpr (List.getLast_mem hp)
    have hb : j b = none := (J.outside _).mpr (List.getLast_mem hq)
    have hs : j (swap a b x) = j x := by
      by_cases hxa : x = a
      · subst x; rw [swap_apply_left,ha,hb]
      by_cases hxb : x = b
      · subst x; rw [swap_apply_right,ha,hb]
      rw [swap_apply_of_ne_of_ne hxa hxb]
    have hc : ∀ z, j ((P.pairing.sum Q.pairing).face z) = (j z).map B.next := by
      intro z; cases z with
      | inl z => exact I.commute z
      | inr z => exact J.commute z
    exact (hc (swap a b x)).trans (congrArg (Option.map B.next) hs)
  injective := by
    intro x y hxy s hx hy
    change P.Dart ⊕ Q.Dart at x y
    cases x with
    | inl x =>
      have hxo : x ∉ P.outside := by
        intro h; have hh : some s = none := hx.symm.trans ((I.outside x).mpr h); cases hh
      obtain ⟨xs,hs,hxm,hms⟩ := append_left_boundary hp hq hxo
      obtain ⟨y',hy',he⟩ := List.mem_map.mp
        (hms.mem_of_sameCycle (List.mem_map.mpr ⟨x,hxm,rfl⟩) hxy)
      subst y
      exact congrArg Sum.inl (I.injective (hs.sameCycle hxm hy') s hx hy)
    | inr x =>
      have hxo : x ∉ Q.outside := by
        intro h; have hh : some s = none := hx.symm.trans ((J.outside x).mpr h); cases hh
      obtain ⟨xs,hs,hxm,hms⟩ := append_right_boundary hp hq hxo
      obtain ⟨y',hy',he⟩ := List.mem_map.mp
        (hms.mem_of_sameCycle (List.mem_map.mpr ⟨x,hxm,rfl⟩) hxy)
      subst y
      exact congrArg Sum.inr (J.injective (hs.sameCycle hxm hy') s hx hy)
  label x s hx := by
    cases x with
    | inl x => exact I.label x s hx
    | inr x => exact J.label x s hx

variable {A : Type*} [AddCommGroup A]
lemma append_chain (weight : C → A) :
    (I.appendNonempty J hp hq).chain weight = I.chain weight + J.chain weight := by
  change (∑ x : P.Dart ⊕ Q.Dart, cornerWeight weight (Sum.elim I.index J.index x)) = _
  rw [Fintype.sum_sum_type]
  rfl

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/IndexedPictureBasic.lean
section

namespace OAI

/-! Exact cell disks, free spurs and cyclic basepoint changes with persistent
cell-side identities. -/
noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V A : Type*} [AddCommGroup A]
  {R : Set (Word E)} {w : Word E} {B : PolygonTarget.Boundary C (E × Bool) V}

namespace Indexing

def empty (B : PolygonTarget.Boundary C (E × Bool) V) (R : Set (Word E)) :
    Indexing B (WordPicture.empty R) where
  index := PEmpty.elim
  outside := fun x => PEmpty.elim x
  commute := fun x => PEmpty.elim x
  injective := fun {x} => PEmpty.elim x
  label := fun x => PEmpty.elim x

lemma empty_chain (weight : C → A) : (empty B R).chain weight = 0 := by
  change (∑ x : PEmpty, cornerWeight (B := B) weight (PEmpty.elim x)) = 0
  exact Finset.sum_eq_zero (fun x _ => PEmpty.elim x)

def freePair (B : PolygonTarget.Boundary C (E × Bool) V) (R : Set (Word E)) (a : E × Bool) :
    Indexing B (WordPicture.freePair R a) where
  index _ := none
  outside x := by
    change Bool at x
    change (none : Option B.Side) = none ↔ x ∈ ([false,true] : List Bool)
    refine iff_of_true rfl ?_
    cases x with
    | false => exact List.mem_cons_self
    | true => exact List.mem_cons_of_mem _ List.mem_cons_self
  commute _ := rfl
  injective := by intros; contradiction
  label := by intros; contradiction

lemma freePair_chain (weight : C → A) (a : E × Bool) : (freePair B R a).chain weight = 0 := by
  simp [chain,freePair,cornerWeight]

def rotate {P : WordPicture R w} (I : Indexing B P) (k : ℕ) : Indexing B (P.rotate k) where
  index := I.index
  outside x := by
    change P.Dart at x
    exact (I.outside x).trans List.mem_rotate.symm
  commute := I.commute
  injective := I.injective
  label := I.label

lemma rotate_chain {P : WordPicture R w} (I : Indexing B P) (weight : C → A) (k : ℕ) :
    (I.rotate k).chain weight = I.chain weight := rfl
end Indexing

variable (B) (hrev : B.rev = invLetter) (c : C)
/-- The literal indicated cell, not a reselected word-equivalent relator. -/
def cellDisk : WordPicture (Set.range B.attachingWord) (B.attachingWord c) where
  Dart := Bool × Fin (B.size c)
  pairing := PolygonSphere.pairing (finRotate (B.size c))
  genusZero := PolygonSphere.genusZero _
    (fun i j => (finRange_boundary _).sameCycle (List.mem_finRange i) (List.mem_finRange j))
    ⟨0,B.positive c⟩
  label x := if x.1 then B.label c x.2 else invLetter (B.label c x.2)
  paired := by
    rintro ⟨b,i⟩
    cases b <;> simp [PolygonSphere.pairing,PolygonSphere.flip,invLetter_invLetter]
  outside := (List.finRange (B.size c)).map (fun i => (true,i))
  boundary := (finRange_boundary _).map (fun i => (true,i))
    (fun i j h => congrArg Prod.snd h) (fun _ => rfl)
  word := by
    simp only [List.map_map,Function.comp_def,ite_true]
    exact List.ofFn_eq_map.symm
  interior := by
    rintro ⟨b,i⟩ hx
    cases b with
    | true => exact False.elim (hx (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
    | false =>
      refine ⟨(List.finRange (B.size c)).reverse.map (fun i => (false,i)),
        (finRange_boundary _).reverse.map (fun i => (false,i))
          (fun i j h => congrArg Prod.snd h) (fun _ => rfl),?_,?_⟩
      · exact List.mem_map.mpr ⟨i,by simp,rfl⟩
      · right
        refine ⟨c,?_⟩
        simp only [List.map_map,Function.comp_def,Bool.false_eq_true,ite_false,List.map_reverse]
        symm
        change FreeGroup.invRev (((List.finRange (B.size c)).map (invLetter ∘ B.label c)).reverse) = _
        rw [←List.map_map,←List.ofFn_eq_map]
        change FreeGroup.invRev (FreeGroup.invRev (B.attachingWord c)) = _
        exact FreeGroup.invRev_invRev

def cellDiskIndex : Indexing B (cellDisk B c) where
  index x := if x.1 then none else some ⟨c,false,x.2⟩
  outside x := by
    change Bool × Fin (B.size c) at x
    rcases x with ⟨b,i⟩
    have ht : (true,i) ∈ (List.finRange (B.size c)).map (fun j => (true,j)) :=
      List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    have hf : (false,i) ∉ (List.finRange (B.size c)).map (fun j => (true,j)) := by
      rintro h
      obtain ⟨j,_,he⟩ := List.mem_map.mp h
      have he := congrArg Prod.fst he
      cases he
    cases b with
    | false => exact iff_of_false (Option.some_ne_none _) hf
    | true => exact iff_of_true rfl ht
  commute x := by
    rcases x with ⟨b,i⟩
    cases b <;> rfl
  injective := by
    rintro ⟨b,i⟩ ⟨b',j⟩ hxy s hi hj
    cases b <;> cases b' <;> simp only [Bool.false_eq_true,ite_false,ite_true,Option.some.injEq,
      reduceCtorEq] at hi hj
    subst s
    have hij : i = j := by simpa using hj.symm
    exact congrArg (fun k => (false,k)) hij
  label x s hx := by
    rcases x with ⟨b,i⟩
    cases b with
    | true => contradiction
    | false =>
      simp only [Bool.false_eq_true,ite_false,Option.some.injEq] at hx
      subst s
      change invLetter (B.label c i) = B.rev (B.label c i)
      rw [hrev]

lemma cellDisk_chain (weight : C → A) :
    (cellDiskIndex B hrev c).chain weight = -weight c := by
  classical
  change (∑ x : Bool × Fin (B.size c), Indexing.cornerWeight weight
    (if x.1 then none else some ⟨c,false,x.2⟩)) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,Indexing.cornerWeight,
    PolygonTarget.Boundary.weight,Finset.sum_const_zero]
  have he : (∑ i : Fin (B.size c), if i.val = 0 then -weight c else 0) = -weight c := by
    have hh : ∀ i : Fin (B.size c), i.val = 0 ↔ i = ⟨0,B.positive c⟩ := fun i => by simp only [Fin.ext_iff]
    simp only [hh,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simpa only [zero_add] using he

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end
