-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.FrozenWalk
import OAI.Geometry.HyperbolicGroups.BalancedGrouping
import OAI.Geometry.HyperbolicGroups.FrozenCancel
import OAI.Geometry.HyperbolicGroups.WalkClasses
import OAI.Geometry.HyperbolicGroups.DipoleStepChain
import OAI.Geometry.HyperbolicGroups.IndexedPictureBasic

-- OAI/Geometry/HyperbolicGroups/FullWalkNormal.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

/-- No adjacent sides are oppositely indexed pieces of the same target cell,
including both the free top occurrences and all genuine frozen cells. -/
def FullyReduced : Prop := ∀ a, P.index (P.pairing.edge a) ≠ T.opposite (P.index a)

/-- Simultaneous normal form for mixed macro walks and literal frozen cells.
Frozen dipoles may be exposed by top surgery or radial switches. The induction
therefore retests all these conditions, and preserves the full elementary
chain, rather than separately asserting that the operations commute. -/
theorem normalize_full (B : FrozenTarget T) (hm : P.FrozenMapped B)
    (apex : V → Bool)
    (hr : ∀ s, apex (T.start (T.label s)) = true →
      apex (T.start (T.rev (T.label s))) = false) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Survives Q) ∧ Q.FrozenMapped B ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
      Q.chain = P.chain := by
  classical
  have produce : ∀ n, ∀ P : WalkPicture.{u} T, Fintype.card P.Dart = n →
      P.FrozenMapped B →
      ∃ Q : WalkPicture.{u} T, Nonempty (P.Survives Q) ∧ Q.FrozenMapped B ∧
        Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
        Q.chain = P.chain := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hn hm
      obtain ⟨P',⟨hret⟩,hs,hnb,hred,hrad,hc⟩ := P.normalize_radial apex hr
      let hsur := hret.survives
      have hm' := hsur.frozenMapped P B hm
      by_cases hf : P'.FullyReduced
      · exact ⟨P',⟨hsur⟩,hm',hs,hnb,hf,hrad,hc⟩
      · obtain ⟨a,ha⟩ := not_forall.mp hf
        have hop : P'.index (P'.pairing.edge a) = T.opposite (P'.index a) := not_not.mp ha
        have hfree : T.free (T.kind (P'.index a)) = false := by
          cases hb : T.free (T.kind (P'.index a)) with
          | false => rfl
          | true => exact False.elim (hred a hb hop)
        obtain ⟨P₀,⟨hcan⟩,hm₀,hsmall,hchain⟩ := P'.cancel_frozen B hm' a hfree hop
        have hsmall' : Fintype.card P₀.Dart < n := by
          apply lt_of_lt_of_le hsmall
          rw [← hn]
          exact Fintype.card_le_of_injective _ hret.injective
        obtain ⟨Q,⟨hq⟩,hqm,hqs,hqb,hqr,hqd,hqc⟩ := ih _ hsmall' P₀ rfl hm₀
        exact ⟨Q,⟨Survives.trans P hsur (Survives.trans P' hcan hq)⟩,
          hqm,hqs,hqb,hqr,hqd,hqc.trans (hchain.trans hc)⟩
  exact produce (Fintype.card P.Dart) P rfl hm
end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/WalkCover.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r q p
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]

/-- Literal voltage data for a regular cover of the indexed cell target.
`offset` is the position of a side's initial vertex relative to its cell lift.
These are local edge equations, not a chain-vanishing assumption. -/
structure WalkCellCover (T : WalkCellTarget S C W L V A) (G : Type q) [Group G] where
  voltage : L → G
  voltage_rev : ∀ l, voltage (T.rev l) = (voltage l)⁻¹
  offset : S → G
  offset_opposite : ∀ s, offset (T.opposite s) = offset s * voltage (T.label s)
  free_back : ∀ s t, T.free (T.kind s) = true → T.kind s = T.kind t →
    T.back s = T.back t → offset (T.opposite s) = offset (T.opposite t)

namespace WalkCellCover
variable {T : WalkCellTarget S C W L V A} {G : Type q} [Group G]
  (H : WalkCellCover T G) {B : Type p} [AddCommMonoid B]

lemma offset_opposite_opposite (s : S) : H.offset (T.opposite (T.opposite s)) = H.offset s := by
  rw [H.offset_opposite,H.offset_opposite,T.opposite_label,H.voltage_rev,mul_inv_cancel_right]

def target (weight : G → S → B)
    (hw : ∀ g s, T.free (T.kind s) = true → weight g s + weight g (T.opposite s) = 0) :
    WalkCellTarget (G × S) (G × C) (G × W) (G × L) (G × V) B where
  kind s := (s.1,T.kind s.2)
  free c := T.free c.2
  front s := (s.1 * H.offset s.2,T.front s.2)
  back s := (s.1 * H.offset (T.opposite s.2),T.back s.2)
  vertex x := (x.1,T.vertex x.2)
  label s := (s.1 * H.offset s.2,T.label s.2)
  start l := (l.1,T.start l.2)
  rev l := (l.1 * H.voltage l.2,T.rev l.2)
  rev_rev := by intro l; ext <;> simp [T.rev_rev,H.voltage_rev]
  front_label := by intro s; exact Prod.ext rfl (T.front_label s.2)
  back_label := by
    intro s; apply Prod.ext
    · exact (mul_assoc _ _ _).trans (congrArg (s.1 * ·) (H.offset_opposite s.2).symm)
    · exact T.back_label s.2
  opposite s := (s.1,T.opposite s.2)
  opposite_kind := by intro s; exact Prod.ext rfl (T.opposite_kind s.2)
  opposite_front := by intro s; exact Prod.ext rfl (T.opposite_front s.2)
  opposite_back := by
    intro s; exact Prod.ext (congrArg (s.1 * ·) (H.offset_opposite_opposite s.2)) (T.opposite_back s.2)
  opposite_label := by
    intro s; apply Prod.ext
    · exact (congrArg (s.1 * ·) (H.offset_opposite s.2)).trans (mul_assoc _ _ _).symm
    · exact T.opposite_label s.2
  loopless := by intro s hs he; exact T.loopless s.2 hs (congrArg Prod.snd he)
  simple := by
    intro s t hs hk hf hb
    exact Prod.ext (congrArg (fun q : G × C => q.1) hk)
      (T.simple s.2 t.2 hs (congrArg Prod.snd hk) (congrArg Prod.snd hf) (congrArg Prod.snd hb))
  weight s := weight s.1 s.2
  opposite_weight := by intro s hs; exact hw s.1 s.2 hs

variable (weight : G → S → B)
  (hw : ∀ g s, T.free (T.kind s) = true → weight g s + weight g (T.opposite s) = 0)

def frozenTarget (F : FrozenTarget T)
    (hw' : ∀ g s, weight g s + weight g (T.opposite s) = 0) :
    FrozenTarget (H.target weight hw) where
  next := Equiv.prodCongr (Equiv.refl G) F.next
  reverse := Equiv.prodCongr (Equiv.refl G) F.reverse
  reverse_eq := by intro s; exact Prod.ext rfl (F.reverse_eq s.2)
  reverse_sq := by
    apply Equiv.ext; intro s
    change (s.1,F.reverse (F.reverse s.2)) = (s.1,s.2)
    apply Prod.ext
    · rfl
    · exact Equiv.congr_fun F.reverse_sq s.2
  reverse_next := by intro s; exact Prod.ext rfl (F.reverse_next s.2)
  opposite_cycle := by
    intro s hh
    apply F.opposite_cycle s.2
    exact semiconj_perm_sameCycle (j := (Prod.snd : G × S → S)) (fun _ => rfl) hh
  opposite_weight := by
    intro s
    change weight s.1 s.2 + weight s.1 (F.reverse s.2) = 0
    rw [F.reverse_eq]; exact hw' s.1 s.2

variable (P : WalkPicture.{u} (H.target weight hw))

/-- Forget deck coordinates but not a single dart or face. -/
def forget : WalkPicture.{u} T where
  Dart := P.Dart
  pairing := P.pairing
  index x := (P.index x).2
  closed := by intro x; exact congrArg Prod.snd (P.closed x)
  kind := by intro x; exact congrArg Prod.snd (P.kind x)
  paired := by intro x; exact congrArg Prod.snd (P.paired x)
  genusZero := P.genusZero

lemma deck_face {a b : P.Dart} (hab : P.pairing.face.SameCycle a b) :
    (P.index a).1 = (P.index b).1 :=
  congrArg (fun q : G × C => q.1) (PictureMap.kind_cycle P.kind hab)

lemma forget_simple (hs : P.Simple) : (H.forget weight hw P).Simple := by
  intro a b ha hab he
  apply hs a b ha hab
  apply Prod.ext
  · change (P.index a).1 * H.offset (T.opposite (P.index a).2) =
      (P.index b).1 * H.offset (T.opposite (P.index b).2)
    rw [H.deck_face weight hw P hab]
    congr 1
    exact H.free_back _ _ ha (PictureMap.kind_cycle (H.forget weight hw P).kind hab) he
  · exact he

lemma forget_noBigon (hs : P.NoBigon) : (H.forget weight hw P).NoBigon := hs

lemma forget_fullyReduced (hs : P.FullyReduced) : (H.forget weight hw P).FullyReduced := by
  intro a he
  apply hs a
  apply Prod.ext
  · have hp := congrArg Prod.fst (P.paired a)
    change (P.index (P.pairing.edge a)).1 * H.offset (P.index (P.pairing.edge a)).2 =
      ((P.index a).1 * H.offset (P.index a).2) * H.voltage (T.label (P.index a).2) at hp
    change (P.index (P.pairing.edge a)).2 = T.opposite (P.index a).2 at he
    rw [he,H.offset_opposite,mul_assoc] at hp
    exact mul_right_cancel hp
  · exact he

lemma forget_radialInjective (apex : V → Bool)
    (hs : P.RadialInjective (apex ∘ Prod.snd)) :
    (H.forget weight hw P).RadialInjective apex := by
  intro a b ha hab he
  apply hs a b ha hab
  apply Prod.ext
  · have hv := sameCycle_le_of_apply
      (s := Setoid.ker (fun x : P.Dart => (H.target weight hw).start ((H.target weight hw).label (P.index x))))
      (fun x => (P.respects.1 x).symm) hab
    exact congrArg (fun q : G × V => q.1) hv
  · exact he

lemma forget_frozenMapped (F : FrozenTarget T)
    (hw' : ∀ g s, weight g s + weight g (T.opposite s) = 0)
    (hm : P.FrozenMapped (H.frozenTarget weight hw F hw')) :
    (H.forget weight hw P).FrozenMapped F := by
  constructor
  · intro x; exact congrArg Prod.snd (hm.commute x)
  · intro x y hxy he
    apply hm.injective hxy
    apply Prod.ext
    · exact H.deck_face weight hw P (semiconj_perm_sameCycle (j := (Subtype.val : P.FrozenDart → P.Dart)) (fun _ => rfl) hxy)
    · exact he

end WalkCellCover
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ProtectedNormal.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

/-- A protected indexed side has no oppositely indexed side anywhere in the
input. A single oriented exterior polygon satisfies this condition literally. -/
def Unopposed (keep : S → Prop) : Prop :=
  ∀ x y : P.Dart, keep (P.index x) → P.index y ≠ T.opposite (P.index x)

structure Preserves (keep : S → Prop) (Q : WalkPicture.{u} T) extends P.Survives Q where
  complete : ∀ x, keep (P.index x) → ∃ y, toSurvives.map y = x

variable {P}
def Preserves.trans {Q R : WalkPicture.{u} T} {keep : S → Prop}
    (hPQ : P.Preserves keep Q) (hQR : Q.Preserves keep R) : P.Preserves keep R := by
  refine ⟨Survives.trans P hPQ.toSurvives hQR.toSurvives,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := hPQ.complete x hx
  obtain ⟨z,hz⟩ := hQR.complete y (by rw [hPQ.index,hy]; exact hx)
  exact ⟨z,by change hPQ.map (hQR.map z) = x; rw [hz,hy]⟩

lemma Survives.unopposed {Q : WalkPicture.{u} T} {keep : S → Prop}
    (hPQ : P.Survives Q) (h : P.Unopposed keep) : Q.Unopposed keep := by
  intro x y hx hy
  apply h (hPQ.map x) (hPQ.map y)
  · rwa [← hPQ.index]
  · rw [← hPQ.index,← hPQ.index]
    exact hy

variable (P)
lemma cancel_frozen_protected (B : FrozenTarget T) (hm : P.FrozenMapped B)
    (keep : S → Prop) (hu : P.Unopposed keep)
    (a : P.Dart) (ha : T.free (T.kind (P.index a)) = false)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a)) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Preserves keep Q) ∧ Q.FrozenMapped B ∧
      Fintype.card Q.Dart < Fintype.card P.Dart ∧ Q.chain = P.chain := by
  let a' : P.FrozenDart := ⟨a,ha⟩
  let I := {x : P.FrozenDart // P.frozenFace.SameCycle a' x}
  obtain ⟨q,v,hF,hv,hmap⟩ := P.frozen_opposite_faces B hm a (P.pairing.edge a) ha hop
  let i₀ : I := ⟨a',SameCycle.rfl⟩
  obtain ⟨R,hRG,hRM,hRF,hRC,hRW,hRchain⟩ := P.pairing.cancel_mapped_dipole hF i₀ hv.symm
    P.respects P.genusZero T.rev_rev
    (fun i => by change T.label (P.index (v i)) = _; rw [hmap,T.opposite_label]; rfl)
    (fun _ : P.Dart => (0 : ℤ)) (fun _ => rfl) (by simp)
  let Q : WalkPicture.{u} T := {
    Dart := {x : P.Dart // ¬ PictureMap.InDipole (fun y : I => y.val.val) v x}
    pairing := R
    index := P.index ∘ Subtype.val
    closed := by
      intro x
      change T.front (P.index (R.face x).val) = T.back (P.index x.val)
      rw [hRF]
      exact P.closed x.val
    kind := by
      intro x
      change T.kind (P.index (R.face x).val) = T.kind (P.index x.val)
      rw [hRF]
      exact P.kind x.val
    paired := hRM.2
    genusZero := hRG }
  have hret : P.Preserves keep Q := {
    map := Subtype.val
    injective := Subtype.val_injective
    index := fun _ => rfl
    face := fun x _ => hRF x
    complete := by
      intro x hx
      refine ⟨⟨x,?_⟩,rfl⟩
      rintro (⟨i,hi⟩ | ⟨i,hi⟩)
      · subst x
        exact hu i.val.val (v i) hx (hmap i)
      · subst x
        apply hu (v i) i.val.val hx
        rw [hmap,← B.reverse_eq,← B.reverse_eq]
        have h := congrArg (fun p : Perm S => p (P.index i.val.val)) B.reverse_sq
        exact h.symm }
  refine ⟨Q,⟨hret⟩,hret.toSurvives.frozenMapped P B hm,?_,?_⟩
  · exact Fintype.card_subtype_lt (x := a) (by
      intro hh
      exact hh (Or.inl ⟨i₀,rfl⟩))
  · change (∑ x : {x : P.Dart // ¬ PictureMap.InDipole (fun y : I => y.val.val) v x},
        T.weight (P.index x.val)) = ∑ x : P.Dart, T.weight (P.index x)
    apply PictureMap.sum_not_inDipole hF (T.weight ∘ P.index)
    intro i
    change T.weight (P.index i.val.val) + T.weight (P.index (v i)) = 0
    rw [hmap,← B.reverse_eq]
    exact B.opposite_weight _

/-- Relative mixed normal form. Every protected frozen side, with its exact
cyclic successor and index, survives. In particular the operation does not
turn an exterior null-word into a fictitious target relator. -/
theorem normalize_protected (B : FrozenTarget T) (hm : P.FrozenMapped B)
    (keep : S → Prop) (hk : ∀ s, keep s → T.free (T.kind s) = false)
    (hu : P.Unopposed keep) (apex : V → Bool)
    (hr : ∀ s, apex (T.start (T.label s)) = true →
      apex (T.start (T.rev (T.label s))) = false) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Preserves keep Q) ∧ Q.FrozenMapped B ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
      Q.chain = P.chain := by
  have produce : ∀ n, ∀ P : WalkPicture.{u} T, Fintype.card P.Dart = n →
      P.FrozenMapped B → P.Unopposed keep →
      ∃ Q : WalkPicture.{u} T, Nonempty (P.Preserves keep Q) ∧ Q.FrozenMapped B ∧
        Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
        Q.chain = P.chain := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hn hm hu
      obtain ⟨P',⟨hret⟩,hs,hnb,hred,hrad,hc⟩ := P.normalize_radial apex hr
      let hsur : P.Preserves keep P' :=
        ⟨hret.survives,fun x hx => hret.complete x (hk _ hx)⟩
      have hm' := hsur.toSurvives.frozenMapped P B hm
      have hu' := hsur.toSurvives.unopposed hu
      by_cases hf : P'.FullyReduced
      · exact ⟨P',⟨hsur⟩,hm',hs,hnb,hf,hrad,hc⟩
      · obtain ⟨a,ha⟩ := not_forall.mp hf
        have hop : P'.index (P'.pairing.edge a) = T.opposite (P'.index a) := not_not.mp ha
        have hfree : T.free (T.kind (P'.index a)) = false := by
          cases hb : T.free (T.kind (P'.index a)) with
          | false => rfl
          | true => exact False.elim (hred a hb hop)
        obtain ⟨P₀,⟨hcan⟩,hm₀,hsmall,hchain⟩ := P'.cancel_frozen_protected B hm' keep hu' a hfree hop
        have hsmall' : Fintype.card P₀.Dart < n := by
          apply lt_of_lt_of_le hsmall
          rw [← hn]
          exact Fintype.card_le_of_injective _ hret.injective
        obtain ⟨Q,⟨hq⟩,hqm,hqs,hqb,hqr,hqd,hqc⟩ :=
          ih _ hsmall' P₀ rfl hm₀ (hcan.toSurvives.unopposed hu')
        exact ⟨Q,⟨hsur.trans (hcan.trans hq)⟩,hqm,hqs,hqb,hqr,hqd,hqc.trans (hchain.trans hc)⟩
  exact produce (Fintype.card P.Dart) P rfl hm hu

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/BoundaryLift.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

/-- A literal boundary can be pulled back through an injective survival map,
provided every one of its sides survives and its successor is retained. -/
lemma IsBoundary.pullback_surviving {D E : Type*} [DecidableEq D] [DecidableEq E]
    {p : Perm D} {q : Perm E} {xs : List D} (h : IsBoundary p xs)
    (j : E → D) (hj : Function.Injective j)
    (hcomplete : ∀ x ∈ xs, ∃ y, j y = x)
    (hface : ∀ y, j y ∈ xs → j (q y) = p (j y)) :
    ∃ ys : List E, IsBoundary q ys ∧ ys.map j = xs := by
  let k : {x : D // x ∈ xs} → E := fun x => Classical.choose (hcomplete x.val x.property)
  have hk : ∀ x, j (k x) = x.val := fun x => Classical.choose_spec (hcomplete x.val x.property)
  let ys := xs.attach.map k
  have he : ys.map j = xs := by
    dsimp only [ys]
    rw [List.map_map]
    have hc : j ∘ k = Subtype.val := funext hk
    rw [hc,List.attach_map_subtype_val]
  refine ⟨ys,⟨?_,?_⟩,he⟩
  · exact List.Nodup.of_map j (he ▸ h.nodup)
  · intro y hy
    have hx : j y ∈ xs := he ▸ List.mem_map_of_mem hy
    apply hj
    rw [hface y hx,h.turn _ hx,← he,formPerm_map_apply j hj]

namespace WalkPicture
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A] {T : WalkCellTarget S C W L V A}
  {P Q : WalkPicture.{u} T} {keep : S → Prop}

/-- Protected-boundary normalization retains the EXACT enumerated word, not
merely its conjugacy class or its image in the presented group. -/
theorem Preserves.boundary (hPQ : P.Preserves keep Q)
    (hk : ∀ s, keep s → T.free (T.kind s) = false)
    (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
    (hs : ∀ x, keep (P.index x) ↔ x ∈ xs) :
    ∃ ys : List Q.Dart, IsBoundary Q.pairing.face ys ∧
      ys.map hPQ.map = xs ∧
      ys.map (T.label ∘ Q.index) = xs.map (T.label ∘ P.index) ∧
      ∀ y, keep (Q.index y) ↔ y ∈ ys := by
  obtain ⟨ys,hy,he⟩ := hx.pullback_surviving hPQ.map hPQ.injective
    (fun x hx => hPQ.complete x ((hs x).mpr hx)) (by
      intro y hy
      apply hPQ.face
      rw [hPQ.index]
      exact hk _ ((hs _).mpr hy))
  refine ⟨ys,hy,he,?_,?_⟩
  · rw [← he,List.map_map]
    apply List.map_congr_left
    intro y _
    exact congrArg T.label (hPQ.index y)
  · intro y
    rw [hPQ.index,hs,← he]
    exact List.mem_map_of_injective hPQ.injective

end WalkPicture
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/IndexedBoundaryPullback.lean
section

namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D S : Type*} [DecidableEq D] [DecidableEq S]

/-- An indexed face map pulls back a complete target polygon to exactly one
source face, without any injectivity assumption on target letter labels. -/
theorem IndexedFaceMap.pullback_boundary {f : Perm D} {t : Perm S} {j : D → S}
    (h : IndexedFaceMap f t j) (a : D) {ys : List S}
    (ht : IsBoundary t ys) (ha : j a ∈ ys) :
    ∃ xs : List D, IsBoundary f xs ∧ a ∈ xs ∧ xs.map j = ys := by
  let p : D → Prop := fun x => f.SameCycle a x
  have hp : ∀ x, p (f x) ↔ p x := by
    intro x
    exact ⟨fun h => h.trans SameCycle.rfl.apply_right.symm,
      fun h => h.trans SameCycle.rfl.apply_right⟩
  let q := f.subtypePerm hp
  let jj : {x // p x} → S := fun x => j x.val
  have hj : Function.Injective jj := by
    intro x y he
    apply Subtype.ext
    exact h.injective (x.property.symm.trans y.property) he
  obtain ⟨zs,hzs,hzm⟩ := ht.pullback_surviving jj hj (by
    intro s hs
    obtain ⟨x,hx,he⟩ := h.orbit_surjective a (ht.sameCycle ha hs)
    exact ⟨⟨x,hx⟩,he⟩) (q := q) (by intro x _; exact h.commute x.val)
  refine ⟨zs.map Subtype.val,?_,?_,?_⟩
  · exact hzs.map Subtype.val Subtype.val_injective (fun _ => rfl)
  · have hm : j a ∈ zs.map jj := hzm.symm ▸ ha
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    have hxa : x.val = a := h.injective x.property.symm he
    exact hxa ▸ List.mem_map_of_mem (f := Subtype.val) hx
  · simpa only [List.map_map,jj,Function.comp_def] using hzm

end HyperbolicObstruction.PictureSwitch
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/ExteriorTarget.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkCellTarget
variable (T : WalkCellTarget S C W L V A)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → L)
  (closed : ∀ i, T.start (word (finRotate ell i)) = T.start (T.rev (word i)))

/-- The outside word is an arbitrary closed edge path, not an attaching word
of a cell of the target. Its second orientation is solely bookkeeping. -/
def exteriorBoundary : PolygonTarget.Boundary Unit L V where
  size := fun _ => ell
  positive := fun _ => hell
  label := fun _ => word
  start := T.start
  rev := T.rev
  inv := T.rev_rev
  closed := fun _ => closed

abbrev ExteriorSide := (T.exteriorBoundary ell hell word closed).Side

/-- Enlarge the indexing types by one protected exterior polygon. Only the
original target's free cone-walk cells may be split. All added side weights
are zero, so the chain is exactly the interior cellular chain. -/
def withExterior : WalkCellTarget (S ⊕ T.ExteriorSide ell hell word closed)
    (C ⊕ Unit) (W ⊕ V) L V A where
  kind := Sum.elim (Sum.inl ∘ T.kind) (fun _ => .inr ())
  free := Sum.elim T.free (fun _ => false)
  front := Sum.elim (Sum.inl ∘ T.front)
    (fun s => .inr (T.start ((T.exteriorBoundary ell hell word closed).sideLabel s)))
  back := Sum.elim (Sum.inl ∘ T.back)
    (fun s => .inr (T.start (T.rev ((T.exteriorBoundary ell hell word closed).sideLabel s))))
  vertex := Sum.elim T.vertex id
  label := Sum.elim T.label (T.exteriorBoundary ell hell word closed).sideLabel
  start := T.start
  rev := T.rev
  rev_rev := T.rev_rev
  front_label := by rintro (s | s); exact T.front_label s; rfl
  back_label := by rintro (s | s); exact T.back_label s; rfl
  opposite := Sum.map T.opposite (T.exteriorBoundary ell hell word closed).opposite
  opposite_kind := by rintro (s | s); exact congrArg Sum.inl (T.opposite_kind s); rfl
  opposite_front := by
    rintro (s | s)
    · exact congrArg Sum.inl (T.opposite_front s)
    · exact congrArg Sum.inr (congrArg T.start ((T.exteriorBoundary ell hell word closed).edge_opposite s))
  opposite_back := by
    rintro (s | s)
    · exact congrArg Sum.inl (T.opposite_back s)
    · dsimp only [Sum.map_inr,Sum.elim_inr]
      rw [(T.exteriorBoundary ell hell word closed).edge_opposite]
      exact congrArg Sum.inr (congrArg T.start (T.rev_rev _))
  opposite_label := by
    rintro (s | s)
    · exact T.opposite_label s
    · exact (T.exteriorBoundary ell hell word closed).edge_opposite s
  loopless := by
    rintro (s | s) h
    · exact Sum.inl_injective.ne (T.loopless s h)
    · cases h
  simple := by
    rintro (s | s) (t | t) h hk hf hb
    · exact congrArg Sum.inl (T.simple s t h (Sum.inl.inj hk) (Sum.inl.inj hf) (Sum.inl.inj hb))
    · cases hk
    · cases h
    · cases h
  weight := Sum.elim T.weight (fun _ => 0)
  opposite_weight := by
    rintro (s | s) h
    · exact T.opposite_weight s h
    · cases h

variable (B : FrozenTarget T)
def exteriorFrozen : FrozenTarget (T.withExterior ell hell word closed) where
  next := Equiv.sumCongr B.next (T.exteriorBoundary ell hell word closed).next
  reverse := Equiv.sumCongr B.reverse (T.exteriorBoundary ell hell word closed).opposite
  reverse_eq := by rintro (s | s); exact congrArg Sum.inl (B.reverse_eq s); rfl
  reverse_sq := by
    apply Equiv.ext
    rintro (s | s)
    · have h := congrArg (fun p : Perm S => p s) B.reverse_sq
      exact congrArg Sum.inl h
    · have h := congrArg (fun p : Perm (T.ExteriorSide ell hell word closed) => p s)
        (T.exteriorBoundary ell hell word closed).opposite_sq
      exact congrArg Sum.inr h
  reverse_next := by
    rintro (s | s)
    · exact congrArg Sum.inl (B.reverse_next s)
    · exact congrArg Sum.inr ((T.exteriorBoundary ell hell word closed).reverse_next s)
  opposite_cycle := by
    let F : S ⊕ T.ExteriorSide ell hell word closed → Quotient (SameCycle.setoid B.next) ⊕ Bool :=
      Sum.elim (Sum.inl ∘ Quotient.mk _) (fun s => .inr s.2.1)
    have hf : ∀ s, F ((Equiv.sumCongr B.next (T.exteriorBoundary ell hell word closed).next) s) = F s := by
      rintro (s | s)
      · exact congrArg Sum.inl (Quotient.sound (SameCycle.rfl (f := B.next) (x := s)).apply_left)
      · rfl
    rintro (s | ⟨a,b,i⟩) h
    · have he := sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Quotient (SameCycle.setoid B.next) ⊕ Bool))) hf h)
      exact B.opposite_cycle s (Quotient.exact (Sum.inl.inj he))
    · have he := sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Quotient (SameCycle.setoid B.next) ⊕ Bool))) hf h)
      cases b <;> cases (Sum.inr.inj he)
  opposite_weight := by
    rintro (s | s)
    · exact B.opposite_weight s
    · exact add_zero _

/-- Protect precisely the added exterior sides. -/
def isExterior : S ⊕ T.ExteriorSide ell hell word closed → Prop := Sum.elim (fun _ => False) (fun _ => True)

lemma exterior_frozen (s) (hs : T.isExterior ell hell word closed s) :
    (T.withExterior ell hell word closed).free ((T.withExterior ell hell word closed).kind s) = false := by
  rcases s with s | s
  · exact False.elim hs
  · rfl

lemma exterior_unopposed (P : WalkPicture.{u} (T.withExterior ell hell word closed))
    (hp : ∀ x s, P.index x = .inr s → s.2.1 = true) :
    P.Unopposed (T.isExterior ell hell word closed) := by
  intro x y hx he
  cases hxi : P.index x with
  | inl s => rw [hxi] at hx; exact hx
  | inr s =>
    have hs := hp x s hxi
    rw [hxi] at he
    change P.index y = .inr ((T.exteriorBoundary ell hell word closed).opposite s) at he
    have ht := hp y _ he
    change (!s.2.1) = true at ht
    rw [hs] at ht
    cases ht

/-- Normalization with the literal outside word preserved side-for-side. -/
theorem normalize_exterior (P : WalkPicture.{u} (T.withExterior ell hell word closed))
    (hm : P.FrozenMapped (T.exteriorFrozen ell hell word closed B))
    (hp : ∀ x s, P.index x = .inr s → s.2.1 = true)
    (apex : V → Bool)
    (hr : ∀ l, apex (T.start l) = true → apex (T.start (T.rev l)) = false) :
    ∃ Q : WalkPicture.{u} (T.withExterior ell hell word closed),
      Nonempty (P.Preserves (T.isExterior ell hell word closed) Q) ∧
      Q.FrozenMapped (T.exteriorFrozen ell hell word closed B) ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
      Q.chain = P.chain := by
  exact P.normalize_protected _ hm _ (T.exterior_frozen ell hell word closed)
    (T.exterior_unopposed ell hell word closed P hp) apex (fun s => hr _)

end WalkCellTarget
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI

end
