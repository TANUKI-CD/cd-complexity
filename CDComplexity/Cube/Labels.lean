import CDComplexity.Cube.Middle

/-!
# Matching labels at the two endpoints (Lemma 7.6)

It suffices to work with one input weight at a time. For each label
and midpoint, the two blocks either both vanish or carry the same
weight. Selection leaves just the matching edge and the diagonal
midpoint.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open MachineProofs.LoopAlgebras
open Classical
abbrev Weight (L : ℕ) := Index L × Fin L

namespace Cloud
variable {R : Type*} [CommRing R] {a : R} {L u : ℕ} (G : Cloud (Fin L) u)
  {J K : Type} [DecidableEq J] [Fintype K]

def extend {X : Type*} [Zero X] (F : G.labels → X) (j : Fin L) (z : Point G.k) : X :=
  if h : (j,z) ∈ G.labels then F ⟨(j,z),h⟩ else 0

theorem extended_selection (H : Selection G.labels J K a)
    (i j : Fin L) (p : G.Mark) (v : Point G.k) :
    H.P (G.label i p) * G.extend H.Q j v + G.extend H.D j v * H.T (G.label i p) =
      if i=j ∧ G.angle i p = v then a • (1 : Matrix J J R) else 0 := by
  unfold extend
  split
  · next h =>
      rw [H.select]
      simp [Subtype.ext_iff,label,Prod.mk.injEq]
  · next h =>
      have e : ¬ (i=j ∧ G.angle i p = v) := by
        rintro ⟨rfl,rfl⟩
        exact h (G.label i p).property
      simp [e]

def atSource (ξ : Index L) (w : Weight L) (s : G.B) (y : G.A) (j : Fin L) (z : G.A) : Prop :=
  s.val + y.val = z.val + z.val + G.v j ∧ G.reaches (y.val-z.val) ∧
    w = (G.displaced ξ (y.val-z.val), j)

def atTarget (η : Index L) (w : Weight L) (x : G.A) (s : G.B) (j : Fin L) (z : G.A) : Prop :=
  x.val + s.val = z.val + z.val + G.v j ∧ G.reaches (x.val-z.val) ∧
    w = (toggle (G.displaced η (x.val-z.val)) j, j)

theorem source_target (ξ : Index L) (w : Weight L) (i j : Fin L) (x y z : G.A) :
    G.atSource ξ w (G.shift i x) y j z ↔ G.atTarget (toggle ξ i) w x (G.shift i y) j z := by
  unfold atSource atTarget
  rw [shift_val,shift_val,add_right_comm x.val (G.v i) y.val,← add_assoc]
  apply and_congr_right
  intro he
  have h : G.incidence x y z i j := he
  rw [G.active_iff h]
  exact and_congr_right fun hy => by rw [G.weight_shift h hy]

variable (H : Selection G.labels J K a)

def sourceBlock (ξ : Index L) (w : Weight L) (s : G.B) (q : G.Mark) (y : G.A) : Matrix K J R :=
  ∑ j, ∑ z, if G.atSource ξ w s y j z then
    G.extend H.Q j (y.val - s.val + (G.point q + G.point q)) else 0

def targetBlock (η : Index L) (w : Weight L) (x : G.A) (p : G.Mark) (s : G.B) : Matrix J K R :=
  ∑ j, ∑ z, if G.atTarget η w x s j z then
    G.extend H.D j (s.val - x.val - (G.point p + G.point p)) else 0

theorem surviving_label (ξ : Index L) (w : Weight L) (i j : Fin L) (x y z : G.A)
    (p : G.Mark) :
    (G.atSource ξ w (G.shift i x) y j z ∧ i=j ∧
      G.angle i p = y.val - x.val + G.angle i p) ↔
      (j=i ∧ z=x ∧ x=y ∧ w=(ξ,i)) := by
  constructor
  · rintro ⟨⟨h,_,hw⟩,rfl,he⟩
    have hy : y = x := by
      apply Subtype.ext
      exact sub_eq_zero.mp (add_right_cancel ((zero_add _).trans he)).symm
    subst y
    rw [shift_val,add_right_comm,add_left_inj] at h
    have hz : x = z := Subtype.ext (twice_injective h)
    subst z
    simpa using hw
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    simp [atSource,add_right_comm z.val (G.v j) z.val]

theorem block_identity (ξ : Index L) (w : Weight L) (i : Fin L) (x y : G.A)
    (p q : G.Mark) (hp : G.point p + G.point q = G.v i) :
    H.P (G.label i p) * G.sourceBlock H ξ w (G.shift i x) q y +
      G.targetBlock H (toggle ξ i) w x p (G.shift i y) * H.T (G.label i p) =
        if x=y ∧ w=(ξ,i) then a • (1 : Matrix J J R) else 0 := by
  obtain ⟨ha,hb⟩ := G.variable_angle hp x y
  simp only [sourceBlock,targetBlock,Matrix.mul_sum,Matrix.sum_mul,
    ← Finset.sum_add_distrib,← G.source_target,ha,hb]
  have h (j : Fin L) (z : G.A) :
      H.P (G.label i p) * (if G.atSource ξ w (G.shift i x) y j z
        then G.extend H.Q j (y.val-x.val+G.angle i p) else 0) +
      (if G.atSource ξ w (G.shift i x) y j z
        then G.extend H.D j (y.val-x.val+G.angle i p) else 0) * H.T (G.label i p) =
      if j=i then (if z=x then (if x=y ∧ w=(ξ,i) then a • (1 : Matrix J J R) else 0)
        else 0) else 0 := by
    simp only [← ite_and,← G.surviving_label ξ w i j x y z p]
    by_cases hc : G.atSource ξ w (G.shift i x) y j z
    · simp only [hc,ite_true,true_and,G.extended_selection]
    · simp [hc]
  simp_rw [h]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj; simp [hj]

end Cloud
end CDComplexity.Cube
