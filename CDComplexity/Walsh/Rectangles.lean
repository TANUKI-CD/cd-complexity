import CDComplexity.Walsh.Interpolation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.ZMod.Basic

/-!
# Two rectangle families

The first family is charged once per query. In the second family the
source and target directions are orthogonal over the binary field.
It is charged only for the incidences of the two endpoints.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Finset
open Classical

abbrev Bit := ZMod 2

structure Rectangles (R : Type*) (V C : Type) [Fintype V] where
  left : C → Finset V
  right : C → Finset V
  cost : C → R

namespace Rectangles
variable {V C : Type} [Fintype V] [Fintype C] {R : Type*} [CommRing R] (F : Rectangles R V C)

def entry [DecidableEq V] (v w : V) := ∑ c, if v ∈ F.left c ∧ w ∈ F.right c then F.cost c else 0

def incidences := ∑ c, ((F.left c).card + (F.right c).card)

omit [CommRing R] in
theorem incidence_bound [DecidableEq V] {d : ℕ}
    (hl : ∀ v, (univ.filter (fun c => v ∈ F.left c)).card ≤ d)
    (hr : ∀ w, (univ.filter (fun c => w ∈ F.right c)).card ≤ d) :
    F.incidences ≤ 2*d*Fintype.card V := by
  have ha (f : C → Finset V) (h : ∀ v, (univ.filter (fun c => v ∈ f c)).card ≤ d) :
      (∑ c, (f c).card) ≤ d*Fintype.card V := by
    simp only [Finset.card_filter] at h
    calc
      _ = ∑ c, ∑ v : V, if v ∈ f c then 1 else 0 := by simp
      _ ≤ ∑ _v : V, d := by rw [sum_comm];exact sum_le_sum fun v _ => h v
      _ = _ := by simp [mul_comm]
  rw [incidences,sum_add_distrib,two_mul,add_mul]
  exact Nat.add_le_add (ha _ hl) (ha _ hr)

end Rectangles

structure Routing (R : Type*) [CommRing R] (V D C F : Type)
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype C] [Fintype F] where
  axis : V → D → Bit
  norm : ∀ v, ∑ i, axis v i * axis v i = 1
  charged : Rectangles R V C
  free : Rectangles R V F
  orthogonal : ∀ c v w, v ∈ free.left c → w ∈ free.right c → ∑ i, axis v i * axis w i = 0
  identity : ∀ v w, charged.entry v w + free.entry v w = if v=w then 1 else 0

namespace Rectangles

variable {R : Type*} [CommRing R] {d L : ℕ}

theorem coefficients {p : ℕ → R} (h : Binomial d p) :
    ∃ r : ℕ → R, ∀ n : ℕ, p n = ∑ j ∈ range (d+1), r j * n.choose j := by
  induction h with
  | term k hk a =>
    refine ⟨fun j => if j=k then a else 0,fun n => ?_⟩
    simp [ite_mul,Nat.lt_succ_of_le hk]
  | add _ _ hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    exact ⟨fun j => a j + b j,fun n => by simp [ha,hb,add_mul,sum_add_distrib]⟩

theorem count_subsets {X : Type} (S : Finset X) (r : ℕ → R) (d : ℕ) :
    (∑ j ∈ range (d+1), r j * S.card.choose j) =
      ∑ s ∈ S.powerset.filter (fun s => s.card ≤ d), r s.card := by
  let B := S.powerset.filter (fun s => s.card ≤ d)
  have h (s : Finset X) (hs : s ∈ B) : s.card ∈ range (d+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2)
  rw [←sum_fiberwise_of_maps_to' h r]
  refine sum_congr rfl fun j hj => ?_
  have he : B.filter (fun s => s.card=j) = S.powersetCard j := by
    ext s
    simp only [B,mem_filter,mem_powerset,mem_powersetCard]
    have := mem_range.mp hj
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  rw [he,sum_const,card_powersetCard,nsmul_eq_mul,mul_comm]

abbrev Small (L d : ℕ) := {s : Finset (Fin L) // s.card ≤ d}
abbrev Paid (L d : ℕ) (X : Type) := Σ s : Small L d, s.val → X
abbrev Labels (L : ℕ) (X : Type) := Fin L → X

variable {X : Type} [Fintype X]

theorem paid_size (L d : ℕ) (hx : 1 ≤ Fintype.card X) :
    Fintype.card (Paid L d X) ≤ 2^L * (Fintype.card X)^d := by
  unfold Paid
  rw [Fintype.card_sigma]
  have hs : Fintype.card (Small L d) ≤ 2^L :=
    (Fintype.card_subtype_le _).trans_eq (by simp)
  apply le_trans _ (Nat.mul_le_mul_right _ hs)
  rw [show Fintype.card (Small L d) * (Fintype.card X)^d =
      ∑ _s : Small L d, (Fintype.card X)^d by simp]
  refine sum_le_sum fun s _ => ?_
  rw [Fintype.card_fun,Fintype.card_coe]
  exact Nat.pow_le_pow_right hx s.property

variable [DecidableEq X]

def equalSites (v w : Labels L X) := univ.filter fun i => v i=w i

def fixed (c : Paid L d X) := univ.filter fun v : Labels L X => ∀ i : c.1.val, v i = c.2 i

def pay (L d : ℕ) (X : Type) [Fintype X] [DecidableEq X] (r : ℕ → R) :
    Rectangles R (Labels L X) (Paid L d X) :=
  ⟨fixed,fixed,fun c => r c.1.val.card⟩

theorem pay_entry (r : ℕ → R) (v w : Labels L X) :
    (pay L d X r).entry v w = ∑ j ∈ range (d+1), r j * (equalSites v w).card.choose j := by
  rw [entry,Fintype.sum_sigma,count_subsets]
  let f (s : Finset (Fin L)) := r s.card
  have he (s : Small L d) :
      (∑ u : s.val → X, if v ∈ fixed (Sigma.mk s u) ∧ w ∈ fixed (Sigma.mk s u)
        then r s.val.card else 0) = if s.val ⊆ equalSites v w then f s.val else 0 := by
    rw [Fintype.sum_eq_single (fun i => v i.val)]
    · have h : (∀ i : s.val, w i = v i) ↔ s.val ⊆ equalSites v w := by
        simp [Finset.subset_iff,equalSites,eq_comm]
      simp only [fixed,mem_filter,mem_univ,true_and,forall_true_iff,h,f]
    · intro u hu
      have hn : ¬∀ i, v i.val = u i := fun h => hu (funext h).symm
      simp only [fixed,mem_filter,mem_univ,true_and,hn,false_and,ite_false]
  trans ∑ s : Small L d, if s.val ⊆ equalSites v w then f s.val else 0
  · exact sum_congr rfl fun s _ => he s
  rw [←sum_filter]
  refine sum_bij' (fun s _ => s.val) (fun s h => ⟨s,(mem_filter.mp h).2⟩)
    (fun s hs => mem_filter.mpr ⟨mem_powerset.mpr (mem_filter.mp hs).2,s.property⟩)
    (fun _ h => mem_filter.mpr ⟨mem_univ _,mem_powerset.mp (mem_filter.mp h).1⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end Rectangles
end CDComplexity.Walsh
