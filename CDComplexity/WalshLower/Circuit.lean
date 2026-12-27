import CDComplexity.LinearPart
import OAI.LinearAlgebra.FiniteFourier.Circuit

/-!
# Translating a set of available rows to a binary linear program

Each new row adds exactly one register. All its scalar multiples can
select that register using the scaled readouts in the Fourier model.
The translation therefore preserves the size even when different
transforms share gates.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.WalshLower
open OAI.LinearAlgebra.FiniteFourier

variable {F I O : Type*} [Field F] [DecidableEq I] {s : ℕ}
  {p : Program F I s} {u v : I → F}

def wire (p : Program F I s) (w : I ⊕ Fin s) (i : I) :=
  let x : I → F := Pi.single i 1
  Sum.elim x (p.value x) w

def Reads (p : Program F I s) (u : I → F) :=
  ∃ (a : F) (w : I ⊕ Fin s), ∀ i, a * wire p w i = u i

theorem Reads.keep (h : Reads p u) (g : BinaryGate F (I ⊕ Fin s)) :
    Reads (p.step g) u := by
  obtain ⟨a,w,hw⟩ := h
  cases w with
  | inl j => exact ⟨a,.inl j,hw⟩
  | inr j => exact ⟨a,.inr j.succ,hw⟩

theorem Reads.add (h : Reads p u) (g : Reads p v) :
    ∃ t : BinaryGate F (I ⊕ Fin s), ∀ c : F, Reads (p.step t) (c • (u+v)) := by
  obtain ⟨a,x,hx⟩ := h
  obtain ⟨b,y,hy⟩ := g
  exact ⟨⟨x,y,a,b⟩,fun c => ⟨c,.inr 0,fun i =>
    congrArg (c * ·) (congrArg₂ (· + ·) (hx i) (hy i))⟩⟩

theorem compile [Nonempty I] {S : Set (I → F)} (h : LinearCircuit F I s S) :
    ∃ p : Program F I s, ∀ u ∈ S, Reads p u := by
  induction h with
  | input =>
    refine ⟨.nil,fun u hu => ?_⟩
    rcases hu with rfl | ⟨j,a,rfl⟩
    · exact ⟨0,.inl (Classical.arbitrary I),fun _ => zero_mul _⟩
    · exact ⟨a,.inl j,fun i => by simp [wire,Pi.single_apply,eq_comm]⟩
  | @gate s S u v _ hu hv ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨t,ht⟩ := (hp u hu).add (hp v hv)
    refine ⟨p.step t,fun w hw => ?_⟩
    rcases hw with hw|⟨c,rfl⟩
    · exact (hp _ hw).keep _
    · exact ht c

theorem realize [Nonempty I] {S : Set (I → F)} (h : LinearCircuit F I s S)
    (M : Matrix O I F) (hm : ∀ o, M o ∈ S) : RealizableAtMost M s := by
  obtain ⟨p,hp⟩ := compile h
  choose c w hw using fun o => hp _ (hm o)
  refine ⟨s,le_rfl,⟨p,fun o => .scaled (c o) (w o)⟩,?_⟩
  ext o i
  rw [Circuit.matrix_apply]
  exact hw o i

end CDComplexity.WalshLower
