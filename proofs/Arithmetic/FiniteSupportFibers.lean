module

public import specs.Arithmetic.FiniteSupportFibers

/-! Proof of finite-support regrouping used in the source
height transport, as specified in `specs/Arithmetic/FiniteSupportFibers.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w

theorem finite_support_fiber_sum {α : Type u} {β : Type v} {M : Type w} [AddCommMonoid M] :
    Statements.FiniteSupportFiberSum (α := α) (β := β) (M := M) := by
  classical
  intro value restriction hfinite
  have hgroup (b : β) :
      (∑ a ∈ hfinite.toFinset.filter (fun a => restriction a = b), value a) =
      ∑ᶠ a : {a // restriction a = b}, value a.val := by
    have hfiber : (fun a : {a // restriction a = b} => value a.val).HasFiniteSupport :=
      hfinite.preimage Subtype.val_injective.injOn
    rw [finsum_eq_sum _ hfiber]
    apply Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩)
    · intro a ha
      exact hfiber.mem_toFinset.mpr (hfinite.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
    · intro a ha c hc he
      exact congrArg Subtype.val he
    · intro a ha
      exact ⟨a.val, Finset.mem_filter.mpr
        ⟨hfinite.mem_toFinset.mpr (hfiber.mem_toFinset.mp ha), a.property⟩, Subtype.ext rfl⟩
    · intro a ha
      rfl
  calc
    (∑ᶠ a : α, value a) = ∑ a ∈ hfinite.toFinset, value a := finsum_eq_sum value hfinite
    _ = ∑ᶠ b : β, ∑ a ∈ hfinite.toFinset with restriction a = b, value a :=
      (finsum_sum_filter restriction hfinite.toFinset value).symm
    _ = ∑ᶠ b : β, ∑ᶠ a : {a // restriction a = b}, value a.val := finsum_congr hgroup

end MachineProofs.Arithmetic.Proofs
