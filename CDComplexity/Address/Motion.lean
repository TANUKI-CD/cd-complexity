import CDComplexity.Address.Separation
import CDComplexity.Address.Labels

/-!
# Simultaneous translations

There is a block of working bits per pattern, but just one register
of monomials. The translation in that register depends only on the
working bits at the selected pattern, which stay fixed. Contributions
from the other patterns have the form G(u) + G(u+r), so they cancel
on composition. This gives the free action used for the output wiring.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Address
open Walsh Finset

abbrev Work (C D K : Type) := C → Finset D → Trace D → Block D K
abbrev Memory (C D K : Type) := Work C D K × Register D K

variable {C D K J : Type}

theorem work_twice (u : Work C D K) : u + u = 0 := by
  funext c s l
  exact bits_twice _

variable [Fintype D] [DecidableEq D] [Nonempty D] [DecidableEq K] [Fintype J]

def travel (a : C) (v : Trace D) (x : J ↪ (D → K)) (r : J → Work C D K)
    (g : Work C D K → Register D K) (w : Bits J) (m : Memory C D K) : Memory C D K :=
  let u := m.1 + ∑ j, w j • r j
  let y := ∑ j, w j • jump (m.1 a) (fun s l => enabled s l v) (x j)
  (u,m.2 + (g m.1 + g u) + y)

variable (a : C) (v : Trace D) (x : J ↪ (D → K)) (r : J → Work C D K)
    (g : Work C D K → Register D K)

theorem travel_free (hr : ∀ j, r j a = 0) : Free (travel a v x r g) := by
  constructor
  · intro m
    simp [travel]
  · rintro w z ⟨u,y⟩
    have he : (u + ∑ j, z j • r j) a = u a := by
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,hr,smul_zero,sum_const_zero,add_zero]
    simp only [travel,Pi.add_apply,add_smul,sum_add_distrib,he]
    rw [add_comm (∑ j, w j • r j),←add_assoc u]
    apply Prod.ext
    · rfl
    · dsimp only
      generalize g (u + ∑ j, z j • r j) = b
      rw [←twice_right y b]
      conv_rhs => rw [twice_right y b]
      abel
  · rintro w ⟨u,y⟩ hm
    have h₁ : u + ∑ j, w j • r j = u := congrArg Prod.fst hm
    have h₂ := congrArg Prod.snd hm
    simp only [travel,h₁,bits_twice,add_zero,add_eq_left] at h₂
    exact independent x (u a) (fun s l => enabled s l v) (fun _ hs => enabled_total hs v) w h₂

theorem travel_basis [DecidableEq J] (i : J) (m : Memory C D K) :
    travel a v x r g (Pi.single i 1) m =
      (m.1 + r i, m.2 + (g m.1 + g (m.1 + r i)) +
        jump (m.1 a) (fun s l => enabled s l v) (x i)) := by
  simp [travel,Pi.single_apply,ite_smul]

end CDComplexity.Address
