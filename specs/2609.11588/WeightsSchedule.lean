module

public import specs.«2609.11588».PairingSchedule

/-!
# Linear-time preparation of the diagonal pairing weights

Source: `sources/2609.11588/main.tex`, Theorem `thm:arithmetic`
(preparation of the pairing weights) and Proposition `prop:workspace`
(shared weight arrays).

The constants are only `μ₁,…,μₙ`, zero, and one. The schedule recursively
prepares one lower weight array, copies it to the left output half,
multiplies it by `μₙ` in a buffer, then subtracts that buffer from zero
into the right output half. The prepared weights are not supplied as
precomputed constants. All child frames are explicitly counted.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u
variable {R : Type u} [CommRing R]

/-- At a positive level: the whole output array, a half-size product
buffer, one zero register, and one lower-level frame. -/
abbrev WeightRegisters : ℕ → Type
  | 0 => Fin 0 → Bool
  | n + 1 => (Fin (n + 1) → Bool) ⊕ ((Fin n → Bool) ⊕ (Unit ⊕ WeightRegisters n))

/-- Finite enumeration of precisely the declared preparation registers. -/
@[instance_reducible] def weightRegisterFintype : (n : ℕ) → Fintype (WeightRegisters n)
  | 0 => inferInstanceAs (Fintype (Fin 0 → Bool))
  | n + 1 =>
      letI := weightRegisterFintype n
      inferInstanceAs (Fintype ((Fin (n + 1) → Bool) ⊕ ((Fin n → Bool) ⊕ (Unit ⊕ WeightRegisters n))))

/-- The compiler uses this fixed register enumeration. -/
instance (n : ℕ) : Fintype (WeightRegisters n) := weightRegisterFintype n

/-- Register equality follows the finite array split and does not
depend on ring values. -/
@[instance_reducible] def weightRegisterDecidableEq : (n : ℕ) → DecidableEq (WeightRegisters n)
  | 0 => inferInstanceAs (DecidableEq (Fin 0 → Bool))
  | n + 1 =>
      letI := weightRegisterDecidableEq n
      inferInstanceAs (DecidableEq ((Fin (n + 1) → Bool) ⊕ ((Fin n → Bool) ⊕ (Unit ⊕ WeightRegisters n))))

/-- Fixed equality tests used consistently by initialization and execution. -/
instance (n : ℕ) : DecidableEq (WeightRegisters n) := weightRegisterDecidableEq n

/-- The output weight's register. -/
def weightOutput : (n : ℕ) → (Fin n → Bool) → WeightRegisters n
  | 0, i => i
  | _ + 1, i => .inl i

/-- Buffer for the products `μₙwᵢ` before their signs are changed. -/
def weightBuffer (n : ℕ) (i : Fin n → Bool) : WeightRegisters (n + 1) := .inr (.inl i)

/-- The parent's one zero cell, used to negate the buffered weights. -/
def weightZero (n : ℕ) : WeightRegisters (n + 1) := .inr (.inr (.inl ()))

/-- Location of the lower-level preparation frame. -/
def weightChild (n : ℕ) (r : WeightRegisters n) : WeightRegisters (n + 1) := .inr (.inr (.inr r))

/-- Fixed pool: the first `n` doubling parameters and the two constants
zero (`false`) and one (`true`). -/
abbrev WeightPool (n : ℕ) := Fin n ⊕ Bool

/-- Embed the lower-level pool in its parent's shared pool. -/
def weightPoolEmbedding (n : ℕ) : WeightPool n → WeightPool (n + 1)
  | .inl k => .inl k.castSucc
  | .inr b => .inr b

/-- Only the source's fixed parameters, zero, and one are supplied as data. -/
def weightConstants (μ : ℕ → R) (n : ℕ) : WeightPool n → R :=
  Sum.elim (fun k => μ (k.val + 1)) (fun b => if b then 1 else 0)

/-- One recursive call, sharing the original parameter pool. -/
def weightChildCall (n : ℕ) (child : Schedule Empty (WeightRegisters n) (WeightPool n)) :
    Schedule Empty (WeightRegisters (n + 1)) (WeightPool (n + 1)) :=
  child.map (Instruction.place Empty.elim (weightChild n) (weightPoolEmbedding n))

/-- Copy lower-level weights into the first output half. -/
noncomputable def weightCopy (n : ℕ) : Schedule Empty (WeightRegisters (n + 1)) (WeightPool (n + 1)) :=
  placedArray (fun i => .inr (weightChild n (weightOutput n i)))
    (fun i => weightOutput (n + 1) (Fin.cons false i)) id Finset.univ.toList
    (fun i => (InputOperation.copy i : InputOperation (Fin n → Bool) (WeightPool (n + 1))))

/-- Multiply the lower weights by the current parameter `μₙ₊₁`. -/
noncomputable def weightScale (n : ℕ) : Schedule Empty (WeightRegisters (n + 1)) (WeightPool (n + 1)) :=
  placedArray (fun i => .inr (weightChild n (weightOutput n i))) (weightBuffer n)
    id Finset.univ.toList
    (fun i => (InputOperation.scale (.inl (Fin.last n)) i :
      InputOperation (Fin n → Bool) (WeightPool (n + 1))))

/-- The subtraction phase reads either the zero register or one buffered product. -/
def weightNegateInputs (n : ℕ) : Option (Fin n → Bool) → Empty ⊕ WeightRegisters (n + 1)
  | none => .inr (weightZero n)
  | some i => .inr (weightBuffer n i)

/-- Form the second half by `0-μₙ₊₁wᵢ`. -/
noncomputable def weightNegate (n : ℕ) : Schedule Empty (WeightRegisters (n + 1)) (WeightPool (n + 1)) :=
  placedArray (weightNegateInputs n) (fun i => weightOutput (n + 1) (Fin.cons true i))
    id Finset.univ.toList
    (fun i => (InputOperation.subtract none (some i) :
      InputOperation (Option (Fin n → Bool)) (WeightPool (n + 1))))

/-- The expanded recursive weight preparation, with exactly one child call. -/
noncomputable def weightSchedule : (n : ℕ) → Schedule Empty (WeightRegisters n) (WeightPool n)
  | 0 => tabulateSchedule (Finset.univ.toList : List (Fin 0 → Bool)) id (fun _ => .constant (.inr true))
  | n + 1 => weightChildCall n (weightSchedule n) ++ [.constant (weightZero n) (.inr false)] ++
      weightCopy n ++ weightScale n ++ weightNegate n

/-- Location of an already prepared lower-level weight inside a
larger frame. `distance` is the number of enclosing recursive frames. -/
def weightDescendant (lower : ℕ) : (distance : ℕ) → (Fin lower → Bool) → WeightRegisters (lower + distance)
  | 0, i => weightOutput lower i
  | distance + 1, i => weightChild (lower + distance) (weightDescendant lower distance i)

/-- The complete preparation program has no variable inputs. It
constructs every weight from the fixed parameter sequence at runtime. -/
noncomputable def weightsProgram (μ : ℕ → R) (n : ℕ) : Program R Empty (Fin n → Bool) :=
  assembleProgram (Fintype.equivFin (WeightRegisters n)) (Fintype.equivFin (WeightPool n))
    (weightConstants μ n) (weightSchedule n) (fun i => .inr (weightOutput n i))

namespace Statements

/-- The output, buffer, zero cell, and lower frame total at most `4N` cells. -/
abbrev WeightRegisterBound : Prop := ∀ n : ℕ, Fintype.card (WeightRegisters n) ≤ 4 * 2 ^ n

/-- The original parameters, zero, and one fit within `3N` fixed entries. -/
abbrev WeightPoolBound : Prop := ∀ n : ℕ, Fintype.card (WeightPool n) ≤ 3 * 2 ^ n

/-- Passing a correct lower preparation schedule through its register
and shared-pool placements preserves its computed weights. -/
abbrev WeightChildCorrect (μ : ℕ → R) : Prop := ∀ (n : ℕ)
  (child : Schedule Empty (WeightRegisters n) (WeightPool n)),
  (∀ (state : (Empty ⊕ WeightRegisters n) → R) (i : Fin n → Bool),
    Schedule.execute (weightConstants μ n) child state (.inr (weightOutput n i)) = pairingWeights μ n i) →
  ∀ (state : (Empty ⊕ WeightRegisters (n + 1)) → R) (i : Fin n → Bool),
    Schedule.execute (weightConstants μ (n + 1)) (weightChildCall n child) state
      (.inr (weightChild n (weightOutput n i))) = pairingWeights μ n i

/-- Copying the first half reads the completed child weights. -/
abbrev WeightCopyCorrect (μ : ℕ → R) : Prop := ∀ (n : ℕ)
  (state : (Empty ⊕ WeightRegisters (n + 1)) → R) (i : Fin n → Bool),
  Schedule.execute (weightConstants μ (n + 1)) (weightCopy n) state
    (.inr (weightOutput (n + 1) (Fin.cons false i))) = state (.inr (weightChild n (weightOutput n i)))

/-- The buffer contains the current-parameter multiples of the child weights. -/
abbrev WeightScaleCorrect (μ : ℕ → R) : Prop := ∀ (n : ℕ)
  (state : (Empty ⊕ WeightRegisters (n + 1)) → R) (i : Fin n → Bool),
  Schedule.execute (weightConstants μ (n + 1)) (weightScale n) state (.inr (weightBuffer n i)) =
    μ (n + 1) * state (.inr (weightChild n (weightOutput n i)))

/-- The last phase subtracts exactly the buffered value from the zero cell. -/
abbrev WeightNegateCorrect (μ : ℕ → R) : Prop := ∀ (n : ℕ)
  (state : (Empty ⊕ WeightRegisters (n + 1)) → R) (i : Fin n → Bool),
  Schedule.execute (weightConstants μ (n + 1)) (weightNegate n) state
    (.inr (weightOutput (n + 1) (Fin.cons true i))) =
      state (.inr (weightZero n)) - state (.inr (weightBuffer n i))

/-- The array phases preserve the lower weights, zero, and completed
first output half needed by subsequent phases. -/
abbrev WeightPhasePreservation (μ : ℕ → R) : Prop := ∀ (n : ℕ)
  (state : (Empty ⊕ WeightRegisters (n + 1)) → R) (i : Fin n → Bool),
  Schedule.execute (weightConstants μ (n + 1)) (weightCopy n) state
      (.inr (weightChild n (weightOutput n i))) = state (.inr (weightChild n (weightOutput n i))) ∧
  Schedule.execute (weightConstants μ (n + 1)) (weightCopy n) state (.inr (weightZero n)) =
      state (.inr (weightZero n)) ∧
  Schedule.execute (weightConstants μ (n + 1)) (weightScale n) state (.inr (weightZero n)) =
      state (.inr (weightZero n)) ∧
  Schedule.execute (weightConstants μ (n + 1)) (weightScale n) state
      (.inr (weightOutput (n + 1) (Fin.cons false i))) = state (.inr (weightOutput (n + 1) (Fin.cons false i))) ∧
  Schedule.execute (weightConstants μ (n + 1)) (weightNegate n) state
      (.inr (weightOutput (n + 1) (Fin.cons false i))) = state (.inr (weightOutput (n + 1) (Fin.cons false i)))

/-- Every nonrecursive array phase preserves the entire lower frame,
including all weight arrays prepared at earlier levels. -/
abbrev WeightPhasesPreserveChild (μ : ℕ → R) : Prop := ∀ (n : ℕ)
  (state : (Empty ⊕ WeightRegisters (n + 1)) → R) (r : WeightRegisters n),
  Schedule.execute (weightConstants μ (n + 1)) (weightCopy n) state (.inr (weightChild n r)) =
      state (.inr (weightChild n r)) ∧
  Schedule.execute (weightConstants μ (n + 1)) (weightScale n) state (.inr (weightChild n r)) =
      state (.inr (weightChild n r)) ∧
  Schedule.execute (weightConstants μ (n + 1)) (weightNegate n) state (.inr (weightChild n r)) =
      state (.inr (weightChild n r))

/-- Finishing an enclosing preparation leaves the whole child frame
exactly as the recursive call produced it. -/
abbrev WeightScheduleChildState (μ : ℕ → R) : Prop := ∀ (n : ℕ)
  (state : (Empty ⊕ WeightRegisters (n + 1)) → R) (r : WeightRegisters n),
  Schedule.execute (weightConstants μ (n + 1)) (weightSchedule (n + 1)) state (.inr (weightChild n r)) =
    Schedule.execute (weightConstants μ (n + 1)) (weightChildCall n (weightSchedule n)) state
      (.inr (weightChild n r))

/-- One fixed multiplication and one subtraction per half-size weight;
copies and zero assignment introduce no arithmetic. -/
abbrev WeightPhaseCounts : Prop := ∀ n : ℕ,
  Schedule.cost (weightCopy n) = 0 ∧ Schedule.variableProducts (weightCopy n) = 0 ∧
  Schedule.cost (weightScale n) = 2 ^ n ∧ Schedule.variableProducts (weightScale n) = 0 ∧
  Schedule.cost (weightNegate n) = 2 ^ n ∧ Schedule.variableProducts (weightNegate n) = 0

/-- The expanded preparation performs exactly `2(N-1)` ring operations
and no variable multiplications. The addition form avoids truncated subtraction. -/
abbrev WeightScheduleCounts : Prop := ∀ n : ℕ,
  Schedule.cost (weightSchedule n) + 2 = 2 * 2 ^ n ∧ Schedule.variableProducts (weightSchedule n) = 0

/-- Correct preparation from arbitrary old frame contents. -/
abbrev WeightScheduleCorrect (μ : ℕ → R) : Prop := ∀ (n : ℕ)
  (state : (Empty ⊕ WeightRegisters n) → R) (i : Fin n → Bool),
  Schedule.execute (weightConstants μ n) (weightSchedule n) state (.inr (weightOutput n i)) =
    pairingWeights μ n i

/-- Proposition `prop:workspace`, shared weights: one preparation at
the top level simultaneously prepares and retains every lower table
within the same counted linear-size frame. -/
abbrev WeightAllLevelsCorrect (μ : ℕ → R) : Prop := ∀ (lower distance : ℕ)
  (state : (Empty ⊕ WeightRegisters (lower + distance)) → R) (i : Fin lower → Bool),
  Schedule.execute (weightConstants μ (lower + distance)) (weightSchedule (lower + distance)) state
      (.inr (weightDescendant lower distance i)) = pairingWeights μ lower i

/-- The source's linear-time, linear-storage weight preparation,
certified for the actual program with its original parameter pool. -/
abbrev WeightsProgramCorrect (μ : ℕ → R) : Prop := ∀ n : ℕ,
  (weightsProgram μ n).Computes (fun _ => pairingWeights μ n) ∧
  (weightsProgram μ n).cost + 2 = 2 * 2 ^ n ∧
  (weightsProgram μ n).variableProducts = 0 ∧
  (weightsProgram μ n).auxiliaryStorage ≤ 7 * 2 ^ n

end Statements
end MachineProofs.CayleyDickson
