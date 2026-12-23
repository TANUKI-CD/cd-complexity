module

public import specs.CayleyDicksonOperations.Operations
public import specs.CayleyDicksonOperations.Ranks

/-!
# The fastCD octonion product schedule

Source: fastCD v1.6.0 (commit af730aa9b843d77eab3dccd8732a4200eefa56ea,
public at github.com/TANUKI-CD/fastCD), `tools/generate_kernels.py`,
lines 169–194, the string `OCTONION_SCHEDULE`. It is a straight-line
product of two octonions with 44 multiplications and 60 additions and
subtractions: 6 sums `u` of coordinates of `x`, 10 sums `v` of
coordinates of `y`, 44 products `m` of a coordinate or sum of `x` with a
coordinate or sum of `y`, and 44 signed sums `q` of products, of which
eight are the outputs `z0, …, z7`. Its only constants are signs.

The program below executes these 104 operations in stages, as complete
array programs joined by `composeProgram`. The first two stages form the
`u` and `v`, the third forms the `m`, and five further stages form the
`q` level by level, each copying the values it does not compute. Copies
are free, and the four assignments `q = -a - b` are a free sign change
of `a` followed by one subtraction, so the fine cost of the program is
exactly the schedule's 104 operations. Coordinate `k` of an octonion is
the standard basis word of the binary digits of `k`, most significant
first, so the program computes the product `(a,b)(c,d) = (ac - d̄b,
da + bc̄)` of the standard `A_3` over every commutative ring.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDicksonOperations

open Arithmetic CayleyDickson
universe u

/-- The standard basis word with binary digits `a b c`, most significant
first: the index of the octonion coordinate `4a + 2b + c`. -/
def octWord3 (a b c : Bool) : Fin 3 → Bool := Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))

/-- The word of the octonion coordinate `k`. -/
def octWord : Fin 8 → Fin 3 → Bool :=
  ![octWord3 false false false, octWord3 false false true, octWord3 false true false,
    octWord3 false true true, octWord3 true false false, octWord3 true false true,
    octWord3 true true false, octWord3 true true true]

/-- The octonion coordinate number of a word. -/
def octIndex (w : Fin 3 → Bool) : Fin 8 :=
  match w 0, Fin.tail w 0, Fin.tail (Fin.tail w) 0 with
  | false, false, false => 0
  | false, false, true => 1
  | false, true, false => 2
  | false, true, true => 3
  | true, false, false => 4
  | true, false, true => 5
  | true, true, false => 6
  | true, true, true => 7

/-- First stage, `false` side: copies of `x0, …, x7`, the sums
`u1 = x5 + x7`, `u2 = x0 + x2`, `u3 = x1 + x3`, `u4 = x4 + x6`, and two
placeholder copies for `u5`, `u6`. -/
def octPrepLeftRows : Fin 14 → InputOperation (Bool × (Fin 3 → Bool)) (Fin 0) :=
  ![
    .copy (false, octWord 0), .copy (false, octWord 1), .copy (false, octWord 2), .copy (false, octWord 3),
    .copy (false, octWord 4), .copy (false, octWord 5), .copy (false, octWord 6), .copy (false, octWord 7),
    .add (false, octWord 5) (false, octWord 7), .add (false, octWord 0) (false, octWord 2), .add (false, octWord 1) (false, octWord 3), .add (false, octWord 4) (false, octWord 6),
    .copy (false, octWord 0), .copy (false, octWord 0)]

/-- First stage, `true` side: `v1, …, v10` and copies of `y0, y3, y4, y5`. -/
def octPrepRightRows : Fin 14 → InputOperation (Bool × (Fin 3 → Bool)) (Fin 0) :=
  ![
    .add (true, octWord 0) (true, octWord 2), .add (true, octWord 1) (true, octWord 3), .subtract (true, octWord 0) (true, octWord 2), .subtract (true, octWord 1) (true, octWord 3),
    .subtract (true, octWord 0) (true, octWord 3), .subtract (true, octWord 5) (true, octWord 7), .add (true, octWord 4) (true, octWord 6), .add (true, octWord 5) (true, octWord 7),
    .subtract (true, octWord 4) (true, octWord 6), .add (true, octWord 4) (true, octWord 5), .copy (true, octWord 0), .copy (true, octWord 3),
    .copy (true, octWord 4), .copy (true, octWord 5)]

/-- Second stage: `u5 = u2 - u3` and `u6 = -u1 + u4`; every other value is copied. -/
def octPrepTwoLeftRows : Fin 14 → InputOperation (Bool × Fin 14) (Fin 0) :=
  ![
    .copy (false, 0), .copy (false, 1), .copy (false, 2), .copy (false, 3),
    .copy (false, 4), .copy (false, 5), .copy (false, 6), .copy (false, 7),
    .copy (false, 8), .copy (false, 9), .copy (false, 10), .copy (false, 11),
    .subtract (false, 9) (false, 10), .subtract (false, 11) (false, 8)]

/-- The 44 products `m1, …, m44`, each of a value on the `false` side
(`x0, …, x7, u1, …, u6`) by a value on the `true` side
(`v1, …, v10, y0, y3, y4, y5`). -/
def octProductRows : Fin 44 → InputOperation (Bool × Fin 14) (Fin 0) :=
  ![
    .multiply (false, 3) (true, 0), .multiply (false, 3) (true, 1),
    .multiply (false, 1) (true, 2), .multiply (false, 1) (true, 3),
    .multiply (false, 10) (true, 11), .multiply (false, 2) (true, 0),
    .multiply (false, 2) (true, 1), .multiply (false, 0) (true, 2),
    .multiply (false, 0) (true, 3), .multiply (false, 9) (true, 10),
    .multiply (false, 12) (true, 4), .multiply (false, 4) (true, 5),
    .multiply (false, 4) (true, 6), .multiply (false, 6) (true, 7),
    .multiply (false, 6) (true, 8), .multiply (false, 11) (true, 12),
    .multiply (false, 7) (true, 5), .multiply (false, 7) (true, 6),
    .multiply (false, 5) (true, 7), .multiply (false, 5) (true, 8),
    .multiply (false, 8) (true, 13), .multiply (false, 13) (true, 9),
    .multiply (false, 0) (true, 8), .multiply (false, 0) (true, 5),
    .multiply (false, 2) (true, 6), .multiply (false, 2) (true, 7),
    .multiply (false, 9) (true, 13), .multiply (false, 3) (true, 8),
    .multiply (false, 3) (true, 5), .multiply (false, 1) (true, 6),
    .multiply (false, 1) (true, 7), .multiply (false, 10) (true, 12),
    .multiply (false, 12) (true, 9), .multiply (false, 4) (true, 0),
    .multiply (false, 4) (true, 3), .multiply (false, 6) (true, 2),
    .multiply (false, 6) (true, 1), .multiply (false, 11) (true, 11),
    .multiply (false, 5) (true, 0), .multiply (false, 5) (true, 3),
    .multiply (false, 7) (true, 2), .multiply (false, 7) (true, 1),
    .multiply (false, 8) (true, 10), .multiply (false, 13) (true, 4)]

/-- The defining operation of every node of the recombination: nodes
`0, …, 43` are `m1, …, m44`, nodes `44, …, 87` are `q1, …, q44`, and nodes
`88, …, 91` are the free sign changes `-m4, -m3, -m26, -m24`. -/
def octNodeOps : Fin 92 → InputOperation (Fin 92) (Fin 1) :=
  ![
    .copy 0, .copy 1, .copy 2, .copy 3,
    .copy 4, .copy 5, .copy 6, .copy 7,
    .copy 8, .copy 9, .copy 10, .copy 11,
    .copy 12, .copy 13, .copy 14, .copy 15,
    .copy 16, .copy 17, .copy 18, .copy 19,
    .copy 20, .copy 21, .copy 22, .copy 23,
    .copy 24, .copy 25, .copy 26, .copy 27,
    .copy 28, .copy 29, .copy 30, .copy 31,
    .copy 32, .copy 33, .copy 34, .copy 35,
    .copy 36, .copy 37, .copy 38, .copy 39,
    .copy 40, .copy 41, .copy 42, .copy 43,
    .add 31 42, .add 20 4, .subtract 9 15, .subtract 26 37,
    .add 44 32, .subtract 47 48, .subtract 10 21, .subtract 45 50,
    .add 44 47, .add 46 51, .subtract 45 46, .subtract 49 43,
    .subtract 88 5, .add 56 14, .add 57 16, .subtract 58 54,
    .subtract 8 0, .subtract 60 13, .add 61 17, .add 62 53,
    .subtract 1 7, .add 64 12, .add 65 18, .subtract 66 54,
    .subtract 89 6, .subtract 68 11, .add 69 19, .add 70 53,
    .subtract 28 24, .subtract 72 35, .add 73 39, .subtract 74 55,
    .subtract 90 27, .subtract 76 34, .subtract 77 40, .add 78 52,
    .subtract 30 22, .subtract 80 33, .subtract 81 41, .subtract 82 55,
    .subtract 91 29, .add 84 36, .subtract 85 38, .add 86 52,
    .scale 0 3, .scale 0 2, .scale 0 25, .scale 0 23]

/-- The stage at which each node is formed; the products are given. -/
def octNodeLevels : Fin 92 → ℕ :=
  ![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
    1, 1, 2, 3, 1, 2, 2, 3, 2, 4, 2, 3, 4, 5, 1, 2, 3, 4, 1, 2, 3, 4, 2,
    3, 4, 5, 1, 2, 3, 5, 2, 3, 4, 5, 1, 2, 3, 5, 2, 3, 4, 5, 1, 1, 1, 1]

/-- The nodes `q16, q20, q24, q28, q32, q36, q40, q44` of `z0, …, z7`. -/
def octOutputNodes : Fin 8 → Fin 92 :=
  ![
    59, 63, 67, 71, 75, 79, 83, 87]

variable {R : Type u} [CommRing R]

/-- The first two stages: the `u` and `v` sums. -/
noncomputable def octPrepProgram : Program R (Bool × (Fin 3 → Bool)) (Bool × Fin 14) :=
  composeProgram
    (tabulateProgram 0 Fin.elim0 (fun j => if j.1 then octPrepRightRows j.2 else octPrepLeftRows j.2))
    (tabulateProgram 0 Fin.elim0 (fun j => if j.1 then .copy j else octPrepTwoLeftRows j.2))

/-- The product stage. -/
noncomputable def octProductProgram : Program R (Bool × Fin 14) (Fin 44) :=
  tabulateProgram 0 Fin.elim0 octProductRows

/-- Load the products into the node array; the other nodes are filled by
copies and overwritten later. -/
noncomputable def octLoadProgram : Program R (Fin 44) (Fin 92) :=
  tabulateProgram 0 Fin.elim0 (fun o => if h : o.val < 44 then .copy ⟨o.val, h⟩ else .copy 0)

/-- Recombination stage `k`: form the nodes of level `k`, copy the others.
The pool holds the sign `-1`. -/
noncomputable def octLevelProgram (k : ℕ) : Program R (Fin 92) (Fin 92) :=
  tabulateProgram 1 (fun _ => -1) (fun o => if octNodeLevels o = k then octNodeOps o else .copy o)

/-- Copy `z0, …, z7` into the standard basis. -/
noncomputable def octOutputProgram : Program R (Fin 92) (Fin 3 → Bool) :=
  tabulateProgram 0 Fin.elim0 (fun w => .copy (octOutputNodes (octIndex w)))

/-- The recombination of the products into the eight outputs. -/
noncomputable def octRecombineProgram : Program R (Fin 44) (Fin 3 → Bool) :=
  composeProgram octLoadProgram (composeProgram (octLevelProgram 1) (composeProgram (octLevelProgram 2)
    (composeProgram (octLevelProgram 3) (composeProgram (octLevelProgram 4)
      (composeProgram (octLevelProgram 5) octOutputProgram)))))

/-- The complete fastCD octonion product schedule. -/
noncomputable def octonionScheduleProgram : Program R (Bool × (Fin 3 → Bool)) (Fin 3 → Bool) :=
  composeProgram octPrepProgram (composeProgram octProductProgram octRecombineProgram)

namespace Statements

/-- Executing a composite runs the second program on the first one's output. -/
abbrev ComposeRun : Prop := ∀ {ι α ο : Type} [Fintype α] [Fintype ο] [DecidableEq ι]
  [DecidableEq α] [DecidableEq ο] (p : Program R ι α) (q : Program R α ο) (input : ι → R),
  (composeProgram p q).run input = q.run (p.run input)

/-- Executing an array program evaluates each row on the input. -/
abbrev TabulateRun : Prop := ∀ {ι ο : Type} [DecidableEq ι] [DecidableEq ο] [Fintype ο]
  (count : ℕ) (constants : Fin count → R) (rows : ο → InputOperation ι (Fin count)) (input : ι → R),
  (tabulateProgram count constants rows).run input = fun o => (rows o).eval constants input

/-- The schedule computes the standard octonion product over every
commutative ring. -/
abbrev OctonionScheduleCorrect : Prop :=
  (octonionScheduleProgram (R := R)).Computes (fun input =>
    multiply (fun _ => (-1 : R)) 3 (fun i => input (false, i)) (fun i => input (true, i)))

/-- The schedule's counts: 44 products and 60 additions or subtractions,
no charged constant multiplication, 104 operations in all. -/
abbrev OctonionScheduleCounts : Prop :=
  (octonionScheduleProgram (R := R)).variableProducts = 44 ∧
  (octonionScheduleProgram (R := R)).additions = 60 ∧
  (octonionScheduleProgram (R := R)).fineFixedScalarProducts = 0 ∧
  (octonionScheduleProgram (R := R)).fineCost = 104

/-- Every product multiplies a linear form in `x` by a linear form in `y`. -/
abbrev OctonionScheduleSeparated : Prop := (octonionScheduleProgram (R := R)).SeparatedProducts

/-- Octonion multiplication takes at most 104 operations over every
commutative ring. -/
abbrev OctonionScheduleOperations : Prop :=
  OperationsAtMost (R := R) (fun input =>
    multiply (fun _ => (-1 : R)) 3 (fun i => input (false, i)) (fun i => input (true, i))) 104

/-- The schedule is a bilinear algorithm of length 44, so the tensor rank
of octonion multiplication is at most 44 over every commutative ring. -/
abbrev OctonionScheduleRank : Prop :=
  HasBilinearRankAtMost (R := R) (multiply (fun _ => (-1 : R)) 3) 44 ∧
  bilinearTensorRank (multiplicationTensor (fun _ => (-1 : R)) 3) ≤ 44

end Statements
end MachineProofs.CayleyDicksonOperations
