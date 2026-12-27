import CDComplexity.LinearPart
import CDComplexity.Restriction

/-!
# A size-preserving reduction to a direct sum of Walsh matrices

The target of a program is a polynomial identity on independent inputs.
Left variables have distinct positions. A right coordinate may be a separate
variable or the constant one. Thus the same theorem handles a single fixed
multiplier, general multiplication, and simultaneous products.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity

open MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
open OpenTanuki.StraightLine TrivSqZeroExt MvPolynomial

universe u v
variable {R : Type u} [CommRing R] {F : Type v} [Field F]
variable {n J d m : ℕ}

/-- The rows of J disjoint copies of the Walsh matrix of order 2^n. -/
def walshRow (F : Type*) [Field F] (j : Fin J) (r : Index n) : Fin J × Index n → F :=
  fun p => if p.1 = j then hadamardEntry r p.2 else 0

def ComputesWalsh (F : Type*) [Field F] (n J s : ℕ) : Prop :=
  ∃ S, LinearCircuit F (Fin J × Index n) s S ∧ ∀ j r, walshRow F j r ∈ S

/-- The positions of the inputs. `none` in the second operand stands for
the constant 1. Sharing among right coordinates is allowed. -/
structure ProductInputs (n J d : ℕ) where
  first : Fin J × Index n → Fin d
  second : Fin J × Index n → Option (Fin d)
  inj : Function.Injective first
  separate : ∀ p q, second p ≠ some (first q)

/-- The formal computation condition with the output wires quantified
individually. An output may use any earlier wire, including an input. -/
def ComputesProducts (P : Program R d m) (I : ProductInputs n J d) : Prop :=
  ∀ (j : Fin J) (r : Index n), ∃ i : Fin m,
    P.run (X : Fin d → MvPolynomial (Fin d) R) i =
      product n (fun p => X (I.first (j,p)))
        (fun q => (I.second (j,q)).elim 1 X) r

/-- Evaluation of the product commutes with any coefficient homomorphism. -/
theorem map_product {A : Type*} [CommRing A] (φ : R →+* A) (x y : Coordinates R n) (r : Index n) :
    φ (product n x y r) = product n (φ ∘ x) (φ ∘ y) r := by
  have h := congrFun (MachineProofs.CayleyDickson.Proofs.map_multiply φ
    (fun _ => (-1 : R)) n x y) r
  simpa [mapCoefficients, product, Function.comp_def] using! h

theorem ComputesProducts.run {P : Program R d m} {I : ProductInputs n J d}
    (h : ComputesProducts P I) {A : Type*} [CommRing A] [Algebra R A] (v : Fin d → A)
    (j : Fin J) (r : Index n) :
    ∃ i, P.run v i = product n (fun p => v (I.first (j,p)))
        (fun q => (I.second (j,q)).elim 1 v) r := by
  obtain ⟨i,hi⟩ := h j r
  refine ⟨i, ?_⟩
  have e := congrArg (aeval v) hi
  rw [Program.run_algHom, show aeval v ∘ X = v by ext; simp] at e
  rw [e, ← AlgHom.coe_toRingHom, map_product]
  simp only [AlgHom.coe_toRingHom, Function.comp_def, aeval_X]
  congr 2
  funext q
  cases I.second (j,q) <;> simp

private abbrev Rows (J n : ℕ) := Fin J × Index n

private def firstJet (F : Type*) [Field F] (j : Fin J) (p : Index n) : Jet F (Rows J n) :=
  inr (Pi.single (j,p) 1)

private theorem sign_jet {ι : Type} (p q : Index n) :
    hadamardEntry (R := Jet F ι) p q = inl (hadamardEntry (R := F) p q) := by
  change _ = (inlHom F (ι → F)) _
  simp [hadamardEntry, apply_ite (inlHom F (ι → F))]

private theorem row_jet (j : Fin J) (r : Index n) :
    (hadamard n (firstJet F j) r).snd = walshRow F j r := by
  rw [MachineProofs.LoopAlgebras.Proofs.hadamard_matrix_entries, snd_sum]
  funext ⟨j',q⟩
  rw [Finset.sum_apply, Fintype.sum_eq_single q]
  · simp [sign_jet, firstJet, Pi.single_apply, walshRow, mul_ite]
  · intro p hp
    simp [sign_jet, firstJet, Ne.symm hp]

def ProductInputs.restrict (I : ProductInputs (n+2) J d) (F : Type*) [Field F] :
    Fin d → Jet F (Rows J n) :=
  Function.extend I.first (fun p => walshInput (firstJet F p.1) p.2) (fun _ => 1)

private theorem restrict_free (I : ProductInputs (n+2) J d) (i : Fin d) :
    (I.restrict F i).snd ∈ inputRows F (Rows J n) := by
  by_cases h : ∃ p, I.first p = i
  · obtain ⟨⟨j,p⟩, rfl⟩ := h
    rw [ProductInputs.restrict, I.inj.extend_apply]
    simp only [walshInput]
    split
    · exact Or.inr ⟨(j, ((tagEquiv n).symm p).1), paritySign F ((tagEquiv n).symm p).1,
        by simp [paritySign, sign_jet, firstJet]⟩
    · exact Or.inl rfl
  · rw [ProductInputs.restrict, Function.extend_apply' _ _ _ h]
    exact Or.inl rfl

private theorem restrict_value [Algebra R F] {P : Program R d m} {I : ProductInputs (n+2) J d}
    (h : ComputesProducts P I) (j : Fin J) (r : Index n) :
    ∃ i, (P.run (I.restrict F) i).snd = paritySign F r • walshRow F j r := by
  obtain ⟨i,hi⟩ := h.run (I.restrict F) j (tag r t3)
  have he (q : Index (n+2)) : (I.second (j,q)).elim 1 (I.restrict F) = 1 := by
    cases e : I.second (j,q) with
    | none => rfl
    | some k =>
      have hk : ¬∃ p, I.first p = k := by
        rintro ⟨p, rfl⟩
        exact I.separate _ p e
      change I.restrict F k = _
      rw [ProductInputs.restrict, Function.extend_apply' _ _ _ hk]
  refine ⟨i, ?_⟩
  rw [hi]
  simp only [he]
  simp only [ProductInputs.restrict, I.inj.extend_apply]
  rw [walsh_restriction]
  simp [paritySign, sign_jet, row_jet]

/-- The unconditional reduction of Section 3. In particular no factor is
lost in the size bound when the circuit has nonlinear intermediate wires.
The field can be a residue field of the original coefficient ring. -/
theorem walsh_circuit (F : Type v) [Field F] [Algebra R F]
    {P : Program R d m} {I : ProductInputs (n+2) J d} (h : ComputesProducts P I) :
    ∃ s ≤ P.cost Costs.total, ComputesWalsh F n J s := by
  obtain ⟨s,S,hs,C,hrows⟩ := linear_parts P (I.restrict F) (restrict_free I)
  refine ⟨s,hs,S,C,?_⟩
  intro j r
  obtain ⟨i,hi⟩ := restrict_value (F := F) h j r
  have he := C.scale (paritySign F r) (hrows i)
  rwa [hi, smul_smul, parity_sq, one_smul] at he

end CDComplexity
