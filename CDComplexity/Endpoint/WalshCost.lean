import CDComplexity.Endpoint.Restriction

/-!
# Comparing the costs at the same level

The restriction with one fixed multiplier recovers a transform two
levels down. Two stages of butterflies restore the original size.
The transform uses coefficients in the given ring throughout.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Set MvPolynomial MachineProofs.CayleyDickson MachineProofs.LoopAlgebras

universe u

/-- The minimum cost of the Walsh transform on formal inputs over R. -/
def walshArith (R : Type u) [CommRing R] (n : ℕ) : ℕ :=
  sInf {c | let x : Coordinates (MvPolynomial (Index n) R) n := X
            Steps R (range x) c (range (hadamard n x))}

theorem walshArith_halves (n : ℕ) : walshArith Halves n = walshCost n := rfl

namespace Endpoint
variable {R : Type u} [CommRing R] {n c : ℕ}

theorem walshArith_le_iff : walshArith R n ≤ c ↔ WalshAt R n c := by
  let x : Coordinates (MvPolynomial (Index n) R) n := X
  constructor
  · intro hc A _ _ y
    have h : Steps R (range x) (walshArith R n) (range (hadamard n x)) :=
      Nat.sInf_mem (s := {c | Steps R (range x) c (range (hadamard n x))}) ⟨_,butterflies _⟩
    let f := eval₂Hom (algebraMap R A) y
    have ht := (h.mono hc).changeRing (R' := R) f (fun a => ⟨a,by simp [f]⟩)
    have he : f ∘ x = y := by funext i; simp [f,x]
    rw [← range_comp,← range_comp,map_hadamard,he] at ht
    exact ht
  · intro h
    exact Nat.sInf_le (s := {c | Steps R (range x) c (range (hadamard n x))}) (h _ x)

open OpenTanuki.StraightLine MachineProofs.LoopAlgebras.Proofs in
/-- One program and one output selector work in every commutative
R-algebra. The input order agrees with that of the multiplication. -/
theorem walshArith_iff_program :
    walshArith R n ≤ c ↔
      ∃ m, ∃ P : Program R (2^n) m, P.cost Costs.total ≤ c ∧
        ∃ out : Index n → Fin m, ∀ (A : Type u) [CommRing A] [Algebra R A]
          (x : Coordinates A n) i, P.run (x ∘ (enumWord n).symm) (out i) = hadamard n x i := by
  rw [walshArith_le_iff]
  constructor
  · intro h
    let v : Coordinates (MvPolynomial (Fin (2^n)) R) n := X ∘ enumWord n
    let f := hadamard n v ∘ (enumWord n).symm
    have hf : ComputableWithin Costs.total f c := by
      apply Steps.computable
      exact ((h _ v).weaken (range_comp_subset_range _ _)).outputs (range_comp_subset_range _ _)
    obtain ⟨m,P,o,ho,hc⟩ := hf
    refine ⟨m,P,hc,o ∘ enumWord n,fun A _ _ x i => ?_⟩
    rw [Function.comp_apply,ho.run_eq]
    simp [f,v,hadamard_matrix_entries,hadamardEntry,apply_ite (aeval _)]
  · rintro ⟨m,P,hc,o,ho⟩ A _ _ x
    refine (((Steps.run (x ∘ (enumWord n).symm) P).mono hc).weaken
      (range_comp_subset_range _ _)).outputs ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨o i,ho A x i⟩

private theorem extend (h : WalshAt R n c) :
    WalshAt R (n+1) (2*c+2^(n+1)) := by
  intro A _ _ x
  have ha : Steps R (range x) (2^n*1) (range (left x + right x)) :=
    .onWords _ (fun i => .add (mem_range_self _) (mem_range_self _))
  have hb : Steps R (range x) (2^n*1) (range (left x - right x)) :=
    .onWords _ (fun i => .sub (mem_range_self _) (mem_range_self _))
  rw [hadamard]
  refine (((ha.thenDo (h _ _)).join (hb.thenDo (h _ _))).mono
    (by rw [pow_succ]; omega)).outputs ?_
  rintro _ ⟨i,rfl⟩
  cases i using Fin.consCases with
  | cons b i =>
    cases b
    · exact Or.inl ⟨i,by simp [pair]⟩
    · exact Or.inr ⟨i,by simp [pair]⟩

private theorem four (hn : 2 ≤ n)
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A] (x : Coordinates A n),
      Steps R (range x) c (range (product n x 1))) :
    walshArith R n ≤ 4*c + 7*2^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine (walshArith_le_iff.mpr (extend (extend (restrict h)))).trans ?_
  rw [pow_add,pow_succ]
  norm_num
  omega

theorem two_stages (h2 : IsUnit (2:R)) (hn : 2 ≤ n) :
    walshArith R n ≤ 4*cdArith R n + 7*2^n ∧
    walshArith R n ≤ 4*loopArith R n + 7*2^n :=
  ⟨four hn (fun _ _ _ => cd_fixed R),four hn (fun _ _ _ => loop_fixed h2)⟩

end Endpoint
end CDComplexity
