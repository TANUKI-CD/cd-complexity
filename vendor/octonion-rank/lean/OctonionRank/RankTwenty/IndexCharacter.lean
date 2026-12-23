module

public import OctonionRank.RankTwenty.IndexQuartic

@[expose] public section


namespace OctonionRank.RankTwenty.Numerical
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {I J : Ideal R} {T : R →ₗ[ℚ] ℚ} {n k l : ℕ} {X Z D x z d : R}


/- The variable h stands for the class of the rank-four A kernel at z.
For a scalar index T, H is the index with this extra bundle factor. -/

def denom (X Z D : R) := (1-X)*(1-D)^3*((1-D)+(1-Z))
def numer (X Z D : R) := 8*(1-Z)*(1-X)*(1-D)^3 + (1-Z)*((1-D)^4-1)
def dualDenom (Z D : R) := (1-Z)*(1+(1-D)*(1-Z))
def dualNumer (X Z D : R) := 8*(1-Z)-(1-X) -
  (1-D)*(8*(1-Z)-8*(1-Z)^2-(1-X)*(1-D)^3)
def projective (X Z : R) := (1-X)^4-8*(1-Z)*(1-X)^3+
  (8*(1-Z)-1-(1-Z)^2)*(1-X)^2+(1-Z)^2
def projPart (X Z : R) := (1-Z)*((1-X)^3-(1-X))

def polynomialTwo (X Z D : R) :=
  denom X Z D * dualNumer X Z D - dualDenom Z D * numer X Z D
def polynomialFour (X Z D : R) :=
  2*(denom X Z D * projective X Z + projPart X Z * numer X Z D) -
    X * polynomialTwo X Z D

structure Characters (X Z D : R) (T H : R →ₗ[ℚ] ℚ) : Prop where
  match_eq : ∀ r, H (denom X Z D * r) = T (numer X Z D * r)
  dual_eq : ∀ r, H (dualDenom Z D * r) = T (dualNumer X Z D * r)
  bundle_eq : ∀ r, H (projPart X Z * r) + T (projective X Z * r) = 0

namespace Characters
variable {H : R →ₗ[ℚ] ℚ} (g : Characters X Z D T H)
include g

theorem two (I : Ideal R) : polynomialTwo X Z D ∈ annih I T 0 := by
  apply mem_annih.mpr
  intro r _
  rw [polynomialTwo,sub_mul,map_sub,mul_comm (denom _ _ _),mul_assoc,
    mul_comm (dualDenom _ _),mul_assoc,← g.dual_eq,← g.match_eq,mul_left_comm,sub_self]

theorem four (I : Ideal R) : polynomialFour X Z D ∈ annih I T 0 := by
  have e : denom X Z D * projective X Z + projPart X Z * numer X Z D ∈ annih I T 0 := by
    apply mem_annih.mpr
    intro r _
    rw [add_mul,map_add,mul_comm (denom _ _ _),mul_assoc,
      mul_comm (projPart _ _),mul_assoc,← g.match_eq,mul_left_comm (denom _ _ _) (projPart _ _),add_comm]
    exact g.bundle_eq _
  exact Submodule.sub_mem _ (Ideal.mul_mem_left _ 2 e) (Ideal.mul_mem_left _ _ (g.two I))

end Characters

omit [Algebra ℚ R] in
theorem orderZero (I : Ideal R) (a : R) : a ∈ I^0 := by simp

omit [Algebra ℚ R] in
theorem orderStep {a b : R} (ha : a ∈ I) (hb : b ∈ I^n) : a*b ∈ I^(n+1) := by
  rw [pow_succ']
  exact Ideal.mul_mem_mul ha hb

end
end OctonionRank.RankTwenty.Numerical
