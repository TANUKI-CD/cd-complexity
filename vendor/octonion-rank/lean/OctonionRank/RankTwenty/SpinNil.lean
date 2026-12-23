module

public import OctonionRank.RankTwenty.SpinDivisor

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable [Algebra ℚ R] {X Z U V W A : R}

variable {D : R}

def MainPower (I J : Ideal R) (D : R) (n : ℕ) (a : R) :=
  a-D^(n+1) ∈ I*J^n

section
omit [Algebra ℚ R]
namespace MainPower

theorem root (ha : a ∈ I) (J : Ideal R) (D : R) :
    MainPower I J D 0 (D+a) := by simpa [MainPower]

theorem mem (ha : MainPower I J D n a) (hi : I ≤ J) (hd : D ∈ J) :
    a ∈ J^(n+1) := by
  have h : I * J^n ≤ J^(n+1) := by rw [pow_succ']; exact mul_le_mul_left hi _
  simpa using (J^(n+1)).add_mem (h ha) (mono_pow hd _)

theorem mul (hi : I ≤ J) (hd : D ∈ J) (ha : MainPower I J D m a)
    (hb : MainPower I J D n b) : MainPower I J D (m+n+1) (a*b) := by
  have hx := Ideal.mul_mem_mul (show a-D^(m+1) ∈ I*J^m from ha) (hb.mem hi hd)
  have hy := Ideal.mul_mem_mul (show b-D^(n+1) ∈ I*J^n from hb) (mono_pow hd (m+1))
  rw [mul_assoc,← pow_add,← add_assoc] at hx
  rw [mul_assoc,← pow_add,← add_assoc,add_comm n m] at hy
  unfold MainPower
  rw [show m+n+1+1=m+1+(n+1) by omega,pow_add D]
  convert (I*J^(m+n+1)).add_mem hx hy using 1
  ring

theorem cube (hi : I ≤ J) (hd : D ∈ J) (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) :
    MainPower I J D 2 ((D+a)*(D+b)*(D+c)) :=
  mul (m := 1) (n := 0) hi hd (mul (m := 0) (n := 0) hi hd (root ha J D) (root hb J D)) (root hc J D)

end MainPower
end

def totalI (X Z U V D : R) := Ideal.span {D} ⊔ baseI X Z U V

section
theorem Roots.monic (p : Roots X Z A U V W) (D : R) :
    MainPower (baseI X Z U V) (totalI X Z U V D) D 32 (divisor X Z (U*V*W) D) := by
  let I := baseI X Z U V
  let J := totalI X Z U V D
  obtain ⟨hx,hz,hu,hv⟩ := base_imem X Z U V
  have hw := p.members.1
  have hi : I ≤ J := le_sup_right
  have hd : D ∈ J := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have a := MainPower.cube hi hd (I.sub_mem hu hx) (I.sub_mem hv hx) (I.sub_mem hw hx)
  have b := MainPower.cube hi hd (I.sub_mem (I.mul_mem_left 2 hu) hz)
    (I.sub_mem (I.mul_mem_left 2 hv) hz) (I.sub_mem (I.mul_mem_left 2 hw) hz)
  have c := MainPower.cube hi hd (I.sub_mem hx hu) (I.sub_mem hx hv) (I.sub_mem hx hw)
  have hp := I.add_mem hx hz
  have d := MainPower.cube hi hd (I.sub_mem hp hu) (I.sub_mem hp hv) (I.sub_mem hp hw)
  rw [p.divA] at a
  rw [p.divB] at b
  rw [p.divC] at c
  rw [p.divD] at d
  have d2 := MainPower.mul hi hd d d
  have d4 := MainPower.mul hi hd d2 d2
  have d8 := MainPower.mul hi hd d4 d4
  rw [← pow_two,← pow_two,← pow_two,← pow_mul,← pow_mul] at d8
  have b' := MainPower.mul hi hd a b
  have c' := MainPower.mul hi hd b' c
  exact MainPower.mul (m := 8) (n := 23) hi hd c' d8

theorem Roots.total_nil (p : Roots X Z A U V W) (hd : divisor X Z (U*V*W) D = 0) :
    (totalI X Z U V D)^45 = ⊥ := by
  have he := p.monic D
  unfold MainPower at he
  rw [hd,zero_sub,neg_mem_iff] at he
  exact monic_nil (m := 32) (a := D) le_rfl (Ideal.mem_sup_left
    (Ideal.subset_span (Set.mem_singleton _))) he p.nil

end

end
end OctonionRank.RankTwenty.Initial
