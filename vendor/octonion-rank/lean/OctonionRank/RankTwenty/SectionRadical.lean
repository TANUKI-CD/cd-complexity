module

public import OctonionRank.RankTwenty.SectionIdeal

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace System
variable {P Q R : System B E} {T : System B V}

variable {J K : System B F} {S : Set X}
open MvPolynomial

def Reduced (J : System B F) := ∀ g f, f ∈ B.forms g →
  ((∀ x, f ∈ J x g) ↔ ∀ y ∈ J.locus, f y = 0)

def HomPrime (J : System B F) :=
  ∀ g h f k, f ∈ B.forms g → k ∈ B.forms h → J.vanishes (g+h) (f*k) →
    J.vanishes g f ∨ J.vanishes h k

omit [DecidableEq ι] in
theorem HomPrime.radical (hj : J.HomPrime) (hf : f ∈ B.forms g) (n : ℕ)
    (he : J.vanishes (n • g) (f^n)) : J.vanishes g f := by
  induction n with
  | zero =>
    rw [zero_smul,pow_zero] at he
    intro y
    simpa [smul_eq_mul] using J.scale (reg_form hf) (he y)
  | succ n ih =>
    rw [succ_nsmul,pow_succ] at he
    exact (hj _ _ _ _ (Cone.pow hf _) hf he).elim ih id

omit [DecidableEq ι] in
theorem form_power {p : MvPolynomial σ F} (hp : B.Presents g f p) (n : ℕ) :
    B.Presents (n • g) (f^n) (p^n) := by
  induction n with
  | zero => simpa using Cone.one_presents B
  | succ n ih =>
    rw [succ_nsmul,pow_succ,pow_succ]
    exact ih.prod hp

theorem HomPrime.reduced [Finite ι] [Finite σ] [IsAlgClosed F]
    (hj : J.HomPrime) (hb : B.Complete) : J.Reduced := by
  classical
  let _ := Fintype.ofFinite ι
  intro g f hf
  refine ⟨fun h y hy => hy g f hf h,fun hv x => ?_⟩
  obtain ⟨k,b,p,hb',hx,hp,hk⟩ := block_form B x Finset.univ (hb.visible x)
  obtain ⟨q,hq⟩ := Cone.represents hf
  have hr : p*q ∈ J.equations.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := F)]
    apply mem_vanishingIdeal_iff.mpr
    intro a ha
    rw [mem_zeroLocus_iff] at ha
    rw [map_mul]
    by_cases hvis : ∀ i, ∃ j, B.deg j = axis i ∧ a j ≠ 0
    · obtain ⟨y,rfl⟩ := hb.closed a hvis fun r h => ha r (by intro s; simp [h])
      have hy : y ∈ J.locus := by
        intro d t ht he
        obtain ⟨s,hs⟩ := Cone.represents ht
        rw [← hs.2,ha s ((presents_equation hs ht).mpr he)]
      rw [hq.2,hv y hy,mul_zero]
    push Not at hvis
    obtain ⟨i,hi⟩ := hvis
    rw [Cone.invisible (i := i) (B := B) (fun ⟨j,hj,hn⟩ => hn (hi j hj)) p
      ((Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))) hk),zero_mul]
  obtain ⟨n,hn⟩ := hr
  have he := (presents_equation (form_power (hp.prod hq) n) (Cone.pow (Cone.mul hb' hf) _)).mp hn
  apply J.unscale (reg_form hb') hx
  rw [add_comm,smul_eq_mul]
  exact hj.radical (Cone.mul hb' hf) n he x

end System

end
end OctonionRank.RankTwenty.Hilbert
