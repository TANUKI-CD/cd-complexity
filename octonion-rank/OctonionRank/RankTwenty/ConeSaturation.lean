module

public import OctonionRank.RankTwenty.ConePolynomial

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace Cone
open MvPolynomial

structure Complete (B : Cone F (Degrees ι) X σ) : Prop where
  standard : ∀ j, ∃ i, B.deg j = axis i
  visible : ∀ x i, ∃ j, B.deg j = axis i ∧ B.point x j ≠ 0
  closed : ∀ a : σ → F, (∀ i, ∃ j, B.deg j = axis i ∧ a j ≠ 0) →
    (∀ p, B.evalGraded p = 0 → aeval a p = 0) → ∃ x, B.point x = a

def block (B : Cone F (Degrees ι) X σ) (i : ι) : Ideal (MvPolynomial σ F) :=
  Ideal.span {p | ∃ j, B.deg j = axis i ∧ p = MvPolynomial.X j}

theorem invisible {a : σ → F} {i : ι} (hi : ¬∃ j, B.deg j = axis i ∧ a j ≠ 0)
    (p : MvPolynomial σ F) (hp : p ∈ B.block i) : aeval a p = 0 := by
  have hl : B.block i ≤ RingHom.ker (aeval a : MvPolynomial σ F →ₐ[F] F) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,aeval_X]
    exact by_contra fun h => hi ⟨j,hj,h⟩
  exact hl hp

omit [DecidableEq ι] in
theorem Presents.mem_local {p : MvPolynomial σ F} (hp : B.Presents h f p)
    (hm : Stable (B.action E) M) (hf : f • u ∈ M (g+h)) :
    p ∈ localIdeal hm g u := by
  classical
  intro a
  rw [hp.1,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split
  · next e => rwa [← e]
  simp

omit [DecidableEq ι] in
theorem Presents.of_local {p : MvPolynomial σ F} (hp : B.Presents h f p)
    (hm : Stable (B.action E) M) (ht : p ∈ localIdeal hm g u) :
    f • u ∈ M (g+h) := by
  have he : (B.evalGraded p).coeff h • u ∈ M (g+h) := ht h
  rwa [hp.1,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same] at he

theorem Complete.saturate [Fintype ι] [Finite σ] [IsAlgClosed F] (hc : Complete B)
    (hm : Stable (B.action E) M) (hl : ∀ x, LocalAt B M x g u) :
    ∃ n : ℕ, (∏ i, B.block i)^n ≤ localIdeal hm g u := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Ideal.fg_of_isNoetherianRing _)
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := F)]
  intro p hp
  apply mem_vanishingIdeal_iff.mpr
  intro a ha
  rw [mem_zeroLocus_iff] at ha
  by_cases hvis : ∀ i, ∃ j, B.deg j = axis i ∧ a j ≠ 0
  · obtain ⟨x,rfl⟩ := hc.closed a hvis fun q hq => ha q (by intro h; simp [hq])
    obtain ⟨h,f,hf,hz,he⟩ := hl x
    obtain ⟨q,hq⟩ := represents hf
    exact (hz ((hq.2 x).symm.trans (ha q (hq.mem_local hm he)))).elim
  push Not at hvis
  obtain ⟨i,hi⟩ := hvis
  exact invisible (i := i) (B := B) (fun ⟨j,hj,hn⟩ => hn (hi j hj)) p
    ((Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))) hp)

end Cone

end
end OctonionRank.RankTwenty.Hilbert
