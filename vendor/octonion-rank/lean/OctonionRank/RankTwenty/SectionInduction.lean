module

public import OctonionRank.RankTwenty.SectionGenerator

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


structure AdditiveTest (D : Index Γ → Prop) : Prop where
  zero : D 0
  add : ∀ {T S}, D T → D S → D (T+S)
  shift : ∀ {T}, D T → ∀ g : Γ, D (twist (t g) T)
variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace System
variable {P Q R : System B E} {T : System B V}

variable {J K : System B F} {S : Set X}
open MvPolynomial

variable [Finite ι] [Finite σ] [IsAlgClosed F]
    {D : Index (Degrees ι) → Prop}

theorem delta_enlarge (hb : B.Complete) (hq : Q.Coherent) (P : System B E)
    (g : Degrees ι) (u : X → E) :
    P.delta Q = P.delta (Q.enlarge g u) +
      twist (t g) ((regular B).delta (Q.colon g u)) := by
  rw [← delta_shift (regular_coherent B) (hq.colon g u) hb,colon_shift,
    ← delta_image ((regular_coherent B).shift _) hq hb]
  rw [enlarge,delta,delta,delta,sub_add_sub_cancel]

/-- Reduction of quotients of the homogeneous coordinate system to
reduced closed subsets. The induction parameter is an ideal in the
finite polynomial ring. -/
theorem scalar_induction (hb : B.Complete) (hd : AdditiveTest D)
    (hs : ∀ A : Set X, A ⊆ S → B.Closed A → D (B.sectionAtSet A).polyIndex)
    (hj : J.Coherent) (hl : J ≤ regular B) (ht : (regular B).Supported J S) :
    D ((regular B).delta J) := by
  classical
  have wf : WellFounded (· > · : Ideal (MvPolynomial σ F) → Ideal (MvPolynomial σ F) → Prop) :=
    IsNoetherian.wf inferInstance
  induction J using (InvImage.wf equations wf).induction with
  | h J ih =>
    by_cases hp : J.HomPrime
    · rw [Cone.quotient_index hb hj hl J.locus_closed (hp.reduced hb)]
      exact hs _ (locus_subset hj ht) J.locus_closed
    unfold HomPrime at hp
    push Not at hp
    obtain ⟨g,h,f,k,hf,hk,hv,hn,hn'⟩ := hp
    have ha : ∀ x, f ∈ regular B x g := fun x => reg_form hf
    have hz : J.equations < (J.enlarge g f).equations :=
      equations_lt (le_enlarge J g f) hf (in_enlarge J g f) hn
    have he : (J.colon g f).vanishes h k := by
      intro x
      rw [mem_colon,smul_eq_mul,mul_comm,add_comm]
      exact ⟨reg_form hk,hv x⟩
    have hz' := equations_lt (le_colon hl hf) hk he hn'
    rw [delta_enlarge hb hj _ g f]
    exact hd.add (ih _ hz (hj.enlarge g f) (enlarge_le hl ha) (ht.enlarge hl ha))
      (hd.shift (ih _ hz' (hj.colon g f) (colon_le _ _ _) (ht.colon ha)) _)

end System

end
end OctonionRank.RankTwenty.Hilbert
