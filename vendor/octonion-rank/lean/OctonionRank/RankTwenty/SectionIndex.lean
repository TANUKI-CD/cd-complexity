module

public import OctonionRank.RankTwenty.SectionKernel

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

open Filter Numerical

/-- The polynomial index of a system of sections, with an arbitrary default
in the absence of a finite model. -/
def chi (P : System B E) : Index (Degrees ι) := by
  classical
  exact if h : P.Coherent then euler (Classical.choose h) else 0

variable [Finite ι] [Finite σ] [IsAlgClosed F]

theorem models.chi_eq (hp : P.models M) (hb : B.Complete) (hm : FinGen (B.action E) M) :
    P.chi = euler M := by
  have h : P.Coherent := ⟨_,hm,hp⟩
  rw [chi,dite_eq_left h]
  obtain ⟨hn,hq⟩ := Classical.choose_spec h
  exact LocallyLe.equal_index
    (fun x g u hu => (hp x g u).mp (hq.mem hu x))
    (fun x g u hu => (hq x g u).mp (hp.mem hu x)) hb hn hm

theorem models.extension (hp : P.models M) (hb : B.Complete) (hm : FinGen (B.action E) M) :
    Extension (series (size M)) P.chi := by
  rw [hp.chi_eq hb hm]
  exact hm.euler hb

theorem Coherent.poly (hp : P.Coherent) (hb : B.Complete) : Poly P.chi := by
  obtain ⟨M,hm,he⟩ := hp
  exact (he.extension hb hm).poly

theorem Coherent.integral (hp : P.Coherent) (hb : B.Complete) (g : Degrees ι) :
    IntegralValue (value P.chi g) := by
  obtain ⟨M,hm,he⟩ := hp
  exact (he.extension hb hm).integral g

theorem Coherent.rank (hp : P.Coherent) (hb : B.Complete) (φ : X → E →ₗ[F] V) :
    (P.range φ).chi + (P.kernel φ).chi = P.chi := by
  obtain ⟨M,hm,he⟩ := hp
  have hi := (he.range hm.stable φ).extension hb (hm.push (intertwine B φ))
  have hk := (he.kernel hm.stable φ).extension hb (hm.null (intertwine B φ))
  have hd := he.extension hb hm
  apply (hi.poly.add hk.poly).unique hd.poly
  unfold TailZero
  filter_upwards [hi.agree,hk.agree,hd.agree] with a ha hb' hc
  change value (P.range φ).chi a + value (P.kernel φ).chi a - value P.chi a = 0
  rw [ha,hb',hc,series_value,series_value,series_value,← Int.cast_add,
    hm.rank (Standard.positive hb.standard) (act φ) a,sub_self]

theorem Coherent.lattice (hp : P.Coherent) (hq : Q.Coherent) (hb : B.Complete) :
    (P ⊔ Q).chi + (P ⊓ Q).chi = P.chi + Q.chi := by
  obtain ⟨M,hm,he⟩ := hp
  obtain ⟨N,hn,hf⟩ := hq
  have hi := (he.sup hf hm.stable hn.stable).extension hb (hm.sup hn)
  have hk := (he.inf hf hm.stable hn.stable).extension hb (hm.inf hn.stable)
  have hd := he.extension hb hm
  have hh := hf.extension hb hn
  apply (hi.poly.add hk.poly).unique (hd.poly.add hh.poly)
  unfold TailZero
  filter_upwards [hi.agree,hk.agree,hd.agree,hh.agree] with a ha hb' hc hd'
  change value (P ⊔ Q).chi a + value (P ⊓ Q).chi a - (value P.chi a + value Q.chi a) = 0
  rw [ha,hb',hc,hd',series_value,series_value,series_value,series_value]
  let _ := hm.dim (Standard.positive hb.standard) a
  let _ := hn.dim (Standard.positive hb.standard) a
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (M a) (N a)
  simp only [size,Pi.sup_apply,Pi.inf_apply,← Int.cast_add,← Nat.cast_add,hh,sub_self]

theorem chi_zero (hb : B.Complete) : (zero B E).chi = 0 := by
  have h := (bottom_fg (B.action E)).euler hb
  have hm : (zero B E).models ⊥ := by
    intro x g u
    constructor
    · intro hu
      exact LocalAt.congr (local_of_mem (Submodule.zero_mem _)) (bottom_fg _).stable
        (EventuallyEq.symm (show u =ᶠ[B.near x] 0 from hu))
    rintro ⟨k,p,hp,hx,hu⟩
    apply (zero B E).unscale (reg_form hp) hx
    simp at hu
    simp [hu]
  rw [hm.chi_eq hb (bottom_fg _)]
  apply h.poly.unique (show Poly (0 : Index (Degrees ι)) from ⟨0,fun _ _ => rfl⟩)
  unfold TailZero
  filter_upwards [h.agree] with a ha
  rw [sub_zero,ha]
  simp [size]

end System

end
end OctonionRank.RankTwenty.Hilbert
