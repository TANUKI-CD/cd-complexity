module

public import OctonionRank.RankTwenty.ActiveIndex

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Numerical Filter
variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {x : X} {g h : Degrees ι} {n : ℤ}
  {M : Pieces F (Degrees (More ι)) (X × E → V)}
  {P Q : System (B.wide a) V}
  {u v : X → E → V}

open Cone

def keep (y : X × Punctured E) : X × E := (y.1,y.2)

theorem wide_near (B : Cone F (Degrees ι) X σ) (a : Basis α F E)
    (y : X × E) (hy : y.2 ≠ 0) : ∀ᶠ p in (B.wide a).near y, p.2 ≠ 0 := by
  obtain ⟨i,hi⟩ := coord_ne a hy
  filter_upwards [near_nonzero ((B.wide a).variable_mem (.inr i)) hi] with p hp
  intro he
  exact hp (show a.coord i p.2 = 0 by rw [he,map_zero])

theorem affine_part (B : Cone F (Degrees ι) X σ) (a : Basis α F E) :
    OpenPart (B.wide a) (B.entire a) keep := by
  refine ⟨?_,?_,?_⟩
  · unfold entire wide extend along
    congr 1
    funext i
    cases i <;> rfl
  · intro y z he
    exact Prod.ext (congrArg (Prod.fst (β := E)) he) (Subtype.ext (congrArg Prod.snd he))
  intro y
  exact (wide_near B a (keep y) y.2.2).mono fun p hp => ⟨(p.1,⟨p.2,hp⟩),rfl⟩

def System.live (P : System (B.wide a) V) := P.active (affine_part B a)

theorem System.Coherent.live (hp : P.Coherent) : P.live.Coherent :=
  hp.active _

variable [DecidableEq ι]

theorem wide_visible {y : X × E} (hy : (B.wide a).Shows y) : y.2 ≠ 0 ∧ B.Shows y.1 := by
  constructor
  · obtain ⟨j,hj,hn⟩ := hy (.inr ())
    rw [← fiber_axis] at hj
    cases j with
    | inl j => exact (old_ne_new _ hj).elim
    | inr j =>
      intro h
      exact hn (show a.coord j y.2 = 0 by rw [h,map_zero])
  intro i
  obtain ⟨j,hj,hn⟩ := hy (.inl i)
  rw [← base_axis] at hj
  cases j with
  | inl j => exact ⟨j,old_injective ι hj,hn⟩
  | inr j => exact (old_ne_new _ hj.symm).elim

theorem affine_covers (B : Cone F (Degrees ι) X σ) (a : Basis α F E) :
    OpenPart.Covers (B.wide a) keep :=
  fun p hp => ⟨(p.1,⟨p.2,(wide_visible hp).1⟩),rfl⟩

variable [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

theorem System.models.live_extension (hp : P.models M) (hm : FinGen ((B.wide a).action V) M)
    (hb : B.Complete) : Extension (series (size M)) P.live.chi :=
  (affine_part B a).extension hp hm (Cone.entire_complete hb a) (affine_covers B a)

omit [AddCommGroup E] [Module F E] [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F] in
theorem Extension.vertical {T : Index (Degrees (More ι))}
    (he : Extension (series (size M)) T) :
    ∀ᶠ n in atTop, Extension (series (size (pieceAt M n)))
      (subst (baseDeg ι) (twist (t (enlarge ι (0,-n))) T)) := by
  obtain ⟨d,hd⟩ := eventually_atTop.mp he.agree
  filter_upwards [eventually_ge_atTop (d (.inr ()))] with n hn
  refine ⟨tail_iff.mpr ⟨fun i => d (.inl i),fun g hg => ?_⟩,(he.poly.twist _).subst _⟩
  rw [value_sub,value_subst,value_shift,show baseDeg ι g = enlarge ι (g,0) from rfl,
    ← map_sub,Prod.mk_sub_mk,sub_zero,zero_sub,neg_neg]
  rw [hd _ (by rintro (i|i); exact hg i; exact hn),series_value,series_value,
    size_pieceAt,sub_self]

theorem System.Coherent.live_agree (hp : P.Coherent) (hb : B.Complete) :
    ∀ᶠ n in atTop, ∀ g, value P.live.chi (Hilbert.enlarge ι (g,n)) = value (P.fixed n).chi g := by
  obtain ⟨M,hm,he⟩ := hp
  filter_upwards [(he.live_extension hm hb).vertical] with n hn g
  rw [← hn.unique ((he.fixed n).extension hb (hm.pieceAt n)),value_subst,value_shift,
    show baseDeg ι g = Hilbert.enlarge ι (g,0) from rfl,← map_sub,Prod.mk_sub_mk,sub_zero,
    zero_sub,neg_neg]

end
end OctonionRank.RankTwenty.Hilbert
