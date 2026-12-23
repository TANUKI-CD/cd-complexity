module

public import OctonionRank.RankTwenty.EdgeRecords

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Numerical Filter Cone

namespace Board

variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {x : X} {g h : Degrees ι} {b c : ℤ}
  {M : Pieces F (Degrees (More (More ι))) ((X × E) × E → V)}
  {P Q : System ((B.wide a).wide a) V}

variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

theorem center_extension (hp : P.models M) (hm : FinGen (((B.wide a).wide a).action V) M)
    (hb : B.Complete) (b c : ℤ) :
    Extension (series (fun g => size M (place g b c))) (center P b c).chi := by
  have he := ((hp.fixed c).fixed b).extension hb ((hm.pieceAt c).pieceAt b)
  rwa [show (fun g => size M (place g b c)) = size (pieceAt (pieceAt M c) b) by
    funext g; rw [size_pieceAt,size_pieceAt]; rfl]

theorem center_symm (hp : P.Coherent) (hb : B.Complete) (b c : ℤ) :
    (center (mirror P) c b).chi = (center P b c).chi := by
  obtain ⟨M,hm,he⟩ := hp
  have h := center_extension (he.renamed (reflect_board B a))
    (hm.renameModel (reflect_board B a)) hb c b
  apply Extension.unique h
  simp_rw [size_renameModel,show (reflectDegree ι).symm = reflectDegree ι from rfl,reflect_place]
  exact center_extension he hm hb b c

theorem fixed_agree (hp : P.Coherent) (hb : B.Complete) :
    ∀ᶠ c in atTop, ∀ d, value (P.fixed c).live.chi d =
      value (full P).chi (enlarge _ (d,c)) := by
  obtain ⟨M,hm,he⟩ := hp
  filter_upwards [(full_extension he hm hb).vertical] with c hc d
  rw [← hc.unique ((he.fixed c).live_extension (hm.pieceAt c) hb),value_subst,value_shift,
    show baseDeg (More ι) d = enlarge _ (d,0) from rfl,← map_sub,Prod.mk_sub_mk,
    sub_zero,zero_sub,neg_neg]

theorem fixed_below (hp : P.Coherent) (hb : B.Complete) :
    ∃ m, ∀ c < m, (P.fixed c).live.chi = 0 := by
  obtain ⟨M,hm,he⟩ := hp
  have hs : Standard (((B.wide a).wide a).action V) := by
    have hh := full_complete hb a
    rw [(full_part B a).induced] at hh
    exact hh.standard
  obtain ⟨m,hm'⟩ := hm.below hs (.inr ())
  refine ⟨m,fun c hc => ?_⟩
  have hh := (he.fixed c).live_extension (hm.pieceAt c) hb
  apply hh.poly.unique (show Poly (0 : Index _) from ⟨0,fun _ _ => rfl⟩)
  unfold TailZero
  filter_upwards [hh.agree] with d hd
  rw [sub_zero,hd,series_value,size_pieceAt]
  unfold size
  rw [hm' _ hc]
  simp

end Board

end
end OctonionRank.RankTwenty.Hilbert
