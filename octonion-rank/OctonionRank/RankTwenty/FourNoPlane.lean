module

public import OctonionRank.RankTwenty.FourPlaneCenter

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}
namespace FourCut
variable (h : FourCut a b c x z I s W)
include h


variable (m : PlaneB a b W z δ y)
include m


theorem off_image (hs : 13 ≤ s.card) (g : SupportedB a b W z s i) (hi : a i y ≠ 0)
    (hu : u ∈ liftB a b W z s i) (hd : ε ∈ multiplierSpace a c W (nextKernel x) s)
    (hv : v ∈ fitImage a c W (nextKernel x) s ε) :
    partner u v ∈ omittedSpace a x (I \ s) := by
  obtain ⟨v',hv',hf'⟩ := fit_exists hd m.kill.1
  have hn := h.plane_kernel m hs g hi hd hv' hf'
  obtain ⟨hv,w,hw,hf⟩ := mem_fitImage.mp hv
  obtain ⟨t,ht⟩ := hyperplane_diff (show W ⊓ (a i).ker ≤ W from inf_le_left)
    (cut_dim W m.kill.1 hi) m.kill.1 (fun h => hi h.2) hw
  have h₁ := h.row_fit ht.1 (hf.sub (hf'.scale t)) (show a i (w - t • y) = 0 from ht.2)
  have h₂ := (nextKernel x).sub_mem hv ((nextKernel x).smul_mem t hv')
  have h₃ := h.product_off hu h₂ (h.four.C_supp h₂) h₁
  rwa [partner_diff_right,off_zero hu.1 (Submodule.smul_mem _ t hn),sub_zero] at h₃

theorem no_plane [IsAlgClosed F] (hs : s.card = 13) (g : SupportedB a b W z s i)
    (hi : a i y ≠ 0) : False := by
  obtain ⟨u,hu,hn⟩ := away_line g.pencil.dim.ge h.flag.first.1
  let Ω := omittedSpace a x (I \ s)
  let Z := (nextKernel x ⊓ prevKernel y) ⊓ Ω.comap (partnerL u)
  have ha : AllC a c W x s Z := by
    intro ε hd v hv
    exact ⟨⟨hv.1,h.plane_image m h.thirteen g hi hd hv⟩,h.off_image m h.thirteen g hi hu hd hv⟩
  have hh := h.C_span hs (show Z ≤ nextKernel x from inf_le_left.trans inf_le_left) ha
  have hd := small_image_kernel (P := Z) (partnerL u) (h.small_omitted h.thirteen)
    fun _ hv => hv.2
  obtain ⟨v,hv,hv'⟩ := away_line (P := Z ⊓ (partnerL u).ker) (by omega) h.flag.last.1
  apply hv'
  apply center_of_plane h.flag _ m.kill.1 hi (mem_next.mpr (mem_prev.mp hv.1.1.2))
  rw [← h.flag.B_supported_plane h.whole.law h.active g.active hu hn]
  exact h.flag.off_line hu.1 hn hv.1.1.1 hv.2

omit m in
theorem B_pair [IsAlgClosed F] (hs : s.card = 13) :
    ∃ i j, SupportedB a b W z s i ∧ SupportedB a b W z s j ∧ group a W i ≠ group a W j := by
  obtain ⟨i,g,hh⟩ := h.B_split hs
  rcases hh with ⟨j,hj,hn⟩|⟨δ,y,m,hi⟩
  · exact ⟨i,j,g,hj,hn⟩
  exact (h.no_plane m hs g hi).elim

end FourCut

end
end OctonionRank.RankTwenty
