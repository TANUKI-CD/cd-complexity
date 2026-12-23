module

public import OctonionRank.RankTwenty.SixInsidePlane

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {d e : s → F} {w₀ w' u' v' : Vec 8 F}


theorem DoubleC.swap (g : DoubleC a c W Z x s i j v u) : DoubleC a c W Z x s j i u v :=
  ⟨g.second,g.first,g.sep.symm,by simpa using Z.neg_mem g.diff⟩

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem double_plane_zero (g : DoubleC a c W Z x s i j v u) (m : PlaneB a b W z d w₀)
    (hi : a i w₀ ≠ 0) : a j w₀ = 0 := by
  by_contra hn
  apply h.double_noncentral g
  apply h.B_plane_center m g.diff
  apply supp_disjoint.mp
  apply Disjoint.mono_left (h.double_support g)
  exact Finset.disjoint_union_left.mpr
    ⟨group_off m.kill.1 m.kill.2 hi,group_off m.kill.1 m.kill.2 hn⟩

theorem double_plane_kill (g : DoubleC a c W Z x s i j v u) (m : PlaneB a b W z d w₀) :
    a i w₀ = 0 := by
  by_contra hi
  have hj := h.double_plane_zero g m hi
  have hp := pencil_at_group h.flag.sing h.flag.dim (h.active.ge g.second.active)
  rw [group_ker_eq (h.active.ge g.second.active)] at hp
  obtain ⟨w,hw,hn⟩ := away_line hp.dim.ge m.ne
  obtain ⟨r,hr,hg⟩ := fit_exists m.mem hw.1
  have hr' : r ∉ Submodule.span F {x} := fun he => hn ((m.line h.flag.dim).le
    ⟨hw.1,hg.ker.mp ((Submodule.span_singleton_le_iff_mem _ _).mpr h.silent he)⟩)
  have hz : zorn r (v - u) = 0 := by
    apply h.six.law.rot.disjoint
    apply Finset.disjoint_left.mpr
    intro k hb hc
    have hks := h.Z_full.le (supp_subset g.diff hc)
    rcases Finset.mem_union.mp (h.double_support g hc) with h₁|h₂
    · exact Finset.disjoint_left.mp (group_off m.kill.1 m.kill.2 hi) h₁
        (short_local (hg.short hr) (Finset.mem_inter.mpr ⟨hb,hks⟩))
    exact mem_supp.mp hb (mem_evaluate_ker.mp (hg.kill_group h.active.le hw.1
      (show a j w = 0 from hw.2)) _ h₂)
  have hh : v-u ∈ prevKernel w₀ := mem_prev.mpr (mem_next.mp (Pencil.product (h.double_pos g) (h.right g.diff)
    h.flag.first.1 (mem_prev.mpr hz) hr' (h.flag.left m.kill.1)
    (mem_prev.mpr (mem_P.mp (m.kernel h.six.law h.active) _ (hg.short hr)))))
  have hu : u ∈ prevKernel w₀ := mem_prev.mpr (mem_next.mp
    (g.second.plane h.six.law h.active ⟨m.kill.1,hj⟩))
  have hv : v ∈ prevKernel w₀ := by simpa using (prevKernel w₀).add_mem hh hu
  have he := g.first.central h.six.law h.active h.flag m.kill.1 hi hv
  exact h.single_out g.first ((Submodule.span_singleton_le_iff_mem _ _).mpr h.singular_pairing he)

variable (f : NullFlag Z y x)
include f


theorem single_outside (g : SingleC a c W x s i v) : a i y ≠ 0 := by
  intro he
  exact h.single_out g ((singular_axis f g.mem.1).mpr
    (g.plane h.six.law h.active ⟨h.y_mem f,he⟩))

theorem double_outside (g : DoubleC a c W Z x s i j v u) {k : Labels}
    (gb : SupportedB a b W z s k) : a k y ≠ 0 := by
  intro h₀
  rcases h.double_groups g gb with e|e
  · exact h.single_outside f g.first (group_kill (h.y_mem f) h₀
      (e.ge (group_self (h.active.ge g.first.active))))
  exact h.single_outside f g.second (group_kill (h.y_mem f) h₀
    (e.ge (group_self (h.active.ge g.second.active))))

theorem outside_pair (ht : 2 ≤ matchDim a c W (nextKernel x) s) :
    ∃ i j, SupportedB a b W z s i ∧ SupportedB a b W z s j ∧
      Disjoint (group a W i) (group a W j) ∧ a i y ≠ 0 ∧ a j y ≠ 0 := by
  by_cases he : InsideAt a c W Z x y s
  · exact h.inside_pair f ht he
  obtain ⟨i,j,v,u,g⟩ := h.double_of_small ht (fun _ hd => by
    by_contra! hr
    exact he (h.inside_of_high f hd hr))
  rcases h.B_shape with ⟨_,_,d,d',hs⟩|⟨k,gb,d,hd,hr,w,hw,hn⟩
  · exact ⟨_,_,d,d',hs,h.double_outside f g d,h.double_outside f g d'⟩
  have m : PlaneB a b W z d w := ⟨hd,hr,hw,fun hv => hn (by rw [hv,map_zero])⟩
  exact (hn (h.double_contains_B g gb hw.1 (h.double_plane_kill g m)
    (h.double_plane_kill g.swap m))).elim


end SixCut

end
end OctonionRank.RankTwenty
