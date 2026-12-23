module

public import OctonionRank.RankTwenty.LineDegree

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

open Polynomial
variable {A : I → F[X]} {n : ℕ}


open Classical

theorem distinct_roots_card [IsAlgClosed F] {P : F[X]}
    (hh : ∀ t : F, P.eval t = 0 → (derivative P).eval t ≠ 0) :
    P.roots.toFinset.card = P.natDegree := by
  rw [(IsAlgClosed.splits P).natDegree_eq_card_roots]
  apply Multiset.toFinset_card_of_nodup
  apply Multiset.nodup_iff_count_le_one.mpr
  intro t
  rw [count_roots]
  by_contra! hn
  exact hh t (isRoot_iterate_derivative_of_lt_rootMultiplicity (n := 0) (by omega))
    (isRoot_iterate_derivative_of_lt_rootMultiplicity hn)

def lineRoots (A : I → F[X]) (b : Factors F) (x : Vec 8 F) : Finset F :=
  (Finset.univ.filter (fun k : I => (k : Labels) ∈ tangentLabels b x I)).biUnion
    fun k => (A k).roots.toFinset

theorem mem_lineRoots : t ∈ lineRoots A b x ↔
    ∃ k : I, (k : Labels) ∈ tangentLabels b x I ∧ t ∈ (A k).roots := by
  simp [lineRoots]

namespace SilentFour
variable [Infinite F] (h : SilentFour a b c x I)
include h


omit [Infinite F] in
theorem root_sep {d' : I → F}
    (g : GeneralCut a b x q)
    (f : RootAt a b x (p + t • q) I d u)
    (f' : RootAt a b x (p + r • q) I d' v)
    (hne : t ≠ r) : v ∉ Submodule.span F {u} := by
  intro hh
  apply root_not_inf f' g
  have hm : v ∈ nextKernel (p + t • q) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (h.root_y f).2 hh
  have h₀ := (prevKernel v).sub_mem
    (mem_prev.mpr (mem_next.mp hm)) (mem_prev.mpr (mem_next.mp (h.root_y f').2))
  rw [add_sub_add_left_eq_sub,← sub_smul] at h₀
  exact ((prevKernel v).smul_mem_iff (sub_ne_zero.mpr hne)).mp h₀

variable (h₂ : (2 : F) ≠ 0) (g : CutLine a b x p q I) (e : PrimitiveLine a b x p q I A n)
include h₂ g e

theorem line_root (k : lineRoots A b x) :
    ∃ y, RootAt a b x (p + (k:F) • q) I (atScalar A k) y := by
  obtain ⟨i,hi,hr⟩ := mem_lineRoots.mp k.property
  have he := (mem_roots (h.line_degree h₂ g e i hi).2).mp hr
  exact h.moving_root ⟨g.cut k,h.on_line_values h₂ g e.line k,e.value_ne g k⟩ hi
    (fun hh => lanes_mem.mp hh he)

theorem line_hits [IsAlgClosed F] {f : lineRoots A b x → Vec 8 F}
    (hf : ∀ k : lineRoots A b x, RootAt a b x (p + (k:F) • q) I (atScalar A k) (f k))
    (i : I) (hi : (i : Labels) ∈ tangentLabels b x I) :
    (hits a f i).card = n := by
  obtain ⟨hd,hn⟩ := h.line_degree h₂ g e i hi
  have hs (t : F) (ht : (A i).eval t = 0) : t ∈ lineRoots A b x :=
    mem_lineRoots.mpr ⟨i,hi,(mem_roots hn).mpr ht⟩
  have hm (k : lineRoots A b x) (hk : (A i).eval (k:F) = 0) :
      (derivative (A i)).eval (k:F) ≠ 0 ∧ a i (f k) ≠ 0 :=
    h.root_simple (hf k) g.top (h.on_line_varies h₂ g e.line k) i hi hk
  have he := distinct_roots_card (P := A i)
    (fun t ht => (hm ⟨t,hs t ht⟩ ht).1)
  rw [← hd,← he]
  apply Finset.card_bij (fun (k : lineRoots A b x) _ => (k:F))
  · intro k hk
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hn).mpr
    change atScalar A k i = 0
    by_contra hh
    exact (hf k).missing (mem_supp.mpr (mem_hits.mp hk)) (lanes_mem.mpr hh)
  · exact fun _ _ _ _ h => Subtype.ext h
  intro t ht
  have hw := (mem_roots hn).mp (Multiset.mem_toFinset.mp ht)
  exact ⟨⟨t,hs t hw⟩,mem_hits.mpr (hm ⟨t,hs t hw⟩ hw).2,rfl⟩

theorem no_primitive [IsAlgClosed F] (hc : I.card = 14) : False := by
  choose f hf using h.line_root h₂ g e
  have hL : LightFamily a b x I f n := by
    refine ⟨fun k => (hf k).y_mem.1,fun k => (hf k).neY,?_,fun k => h.root_weight (hf k) h₂,
      fun k => (h.root_kernel (hf k)).ge,
      fun k => h.root_pin g.top (h.line_lead h₂ g e) e.top_ne (hf k),?_⟩
    · exact fun k l hne => h.root_sep g.top (hf k) (hf l) (fun he => hne (Subtype.ext he))
    exact fun i hi => h.line_hits h₂ g e hf ⟨i,(Finset.mem_inter.mp hi).2⟩ hi
  exact hL.impossible h h₂ hc (h.line_positive h₂ g e)

omit e in
theorem live_finite [IsAlgClosed F] (hc : I.card = 14) : (liveB a b x p q I).Finite := by
  by_contra hn
  obtain ⟨n,A,e⟩ := primitive_exists g hn
  exact h.no_primitive h₂ g e hc

end SilentFour

end
end OctonionRank.RankTwenty
