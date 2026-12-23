module

public import OctonionRank.RankTwenty.Omitted

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


/-- A single value of a match with multipliers d, lifted back
to the original eight-dimensional input space. -/
def Fits (a b : Factors F) {s : LabelSet} (d : s → F) (w u : Vec 8 F) : Prop :=
  ∀ i : s, b i u = d i * a i w

variable {w w' u' v' : Vec 8 F} {d e : s → F}

theorem fits_iff : Fits a b d w u ↔ ∀ i, ∀ hi : i ∈ s, b i u = d ⟨i,hi⟩ * a i w :=
  ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i i.property⟩

theorem Fits.cross (h : Fits a b d w u) (h' : Fits a b d w' u')
    (g : Fits a c e w v) (g' : Fits a c e w' v') (i : Labels) (hi : i ∈ s) :
    b i u * c i v' = b i u' * c i v := by
  rw [fits_iff.mp h i hi,fits_iff.mp g' i hi,fits_iff.mp h' i hi,fits_iff.mp g i hi]
  ring

theorem Fits.ker (h : Fits a b d w u) :
    u ∈ (evaluate b s).ker ↔ w ∈ (evaluate a (lanes s d)).ker := by
  constructor
  · intro hu
    apply mem_evaluate_ker.mpr
    intro i hi
    obtain ⟨hs,hd⟩ := mem_lanes.mp hi
    exact (mul_eq_zero.mp (((fits_iff.mp h i hs).symm).trans (mem_evaluate_ker.mp hu i hs))).resolve_left hd
  · intro hw
    apply mem_evaluate_ker.mpr
    intro i hi
    rw [fits_iff.mp h i hi]
    by_cases hd : d ⟨i,hi⟩ = 0
    · rw [hd,zero_mul]
    rw [mem_evaluate_ker.mp hw _ (mem_lanes.mpr ⟨hi,hd⟩),mul_zero]

theorem Fits.short (h : Fits a b d w u) (hu : u ∈ P) :
    u ∈ shortened b P s (lanes s d) := by
  apply mem_short.mpr
  refine ⟨hu,fun i hi he => ?_⟩
  have hz : d ⟨i,hi⟩ = 0 := by by_contra hn; exact he (mem_lanes.mpr ⟨hi,hn⟩)
  rw [fits_iff.mp h i hi,hz,zero_mul]

theorem fits_eval (w : W) (u : Vec 8 F) :
    Fits a b d w u ↔ evaluate b s u = scaleRows (restricted a W s) d w :=
  ⟨fun h => funext h,fun h => congrFun h⟩

theorem fit_exists (hd : d ∈ multiplierSpace a b W P s) (hw : w ∈ W) :
    ∃ u ∈ P, Fits a b d w u := by
  obtain ⟨u,hu,he⟩ := mem_matching.mp hd ⟨w,hw⟩
  exact ⟨u,hu,(fits_eval (W := W) ⟨w,hw⟩ _).mpr he⟩

theorem fit_onto (hd : d ∈ multiplierSpace a b W P s)
    (hr : projDim b P s ≤ projDim a W (lanes s d)) (hu : u ∈ P) :
    ∃ w ∈ W, Fits a b d w u := by
  have he := Submodule.eq_of_le_of_finrank_le (matching_iff.mp hd) (by
    rw [← lanes_rank (s := s) (a := a) (W := W) (d := d)]
    exact hr)
  obtain ⟨w,hw⟩ := he.ge (Submodule.mem_map_of_mem hu)
  exact ⟨w,w.property,(fits_eval w _).mpr hw.symm⟩

theorem fit_nonzero (hw : w ∈ W) (hn : w ≠ 0) (h : Fits a b d w u)
    (hr : finrank F W ≤ projDim a W (lanes s d)) : u ≠ 0 := by
  intro he
  have hh := h.ker.mp (he.symm ▸ (evaluate b s).ker.zero_mem)
  have := dim_pos_mem (show w ∈ W ⊓ (evaluate a (lanes s d)).ker from ⟨hw,hh⟩) hn
  have := projDim_add a W (lanes s d)
  omega

theorem fit_inverse (hd : d ∈ multiplierSpace a b W P s)
    (hs : projDim b (shortened b P s (lanes s d)) s ≤ projDim a W (lanes s d))
    (hu : u ∈ shortened b P s (lanes s d)) :
    ∃ w ∈ W, Fits a b d w u :=
  fit_onto (matching_iff.mpr (matching_short hd)) hs hu

theorem Fits.from_match (hd : d ∈ multiplierSpace a b W P s)
    (hU : P.map (evaluate b s) ≤ Y.map (evaluate b s)) :
    d ∈ multiplierSpace a b W Y s :=
  matching_mono _ hU hd

theorem exists_full_lanes [Infinite F] (hd : d ∈ multiplierSpace a b W P s)
    (he : e ∈ multiplierSpace a b W P s) :
    ∃ f ∈ multiplierSpace a b W P s, lanes s f = lanes s d ∪ lanes s e := by
  let D := Submodule.span F {d} ⊔ Submodule.span F {e}
  have hle : D ≤ multiplierSpace a b W P s := sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hd)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr he)
  let p : s → Dual F (s → F) := fun i => LinearMap.proj i
  obtain ⟨f,hf,hs⟩ := generic_input p D
  refine ⟨f,hle hf,?_⟩
  ext i
  by_cases hi : i ∈ s
  · let j : s := ⟨i,hi⟩
    change (j : Labels) ∈ lanes s f ↔ (j : Labels) ∈ _
    rw [Finset.mem_union,lanes_mem,lanes_mem,lanes_mem]
    constructor
    · have hd' : j ∈ supp p f ↔ f j ≠ 0 := mem_supp
      rw [← hd',hs,mem_used]
      rintro ⟨v,hv,hv'⟩
      obtain ⟨u,hu,t,ht,rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨l,rfl⟩ := Submodule.mem_span_singleton.mp ht
      change (r • d + l • e) j ≠ 0 at hv'
      by_contra! hn
      simp [hn.1,hn.2] at hv'
    · intro h
      apply (show j ∈ supp p f ↔ f j ≠ 0 from mem_supp).mp
      rw [hs,mem_used]
      exact h.elim (fun h => ⟨d,Submodule.mem_sup_left (Submodule.mem_span_singleton_self d),h⟩)
        (fun h => ⟨e,Submodule.mem_sup_right (Submodule.mem_span_singleton_self e),h⟩)
  · exact iff_of_false (fun h => hi (lanes_sub _ _ h))
      fun h => hi (Finset.union_subset (lanes_sub _ _) (lanes_sub _ _) h)

end
end OctonionRank.RankTwenty
