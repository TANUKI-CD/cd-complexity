module

public import OctonionRank.RankTwenty.FourCFull

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}

/-- Two multipliers with no zero entries and distinct coordinate ratios. -/
structure FullPencil (a c : Factors F) (W Q : Space F) {s : LabelSet}
    (δ ε : s → F) : Prop where
  first : δ ∈ multiplierSpace a c W Q s
  second : ε ∈ multiplierSpace a c W Q s
  live : ∀ i, δ i ≠ 0
  live' : ∀ i, ε i ≠ 0
  separate : Function.Injective (fun i => ε i / δ i)

namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h


theorem full_pencil (hs : s.card = 14) (ht : 2 ≤ matchDim a c W (nextKernel x) s) :
    ∃ δ ε : s → F, FullPencil a c W (nextKernel x) δ ε := by
  let M := multiplierSpace a c W (nextKernel x) s
  obtain ⟨p⟩ : Nonempty (PivotsOn a c W (nextKernel x) s 2) := by
    rw [← h.active] at ht ⊢
    exact pick_on ht
  have h₀ (i : s) : ∃ δ ∈ M, δ i ≠ 0 := by
    by_cases he : p.d 0 i = 0
    · have hn : p.d 0 ≠ 0 := fun h => lanes_mem.mp (p.p_in 0) (congrFun h _)
      have hi : i = p.p 1 := h.C_only_zero hs (p.mem 0) hn he
        (not_ne_iff.mp fun hh => p.p_notin (by decide : (1 : Fin 2) ≠ 0) (lanes_mem.mpr hh))
      exact ⟨_,p.mem 1,by rw [hi]; exact lanes_mem.mp (p.p_in 1)⟩
    exact ⟨_,p.mem 0,he⟩
  let f : s → Dual F (s → F) := fun i => LinearMap.proj i
  obtain ⟨δ,hd,hd'⟩ := generic_input f M
  have h₁ : ∀ i, δ i ≠ 0 := fun i => mem_supp.mp (hd'.ge (mem_used.mpr (h₀ i)))
  let U : Option s → Submodule F (s → F)
    | none => Submodule.span F {δ}
    | some i => (f i).ker
  obtain ⟨ε,he,he'⟩ := avoid_subspaces M U
  have h₂ : ∀ i, ε i ≠ 0 := fun i hh => h₁ i (he' (some i) hh hd)
  have hn (t : F) : ε - t • δ ≠ 0 := by
    intro hh
    have hl : M ≤ Submodule.span F {δ} :=
      he' none (Submodule.mem_span_singleton.mpr ⟨t,(sub_eq_zero.mp hh).symm⟩)
    have hh' := Submodule.finrank_mono hl
    have hn' : δ ≠ 0 := fun h => h₁ (p.p 0) (congrFun h _)
    rw [finrank_span_singleton hn'] at hh'
    change 2 ≤ finrank F M at ht
    omega
  refine ⟨δ,ε,hd,he,h₁,h₂,?_⟩
  intro i j hij
  have hz (k : s) (t : F) (he : ε k / δ k = t) : (ε - t • δ) k = 0 := by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero]
    exact (div_eq_iff (h₁ k)).mp he
  exact h.C_only_zero hs (M.sub_mem he (M.smul_mem _ hd)) (hn _)
    (hz i _ hij) (hz j _ rfl)

end FourCut

end
end OctonionRank.RankTwenty
