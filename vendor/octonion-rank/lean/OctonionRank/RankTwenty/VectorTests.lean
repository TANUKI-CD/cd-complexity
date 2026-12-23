module

public import OctonionRank.RankTwenty.VectorFullCuts

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
variable {X ρ τ : Type*} {B : Cone F Γ X σ}
    {U W P : X → Submodule F E} {d : Γ} {l k : List Γ} {n : ℕ}
    {p : X → Module.Dual F E}

variable {r : ρ → ℤ} {D : ρ → Γ} {q : ρ → X → Module.Dual F E} {s : Finset ρ}

def InOrder (B : Cone F Γ X σ) (U : X → Submodule F E) (r : ρ → ℤ)
    (D : ρ → Γ) (q : ρ → X → Module.Dual F E) :=
  ∀ i, RegularMap B (testKernels U q (before r i)) (D i) (q i)

theorem InOrder.initial [DecidableEq ρ] (h : InOrder B U r D q) (hs : Down r s) :
    ∃ L : List ρ, L.Nodup ∧ L.toFinset = s ∧ Cuts B U (testKernels U q s) (L.map D) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hn
    · exact ⟨[],by simp,rfl,by rw [Finset.coe_empty,test_empty]; exact .nil _⟩
    obtain ⟨i,hi,hm⟩ := s.exists_max_image r hn
    obtain ⟨L,hL,he,hc⟩ := ih (s.erase i) (Finset.erase_ssubset hi) (hs.erase hm)
    have hn' : i ∉ L := by rw [← List.mem_toFinset,he]; simp
    have hl : ∀ y, testKernels U q ↑(s.erase i) y ≤ testKernels U q (before r i) y := by
      intro y v hv
      exact ⟨hv.1,fun j hj => hv.2 j (Finset.mem_erase.mpr ⟨fun he => by
        subst j; exact (lt_irrefl (r i) hj),hs hi hj⟩)⟩
    refine ⟨L++[i],?_,?_,?_⟩
    · simp [List.nodup_append,hL]
      exact fun a ha he => hn' (he ▸ ha)
    · simp [he,Finset.insert_erase hi]
    have he' : (s : Set ρ) = insert i (↑(s.erase i) : Set ρ) := by
      rw [← Finset.coe_insert,Finset.insert_erase hi]
    rw [he',test_insert,List.map_append,List.map_singleton]
    exact hc.append (Cuts.single ((h i).restrict hl))

def Enumerates [Fintype ρ] (l : List Γ) (D : ρ → Γ) :=
  List.Perm l (Finset.univ.toList.map D)

theorem InOrder.all [Fintype ρ] (h : InOrder B U r D q) :
    ∃ l, Enumerates l D ∧ Cuts B U (testKernels U q Set.univ) l := by
  classical
  obtain ⟨L,hL,he,hc⟩ := h.initial (s := Finset.univ) (by rw [Finset.coe_univ]; exact down_univ _)
  rw [Finset.coe_univ] at hc
  refine ⟨L.map D,List.Perm.map D ?_,hc⟩
  rw [← he]
  exact (List.toFinset_toList hL).symm

omit [AddCommGroup Γ] in
theorem Enumerates.length [Fintype ρ] (h : Enumerates l D) : l.length = Fintype.card ρ := by
  simpa using List.Perm.length_eq h

theorem Enumerates.sum [Fintype ρ] (h : Enumerates l D) : l.sum = ∑ i, D i := by
  rw [List.Perm.sum_eq h,Finset.sum_map_toList]

omit [AddCommGroup Γ] in
theorem Enumerates.prod [Fintype ρ] (h : Enumerates l D) {R : Type*} [CommMonoid R] (f : Γ → R) :
    (l.map f).prod = ∏ i, f (D i) := by
  rw [(List.Perm.map f h).prod_eq,List.map_map,Finset.prod_map_toList]
  rfl

end
end OctonionRank.RankTwenty.Hilbert
