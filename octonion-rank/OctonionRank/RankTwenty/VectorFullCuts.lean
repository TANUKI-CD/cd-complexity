module

public import OctonionRank.RankTwenty.VectorCuts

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

namespace ExactCuts

theorem append (h : ExactCuts B U W l) (h' : ExactCuts B W P k) : ExactCuts B U P (l++k) :=
  ⟨h.cuts.append h'.cuts,fun t => by rw [h.dim,h'.dim,List.length_append]; omega⟩

theorem family {ι : Type*} {B : Cone F (Degrees ι) X σ} {l : List (Degrees ι)}
    [FiniteDimensional F E] (h : ExactCuts B U W l) (hf : Family B U n) :
    Family B W (n-l.length) := by
  induction l generalizing U n with
  | nil =>
    have h := h.cuts
    cases h
    exact hf
  | cons d l ih =>
    obtain ⟨p,hp,_h,ht⟩ := h.head
    have hh : ∀ y, finrank F (nulls U p y) = n-1 := by
      intro y
      have := h.dim y
      rw [hf.dim,List.length_cons] at this
      rw [ht.dim]
      omega
    rw [List.length_cons,show n-(l.length+1)=n-1-l.length by omega]
    exact ih ht (hf.kernel hp hh)

theorem nil_iff : ExactCuts B U W [] ↔ U = W := by
  constructor
  · intro h
    cases h.cuts
    rfl
  rintro rfl
  exact ⟨.nil _,fun _ => rfl⟩

end ExactCuts

def testKernels (U : X → Submodule F E) (p : ρ → X → Module.Dual F E)
    (s : Set ρ) (y : X) : Submodule F E where
  carrier := {v | v ∈ U y ∧ ∀ i ∈ s, p i y v = 0}
  zero_mem' := ⟨(U y).zero_mem,fun _ _ => map_zero _⟩
  add_mem' := fun {v w} hv hw => ⟨(U y).add_mem hv.1 hw.1,
    fun i hi => by rw [map_add,hv.2 i hi,hw.2 i hi,add_zero]⟩
  smul_mem' := fun a v hv => ⟨(U y).smul_mem _ hv.1,
    fun i hi => by rw [map_smul,hv.2 i hi,smul_zero]⟩

theorem mem_test {p : ρ → X → Module.Dual F E} {s : Set ρ} {y : X} {v : E} :
    v ∈ testKernels U p s y ↔ v ∈ U y ∧ ∀ i ∈ s, p i y v = 0 := Iff.rfl

theorem test_empty (U : X → Submodule F E) (p : ρ → X → Module.Dual F E) :
    testKernels U p ∅ = U := by ext; simp [mem_test]

theorem test_insert (U : X → Submodule F E) (p : ρ → X → Module.Dual F E) (s : Set ρ)
    (i : ρ) : testKernels U p (insert i s) = nulls (testKernels U p s) (p i) := by
  ext
  simp only [mem_test,nulls,Submodule.mem_inf,LinearMap.mem_ker,Set.forall_mem_insert]
  tauto

end
end OctonionRank.RankTwenty.Hilbert
