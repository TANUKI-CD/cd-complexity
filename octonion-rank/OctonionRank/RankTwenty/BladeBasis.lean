module

public import OctonionRank.RankTwenty.BladeOrder

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ}
  {x z a b c u v w : Vec 8 F} {W : Space F}
  {o : X} {g h' k : Γ} {f : X → F} {p q r : X → Vec 8 F}

variable {t : F} {l : Vec 8 F} {A D : Three → Vec 8 F}

variable {e f₀ : Three → E}

theorem BasisOn.coeff [FiniteDimensional F E] {U : Submodule F E} (ha : BasisOn U e)
    (hd : finrank F U = 3) {y : E} (hy : y ∈ U) :
    ∃ s : F, y - s • e 2 ∈ plane F e := by
  rw [← ha.span hd,Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨f,rfl⟩ := hy
  refine ⟨f 2,?_⟩
  rw [Fin.sum_univ_three,add_sub_cancel_right]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (in_plane F e).1)
    (Submodule.smul_mem _ _ (in_plane F e).2)

theorem BasisOn.move {U : Submodule F E} (ha : BasisOn U e) (ht : Triangular F steps e f₀) :
    BasisOn U f₀ := by
  refine ⟨fun i => ?_,ht.independent ha.independent⟩
  have hl : part F e (before steps i) ≤ U := part_le.mpr fun j _ => ha.mem j
  simpa using U.add_mem (hl (ht i)) (ha.mem i)

theorem turn_triangle (hs : Singular W) (ha : A 0 ∈ W) (hb : A 1 ∈ W)
    (ht : Triangular F steps A D) (x : Vec 8 F) : turn x D = turn x A := by
  obtain ⟨he,hf,hg⟩ := triangle.mp ht
  change lastMap x (D 0) (D 1) (D 2) = lastMap x (A 0) (A 1) (A 2)
  rw [he,last_change (hs _ ha) hf]
  exact sub_eq_zero.mp (by rw [← map_sub]; exact last_kills hs ha hb x hg)

variable (n : NullFlag W x z) (h : BasisOn W A)
include n h

/-- The top quotient of the flag is canonically identified with the
last kernel line, once the other three representatives are fixed. -/
theorem last_plane (hc : c ∈ W) : ∃ s : F, c - s • A 2 ∈ plane F A ∧
    lastMap x (A 0) (A 1) c = s • turn x A := by
  obtain ⟨s,hs⟩ := h.coeff n.dim hc
  have ht := LinearMap.mem_ker.mp (last_kills n.sing (h.mem 0) (h.mem 1) x hs)
  rw [map_sub,map_smul,sub_eq_zero] at ht
  exact ⟨s,hs,ht⟩

theorem last_iff (hc : c ∈ W) : lastMap x (A 0) (A 1) c = turn x A ↔ c - A 2 ∈ plane F A := by
  obtain ⟨s,hs,he⟩ := last_plane n h hc
  constructor
  · intro hf
    have ht : s = 1 := (smul_left_injective F (turn_ne n h))
      (he.symm.trans (hf.trans (one_smul F _).symm))
    simpa only [ht,one_smul] using hs
  intro hf
  have ht := LinearMap.mem_ker.mp (last_kills n.sing (h.mem 0) (h.mem 1) x hf)
  rw [map_sub,sub_eq_zero] at ht
  exact ht

theorem rescale_last : ∃ D, BasisOn W D ∧ D 0 = A 0 ∧ D 1 = A 1 ∧ turn x D = z := by
  obtain ⟨s,hs,he⟩ := turn_as n h
  let f : Three → F := ![1,1,s⁻¹]
  have hf : ∀ i, f i ≠ 0 := by
    intro i
    fin_cases i <;> simp [f,hs]
  have hi : LinearIndependent F (fun i => f i • A i) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    simp only [smul_smul] at hg
    exact (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp h.independent)
      (fun j => g j * f j) hg i)).resolve_right (hf i)
  refine ⟨fun i => f i • A i,⟨fun i => W.smul_mem _ (h.mem i),hi⟩,
    one_smul F _,one_smul F _,?_⟩
  change lastMap x ((1:F) • A 0) ((1:F) • A 1) (s⁻¹ • A 2) = _
  rw [one_smul,one_smul,map_smul]
  change s⁻¹ • turn x A = _
  rw [he,inv_smul_smul₀ hs]

end Triality

end
end OctonionRank.RankTwenty.Hilbert
