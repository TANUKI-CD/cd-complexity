module

public import OctonionRank.RankTwenty.TripleSkew

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


namespace Triality
variable {S W U V : Space F} {A B C L M : Map8 F}
  {x y z r u v w p q : Vec 8 F} {i : Labels} {a b c : Factors F} {t : F}

def partnerBi (F : Type*) [Field F] : Vec 8 F →ₗ[F] Map8 F :=
  LinearMap.mk₂ F partner (fun _ _ v => map_add (partnerR v) _ _)
    (fun _ _ v => map_smul (partnerR v) _ _) (fun u _ _ => map_add (partnerL u) _ _)
    (fun _ u _ => map_smul (partnerL u) _ _)

def crosses (A B : Map8 F) : Square8 F →ₗ[F] Vec 8 F :=
  contract ((partnerBi F).compl₁₂ A B)

theorem crosses_outer (A B : Map8 F) (u v : Vec 8 F) :
    crosses A B (outer F u v) = partner (A u) (B v) := contract_outer _ _ _

variable {D : Three → Vec 8 F}
theorem mixed_le (hd : BasisOn S D) (hr : r ∈ S) : mixedSpace S D r ≤ outerSpace S := by
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact Submodule.sub_mem _ (outer_mem (hd.mem _) (hd.mem _)) (outer_mem (hd.mem _) (hd.mem _))
  rintro _ ⟨v,hv,rfl⟩
  exact outer_mem hr hv

namespace Tripod
variable (h : Tripod S A B C r)
include h

theorem mixed (hd : BasisOn S D) : mixedSpace S D r ≤ (crosses A B).ker := by
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change crosses A B (outer F (D k.1.1) (D k.1.2) - outer F (D k.1.2) (D k.1.1)) = 0
    rw [map_sub,crosses_outer,crosses_outer,h.ab (hd.mem _) (hd.mem _),sub_self]
  rintro _ ⟨v,hv,rfl⟩
  rw [LinearMap.mem_ker,crosses_outer,h.ab h.vertex hv,partner_eq_zero]
  exact mem_next.mpr (mem_prev.mp (h.fa.left (Submodule.mem_map_of_mem hv)))

theorem image [IsAlgClosed F] (h₂ : (2:F) ≠ 0) (P : Submodule F (Square8 F))
    (hle : P ≤ outerSpace S)
    (hl : outerSpace S ⊓ (crosses B C).ker ⊓ (crosses C A).ker ≤ P) :
    P.map (crosses A B) = Submodule.span F {C r} := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply hle.trans
    apply outer_le
    intro u hu v hv
    rw [Submodule.mem_comap,crosses_outer,h.prod hu hv]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  obtain ⟨u,hu,v,hv,he,hf,hg⟩ := h.isolate h₂
  have hp : outer F u v ∈ P := by
    apply hl
    refine ⟨⟨outer_mem hu hv,?_⟩,?_⟩
    · exact (crosses_outer _ _ _ _).trans ((h.rot.zero hu hv).mp hf)
    exact (crosses_outer _ _ _ _).trans ((h.rot.rot.zero hu hv).mp hg)
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  exact span_nonzero_mem (h.prod hu hv) (mt (h.zero hu hv).mpr he)
    ⟨_,hp,crosses_outer _ _ _ _⟩

end Tripod

end Triality

end
end OctonionRank.RankTwenty.Hilbert
