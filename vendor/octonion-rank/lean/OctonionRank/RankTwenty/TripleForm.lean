module

public import OctonionRank.RankTwenty.TripleVertex

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


namespace Triality
variable {S W U V : Space F} {A B C L M : Map8 F}
  {x y z r u v w p q : Vec 8 F} {i : Labels} {a b c : Factors F} {t : F}

abbrev Bil8 (F : Type*) [Field F] := Vec 8 F →ₗ[F] Form F

def coefficient (A B : Map8 F) (z : Vec 8 F) : Bil8 F :=
  (beta z).flip.compl₁₂ A B

theorem coefficient_apply : coefficient A B z u v = beta z (B v) (A u) := rfl

theorem Injects.line (h : Injects S A) (hu : u ∈ S) (hv : v ∈ S) :
    A u ∈ Submodule.span F {A v} ↔ u ∈ Submodule.span F {v} := by
  rw [Submodule.mem_span_singleton,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,h (S.smul_mem t hv) hu ((map_smul A t v).trans ht)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,(map_smul A t v).symm⟩

structure Binary (S : Space F) (r : Vec 8 F) (D : Bil8 F) : Prop where
  symm : ∀ ⦃u v⦄, u ∈ S → v ∈ S → D u v = D v u
  radical : ∀ ⦃u⦄, u ∈ S → ((∀ v ∈ S, D u v = 0) ↔ u ∈ Submodule.span F {r})

namespace Tripod
variable (h : Tripod S A B C r)
include h

theorem prod (hu : u ∈ S) (hv : v ∈ S) :
    partner (A u) (B v) = coefficient A B (C r) u v • C r := by
  apply polar_ext
  intro w
  rw [← cyc_partner_polar,cyc_rot,cyc_rot,zornPolar_smul_left,coefficient_apply,
    beta_scalar h.fa.last (h.fb.left (Submodule.mem_map_of_mem hv))
      (h.fa.right (Submodule.mem_map_of_mem hu)),mul_comm]

theorem zero (hu : u ∈ S) (hv : v ∈ S) :
    coefficient A B (C r) u v = 0 ↔ partner (A u) (B v) = 0 := by
  rw [h.prod hu hv,smul_eq_zero,or_iff_left h.fa.last.1]

theorem binary : Binary S r (coefficient A B (C r)) := by
  constructor
  · intro u v hu hv
    apply smul_left_injective F h.fa.last.1
    dsimp only
    rw [← h.prod hu hv,← h.prod hv hu,h.ab hu hv]
  intro u hu
  rw [← h.ib.line hu h.vertex,← h.fa.lineB,mem_N]
  constructor
  · rintro hh _ ⟨v,hv,rfl⟩
    rw [← mem_next,← partner_eq_zero,h.ab hv hu]
    exact (h.zero hu hv).mp (hh v hv)
  · intro hh v hv
    rw [h.zero hu hv,h.ab hu hv,partner_eq_zero,mem_next]
    exact hh _ (Submodule.mem_map_of_mem hv)

theorem compare (hu : u ∈ S) (hv : v ∈ S)
    (hn : u ∉ Submodule.span F {r}) (he : coefficient A B (C r) u v = 0) :
    ∃ m : F, ∀ w ∈ S, coefficient C A (B r) v w = m * coefficient B C (A r) u w := by
  apply form_proportional
  intro w hw hh
  rw [h.rot.rot.binary.symm hv hw,h.rot.rot.zero hw hv,partner_eq_zero,mem_next]
  exact mem_next.mp (h.fa.off_line (h.fb.left (Submodule.mem_map_of_mem hu))
    (mt (h.ib.line hu h.vertex).mp hn) (h.fc.right (Submodule.mem_map_of_mem hw))
    ((h.rot.zero hu hw).mp hh) (show A v ∈ S.map A ⊓ prevKernel (B u) from
      ⟨Submodule.mem_map_of_mem hv,mem_prev.mpr (mem_next.mp ((partner_eq_zero _ _).mp
        ((h.ab hu hv).symm.trans ((h.zero hu hv).mp he))))⟩))

end Tripod

end Triality

end
end OctonionRank.RankTwenty.Hilbert
