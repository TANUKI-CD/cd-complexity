module

public import OctonionRank.RankTwenty.KappaPair

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
variable {X ι : Type*} {B : Cone F Γ X σ}
    {P R : Submodule F E} {Q S : Submodule F V}
    {k : E →ₗ[F] V →ₗ[F] F} {l : Module.Dual F E} {m : Module.Dual F V}

def perpendicular (k : E →ₗ[F] V →ₗ[F] F) (P : Submodule F E) (Q : Submodule F V) :=
  Q ⊓ (P.subtype.dualMap.comp k.flip).ker

theorem mem_perpendicular {v : V} : v ∈ perpendicular k P Q ↔
    v ∈ Q ∧ ∀ u ∈ P, k u v = 0 := by
  rw [perpendicular,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.ext_iff]
  exact and_congr_right fun _ => ⟨fun h u hu => h ⟨u,hu⟩,fun h u => h u u.2⟩

theorem perp_anti_left (k : E →ₗ[F] V →ₗ[F] F) (Q : Submodule F V) (h : R ≤ P) :
    perpendicular k P Q ≤ perpendicular k R Q := by
  intro v hv
  obtain ⟨h₁,h₂⟩ := mem_perpendicular.mp hv
  exact mem_perpendicular.mpr ⟨h₁,fun u hu => h₂ u (h hu)⟩

theorem perpendicular_flip (k : E →ₗ[F] V →ₗ[F] F) (P : Submodule F E) (Q : Submodule F V) :
    perpendicular k.flip Q P = P ⊓ (Q.subtype.dualMap.comp k).ker := rfl

theorem perpendicular_dim [FiniteDimensional F E] [FiniteDimensional F V]
    (k : E →ₗ[F] V →ₗ[F] F) (P : Submodule F E) (Q : Submodule F V) :
    finrank F (perpendicular k P Q) + finrank F P =
      finrank F (perpendicular k.flip Q P) + finrank F Q := by
  let f := (Q.subtype.dualMap.comp k).domRestrict P
  let g := (P.subtype.dualMap.comp k.flip).domRestrict Q
  have he : f.dualMap.range = g.range := by
    apply le_antisymm
    · rintro _ ⟨l,rfl⟩
      obtain ⟨v,rfl⟩ := (Module.evalEquiv F Q).surjective l
      exact ⟨v,rfl⟩
    rintro _ ⟨v,rfl⟩
    exact ⟨Module.evalEquiv F Q v,rfl⟩
  have hr := finrank_range_dualMap_eq_finrank_range f
  rw [he] at hr
  have hp := sub_rank (Q.subtype.dualMap.comp k) P
  have hq := sub_rank (P.subtype.dualMap.comp k.flip) Q
  rw [← LinearMap.range_domRestrict,← perpendicular_flip] at hp
  rw [← LinearMap.range_domRestrict] at hq
  change finrank F f.range + _ = _ at hp
  change finrank F g.range + finrank F (perpendicular k P Q) = _ at hq
  omega

theorem perpendicular_cut (hp : R ≤ P) (hr : perpendicular k.flip Q P ≤ R) :
    perpendicular k.flip Q R = perpendicular k.flip Q P := by
  rw [perpendicular_flip,perpendicular_flip]
  exact le_antisymm (inf_le_inf hp le_rfl) (le_inf hr inf_le_right)

theorem split_pair {u : E} (hu : u ∈ P) (hl : l u = 1)
    {a : E} (ha : a ∈ P) {b : V} (hb : b ∈ perpendicular k (P ⊓ l.ker) Q) :
    k a b = l a * k u b := by
  have hx : a - l a • u ∈ P ⊓ l.ker := ⟨P.sub_mem ha (P.smul_mem _ hu),
    LinearMap.mem_ker.mpr (by rw [map_sub,map_smul,hl,smul_eq_mul,mul_one,sub_self])⟩
  have hh := (mem_perpendicular.mp hb).2 _ hx
  rwa [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_eq_zero] at hh

end
end OctonionRank.RankTwenty.Hilbert
