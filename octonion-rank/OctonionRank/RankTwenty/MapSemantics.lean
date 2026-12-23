module

public import OctonionRank.RankTwenty.MapUnpack

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ} {o : X} {g h d : Γ}
  {a b : Three → Vec 8 F} {l m : Form F} {W : Space F}
  {f : Vec 8 F →ₗ[F] E} {i : Three}

variable {D : Vec 8 F →ₗ[F] (Three → F)} {v : Three → E} {T : Pack F E}

theorem BasisOn.eq_on {f g : Vec 8 F →ₗ[F] E} (ha : BasisOn W a) (hd : finrank F W = 3)
    (he : ∀ i, f (a i) = g (a i)) : ∀ v ∈ W, f v = g v := by
  have hh : W ≤ (f-g).ker := by
    rw [← ha.span hd]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact sub_eq_zero.mpr (he i)
  exact fun v hv => sub_eq_zero.mp (hh hv)

theorem BasisOn.unpack_pack (ha : BasisOn W a) (hd : finrank F W = 3)
    (f : Vec 8 F →ₗ[F] E) : ∀ v ∈ W, unpack a (pack a f) v = f v := by
  apply ha.eq_on hd
  intro i
  rw [unpack,pack_apply,resolve_at (dual_of ha.independent),extract_assemble (dual_of ha.independent)]
  rfl

theorem BasisOn.pack_congr {f g : Vec 8 F →ₗ[F] E} (ha : BasisOn W a)
    (he : ∀ v ∈ W, f v = g v) : pack a f = pack a g := by
  rw [pack_apply,pack_apply]
  exact congrArg (assemble a) (funext fun j => he _ (ha.mem j))

theorem BasisOn.eq_const (ha : BasisOn W a) (hd : finrank F W = 3)
    (hT : T ∈ collection E a) (hD : DualTo D a) :
    ∀ v ∈ W, resolve D T v = unpack a T v := by
  obtain ⟨v,rfl⟩ := hT
  apply ha.eq_on hd
  intro i
  rw [unpack,resolve_at hD,resolve_at (dual_of ha.independent),
    extract_assemble hD,extract_assemble (dual_of ha.independent)]

theorem BasisOn.nonzero (ha : BasisOn W a) (hT : T ∈ collection E a) :
    T ≠ 0 ↔ ∃ v ∈ W, unpack a T v ≠ 0 := by
  constructor
  · intro hn
    by_contra! h
    apply hn
    rw [← collection_at ha.independent hT,ha.pack_congr (g := 0) h,map_zero]
  rintro ⟨v,_,hv⟩ rfl
  exact hv (by simp)

theorem triangle_expansion (h : Triangular F steps a b) :
    ∃ s t u : F, b 0 = a 0 ∧ b 1 = s • a 0 + a 1 ∧
      b 2 = t • a 0 + u • a 1 + a 2 := by
  obtain ⟨h₀,h₁,h₂⟩ := triangle.mp h
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp h₁
  have hh : plane F a ≤ Submodule.span F {a 0} ⊔ Submodule.span F {a 1} :=
    plane_le.mpr ⟨Submodule.mem_sup_left (Submodule.mem_span_singleton_self _),
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
  obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp (hh h₂)
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨s,t,u,h₀,sub_eq_iff_eq_add.mp hs.symm,sub_eq_iff_eq_add.mp he.symm⟩

end Triality

end
end OctonionRank.RankTwenty.Hilbert
