module

public import OctonionRank.RankTwenty.RowRegular

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System Matrix
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ} {o : X} {g h d : Γ}
  {A D : Three → Vec 8 F} {W : Space F} {L M : Map8 F} {H : Pack F E}
  {p q r : Row F} {l m n : Form F} {u v w : Vec 3 F} {a b c : Factors F} {T S : Maps F}

def entries (A : Three → Vec 8 F) (b : Factors F) : Maps F →ₗ[F] (Labels → Vec 3 F) :=
  LinearMap.pi fun i => (values A).comp (pushPack (b i))

def kappa (A : Three → Vec 8 F) (a b c : Factors F) : Maps F →ₗ[F] Module.Dual F (Maps F) :=
  (rowPairing (fun i => values A (pack A (a i)))).compl₁₂ (entries A b) (entries A c)

theorem kappa_apply (A : Three → Vec 8 F) (a b c : Factors F) (T S : Maps F) :
    kappa A a b c T S = ∑ i, volume₃ A (pack A (a i)) (pushPack (b i) T) (pushPack (c i) S) :=
  rfl

theorem kappa_cyc (h : Law a b c) (ha : LinearIndependent F A) (T S : Maps F) :
    kappa A a b c T S =
    (cyc (A 1) (values A T 2) (values A S 0) - cyc (A 2) (values A T 1) (values A S 0)) +
    (cyc (A 2) (values A T 0) (values A S 1) - cyc (A 0) (values A T 2) (values A S 1)) +
    (cyc (A 0) (values A T 1) (values A S 2) - cyc (A 1) (values A T 0) (values A S 2)) := by
  rw [kappa_apply]
  unfold Law at h
  simp only [h,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [volume₃,bracket_def,values_pack ha,values_push,values_push]
  simp only [Function.comp_apply]
  ring

theorem cyc_pair_eq {u v x y : Vec 8 F} :
    partner u v = partner x y ↔ ∀ w, cyc u v w = cyc x y w := by
  have he (u v w : Vec 8 F) : cyc u v w = zornPolar (partner u v) w :=
    (cyc_rot w _ _).symm.trans (cyc_partner_polar ..)
  simp only [he]
  exact ⟨fun h _ => by rw [h],polar_ext⟩

theorem Aligned.vanish (hl : Aligned W LinearMap.id (unpack A T))
    (h : Law a b c) (ha : BasisOn W A) (S : Maps F) : kappa A a b c T S = 0 := by
  have hz (i j : Three) (w : Vec 8 F) : cyc (A i) (values A T j) w = cyc (A j) (values A T i) w := by
    rw [values_unpack ha.independent,values_unpack ha.independent]
    exact cyc_pair_eq.mp (hl (ha.mem _) (ha.mem _)) w
  rw [kappa_cyc h ha.independent,hz 1 2,hz 2 0,hz 0 1]
  simp only [sub_self,add_zero]

theorem kappa_extract (h : Law a b c) (ha : LinearIndependent F A)
    (ht : ∀ S ∈ collection (Vec 8 F) A, kappa A a b c T S = 0) (i j : Three) :
    partner (A i) (values A T j) = partner (A j) (values A T i) := by
  apply cyc_pair_eq.mpr
  intro w
  have he (s : Three) := ht _ (show assemble A (Pi.single s w) ∈ collection (Vec 8 F) A from ⟨_,rfl⟩)
  simp only [kappa_cyc h ha,values_assemble ha] at he
  have hz (x y : Vec 8 F) : cyc x y 0 = 0 := map_zero (cycForm x y)
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he 2
  simp [hz,sub_eq_zero] at h₀ h₁ h₂
  fin_cases i <;> fin_cases j <;> first | rfl | exact h₀ | exact h₁ | exact h₂ | exact h₀.symm | exact h₁.symm | exact h₂.symm

end Triality

end
end OctonionRank.RankTwenty.Hilbert
