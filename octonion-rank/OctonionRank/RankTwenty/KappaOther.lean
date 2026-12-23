module

public import OctonionRank.RankTwenty.TowerRemainder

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


theorem kappa_right (h : Law a b c) (ha : LinearIndependent F A) (T S : Maps F) :
    kappa A a b c T S =
    (cyc (values A S 1) (A 2) (values A T 0) - cyc (values A S 2) (A 1) (values A T 0)) +
    (cyc (values A S 2) (A 0) (values A T 1) - cyc (values A S 0) (A 2) (values A T 1)) +
    (cyc (values A S 0) (A 1) (values A T 2) - cyc (values A S 1) (A 0) (values A T 2)) := by
  rw [kappa_cyc h ha]
  simp only [cyc_rot (values A S _) (A _) (values A T _)]
  ring

theorem Aligned.vanish_right (hl : Aligned W (unpack A S) LinearMap.id)
    (h : Law a b c) (ha : BasisOn W A) (T : Maps F) : kappa A a b c T S = 0 := by
  have hz (i j : Three) (w : Vec 8 F) : cyc (values A S i) (A j) w = cyc (values A S j) (A i) w := by
    rw [values_unpack ha.independent,values_unpack ha.independent]
    exact cyc_pair_eq.mp (hl (ha.mem _) (ha.mem _)) w
  rw [kappa_right h ha.independent,hz 1 2,hz 2 0,hz 0 1]
  simp only [sub_self,add_zero]

theorem kappa_other_extract (h : Law a b c) (ha : LinearIndependent F A)
    (ht : ∀ T ∈ collection (Vec 8 F) A, kappa A a b c T S = 0) (i j : Three) :
    partner (values A S i) (A j) = partner (values A S j) (A i) := by
  apply cyc_pair_eq.mpr
  intro w
  have he (s : Three) := ht _ (show assemble A (Pi.single s w) ∈ collection (Vec 8 F) A from ⟨_,rfl⟩)
  simp only [kappa_right h ha,values_assemble ha] at he
  have hz (x y : Vec 8 F) : cyc x y 0 = 0 := map_zero (cycForm x y)
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he 2
  simp [hz,sub_eq_zero] at h₀ h₁ h₂
  fin_cases i <;> fin_cases j <;> first | rfl | exact h₀ | exact h₁ | exact h₂ | exact h₀.symm | exact h₁.symm | exact h₂.symm

theorem kappa_other_zero (h : Law a b c) (ha : BasisOn W A) (hd : finrank F W = 3) :
    (∀ T ∈ collection (Vec 8 F) A, kappa A a b c T S = 0) ↔
      Aligned W (unpack A S) LinearMap.id := by
  refine ⟨fun ht => ?_,fun hl T _ => hl.vanish_right h ha T⟩
  have he := kappa_other_extract h ha.independent ht
  simp only [values_unpack ha.independent] at he
  exact fun u v hu hv =>
    ha.symmetric (R := (partnerBi F).compl₁₂ (unpack A S) LinearMap.id) hd he _ hu _ hv

end Triality

end
end OctonionRank.RankTwenty.Hilbert
