module

public import OctonionRank.RankTwenty.MapKappa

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

theorem BasisOn.symmetric (ha : BasisOn W A) (hd : finrank F W = 3)
    {R : Vec 8 F →ₗ[F] Vec 8 F →ₗ[F] E}
    (he : ∀ i j, R (A i) (A j) = R (A j) (A i)) : ∀ u ∈ W, ∀ v ∈ W, R u v = R v u := by
  intro u hu v hv
  exact ha.eq_on (f := R.flip v) (g := R v) hd
    (fun i => ha.eq_on (f := R (A i)) (g := R.flip (A i)) hd (he i) _ hv) _ hu

theorem kappa_zero (h : Law a b c) (ha : BasisOn W A) (hd : finrank F W = 3) :
    (∀ S ∈ collection (Vec 8 F) A, kappa A a b c T S = 0) ↔
      Aligned W LinearMap.id (unpack A T) := by
  refine ⟨fun ht => ?_,fun hl S _ => hl.vanish h ha S⟩
  have he := kappa_extract h ha.independent ht
  simp only [values_unpack ha.independent] at he
  exact fun u v hu hv =>
    ha.symmetric (R := (partnerBi F).compl₁₂ LinearMap.id (unpack A T)) hd he _ hu _ hv

theorem kappa_radical (h : Law a b c) (ha : BasisOn W A) (hd : finrank F W = 3) :
    T ∈ radicalB W A ↔ T ∈ collection (Vec 8 F) A ∧
      ∀ S ∈ collection (Vec 8 F) A, kappa A a b c T S = 0 := by
  rw [mem_radicalB,kappa_zero h ha hd]

theorem kappa_regular {A : X → Three → Vec 8 F} {Y : X → Space F} {m : Three → Γ}
    (hA : ∀ t, Adapted B t Y A m) (a b c : Factors F) :
    PairRegular (E := Maps F) (V := Maps F) B (fun t => kappa (A t) a b c)
      (allMaps (Vec 8 F) A) (allMaps (Vec 8 F) A) (total m) := by
  intro o g k T S hT hS
  simp only [kappa_apply]
  apply Reg.sum_fn
  intro i _
  have hp := (hA o).to_section ((regularMap_const B Y (a i)).atPoint o)
  have hq : (fun t => pushPack (b i) (T t)) ∈ fibers B (allMaps F A) o g :=
    ⟨hT.1.linear (pushPack (b i)),hT.2.mono fun _ ht => push_mem _ ht⟩
  have hr : (fun t => pushPack (c i) (S t)) ∈ fibers B (allMaps F A) o k :=
    ⟨hS.1.linear (pushPack (c i)),hS.2.mono fun _ ht => push_mem _ ht⟩
  rw [show g+k-total m=total m+0+g+k-(total m+total m) by abel]
  exact (hA o).volume hp hq hr

end Triality

end
end OctonionRank.RankTwenty.Hilbert
