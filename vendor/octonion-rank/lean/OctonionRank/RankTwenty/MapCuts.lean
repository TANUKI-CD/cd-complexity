module

public import OctonionRank.RankTwenty.TestAlternating

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X Y ι ρ : Type*} {B : Cone F (Degrees ι) X σ}
  {p q r : X → Vec 8 F} {W U V : X → Space F}
  {x y z u v w d : Degrees ι} {o : X}

variable {A : X → Three → Vec 8 F} {L M : X → Map8 F} {e : Degrees ι}
open CyclicTest

def universalD (x z u v w : Γ) (i : Three × Fin 8) := triple u v w i.1 + (0:Γ) + -(x+z)
def normalD (x z u v w : Γ) (i : Three × Right) :=
  triple u v w i.1 + second x z u v w i.2 + -(x+z)
def skewD (x z u v w : Γ) (i : PairLT Three) :=
  triple u v w i.1.1 + triple u v w i.1.2 + (-(x+z)-z)
def symD (x z u v w : Γ) (i : PairLE Three) :=
  triple u v w i.1.1 + triple u v w i.1.2 + (-(x+z)-z)
def pointD (x z u v w : Γ) (i : Three × Unit) :=
  triple u v w i.1 + (0:Γ) + (-(x+z)-x)

theorem full_lines [DecidableEq ι] [FiniteDimensional F E] {n : ℕ} (B : Cone F (Degrees ι) X σ)
    (h : finrank F E = n) :
    HasLines B (fun _ => (⊤ : Submodule F E)) (fun _ : Fin n => 0) := by
  let a := finBasisOfFinrankEq F E h
  exact ⟨_,_,filtered_const B a.linearIndependent,funext fun _ => a.span_eq⟩

theorem zero_into (ha : BasisOn (W o) (A o))
    (T : Maps F) :
    T ∈ (⊥ : Submodule F (Maps F)) ↔ T ∈ allMaps (Vec 8 F) A o ∧
      VanishOn (W o) ⊤ (mapPair A (fun _ => zornPolarForm) o T) := by
  rw [Submodule.mem_bot]
  constructor
  · rintro rfl
    exact ⟨Submodule.zero_mem _,by rw [map_zero]; exact fun _ _ _ _ => rfl⟩
  rintro ⟨ht,he⟩
  by_contra hn
  obtain ⟨v,hv,hv'⟩ := (ha.nonzero ht).mp hn
  obtain ⟨w,hw⟩ := exists_polar_eq_one hv'
  exact one_ne_zero (hw.symm.trans (he v hv w trivial))


namespace Volume
variable (h : Volume B W A p q x z u v w)
include h

theorem full_cuts [DecidableEq ι] :
    ∃ l, Enumerates l (universalD x z u v w) ∧
      Cuts B (allMaps (Vec 8 F) A) (fun _ => ⊥) l := by
  have h₈ : finrank F (Vec 8 F) = 8 := by rw [finrank_fintype_fun_eq_card,Fintype.card_fin]
  exact (h.polar_test (fun _ => ⊤)).rectangle h.geometry.lines (full_lines B h₈)
    (fun t => zero_into (h.basis t))

theorem normal_cuts :
    ∃ l, Enumerates l (normalD x z u v w) ∧
      Cuts B (allMaps (Vec 8 F) A) (intoBundle W A (prevKernel ∘ q)) l := by
  apply (h.polar_test (prevKernel ∘ q)).rectangle h.geometry.lines h.geometry.flagB
  intro t T
  rw [intoBundle,mem_into]
  apply and_congr_right
  intro _
  have he := (prev_singular (h.flag t).last.1).perp_eq (prev_dim (h.flag t).last)
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  change unpack (A t) T a ∈ prevKernel (q t) ↔ ∀ b ∈ prevKernel (q t), zornPolar (unpack (A t) T a) b = 0
  conv_lhs => rw [← he,mem_perp]
  exact forall_congr' fun b => forall_congr' fun _ => by rw [zornPolar_symm b]

theorem skew_cuts (h₂ : (2:F) ≠ 0) :
    ∃ l, Enumerates l (skewD x z u v w) ∧
      Cuts B (intoBundle W A (prevKernel ∘ q)) (radicals W A) l := by
  apply h.right_test.alternating h.geometry.lines
  intro t T
  rw [radicals,mem_radicalB,intoBundle,mem_into,align_iff (h.flag t) h₂,← and_assoc]
  rfl

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
