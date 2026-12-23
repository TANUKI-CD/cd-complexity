module

public import OctonionRank.RankTwenty.RowAssembly

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ} {S : Set X} {o : X}
  {g h k r e : Γ} {d : Three → Γ} {j : Three}
  {P Q : System B (Vec 3 F)} {s : X → Cols F} {u v w z : X → Vec 3 F}

variable {A : X → Three → Vec 8 F} {Y : X → Space F} {m : Three → Γ}
  {T : X → Maps F}

variable {U : X → Maps F} {a b c : Factors F}

open TwoStep


theorem column_forms {A : Three → Vec 8 F} (ha : LinearIndependent F A)
    (T U : Maps F) (a b c : Factors F) (i : Labels) :
    columnsAt A T U a b c i =
      ![a i ∘ A,(b i).comp (unpack A T) ∘ A,(c i).comp (unpack A U) ∘ A] := by
  rw [columnsAt,values_pack ha,values_push,values_push,
    show values A T = unpack A T ∘ A from funext (values_unpack ha T),
    show values A U = unpack A U ∘ A from funext (values_unpack ha U)]
  rfl

def matchesAt (Y : X → Space F) (A : X → Three → Vec 8 F) (T U : X → Maps F)
    (a b c : Factors F) (S : Set X) : Set X :=
  {y | y ∈ S ∧ Full (Y y) (unpack (A y) (T y)) (unpack (A y) (U y)) a b c}

namespace RowData
variable (hD : RowData B Y A T U S m d k)
include hD

theorem contractions (a b c : Factors F) (r : Γ) (y : X) (hy : y ∈ S)
    (hn : y ∉ matchesAt Y A T U a b c S) :
    (complex B A T U a b c d r k).Contracts S y 0 k := by
  by_contra he
  apply hn
  obtain ⟨ha,hd⟩ := Cone.at_point (hD.adapted y).basis
  refine ⟨hy,short_triple ha hd fun i => ?_⟩
  rw [← column_forms ha.independent]
  by_contra hh
  have hc := (hD.adapted y).diagram_contracts (hD.cols a b c i y) hh r
  rw [hD.period] at hc
  exact he (nineteen_contracts (C := singleRow B A T U a b c d r) (j := i) hc)

theorem closed (r : Γ) (he : ∀ y ∈ S, kappa (A y) a b c (T y) (U y) = 0) :
    (complex B A T U a b c d r k).Closed S 0 k :=
  ⟨hD.homog a b c r,(complex_square B A T U a b c d r k S).restrict (Set.Subset.refl S) he⟩

theorem supported (r : Γ) (hs : B.Closed S) (he : ∀ y ∈ S, kappa (A y) a b c (T y) (U y) = 0) :
    let C := complex B A T U a b c d r k
    let M := matchesAt Y A T U a b c S
    (C.cycles S).Supported (C.boundaries S k) M ∧
    (C.flip.cycles S).Supported (C.flip.boundaries S 0) M := by
  have h := hD.closed r he
  exact ⟨h.supported hs (hD.contractions a b c r),
    h.flip.supported hs fun y hy hn => (hD.contractions a b c r y hy hn).flip⟩

end RowData

end Triality

end
end OctonionRank.RankTwenty.Hilbert
