module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace OctonionRank

open Module

variable {F V L : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup L] [Module F L]

/-- A commuting pair of hidden maps recovers a vector in an output sum of
images of the kernel, under the slice identities used in the quaternion bound. -/
theorem mem_lifted_kernel_sup_of_commute
    (B : V →ₗ[F] L) (C : L →ₗ[F] V) (X Y : L →ₗ[F] L)
    (hComm : Function.Commute X Y) (v w : V)
    (hY : C (Y (B v)) = 0) (hX : C (X (B v)) = C (B w))
    (hv : C (Y (B w)) = v) :
    v ∈ (LinearMap.ker C).map (C.comp X) ⊔ (LinearMap.ker C).map (C.comp Y) := by
  have hp : Y (B v) ∈ LinearMap.ker C := hY
  have hq : X (B v) - B w ∈ LinearMap.ker C := by
    rw [LinearMap.mem_ker, map_sub, hX, sub_self]
  have hleft : C (X (Y (B v))) ∈
      (LinearMap.ker C).map (C.comp X) ⊔ (LinearMap.ker C).map (C.comp Y) :=
    Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨_, hp, rfl⟩)
  have hright : C (Y (X (B v) - B w)) ∈
      (LinearMap.ker C).map (C.comp X) ⊔ (LinearMap.ker C).map (C.comp Y) :=
    Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨_, hq, rfl⟩)
  have h := Submodule.sub_mem _ hleft hright
  rwa [map_sub, map_sub, hComm (B v), sub_sub_cancel, hv] at h

variable [Module.Finite F L]

/-- Dimension count for two lifted slice kernels after removing their common
subspace. The factor of two counts the two rank contributions in the quotient. -/
theorem commutingLift_dimension_bound
    (B : V →ₗ[F] L) (C : L →ₗ[F] V) (X Y : L →ₗ[F] L)
    (hB : Function.Injective B) (hC : Function.Surjective C)
    (V₀ E : Submodule F V) (hDis : Disjoint V₀ E)
    (hK : ∀ v ∈ V₀, C (B v) = 0)
    (hX : ∀ v ∈ V₀, C (X (B v)) ∈ E)
    (hY : ∀ v ∈ V₀, C (Y (B v)) ∈ E)
    (hSpan : V₀ ≤ (LinearMap.ker C).map (C.comp X) ⊔
      (LinearMap.ker C).map (C.comp Y)) :
    3 * finrank F V₀ + 2 * finrank F V ≤ 2 * finrank F L := by
  let Z := LinearMap.ker C
  let B₀ : V₀ →ₗ[F] Z := (B.domRestrict V₀).codRestrict Z fun v => hK v v.2
  have hB₀ : Function.Injective B₀ := by
    intro u v huv
    exact Subtype.ext (hB (congrArg Subtype.val huv))
  let f (A : L →ₗ[F] L) := (E.mkQ.comp (C.comp A)).domRestrict Z
  have hRange (A : L →ₗ[F] L) :
      LinearMap.range (f A) = (Z.map (C.comp A)).map E.mkQ := by
    change LinearMap.range ((E.mkQ.comp (C.comp A)).domRestrict Z) = _
    rw [LinearMap.range_domRestrict, Submodule.map_comp]
  have hSmall (A : L →ₗ[F] L) (hA : ∀ v ∈ V₀, C (A (B v)) ∈ E) :
      finrank F (LinearMap.range (f A)) + finrank F V₀ ≤ finrank F Z := by
    have hIncl : LinearMap.range B₀ ≤ LinearMap.ker (f A) := by
      rintro z ⟨v, rfl⟩
      change E.mkQ (C (A (B v))) = 0
      exact Submodule.Quotient.mk_eq_zero E |>.mpr (hA v v.2)
    have hle := Submodule.finrank_mono hIncl
    rw [LinearMap.finrank_range_of_inj hB₀] at hle
    exact (Nat.add_le_add_left hle _).trans_eq (f A).finrank_range_add_finrank_ker
  have hMap : V₀.map E.mkQ ≤ LinearMap.range (f X) ⊔ LinearMap.range (f Y) := by
    rw [hRange, hRange, ← Submodule.map_sup]
    exact Submodule.map_mono hSpan
  have hEq : finrank F (V₀.map E.mkQ) = finrank F V₀ := by
    have hinj : Function.Injective (E.mkQ.domRestrict V₀) := by
      rw [← LinearMap.ker_eq_bot]
      refine le_antisymm (fun v hv => ?_) bot_le
      have hv' : v.1 ∈ E := by
        exact (Submodule.Quotient.mk_eq_zero E).mp hv
      exact (Submodule.mem_bot F).2 (Subtype.ext (Submodule.disjoint_def.mp hDis v.1 v.2 hv'))
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj hinj
  have hSum := Submodule.finrank_mono hMap
  rw [hEq] at hSum
  have hSup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (f X)) (LinearMap.range (f Y))
  have hLeft := hSmall X hX
  have hRight := hSmall Y hY
  have hZ := C.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hC, finrank_top] at hZ
  change finrank F V + finrank F Z = finrank F L at hZ
  omega

end OctonionRank
