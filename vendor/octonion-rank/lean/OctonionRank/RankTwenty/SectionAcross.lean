module

public import OctonionRank.RankTwenty.InduceRows

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
variable {X Y τ Δ ρ : Type*} [AddCommGroup Δ]
  {B : Cone F Γ X σ} {D : Cone F Δ Y τ} {φ : Y → X} {K : Γ →+ Δ}
  {P Q : System B E} {R U : System D E}
  {a b : Γ} {d s r : Δ} {g : Γ} {y : Y}
  {L M : Y → Module.End F E}

def across (φ : Y → X) (L : Y → Module.End F E) : (X → E) →ₗ[F] (Y → E) :=
  (act L).comp (onPart F φ)

theorem across_apply (φ : Y → X) (L : Y → Module.End F E) (u : X → E) (y : Y) :
    across φ L u y = L y (u (φ y)) := rfl

def Pulls (φ : Y → X) (K : Γ →+ Δ) (s : Δ) (L : Y → Module.End F E)
    (P : System B E) (R : System D E) :=
  ∀ ⦃y g u⦄, u ∈ P (φ y) g → across φ L u ∈ R y (K g-s)

def ContinuousOnCone (B : Cone F Γ X σ) (D : Cone F Δ Y τ) (φ : Y → X) :=
  ∀ y, Tendsto φ (D.near y) (B.near (φ y))

namespace Pulls

theorem shift (hp : Pulls φ K s L P R) (a : Γ) (d : Δ) :
    Pulls φ K (s+K a-d) L (P.shift a) (R.shift d) := by
  intro y g u hu
  rw [shift_apply,show K g - (s+K a-d) - d = K (g-a) - s by rw [map_sub]; abel]
  exact hp hu

theorem shift_same (hp : Pulls φ K s L P R) (he : K a = d) :
    Pulls φ K s L (P.shift a) (R.shift d) := by
  simpa only [he,add_sub_cancel_right] using hp.shift a d

theorem prod {A : System B V} {Z : System D V} {N : Y → Module.End F V}
    (hp : Pulls φ K s L P R) (ha : Pulls φ K s N A Z) :
    Pulls φ K s (fun y => (L y).prodMap (N y)) (P.prod A) (R.prod Z) :=
  fun _ _ _ hu => ⟨hp hu.1,ha hu.2⟩

theorem retag (hp : Pulls φ K s L P R) (he : s = d) :
    Pulls φ K d L P R := he ▸ hp

theorem tensor [Fintype ρ] [DecidableEq ρ] {A : System B (ρ → F)} {Z : System D (ρ → F)}
    {N : Y → Module.End F (ρ → F)}
    (ha : Pulls φ K d N A Z) (hp : Pulls φ K s L P R) (hc : ContinuousOnCone B D φ) :
    Pulls φ K (d+s) (fun y => Tensor.lift (N y) (L y)) (A.tensor P) (Z.tensor R) := by
  intro y g w hw
  let J := fun y => Tensor.lift (N y) (L y)
  let M := (Z.tensor R) y (K g-(d+s))
  refine tensor_induction (D := fun u => across φ J u ∈ M) hw ?_
    (by rw [map_zero]; exact M.zero_mem)
    (fun u v hu hv => by rw [map_add]; exact M.add_mem hu hv)
    (fun c u hu => by rw [map_smul]; exact M.smul_mem _ hu)
    (fun u v hu he => (Z.tensor R).germ hu (act_local J (he.comp_tendsto (hc y))))
  rintro i j hij t ht u hu
  have he : across φ J (pureSec t u) = pureSec (across φ N t) (across φ L u) :=
    funext fun x => Tensor.lift_pure (N x) (L x) _ _
  rw [he]
  have hh := pure_mem (ha ht) (hp hu)
  rwa [show K i-d+(K j-s) = K g-(d+s) by rw [← hij,map_add]; abel] at hh

end Pulls

end
end OctonionRank.RankTwenty.Hilbert
