module

public import OctonionRank.RankTwenty.SectionSends

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Numerical
variable {X ρ κ τ : Type*} {B : Cone F Γ X σ}
    {x : X} {g h k : Γ} {P : System B (ρ → F)} {Q : System B E}
    {r : X → ρ → F} {u : X → E} {w : X → ρ → E}


open Hilbert.System
variable {S : Set X}
  {R : System B (κ → F)} {W : System B V}
  {a : X → (ρ → F) →ₗ[F] (κ → F)} {b : X → E →ₗ[F] V}

theorem System.pure_mask_left (S : Set X) (r : X → ρ → F) (u : X → E) :
    pureSec (act (mask (F := F) S (ρ → F)) r) u =
      act (mask (F := F) S (ρ → E)) (pureSec r u) := by
  funext y i
  by_cases hy : y ∈ S <;> simp [pureSec,pureVec,hy]

theorem System.tensor_trim_left (P : System B (ρ → F)) (Q : System B E) (S : Set X) :
    (P.tensor Q).trim S = (P.trim S).tensor Q := by
  refine le_antisymm (range_le.mpr ?_) (tensor_le ?_)
  · intro x g w hw
    let M := (P.trim S).tensor Q x g
    apply tensor_induction (D := fun v => act (mask (F := F) S (ρ → E)) v ∈ M) hw
    · rintro a b rfl r hr u hu
      rw [← pure_mask_left]
      exact pure_mem (trim_mem hr) hu
    · rw [map_zero]; exact M.zero_mem
    · intro u v hu hv
      rw [map_add]; exact M.add_mem hu hv
    · intro c u hu
      rw [map_smul]; exact M.smul_mem _ hu
    exact fun _ _ hu he => ((P.trim S).tensor Q).germ hu (act_local _ he)
  intro x g h r hr u hu
  obtain ⟨v,hv,he⟩ := System.mem_range.mp hr
  have hh := trim_mem (S := S) (pure_mem hv hu)
  rw [← pure_mask_left] at hh
  exact ((P.tensor Q).trim S).germ hh (he.mono fun y hy => congrArg (fun z => pureVec z (u y)) hy)

theorem System.tensor_trim_both (P : System B (ρ → F)) (Q : System B E) (S : Set X) :
    (P.tensor Q).trim S = (P.trim S).tensor (Q.trim S) := by
  rw [← tensor_trim,← tensor_trim_left,trim_trim _ (Set.Subset.refl S)]

variable [Fintype ρ] [DecidableEq ρ]

theorem Sends.tensor (ha : Sends P R x g a) (hb : Sends Q W x h b) :
    Sends (P.tensor Q) (R.tensor W) x (g+h) (fun y => Tensor.lift (a y) (b y)) := by
  intro d w hw
  let M := (R.tensor W) x (d+(g+h))
  let L := fun y => Tensor.lift (a y) (b y)
  apply tensor_induction (D := fun v => act L v ∈ M) hw
  · rintro j k rfl r hr u hu
    have he : act L (pureSec r u) = pureSec (act a r) (act b u) :=
      funext fun y => Tensor.lift_pure (a y) (b y) (r y) (u y)
    rw [he]
    dsimp only [M]
    rw [show j+k+(g+h)=(j+g)+(k+h) by abel]
    exact pure_mem (ha hr) (hb hu)
  · rw [map_zero]; exact M.zero_mem
  · intro u v hu hv
    rw [map_add]; exact M.add_mem hu hv
  · intro c u hu
    rw [map_smul]; exact M.smul_mem _ hu
  exact fun _ _ hu he => (R.tensor W).germ hu (act_local _ he)

theorem Sends.tensor_trim (ha : Sends (P.trim S) (R.trim S) x g a)
    (hb : Sends (Q.trim S) (W.trim S) x h b) :
    Sends ((P.tensor Q).trim S) ((R.tensor W).trim S) x (g+h) (fun y => Tensor.lift (a y) (b y)) := by
  rw [tensor_trim_both,tensor_trim_both]
  exact ha.tensor hb

end
end OctonionRank.RankTwenty.Hilbert
