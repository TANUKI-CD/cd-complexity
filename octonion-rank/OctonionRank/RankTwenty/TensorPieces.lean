module

public import OctonionRank.RankTwenty.TensorTriangle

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
variable {I : Type} [Fintype I] [DecidableEq I] [Fintype ρ] [DecidableEq ρ]
    {d : I → Γ} {q : I → ℤ} {G : Finset I} {j : I}
    {a : I → ρ → F} {l m : I → Module.Dual F (ρ → F)}
    {b : ρ → E}

variable {L : I → X → Module.Dual F (ρ → F)}

def columns (P : System B (ρ → F)) (Q : System B E)
    (L : I → X → Module.Dual F (ρ → F)) (G : Finset I) : System B (ρ → E) :=
  (P.tensor Q).kernel (fun y => LinearMap.pi fun i => if i ∈ G then 0
    else Tensor.read E (L i y))

omit [Fintype I] in
theorem mem_columns : w ∈ columns P Q L G x g ↔ w ∈ P.tensor Q x g ∧
    ∀ᶠ y in B.near x, ∀ i ∉ G, Tensor.read E (L i y) (w y) = 0 := by
  rw [columns,mem_kernel]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact h.mono fun y hy i hi => by simpa [hi] using congrFun hy i
  intro h
  filter_upwards [h] with y hy
  funext i
  by_cases hi : i ∈ G
  · simp [hi]
  simp [hi,hy]

omit [Fintype I] in
theorem columns_coherent [Finite σ] (hp : P.Coherent) (hq : Q.Coherent)
    (L : I → X → Module.Dual F (ρ → F)) (G : Finset I) :
    (columns P Q L G).Coherent := (hp.tensor hq).kernel _

theorem columns_full (P : System B (ρ → F)) (Q : System B E)
    (L : I → X → Module.Dual F (ρ → F)) : columns P Q L Finset.univ = P.tensor Q := by
  apply System.ext
  intro x g w
  rw [mem_columns]
  simp

omit [Fintype I] in
theorem columns_kernel (P : System B (ρ → F)) (Q : System B E)
    (L : I → X → Module.Dual F (ρ → F)) (G : Finset I) (j : I) :
    (columns P Q L G).kernel (fun y => Tensor.read E (L j y)) =
      columns P Q L (G.erase j) := by
  apply System.ext
  intro x g w
  rw [mem_kernel,mem_columns,mem_columns]
  constructor
  · rintro ⟨⟨hw,h⟩,hh⟩
    refine ⟨hw,(h.and hh).mono fun y hy i hi => ?_⟩
    by_cases he : i = j
    · subst i; exact hy.2
    exact hy.1 i fun hk => hi (Finset.mem_erase.mpr ⟨he,hk⟩)
  rintro ⟨hw,h⟩
  exact ⟨⟨hw,h.mono fun y hy i hi => hy i (fun h => hi (Finset.mem_erase.mp h).2)⟩,
    h.mono fun y hy => hy j (Finset.notMem_erase _ _)⟩

namespace FlagFrame
variable (t₀ : FlagFrame P q d L)
include t₀

theorem columns_empty (Q : System B E) : columns P Q L ∅ = zero B (ρ → E) := by
  refine le_antisymm ?_ (zero_le _)
  intro x g w hw
  obtain ⟨e,_,he⟩ := t₀.frame x
  change w =ᶠ[B.near x] 0
  filter_upwards [he,e.total,(mem_columns.mp hw).2] with y hy ht hh
  exact hy.detect ht fun i => hh _ (by simp)

theorem columns_range (Q : System B E) (hs : Down q G) (hj : j ∈ G)
    (hm : ∀ i ∈ G, q i ≤ q j) :
    (columns P Q L G).range (fun y => Tensor.read E (L j y)) = Q.shift (d j) := by
  apply System.ext
  intro x g u
  obtain ⟨e,hd,he⟩ := t₀.frame x
  rw [System.mem_range,shift_apply,← hd]
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨hw,h'⟩ := mem_columns.mp hw
    apply Q.germ (e.read_tensor j hw)
    filter_upwards [he,e.total,h',h] with y hy ht hh hv
    exact (hy.top ht hs hm hh).symm.trans hv
  intro hu
  have h := pure_mem (e.section_mem j) hu
  rw [add_sub_cancel] at h
  refine ⟨_,mem_columns.mpr ⟨h,?_⟩,?_⟩
  · filter_upwards [he] with y hy i hi
    have hq : q j ≤ q i := le_of_not_gt (fun h => hi (hs hj h))
    rw [pureSec,Tensor.read_pure,hy.entry _ _ hq,ite_eq_right (show i ≠ j by
      rintro rfl; contradiction),zero_smul]
  filter_upwards [he] with y hy
  rw [act_apply,pureSec,Tensor.read_pure,hy.entry _ _ le_rfl,ite_eq_left rfl,one_smul]

end FlagFrame

end
end OctonionRank.RankTwenty.Hilbert
