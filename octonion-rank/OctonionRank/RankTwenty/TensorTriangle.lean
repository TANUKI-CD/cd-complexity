module

public import OctonionRank.RankTwenty.TensorFrame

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

structure Upper (q : I → ℤ) (a : I → ρ → F) (l : I → Module.Dual F (ρ → F)) : Prop where
  entry : ∀ i j, q j ≤ q i → l i (a j) = if i = j then 1 else 0

namespace Upper
variable (ha : Upper q a l) (ht : ∀ r, ∑ i, m i r • a i = r)

include ha ht

theorem coeff (hh : ∀ i, q j < q i → Tensor.read E (m i) b = 0) :
    Tensor.read E (l j) b = Tensor.read E (m j) b := by
  have he := congrArg (Tensor.read E (l j)) (Tensor.pure_total ht b)
  rw [map_sum] at he
  rw [← he,Finset.sum_eq_single j]
  · rw [Tensor.read_pure,ha.entry _ _ le_rfl,ite_eq_left rfl,one_smul]
  · intro i _ hi
    rw [Tensor.read_pure]
    rcases le_or_gt (q i) (q j) with hj|hj
    · rw [ha.entry _ _ hj,ite_eq_right (Ne.symm hi),zero_smul]
    rw [hh _ hj,smul_zero]
  simp

theorem vanish (hs : Down q G)
    (hh : ∀ i ∉ G, Tensor.read E (l i) b = 0) :
    ∀ i ∉ G, Tensor.read E (m i) b = 0 := by
  classical
  let s := Finset.univ.filter fun i => i ∉ G ∧ Tensor.read E (m i) b ≠ 0
  intro i hi
  by_contra hn
  obtain ⟨j,hj,hm⟩ := s.exists_max_image q
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hn⟩⟩
  obtain ⟨_,hj,hj'⟩ := Finset.mem_filter.mp hj
  apply hj'
  rw [← ha.coeff ht,hh _ hj]
  intro k hk
  by_contra he
  exact (hm k (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun h => hj (hs h hk),he⟩)).not_gt hk

theorem top (hs : Down q G) (hm : ∀ i ∈ G, q i ≤ q j)
    (hh : ∀ i ∉ G, Tensor.read E (l i) b = 0) :
    Tensor.read E (l j) b = Tensor.read E (m j) b :=
  ha.coeff ht fun i hi => ha.vanish ht hs hh i (fun he => hi.not_ge (hm i he))

theorem detect (hh : ∀ i, Tensor.read E (l i) b = 0) : b = 0 := by
  have he := ha.vanish ht (G := ∅) (by simp [Down]) (b := b) (fun i _ => hh i)
  have hz (i) : Tensor.read E (m i) b = 0 := he i (by simp)
  have ht' := Tensor.pure_total ht b
  rw [← ht']
  simp [hz,show ∀ r : ρ → F, pureVec r (0:E) = 0 by intro r; funext i; exact smul_zero _]

end Upper

structure FlagFrame (P : System B (ρ → F)) (q : I → ℤ) (d : I → Γ)
    (L : I → X → Module.Dual F (ρ → F)) : Prop where
  frame : ∀ x, ∃ e : LocalFrame P x I, e.deg = d ∧
    ∀ᶠ y in B.near x, Upper q (fun i => e.col i y) (fun i => L i y)

def LineFactors (P : System B (ρ → F)) (d : I → Γ) :=
  ∃ q L, FlagFrame P q d L

omit [Fintype ρ] [DecidableEq ρ] in
theorem LineFactors.free (h : LineFactors P d) : P.LocallyFree := by
  obtain ⟨_,_,h⟩ := h
  intro x
  obtain ⟨e,_⟩ := h.frame x
  exact ⟨I,inferInstance,⟨e⟩⟩

end
end OctonionRank.RankTwenty.Hilbert
