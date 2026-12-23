module

public import OctonionRank.RankTwenty.TensorIndex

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

omit [Fintype ρ] [DecidableEq ρ] in
theorem LineFactors.shift (hf : LineFactors P d) (g : Γ) :
    LineFactors (P.shift g) (fun i => d i + g) := by
  obtain ⟨q,L,he⟩ := hf
  refine ⟨q,L,⟨fun x => ?_⟩⟩
  obtain ⟨e,rfl,ht⟩ := he.frame x
  refine ⟨⟨_,e.col,e.read,fun i => mem_shift.mpr (e.section_mem i),?_,e.total⟩,rfl,ht⟩
  intro i h u hu
  rw [show h-(e.deg i + g) = h-g-e.deg i by abel]
  exact e.coeff i hu

variable {U : X → Submodule F E} {p : X → E →ₗ[F] (ρ → F)}
    {z : X → (ρ → F) →ₗ[F] E}

omit [Fintype ρ] [DecidableEq ρ] in
theorem HasLines.local_factors (hf : HasLines B U d)
    (hp : ∀ y v, p y (z y v) = v)
    (hz : ∀ y v, z y v ∈ U y) (he : ∀ y v, v ∈ U y → z y (p y v) = v) :
    LineFactors ((fibers B U).range p) d := by
  obtain ⟨q,A,ha,rfl⟩ := hf
  obtain ⟨L,hL⟩ := ha.coordinates
  let read := fun (M : X → E →ₗ[F] (I → F)) (i : I) (y : X) =>
    (LinearMap.proj i).comp ((M y).comp (z y))
  refine ⟨q,read L,⟨fun x => ?_⟩⟩
  obtain ⟨b,hb,ht⟩ := ha.adapt x
  obtain ⟨M,hm,hM⟩ := hb.dual ((Cone.at_point ht).independent (ha.independent x))
  have hmem (i : I) : (fun y => b y i) ∈ fibers B (totalSpace F A) x (d i) := by
    refine ⟨hb i,ht.mono fun y hy => ?_⟩
    rw [totalSpace,← hy.full]
    exact Submodule.subset_span (Set.mem_range_self _)
  refine ⟨⟨d,fun i y => p y (b y i),read M,
    fun i => range_maps _ _ x _ _ (hmem i),?_,?_⟩,rfl,?_⟩
  · intro i g u hu
    obtain ⟨v,hv,hh⟩ := System.mem_range.mp hu
    apply (hm hv.1 i).congr
    filter_upwards [hh,hv.2] with y hy hv'
    change M y (v y) i = M y (z y (u y)) i
    rw [← hy,act_apply,he _ _ hv']
  · filter_upwards [ht,hM] with y hy hh r
    have hi : z y r ∈ Submodule.span F (Set.range (b y)) := by rw [hy.full]; exact hz _ _
    have hv := congrArg (p y) (hh.reconstruct hi)
    rw [map_sum,hp] at hv
    simp only [map_smul] at hv
    exact hv
  have hi : ∀ᶠ y in B.near x, ∀ i, b y i ∈ totalSpace F A y :=
    eventually_all.mpr fun i => (hmem i).2
  filter_upwards [ht,hi] with y hy hi
  refine ⟨fun i j h => ?_⟩
  change L y (z y (p y (b y j))) i = _
  rw [he _ _ (hi j)]
  have hh := (hL y).outside (hy j) (i := i) (not_lt.mpr h)
  rw [map_sub,Pi.sub_apply,sub_eq_zero,(hL y).single] at hh
  exact hh

def diagonal (B : Cone F Γ X σ) (d : I → Γ) : System B (I → F) where
  atGrade x g := {
    carrier := {f | ∀ i, Reg B x (g-d i) (fun y => f y i)}
    zero_mem' := fun _ => reg_zero
    add_mem' := fun hf hg i => (hf i).add (hg i)
    smul_mem' := fun r _ hf i => (hf i).scale r }
  scale := by
    intro x g h f v hf hv i
    rw [show g+h-d i = h+(g-d i) by abel]
    exact hf.mul (hv i)
  germ := fun hu he i => (hu i).congr (he.mono fun _ h => congrFun h i)

omit [Fintype I] [DecidableEq I] in
theorem mem_diagonal {v : X → I → F} :
    v ∈ diagonal B d x g ↔ ∀ i, Reg B x (g-d i) (fun y => v y i) := Iff.rfl

omit [Fintype I] in
theorem diagonal_mem (B : Cone F Γ X σ) (d : I → Γ) (x : X) (j : I) :
    (fun _ => Pi.single j 1) ∈ diagonal B d x (d j) := by
  intro i
  by_cases h : i = j
  · subst i
    simp only [Pi.single_eq_same,sub_self]
    exact reg_one
  simp only [Pi.single_eq_of_ne h]
  exact reg_zero

theorem diagonal_factors (B : Cone F Γ X σ) (d : I → Γ) :
    LineFactors (diagonal B d) d := by
  let L := fun i (_ : X) => (LinearMap.proj i : Module.Dual F (I → F))
  refine ⟨fun _ => 0,L,⟨fun x =>
    ⟨⟨d,fun j _ => Pi.single j 1,L,diagonal_mem B d x,fun i _ _ h => h i,?_⟩,rfl,?_⟩⟩⟩
  · exact Eventually.of_forall fun y v => by
      funext i; simp [L,Finset.sum_apply,Pi.single_apply]
  exact Eventually.of_forall fun y => ⟨fun i j _ => by simp [L,Pi.single_apply]⟩

theorem diagonal_coherent (B : Cone F Γ X σ) (d : I → Γ) :
    (diagonal B d).Coherent := by
  let G := Set.range (fun j => (d j,fun _ : X => (Pi.single j 1 : I → F)))
  have he : System.span B G = diagonal B d := by
    refine le_antisymm (span_le.mpr ?_) ?_
    · rintro x _ ⟨j,rfl⟩; exact diagonal_mem _ _ _ _
    intro x g v hv
    have hh : v = ∑ j, (fun y => v y j) • (fun _ : X => (Pi.single j 1 : I → F)) := by
      funext y i; simp [Finset.sum_apply,Pi.single_apply]
    rw [hh]
    refine Submodule.sum_mem _ fun j _ => ?_
    have ht := (System.span B G).scale (mem_diagonal.mp hv j)
      (span_mem (S := G) (g := d j) (u := fun _ => Pi.single j 1) ⟨j,rfl⟩ x)
    rw [add_sub_cancel] at ht
    exact ht
  rw [← he]
  exact span_coherent (Set.finite_range _)

end
end OctonionRank.RankTwenty.Hilbert
