module

public import OctonionRank.RankTwenty.VectorCharacter

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter Hilbert.System
variable {Y H ρ : Type*} [AddCommGroup H] [Module F H] {φ : Y → X} {w : X → V}
variable {U W : X → Submodule F E} {A : X → Submodule F V} {r s : ℕ}


variable {τ : Type*} {q : ρ → ℤ} {D : ρ → Degrees ι} {a b : X → ρ → E} {G : Finset ρ} {j : ρ}
variable [Finite ι] [Finite σ] [IsAlgClosed F] [FiniteDimensional F E]

omit [Finite ι] [Finite σ] [IsAlgClosed F] [FiniteDimensional F E] [DecidableEq ι] in
theorem filtered_const (B : Cone F (Degrees ι) X σ) {a : ρ → E}
    (ha : LinearIndependent F a) :
    Filtered B (fun _ => 0) (fun _ => 0) (fun _ => a) := by
  refine ⟨fun _ => ha,fun _ => ⟨fun _ => a,fun _ => RegV.const _,?_⟩⟩
  exact Eventually.of_forall fun y i => by rw [sub_self]; exact Submodule.zero_mem _

theorem const_chi (hb : B.Complete) (P : Submodule F E) :
    (fibers B (fun _ => P)).chi = twist (finrank F P) B.polyIndex := by
  obtain ⟨e,he,hi⟩ := independent_basis P rfl
  have hh := (filtered_const B he).chi hb
  have hx : totalSpace F (fun _ : X => e) = fun _ => P :=
    funext fun _ => span_of_rank he hi le_rfl
  rw [hx] at hh
  simpa using hh

theorem Filtered.constant [Fintype ρ] (p : Filtered B q D a) (hb : B.Complete)
    (P : Submodule F E) (hP : ∀ x, totalSpace F a x = P) (he : finrank F P = r) :
    project B.polyIndex (∑ j, t (D j)) = r := by
  have hh := p.chi hb
  rw [funext hP,const_chi hb,he] at hh
  rw [← map_natCast (project B.polyIndex),project_twist,hh]

theorem Filtered.full [Fintype ρ] (p : Filtered B q D a) (hb : B.Complete)
    (he : finrank F E = Fintype.card ρ) :
    project B.polyIndex (∑ j, t (D j)) = Fintype.card ρ := by
  refine p.constant hb ⊤ (fun y => Submodule.eq_of_le_of_finrank_le le_top ?_) (by simpa)
  rw [finrank_top,p.dim,he]

omit [Finite σ] [IsAlgClosed F] [FiniteDimensional F E] in
theorem Filtered.family [Fintype ρ] (p : Filtered B q D a) (hb : B.Complete) :
    Family B (totalSpace F a) (Fintype.card ρ) := by
  refine ⟨p.dim,fun x e he => ?_⟩
  obtain ⟨b,hb',ht⟩ := p.adapt x
  change e ∈ Submodule.span F (Set.range (a x)) at he
  rw [← (Cone.at_point ht).full] at he
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp he
  choose f hf he using fun i => hb.unit x (0 - D i)
  let m := fun y i => c i * f i y
  have h : ∀ i, Reg B x (0-D i) (fun y => m y i) := fun i => (hf i).scale (c i)
  have hr := hb'.lincomb (b := m) h
  refine ⟨_,⟨hr,?_⟩,?_⟩
  · filter_upwards [ht] with y hy
    rw [totalSpace,← hy.full]
    exact (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨_,rfl⟩
  simp [m,he]

end
end OctonionRank.RankTwenty.Hilbert
