module

public import OctonionRank.RankTwenty.SectionSpan

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {A : Action F Γ E σ} {M N L : Pieces F Γ E} {g h : Γ} {x y : E} {i : σ}


variable {D : Action F Γ V σ} {P : Pieces F Γ V} {φ : E →ₗ[F] V}

def push (φ : E →ₗ[F] V) (M : Pieces F Γ E) : Pieces F Γ V :=
  fun g => (M g).map φ

def pull (φ : E →ₗ[F] V) (P : Pieces F Γ V) : Pieces F Γ E :=
  fun g => (P g).comap φ

def null (φ : E →ₗ[F] V) (M : Pieces F Γ E) : Pieces F Γ E :=
  fun g => M g ⊓ φ.ker

structure Intertwine (A : Action F Γ E σ) (D : Action F Γ V σ) (φ : E →ₗ[F] V) : Prop where
  same : ∀ i, A.weight i = D.weight i
  comm : ∀ i x, φ (A.op i x) = D.op i (φ x)

theorem Stable.push (hm : Stable A M) (hφ : Intertwine A D φ) :
    Stable D (push φ M) := by
  rintro i g _ ⟨u,hu,rfl⟩
  rw [← hφ.same]
  exact ⟨_,hm i g u hu,hφ.comm i u⟩

theorem Stable.pull (hp : Stable D P) (hφ : Intertwine A D φ) :
    Stable A (pull φ P) := by
  intro i g u hu
  change φ (A.op i u) ∈ P _
  rw [hφ.comm,hφ.same]
  exact hp _ _ _ hu

theorem Stable.null (hm : Stable A M) (hφ : Intertwine A D φ) :
    Stable A (null φ M) := by
  intro i g u hu
  refine ⟨hm _ _ _ hu.1,?_⟩
  change φ (A.op i u) = 0
  rw [hφ.comm,show φ u = 0 from hu.2,map_zero]

theorem FinGen.push (hm : FinGen A M) (hφ : Intertwine A D φ) :
    FinGen D (push φ M) := by
  obtain ⟨S,hs,hi,hl⟩ := hm.finite
  let e : Γ × E → Γ × V := fun p => (p.1,φ p.2)
  refine ⟨hm.stable.push hφ,e '' S,hs.image _,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,hi p hp,rfl⟩
  have hh : M ≤ pull φ (Generated D (e '' S)) :=
    hl.trans (generated_le ((generated_stable _ _).pull hφ) fun p hp =>
      generated_of (Set.mem_image_of_mem e hp))
  rintro g _ ⟨u,hu,rfl⟩
  exact hh g hu

theorem FinGen.null [Finite σ] (hm : FinGen A M) (hφ : Intertwine A D φ) :
    FinGen A (null φ M) := hm.sub (hm.stable.null hφ) fun _ => inf_le_left

theorem FinGen.rank [Finite σ] (hm : FinGen A M) (hp : Positive A)
    (φ : E →ₗ[F] V) (g : Γ) : size (Hilbert.push φ M) g + size (Hilbert.null φ M) g = size M g := by
  let _ := hm.dim hp g
  unfold size Hilbert.push Hilbert.null
  rw [← Nat.cast_add, sub_rank]

def move (g : Γ) (M : Pieces F Γ E) : Pieces F Γ E := fun h => M (h-g)

theorem Stable.move (hm : Stable A M) (g : Γ) : Stable A (move g M) := by
  intro i h u hu
  unfold Hilbert.move
  rw [show h + A.weight i - g = h-g+A.weight i by abel]
  exact hm i _ _ hu

theorem FinGen.move (hm : FinGen A M) (g : Γ) : FinGen A (move g M) := by
  obtain ⟨S,hs,hi,hl⟩ := hm.finite
  let e : Γ × E → Γ × E := fun p => (p.1+g,p.2)
  refine ⟨hm.stable.move g,e '' S,hs.image _,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    simpa [e,Hilbert.move] using hi p hp
  have hh : M ≤ Hilbert.move (-g) (Generated A (e '' S)) := by
    refine hl.trans (generated_le ((generated_stable _ _).move _) ?_)
    intro p hp
    rw [Hilbert.move,sub_neg_eq_add]
    exact generated_of (Set.mem_image_of_mem e hp)
  intro h u hu
  have hk := hh (h-g) hu
  rwa [Hilbert.move,sub_neg_eq_add,sub_add_cancel] at hk

end
end OctonionRank.RankTwenty.Hilbert
