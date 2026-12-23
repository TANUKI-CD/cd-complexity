module

public import OctonionRank.RankTwenty.GradedChange

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {Δ τ : Type*} [AddCommGroup Δ]
  {A : Action F Γ E σ} {D : Action F Δ E τ}
  {M N L : Pieces F (Γ × Δ) E} {g : Γ} {h : Δ} {u : E}

def Together (A : Action F Γ E σ) (D : Action F Δ E τ) :=
  ∀ i j x, A.op i (D.op j x) = D.op j (A.op i x)

namespace Together

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem symm (c : Together A D) : Together D A := fun _ _ _ => (c _ _ _).symm

def both (c : Together A D) : Action F (Γ × Δ) E (σ ⊕ τ) where
  weight := Sum.elim (fun i => (A.weight i,0)) (fun j => (0,D.weight j))
  op := Sum.elim A.op D.op
  comm := by
    rintro (i|i) (j|j) x
    · exact A.comm _ _ _
    · exact c _ _ _
    · exact c.symm _ _ _
    · exact D.comm _ _ _

omit [AddCommGroup Δ] [AddCommGroup Γ] in
theorem word (c : Together A D) (i : σ) (w : List τ) (x : E) :
    A.op i (D.word w x) = D.word w (A.op i x) := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [Action.word_cons,Action.word_cons,c,ih]

end Together

variable {c : Together A D}

theorem Stable.left (hm : Stable c.both M) (hu : u ∈ M (g,h)) (i : σ) :
    A.op i u ∈ M (g+A.weight i,h) := by
  have := hm (.inl i) _ u hu
  rwa [show (g,h) + c.both.weight (.inl i) = (g+A.weight i,h) by
    change (g+A.weight i,h+0) = _; rw [add_zero]] at this

theorem Stable.right (hm : Stable c.both M) (hu : u ∈ M (g,h)) (j : τ) :
    D.op j u ∈ M (g,h+D.weight j) := by
  have := hm (.inr j) _ u hu
  rwa [show (g,h) + c.both.weight (.inr j) = (g,h+D.weight j) by
    change (g+0,h+D.weight j) = _; rw [add_zero]] at this

theorem stable_both
    (hl : ∀ g h u, u ∈ M (g,h) → ∀ i, A.op i u ∈ M (g+A.weight i,h))
    (hr : ∀ g h u, u ∈ M (g,h) → ∀ j, D.op j u ∈ M (g,h+D.weight j)) :
    Stable c.both M := by
  rintro (i|j) ⟨g,h⟩ u hu
  · change A.op i u ∈ M (g + A.weight i,h+0)
    rw [add_zero]
    exact hl _ _ _ hu _
  change D.op j u ∈ M (g+0,h+D.weight j)
  rw [add_zero]
  exact hr _ _ _ hu _

def flipGrade (M : Pieces F (Γ × Δ) E) : Pieces F (Δ × Γ) E := fun a => M a.swap

theorem Stable.flip (hm : Stable c.both M) : Stable c.symm.both (flipGrade M) :=
  stable_both (fun _ _ _ hu i => hm.right hu i) (fun _ _ _ hu j => hm.left hu j)

theorem FinGen.flip (hm : FinGen c.both M) : FinGen c.symm.both (flipGrade M) := by
  obtain ⟨S,hs,hi,hl⟩ := hm.finite
  let f : (Γ × Δ) × E → (Δ × Γ) × E := fun p => (p.1.swap,p.2)
  refine ⟨hm.stable.flip,f '' S,hs.image _,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact hi p hp
  have hh := hl.trans (generated_le (generated_stable c.symm.both (f '' S)).flip
    (fun _ h => generated_of (Set.mem_image_of_mem _ h)))
  exact fun a _ hx => hh a.swap hx

theorem Fraction.flip (hm : Fraction c.both M N) :
    Fraction c.symm.both (flipGrade M) (flipGrade N) :=
  ⟨hm.top.flip,fun a => hm.sub a.swap,hm.stable.flip⟩

def slice (M : Pieces F (Γ × Δ) E) (h : Δ) : Pieces F Γ E := fun g => M (g,h)

theorem Stable.slice (hm : Stable c.both M) (h : Δ) : Stable A (slice M h) :=
  fun i _ _ hu => hm.left hu i

end
end OctonionRank.RankTwenty.Hilbert
