module

public import OctonionRank.RankTwenty.GradedNoether

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {A : Action F Γ E σ} {M N L : Pieces F Γ E} {g h : Γ} {x y : E} {i : σ}


namespace Action

def count (A : Action F Γ E σ) (w : List σ) : Γ := (w.map A.weight).sum

def word (A : Action F Γ E σ) : List σ → E →ₗ[F] E
  | [] => LinearMap.id
  | i::w => A.op i ∘ₗ A.word w

@[simp] theorem count_nil (A : Action F Γ E σ) : A.count [] = 0 := rfl

@[simp] theorem count_cons (A : Action F Γ E σ) (i : σ) (w : List σ) :
    A.count (i :: w) = A.weight i + A.count w := rfl

@[simp] theorem count_append (A : Action F Γ E σ) (v w : List σ) :
    A.count (v ++ w) = A.count v + A.count w := by simp [count]

section
omit [AddCommGroup Γ]

@[simp] theorem word_nil (A : Action F Γ E σ) (x : E) : A.word [] x = x := rfl

@[simp] theorem word_cons (A : Action F Γ E σ) (i : σ) (w : List σ) (x : E) :
    A.word (i :: w) x = A.op i (A.word w x) := rfl

@[simp] theorem word_append (A : Action F Γ E σ) (v w : List σ) (x : E) :
    A.word (v ++ w) x = A.word v (A.word w x) := by
  induction v with
  | nil => rfl
  | cons i l ih => simp [ih]

theorem comm_word (A : Action F Γ E σ) (i : σ) (w : List σ) (x : E) :
    A.op i (A.word w x) = A.word w (A.op i x) := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [word_cons,word_cons,A.comm,ih]

end

def seeds (A : Action F Γ E σ) (S : Set (Γ × E)) (g : Γ) : Set E :=
  {y | ∃ p ∈ S, ∃ w : List σ, p.1 + A.count w = g ∧ A.word w p.2 = y}

end Action

theorem Stable.word (hm : Stable A M) (hx : x ∈ M g) (w : List σ) :
    A.word w x ∈ M (g + A.count w) := by
  induction w with
  | nil => simpa
  | cons i w ih =>
    rw [Action.word_cons,Action.count_cons,add_comm (A.weight i),← add_assoc]
    exact hm _ _ _ ih

theorem pieces_span (A : Action F Γ E σ) (S : Set (Γ × E)) (g : Γ) :
    Generated A S g = Submodule.span F (A.seeds S g) := by
  apply le_antisymm
  · intro x hx
    refine generated_induction (P := fun g x => x ∈ Submodule.span F (A.seeds S g)) hx
      ?_ (fun _ => Submodule.zero_mem _) (fun _ _ _ => Submodule.add_mem _)
      (fun _ r _ => Submodule.smul_mem _ r) ?_
    · intro g x hx
      exact Submodule.subset_span ⟨(g,x),hx,[],by simp⟩
    · intro i h y hy
      apply Submodule.span_induction (p := fun y _ =>
        A.op i y ∈ Submodule.span F (A.seeds S (h+A.weight i))) _ _ _ _ hy
      · rintro _ ⟨p,hp,w,rfl,rfl⟩
        exact Submodule.subset_span ⟨p,hp,i::w,by simp [add_assoc,add_comm],rfl⟩
      · simp
      · intro u v _ _ hu hv
        rw [map_add]
        exact Submodule.add_mem _ hu hv
      intro r u _ hu
      rw [map_smul]
      exact Submodule.smul_mem _ _ hu
  rw [Submodule.span_le]
  rintro _ ⟨p,hp,w,rfl,rfl⟩
  exact (generated_stable A S).word (generated_includes A S p hp) w

theorem finite_lists [Finite σ] (n : ℕ) : Set.Finite {w : List σ | w.length ≤ n} := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List σ)).subset
    simp
  | succ n ih =>
    let t := {w : List σ | w.length ≤ n}
    have hh : Set.Finite (⋃ i : σ, List.cons i '' t) :=
      Set.finite_iUnion fun _ => ih.image _
    apply (hh.insert []).subset
    rintro (_|⟨i,w⟩) hw
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i,w,by simpa [t] using hw,rfl⟩)

end
end OctonionRank.RankTwenty.Hilbert
