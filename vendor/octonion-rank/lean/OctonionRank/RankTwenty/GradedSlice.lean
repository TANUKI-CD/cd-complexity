module

public import OctonionRank.RankTwenty.GradedBoth

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {Δ τ : Type*} [AddCommGroup Δ]
  {A : Action F Γ E σ} {D : Action F Δ E τ}
  {M N L : Pieces F (Γ × Δ) E} {g : Γ} {h : Δ} {u : E}

variable {c : Together A D}

theorem Stable.right_word (hm : Stable c.both M) (hu : u ∈ M (g,h)) (w : List τ) :
    D.word w u ∈ M (g,h+D.count w) := by
  induction w with
  | nil => simpa
  | cons i w ih =>
    rw [Action.count_cons,add_comm (D.weight i),← add_assoc]
    exact hm.right ih i

def sliceSeeds (D : Action F Δ E τ) (S : Set ((Γ × Δ) × E)) (h : Δ) : Set (Γ × E) :=
  {p | ∃ a ∈ S, ∃ w : List τ, a.1.2+D.count w = h ∧ (a.1.1,D.word w a.2) = p}

omit [AddCommGroup Γ] in
theorem sliceSeeds_finite [Finite τ] {S : Set ((Γ × Δ) × E)}
    (hd : Positive D) (hs : S.Finite) (h : Δ) : (sliceSeeds D S h).Finite := by
  let f : (Γ × Δ) × E → Δ × E := fun a => (a.1.2,a.2)
  refine ((hs.image (fun a => a.1.1)).prod (hd.finite (hs.image f) h)).subset ?_
  rintro _ ⟨a,ha,w,hw,rfl⟩
  exact ⟨Set.mem_image_of_mem _ ha,_,Set.mem_image_of_mem f ha,w,hw,rfl⟩

theorem sliceSeeds_induction {S : Set ((Γ × Δ) × E)}
    (hu : u ∈ Generated c.both S (g,h)) : u ∈ Generated A (sliceSeeds D S h) g := by
  let P := Generated A (sliceSeeds D S h)
  have hh : ∀ w : List τ, h+D.count w = h → D.word w u ∈ P g := by
    apply generated_induction (P := fun a v =>
      ∀ w : List τ, a.2+D.count w = h → D.word w v ∈ P a.1) hu
    · exact fun a v hv w hw => generated_of ⟨_,hv,w,hw,rfl⟩
    · simp
    · intro a v t hv ht w hw
      rw [map_add]
      exact Submodule.add_mem _ (hv w hw) (ht w hw)
    · intro a r v hv w hw
      rw [map_smul]
      exact Submodule.smul_mem _ _ (hv w hw)
    rintro (i|j) ⟨g,k⟩ v hv w hw
    · change k+0+D.count w = h at hw
      rw [add_zero] at hw
      change D.word w (A.op i v) ∈ P (g+A.weight i)
      rw [← c.word]
      exact generated_stable _ _ i _ _ (hv w hw)
    change k+D.weight j+D.count w = h at hw
    change D.word w (D.op j v) ∈ P (g+0)
    rw [add_zero,← D.comm_word]
    exact hv (j::w) (by rwa [Action.count_cons,← add_assoc])
  exact hh [] (by simp)

theorem FinGen.slice [Finite τ] (hm : FinGen c.both M) (hd : Positive D) (h : Δ) :
    FinGen A (slice M h) := by
  obtain ⟨S,hs,hi,hl⟩ := hm.finite
  refine ⟨hm.stable.slice h,_,sliceSeeds_finite hd hs h,?_,
    fun g u hu => sliceSeeds_induction (hl (g,h) hu)⟩
  rintro _ ⟨a,ha,w,rfl,rfl⟩
  exact hm.stable.right_word (hi _ ha) w

theorem Fraction.slice [Finite τ] (hm : Fraction c.both M N) (hd : Positive D) (h : Δ) :
    Fraction A (slice M h) (slice N h) :=
  ⟨hm.top.slice hd h,fun g => hm.sub (g,h),hm.stable.slice h⟩

end
end OctonionRank.RankTwenty.Hilbert
