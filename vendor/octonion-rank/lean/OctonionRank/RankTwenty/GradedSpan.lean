module

public import OctonionRank.RankTwenty.GradedRing

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {A : Action F Γ E σ} {M N L : Pieces F Γ E} {g h : Γ} {x y : E} {i : σ}


open scoped Classical

def pack (p : Γ × E) : Γ → E := Pi.single p.1 p.2

def envelope (A : Action F Γ E σ) (S : Set (Γ × E)) :=
  Submodule.span A.ring (pack '' S)

theorem pack_op (A : Action F Γ E σ) (i : σ) (g : Γ) (x : E) :
    pack (g+A.weight i,A.op i x) = A.variableOp i • pack (g,x) := by
  ext h
  change pack (g+A.weight i,A.op i x) h = A.op i (pack (g,x) (h-A.weight i))
  unfold pack
  dsimp only
  rw [Pi.single_apply,Pi.single_apply,sub_eq_iff_eq_add]
  split <;> simp

theorem pack_mem {S : Set (Γ × E)} (hx : x ∈ Generated A S g) :
    pack (g,x) ∈ envelope A S := by
  refine generated_induction (P := fun u y => pack (u,y) ∈ envelope A S) hx
    (fun u y hy => Submodule.subset_span (Set.mem_image_of_mem _ hy)) ?_ ?_ ?_ ?_
  · intro u
    simp [pack]
  · intro u a b ha hb
    rw [show pack (u,a+b) = pack (u,a)+pack (u,b) by
      funext i; simp [pack,Pi.single_apply]; split <;> simp]
    exact (envelope _ _).add_mem ha hb
  · intro u r a ha
    rw [show pack (u,r • a) = algebraMap F A.ring r • pack (u,a) by
      change pack (u,r • a) = r • pack (u,a)
      unfold pack
      ext; simp [Pi.single_apply]]
    exact (envelope _ _).smul_mem _ ha
  · intro i u a ha
    rw [pack_op]
    exact (envelope _ _).smul_mem _ ha

theorem envelope_mem {S : Set (Γ × E)} {f : Γ → E} (hf : f ∈ envelope A S) :
    ∀ g, f g ∈ Generated A S g := by
  refine Submodule.span_induction (p := fun f _ => ∀ g, f g ∈ Generated A S g)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨u,y⟩,hy,rfl⟩ g
    by_cases hg : g = u
    · simpa [pack,hg] using (generated_of (A := A) hy : y ∈ Generated A S u)
    simp [pack,hg]
  · exact fun _ => Submodule.zero_mem _
  · intro a b _ _ ha hb g
    exact Submodule.add_mem _ (ha g) (hb g)
  exact fun r a _ ha => Action.stable_action (generated_stable A S) r a ha

theorem unpack_mem {S : Set (Γ × E)} (hf : pack (g,x) ∈ envelope A S) :
    x ∈ Generated A S g := by simpa [pack] using envelope_mem hf g

def points (M : Pieces F Γ E) : Set (Γ × E) := {p | p.2 ∈ M p.1}

theorem envelope_fg (hm : FinGen A M) : (envelope A (points M)).FG := by
  obtain ⟨S,hs,hi,hl⟩ := hm.finite
  have he : envelope A (points M) = envelope A S := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨g,x⟩,hx,rfl⟩
      exact pack_mem (hl g hx)
    exact Submodule.span_mono (Set.image_mono (show S ⊆ points M from hi))
  rw [he]
  exact Submodule.fg_span (hs.image _)

end
end OctonionRank.RankTwenty.Hilbert
