module

public import OctonionRank.RankTwenty.IndexParity
public import Mathlib.RingTheory.FiniteType

@[expose] public section

namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


/-- Pieces in distinct grades need not be independent in E. This convention
allows working with restrictions to cones, and coarsening a grading without
changing the target space when the different pieces are independent. -/
abbrev Pieces (F Γ E : Type*) [Field F] [AddCommGroup E] [Module F E] := Γ → Submodule F E

structure Action (F Γ E σ : Type*) [Field F] [AddCommGroup E] [Module F E] where
  weight : σ → Γ
  op : σ → E →ₗ[F] E
  comm : ∀ i j x, op i (op j x) = op j (op i x)

def Stable (A : Action F Γ E σ) (M : Pieces F Γ E) : Prop :=
  ∀ i g x, x ∈ M g → A.op i x ∈ M (g + A.weight i)

def Includes (M : Pieces F Γ E) (S : Set (Γ × E)) : Prop :=
  ∀ p ∈ S, p.2 ∈ M p.1

def Generated (A : Action F Γ E σ) (S : Set (Γ × E)) : Pieces F Γ E := fun g =>
  sInf { W | ∃ M : Pieces F Γ E, Stable A M ∧ Includes M S ∧ W = M g }

structure FinGen (A : Action F Γ E σ) (M : Pieces F Γ E) : Prop where
  stable : Stable A M
  finite : ∃ S, Set.Finite S ∧ Includes M S ∧ M ≤ Generated A S

variable {A : Action F Γ E σ} {M N L : Pieces F Γ E} {g h : Γ}
  {x y : E} {i : σ} {S : Set (Γ × E)}

theorem generated_iff : x ∈ Generated A S g ↔
    ∀ M : Pieces F Γ E, Stable A M → Includes M S → x ∈ M g := by
  rw [Generated,Submodule.mem_sInf]
  refine ⟨fun h M hs hi => h _ ⟨M,hs,hi,rfl⟩,?_⟩
  rintro hh _ ⟨M,hs,hi,rfl⟩
  exact hh M hs hi

theorem generated_le (hm : Stable A M) (hs : Includes M S) : Generated A S ≤ M :=
  fun _ _ hx => generated_iff.mp hx M hm hs

theorem generated_of (hs : (g,x) ∈ S) : x ∈ Generated A S g :=
  generated_iff.mpr fun _ _ h => h (g,x) hs

theorem generated_stable (A : Action F Γ E σ) (S : Set (Γ × E)) : Stable A (Generated A S) :=
  fun i g x hx => generated_iff.mpr fun M h h' => h i g x (generated_iff.mp hx M h h')

theorem generated_includes (A : Action F Γ E σ) (S : Set (Γ × E)) :
    Includes (Generated A S) S := fun _ hp => generated_of hp

theorem generated_fg (A : Action F Γ E σ) (hs : S.Finite) : FinGen A (Generated A S) :=
  ⟨generated_stable _ _,S,hs,generated_includes _ _,le_rfl⟩

theorem generated_induction {P : Γ → E → Prop} (hx : x ∈ Generated A S g)
    (seed : ∀ g x, (g,x) ∈ S → P g x)
    (zero : ∀ g, P g 0)
    (add : ∀ g x y, P g x → P g y → P g (x+y))
    (smul : ∀ g (r : F) x, P g x → P g (r • x))
    (step : ∀ i g x, P g x → P (g + A.weight i) (A.op i x)) :
    P g x := by
  let M : Pieces F Γ E := fun g => {
    carrier := {x | P g x}
    zero_mem' := zero g
    add_mem' := by intro a b ha hb; exact add _ _ _ ha hb
    smul_mem' := fun r x h => smul g r x h }
  exact generated_iff.mp hx M step (fun p hp => seed p.1 p.2 hp)

theorem Stable.inf (hm : Stable A M) (hn : Stable A N) : Stable A (M ⊓ N) :=
  fun i g x hx => ⟨hm i g x hx.1,hn i g x hx.2⟩

theorem Stable.sup (hm : Stable A M) (hn : Stable A N) : Stable A (M ⊔ N) := by
  intro i g x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hm i g a ha,_,hn i g b hb,rfl⟩

theorem FinGen.sup (hm : FinGen A M) (hn : FinGen A N) : FinGen A (M ⊔ N) := by
  obtain ⟨S,hs,hi,hg⟩ := hm.finite
  obtain ⟨T,ht,hj,hk⟩ := hn.finite
  refine ⟨hm.stable.sup hn.stable, S ∪ T, hs.union ht,?_,sup_le ?_ ?_⟩
  · rintro p (hp|hp)
    · exact Submodule.mem_sup_left (hi p hp)
    · exact Submodule.mem_sup_right (hj p hp)
  · exact hg.trans (generated_le (generated_stable _ _) fun _ hp => generated_of (Or.inl hp))
  · exact hk.trans (generated_le (generated_stable _ _) fun _ hp => generated_of (Or.inr hp))

theorem bottom_fg (A : Action F Γ E σ) : FinGen A ⊥ := by
  refine ⟨?_,∅,Set.finite_empty,by simp [Includes],bot_le⟩
  intro i g x hx
  simp at hx
  simp [hx]

end
end OctonionRank.RankTwenty.Hilbert
