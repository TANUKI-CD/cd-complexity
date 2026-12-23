module

public import OctonionRank.RankTwenty.BoardProduct

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X Y ι ρ : Type*} {B : Cone F (Degrees ι) X σ}
  {p q r : X → Vec 8 F} {W U V : X → Space F}
  {x y z u v w d : Degrees ι} {o : X}

variable {A : X → Three → Vec 8 F} {L M : X → Map8 F} {e : Degrees ι}
open CyclicTest

namespace Volume
variable {κ τ : Type*} {C : Cone F (Degrees κ) Y τ} {φ : Y → X} {j : σ → τ}
  {k : Degrees ι →+ Degrees κ}

theorem pull (h : Volume B W A p q x z u v w) (s : Cone.Projection B C φ j k) :
    Volume C (W ∘ φ) (A ∘ φ) (p ∘ φ) (q ∘ φ) (k x) (k z) (k u) (k v) (k w) := by
  refine ⟨fun _ => h.flag _,fun _ => h.basis _,fun _ => h.orient _,
    fun _ => s.vector (h.rp _),fun _ => s.vector (h.rq _),?_,?_⟩
  · rw [← map_add,← map_add,h.weight,map_add]
  have hh : k ∘ triple u v w = triple (k u) (k v) (k w) := by
    funext i; fin_cases i <;> rfl
  rw [← hh]
  exact s.filtered h.filtered

variable [DecidableEq ι] [Finite ι] [Finite σ] [IsAlgClosed F]
    {P Q : System B E}

theorem relations_of_system (h : Volume B W A p q x z u v w) (hb : B.Complete) (hp : P.Coherent) :
    Satisfies P.chi (relations x z u v w) := by
  have ht : P.Supported (zero B E) Set.univ := fun _ hn => (hn trivial).elim
  have he := System.reduce hb (Satisfies.additive (relations x z u v w))
    (fun S _ hs => (satisfies_iff h.weight).mpr
      ((h.along (Subtype.val : S → X)).geometry.spin (hs.complete hb) h.weight))
    hp (zero_coherent _) (System.zero_le P) ht
  rwa [delta,chi_zero hb,sub_zero] at he

open Board Edge
variable {α : Type*} [Finite α] {a : Basis α F E}
  {H : Type*} [AddCommGroup H] [Module F H] {P' : System ((B.wide a).wide a) H}

theorem left_relations (h : Volume B W A p q x z u v w) (hb : B.Complete)
    (hp : P'.Coherent) (s : Degrees ι) (c : ℤ) :
    Satisfies ((edges s P').1 c) (send (incl _) '' relations x z u v w) := by
  apply Satisfies.subst
  rw [send_relations,send_relations]
  let π := B.extend_base a (Prod.fst : X × Cone.Punctured E → X) (fun p => (p.2 : E))
  have ht := (h.pull π).relations_of_system (Cone.entire_complete hb a) (hp.fixed c).live
  have he (d : Degrees ι) : Board.plus s (incl _ d) = baseDeg ι d := by
    change enlarge ι (d - (0:ℤ) • s,0) = _
    rw [zero_smul,sub_zero]; rfl
  rw [he,he,he,he,he]
  exact ht

theorem right_relations (h : Volume B W A p q x z u v w) (hb : B.Complete)
    (hp : P'.Coherent) (s : Degrees ι) (b : ℤ) :
    Satisfies ((edges s P').2 b) (send (incl _) '' relations x z u v w) := by
  apply Satisfies.test
  apply Satisfies.subst
  rw [send_relations,send_relations]
  let π := B.extend_base a (Prod.fst : X × Cone.Punctured E → X) (fun p => (p.2 : E))
  exact (h.pull π).relations_of_system (Cone.entire_complete hb a)
    ((mirror_coherent hp).fixed b).live

theorem aligned_spin (h : Volume B W A p q x z u v w) (hb : B.Complete)
    (hp : P'.Coherent) (s : Degrees ι) :
    OnBase (alignedIndex s P') x z u v w := by
  have he := satisfies_residue (lower hp hb s) (corner hp hb s).choose_spec
    (h.left_relations hb hp s) (h.right_relations hb hp s)
  rw [send_relations] at he
  have hd := congrArg (incl (Degrees ι)) h.weight
  simp only [map_add] at hd
  exact ((satisfies_iff hd).mp he).spinIndex

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
