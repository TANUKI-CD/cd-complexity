module

public import OctonionRank.RankTwenty.MapRegular

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ} {o : X} {g h d : Γ}
  {a b : Three → Vec 8 F} {l m : Form F} {W : Space F}
  {f : Vec 8 F →ₗ[F] E} {i : Three}

variable {A C : X → Three → Vec 8 F} {D : X → Vec 8 F →ₗ[F] (Three → F)}
    {m : Three → Γ} {T : X → Pack F E} {Z : X → Three → E}
    {P : X → Space F} {L : X → Vec 8 F →ₗ[F] E} {p : Γ}

structure Adapted (B : Cone F Γ X σ) (o : X) (P : X → Space F) (A : X → Three → Vec 8 F)
    (m : Three → Γ) : Prop where
  basis : ∀ᶠ y in B.near o, BasisOn (P y) (A y) ∧ finrank F (P y) = 3
  adapt : ∃ C, RegularColumns B o m C ∧ ∀ᶠ y in B.near o, Triangular F steps (A y) (C y)

def readMap (A : X → Three → Vec 8 F) (T : X → Pack F E) :=
  fun y => unpack (A y) (T y)

def writeMap (A : X → Three → Vec 8 F) (L : X → Vec 8 F →ₗ[F] E) :=
  fun y => pack (A y) (L y)

def allMaps (E : Type*) [AddCommGroup E] [Module F E] (A : X → Three → Vec 8 F) :=
  fun y => collection E (A y)

namespace Adapted
variable (ha : Adapted B o P A m)
include ha

theorem from_section (ht : T ∈ fibers B (allMaps E A) o g) :
    AtMap B o P (g-total m) (readMap A T) := by
  obtain ⟨C,hc,hh⟩ := ha.adapt
  have hi := (Cone.at_point hh).independent (Cone.at_point ha.basis).1.independent
  obtain ⟨D,hd,he⟩ := hc.dual hi
  intro k s hs
  apply (regular_resolve hd ht.1 hs.1).congr
  filter_upwards [hh,he,ha.basis,ht.2,hs.2] with y hy ht' hp hT hS
  exact hp.1.swap hp.2 hT hy ht' _ hS

theorem to_section (hl : AtMap B o P g L) :
    writeMap A L ∈ fibers B (allMaps E A) o (total m+g) := by
  obtain ⟨C,hc,hh⟩ := ha.adapt
  have hz : RegularColumns B o (fun i => m i + g) (fun y => L y ∘ C y) := by
    intro i
    apply hl
    refine ⟨hc _,?_⟩
    filter_upwards [ha.basis,hh] with y hy hy'
    exact (hy.1.move hy').mem _
  refine ⟨(regular_assembly hc hz).congr ?_,Eventually.of_forall fun _ => pack_mem _ _⟩
  exact hh.mono fun _ h => pack_triangle h _

theorem generated (E : Type*) [AddCommGroup E] [Module F E]
    (hu : ∀ g, ∃ f : X → F, Reg B o g f ∧ f o = 1) :
    GeneratedAt B (allMaps E A) o := by
  intro T hT
  obtain ⟨C,hc,hh⟩ := ha.adapt
  have hi := (Cone.at_point ha.basis).1.independent
  change T ∈ collection E (A o) at hT
  have h₀ := Cone.at_point hh
  rw [← collection_triangle E hi h₀] at hT
  obtain ⟨v,rfl⟩ := hT
  choose f hf he using fun j => hu (m j + -total m)
  let Z := fun y j => f j y • v j
  have hz : RegularColumns B o (fun i => m i + -total m) Z := by
    intro j
    have ht := RegV.smul (hf j) (RegV.const (v j))
    rw [add_zero] at ht
    exact ht
  have hs := regular_assembly hc hz
  rw [add_neg_cancel] at hs
  refine ⟨_,⟨hs,?_⟩,?_⟩
  · filter_upwards [hh,ha.basis] with y hy hy'
    rw [allMaps,← collection_triangle E hy'.1.independent hy]
    exact ⟨_,rfl⟩
  rw [show Z o = v from funext fun j => by simp [Z,he]]

end Adapted

end Triality

end
end OctonionRank.RankTwenty.Hilbert
