module

public import OctonionRank.RankTwenty.SectionRename

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Numerical Filter Cone

namespace Board

variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {x : X} {g h : Degrees ι} {b c : ℤ}
  {M : Pieces F (Degrees (More (More ι))) ((X × E) × E → V)}
  {P Q : System ((B.wide a).wide a) V}

abbrev Grid (ι : Type*) := Degrees (More (More ι))
abbrev Site (X E : Type*) := (X × E) × E

def place (g : Degrees ι) (b c : ℤ) : Grid ι := enlarge _ (enlarge ι (g,b),c)

theorem place_add (g h : Degrees ι) (b c d e : ℤ) :
    place g b c + place h d e = place (g+h) (b+d) (c+e) := by
  unfold place
  rw [← map_add,Prod.mk_add_mk,← map_add,Prod.mk_add_mk]

theorem place_sub (g h : Degrees ι) (b c d e : ℤ) :
    place g b c - place h d e = place (g-h) (b-d) (c-e) := by
  unfold place
  rw [← map_sub,Prod.mk_sub_mk,← map_sub,Prod.mk_sub_mk]

def reflectPoint (X E : Type*) : Site X E ≃ Site X E where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def reflectIndex (σ α : Type*) : (σ ⊕ α) ⊕ α → (σ ⊕ α) ⊕ α
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr i) => .inr i
  | .inr i => .inl (.inr i)

theorem reflect_involution (σ α : Type*) : Function.Involutive (reflectIndex σ α) := by
  rintro ((i|i)|i) <;> rfl

def reflectAxis (σ α : Type*) : (σ ⊕ α) ⊕ α ≃ (σ ⊕ α) ⊕ α :=
  (reflect_involution σ α).toPerm

def reflectDegree (ι : Type*) : Grid ι ≃+ Grid ι where
  toFun d := d ∘ reflectIndex ι Unit
  invFun d := d ∘ reflectIndex ι Unit
  left_inv d := funext fun i => congrArg d (reflect_involution ι Unit i)
  right_inv d := funext fun i => congrArg d (reflect_involution ι Unit i)
  map_add' _ _ := rfl

theorem reflect_place (g : Degrees ι) (b c : ℤ) :
    reflectDegree ι (place g b c) = place g c b := by
  funext i
  rcases i with ((i|i)|i) <;> rfl

theorem reflect_board (B : Cone F (Degrees ι) X σ) (a : Basis α F E) :
    Rename ((B.wide a).wide a) ((B.wide a).wide a)
      (reflectPoint X E) (reflectDegree ι) (reflectAxis σ α) := by
  have hf : Projection ((B.wide a).wide a) ((B.wide a).wide a) (reflectPoint X E)
      (reflectAxis σ α) (reflectDegree ι).toAddMonoidHom := by
    constructor
    · rintro ((i|i)|i) <;> funext j <;> rcases j with ((j|j)|j) <;> rfl
    rintro ((i|i)|i) <;> rfl
  exact ⟨hf,hf⟩

def mirror (P : System ((B.wide a).wide a) V) := P.renamed (reflect_board B a)

theorem mirror_coherent (hp : P.Coherent) : (mirror P).Coherent :=
  hp.renamed _

theorem mem_mirror {u : Site X E → V} {p : Site X E} {d : Grid ι} :
    u ∈ mirror P p d ↔ u ∘ reflectPoint X E ∈ P (reflectPoint X E p) (reflectDegree ι d) :=
  Iff.rfl

def center (P : System ((B.wide a).wide a) V) (b c : ℤ) := (P.fixed c).fixed b

theorem mem_center {f : X → E → E → V} :
    f ∈ center P b c x g ↔
      (fun p => f p.1.1 p.1.2 p.2) ∈ P ((x,0),0) (place g b c) := Iff.rfl

theorem center_coherent [Finite α] (hp : P.Coherent) (b c : ℤ) : (center P b c).Coherent :=
  (hp.fixed _).fixed _

end Board

end
end OctonionRank.RankTwenty.Hilbert
