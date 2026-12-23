module

public import OctonionRank.RankTwenty.InduceTensor

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter
variable {Y : Type*} {e : Y → X} {y : Y} {P Q : System B E} {S : Set X}

open Hilbert.System
namespace TwoStep

def induce (C : TwoStep B E) (e : Y → X) : TwoStep (B.along e) E :=
  ⟨C.P.induce e,C.Q.induce e,C.p ∘ e,C.q ∘ e⟩

theorem induce_flip (C : TwoStep B E) (e : Y → X) :
    C.flip.induce e = (C.induce e).flip := rfl

theorem induce_cycles (C : TwoStep B E) (he : Region B S e) :
    (C.cycles S).induce e = (C.induce e).P.kernel (C.induce e).p :=
  he.induce_kernel _ _

theorem induce_boundaries (C : TwoStep B E) (he : Region B S e) (d : Γ) :
    (C.boundaries S d).induce e = ((C.induce e).Q.range (C.induce e).q).shift d := by
  rw [boundaries,induce_shift,induce_range,he.induce_trim]
  rfl

theorem induce_tensor {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (R : TwoStep B (ρ → F))
    (C : TwoStep B E) (e : Y → X) (d : Γ) :
    (R.tensor C d).induce e = (R.induce e).tensor (C.induce e) d := by
  simp only [induce,tensor,induce_prod,induce_shift,System.induce_tensor]
  rfl

open Triality
theorem induce_combine (C : Labels → TwoStep B (Vec 3 F)) (e : Y → X)
    (d : Γ) (i : Labels) (l : List Labels) :
    (combine C d i l).induce e = combine (fun k => (C k).induce e) d i l := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih =>
    exact (induce_tensor (C i) (combine C d j l) e d).trans
      (congrArg (fun Z => ((C i).induce e).tensor Z d) (ih j))

theorem induce_nineteen (C : Labels → TwoStep B (Vec 3 F)) (e : Y → X) (d : Γ) :
    (nineteen C d).induce e = nineteen (fun k => (C k).induce e) d :=
  induce_combine _ _ _ _ _

end TwoStep

namespace Triality

theorem induce_row {A : X → Three → Vec 8 F} (h : Bundled B (allMaps F A)) (e : Y → X) :
    (rowSystem B A).induce e = rowSystem (B.along e) (A ∘ e) := by
  rw [rowSystem,induce_range,induce_fibers h]
  rfl

theorem induce_single {A : X → Three → Vec 8 F} (h : Bundled B (allMaps F A)) (e : Y → X)
    (L M : X → Maps F) (a b c : Factors F) (d : Three → Γ) (r : Γ) (i : Labels) :
    (singleRow B A L M a b c d r i).induce e =
      singleRow (B.along e) (A ∘ e) (L ∘ e) (M ∘ e) a b c d r i := by
  simp only [TwoStep.induce,singleRow,diagram,induce_diagonal,induce_shift,induce_row h]
  rfl

theorem induce_complex {A : X → Three → Vec 8 F} (h : Bundled B (allMaps F A)) (e : Y → X)
    (L M : X → Maps F) (a b c : Factors F) (d : Three → Γ) (r k : Γ) :
    (complex B A L M a b c d r k).induce e =
      complex (B.along e) (A ∘ e) (L ∘ e) (M ∘ e) a b c d r k := by
  rw [complex,TwoStep.induce_nineteen,complex,funext (induce_single h e L M a b c d r)]

end Triality

end
end OctonionRank.RankTwenty.Hilbert
