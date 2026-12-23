module

public import OctonionRank.RankTwenty.RowSections

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ} {S : Set X} {o : X}
  {g h k r e : Γ} {d : Three → Γ} {j : Three}
  {P Q : System B (Vec 3 F)} {s : X → Cols F} {u v w z : X → Vec 3 F}


theorem diag_shift (B : Cone F Γ X σ) (d : Three → Γ) (r : Γ) :
    diagonal B (fun i => d i + r) = (diagonal B d).shift r := by
  apply System.ext
  intro o g u
  rw [shift_apply,mem_diagonal,mem_diagonal]
  exact forall_congr' fun i => by rw [show g-(d i+r)=g-r-d i by abel]

theorem OnCols.up (hs : OnCols Q S o d s) :
    Sends ((diagonal B d).trim S) (Q.trim S) o 0 (fun t => expandCols (s t)) := by
  apply Sends.of_onSet
  intro g u hu
  rw [add_zero]
  exact hs.expand hu

theorem OnCols.down (hs : OnCols Q S o d s) (hq : DetGrade Q o e) :
    Sends (Q.trim S) ((diagonal B d).trim S) o (total d-e) (fun t => Triality.cof (s t)) :=
  Sends.of_onSet fun _ _ hu => on_diagonal (hs.cof hq hu)

theorem OnCols.diagram (hs : OnCols Q S o d s) (hq : DetGrade Q o e) (r : Γ) :
    (Triality.diagram Q d r s).Homog S o 0 (total d-e) := by
  constructor <;> simp only [Triality.diagram,diag_shift,trim_shift]
  · exact hs.up.shift (by abel)
  exact (hs.down hq).shift (a := r) (b := r) (r := total d-e) (add_comm _ _)

def change (d : Three → Γ) (j : Three) (g : Γ) := fun i => if i=j then g else d i

theorem total_change (d : Three → Γ) (j : Three) (g : Γ) :
    total (change d j g) = total d + g - d j := by
  fin_cases j <;> norm_num [total,change,Three] <;> abel

theorem OnCols.replace (hs : OnCols Q S o d s) (hz : Q.OnSet S o g z) (j : Three) :
    OnCols Q S o (change d j g) (fun t => Triality.replace (s t) j (z t)) := by
  intro i
  by_cases he : i = j
  · subst i
    simpa only [change,Triality.replace,ite_true] using hz
  simpa only [change,Triality.replace,ite_eq_right he] using hs i

theorem sends_partial_up (hz : Q.OnSet S o g z) (d : Three → Γ) (j : Three) :
    Sends ((diagonal B d).trim S) (Q.trim S) o (g-d j) (fun t => partialUp j (z t)) := by
  apply Sends.of_onSet
  intro h u hu
  have he : (fun t => u t j) ∈ regular B o (h-d j) := mem_diagonal.mp hu j
  rw [show h+(g-d j)=g+(h-d j) by abel]
  exact OnSet.smul (OnSet.of_mem he) hz

theorem OnCols.partial_down (hs : OnCols Q S o d s) (hq : DetGrade Q o e)
    (hz : Q.OnSet S o g z) (j : Three) :
    Sends (Q.trim S) ((diagonal B d).trim S) o (total (change d j g)-e)
      (fun t => partialDown (s t) j (z t)) := by
  apply Sends.of_onSet
  intro h u hu
  apply on_diagonal
  intro i
  simp only [act_apply,partialDown_apply]
  by_cases he : i=j
  · simp only [ite_eq_left he]
    exact OnSet.of_mem (Submodule.zero_mem _)
  simp only [ite_eq_right he]
  have hh := (hs.replace hz j).cof hq hu i
  rwa [show change d j g i=d i from ite_eq_right he] at hh

end Triality

end
end OctonionRank.RankTwenty.Hilbert
