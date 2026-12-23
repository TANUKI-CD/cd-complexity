module

public import OctonionRank.RankTwenty.RowDerivative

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


def DetGrade (Q : System B (Vec 3 F)) (o : X) (e : Γ) :=
  ∀ ⦃g h k u v w⦄, u ∈ Q o g → v ∈ Q o h → w ∈ Q o k →
    Reg B o (g+h+k-e) (fun t => bracket (u t) (v t) (w t))

def OnCols (Q : System B (Vec 3 F)) (S : Set X) (o : X) (d : Three → Γ) (s : X → Cols F) :=
  ∀ i, Q.OnSet S o (d i) (fun t => s t i)

theorem DetGrade.onSet (hq : DetGrade Q o e) (hu : Q.OnSet S o g u)
    (hv : Q.OnSet S o h v) (hw : Q.OnSet S o k w) :
    (regular B).OnSet S o (g+h+k-e) (fun t => bracket (u t) (v t) (w t)) := by
  obtain ⟨a,ha,he⟩ := hu
  obtain ⟨b,hb,hf⟩ := hv
  obtain ⟨c,hc,hg⟩ := hw
  refine ⟨_,hq ha hb hc,?_⟩
  filter_upwards [he,hf,hg] with y hy hy' hy'' hi
  rw [hy hi,hy' hi,hy'' hi]

theorem OnCols.det (hs : OnCols Q S o d s) (hq : DetGrade Q o e) :
    (regular B).OnSet S o (total d-e) (fun t => detCols (s t)) :=
  hq.onSet (hs 0) (hs 1) (hs 2)

theorem OnCols.cof (hs : OnCols Q S o d s) (hq : DetGrade Q o e)
    (hu : u ∈ Q o g) (i : Three) :
    (regular B).OnSet S o (g+(total d-e)-d i) (fun t => Triality.cof (s t) (u t) i) := by
  rw [← cyclic_total d i,show g+(d (i+1)+d (i+2)+d i-e)-d i =
    g+d (i+1)+d (i+2)-e by abel]
  exact hq.onSet (OnSet.of_mem hu) (hs (i+1)) (hs (i+2))

theorem on_diagonal (hu : ∀ i, (regular B).OnSet S o (g-d i) (fun t => u t i)) :
    (diagonal B d).OnSet S o g u := by
  choose p hp he using hu
  refine ⟨fun t i => p i t,mem_diagonal.mpr hp,?_⟩
  filter_upwards [eventually_all.mpr he] with t ht hi
  exact funext fun i => ht i hi

theorem OnCols.expand (hs : OnCols Q S o d s) (hu : u ∈ diagonal B d o g) :
    Q.OnSet S o g (fun t => expandCols (s t) (u t)) := by
  have hi (i : Three) : Q.OnSet S o g ((fun y => u y i) • (fun y => s y i)) := by
    have hr : (fun y => u y i) ∈ regular B o (g-d i) := mem_diagonal.mp hu i
    have hh := OnSet.smul (OnSet.of_mem hr) (hs i)
    rwa [add_sub_cancel] at hh
  apply (((hi 0).add (hi 1)).add (hi 2)).congr
  exact Eventually.of_forall fun y _ => by
    funext i
    simp [expand_apply,add_assoc]

def diagram (Q : System B (Vec 3 F)) (d : Three → Γ) (r : Γ) (s : X → Cols F) :
    TwoStep B (Vec 3 F) where
  P := diagonal B (fun i => d i+r)
  Q := Q.shift r
  p y := expandCols (s y)
  q y := cof (s y)

theorem diagram_square (Q : System B (Vec 3 F)) (d : Three → Γ) (r : Γ)
    (s : X → Cols F) (S : Set X) : (diagram Q d r s).Square S (fun y => detCols (s y)) :=
  ⟨fun _ _ => cof_expand _,fun _ _ => expand_cof _⟩

end Triality

end
end OctonionRank.RankTwenty.Hilbert
