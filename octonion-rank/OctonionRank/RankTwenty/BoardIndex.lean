module

public import OctonionRank.RankTwenty.BoardSlices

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

def plus (d : Degrees ι) : Degrees ι × ℤ →+ Degrees (More ι) where
  toFun p := enlarge ι (p.1-p.2 • d,p.2)
  map_zero' := by simp
  map_add' p q := by
    rw [← map_add]
    simp only [Prod.fst_add,Prod.snd_add,add_smul,Prod.mk_add_mk]
    congr 2
    abel

def joint (d : Degrees ι) : Degrees ι × ℤ × ℤ →+ Grid ι where
  toFun p := place (p.1-p.2.1 • d) p.2.1 p.2.2
  map_zero' := by simp [place]
  map_add' p q := by
    rw [place_add]
    simp only [Prod.fst_add,Prod.snd_add,add_smul]
    congr 1
    abel

def planeIndex (d : Degrees ι) (P : System ((B.wide a).wide a) V) :=
  subst (joint d) (full P).chi

def edges (d : Degrees ι) (P : System ((B.wide a).wide a) V) : Edge (Degrees ι) :=
  (fun c => subst (plus d) (P.fixed c).live.chi,
   fun b => twist (t (b • d,0)) (subst (enlarge ι).toAddMonoidHom
     ((mirror P).fixed b).live.chi))

def table (d : Degrees ι) (P : System ((B.wide a).wide a) V) : Edge.Table (Degrees ι) :=
  fun g b c => value (center P b c).chi (g-b • d)

theorem left_value (P : System ((B.wide a).wide a) V) (d g : Degrees ι) (b c : ℤ) :
    value ((edges d P).1 c) (g,b) = value (P.fixed c).live.chi (enlarge ι (g-b • d,b)) :=
  value_subst _ _ _

theorem right_value (P : System ((B.wide a).wide a) V) (d g : Degrees ι) (b c : ℤ) :
    value ((edges d P).2 b) (g,c) =
      value ((mirror P).fixed b).live.chi (enlarge ι (g-b • d,c)) := by
  rw [edges,value_shift,Prod.mk_sub_mk,sub_zero,value_subst]
  rfl

theorem joint_value (P : System ((B.wide a).wide a) V) (d g : Degrees ι) (b c : ℤ) :
    value (planeIndex d P) (g,b,c) = value (full P).chi (place (g-b • d) b c) :=
  value_subst _ _ _

variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

theorem records (hp : P.Coherent) (hb : B.Complete) (d : Degrees ι) :
    (edges d P).Records (table d P) := by
  constructor
  · intro c
    refine ⟨((hp.fixed c).live.poly (entire_complete hb a)).subst _,?_⟩
    filter_upwards [(hp.fixed c).live_agree hb] with b hh g
    rw [left_value,hh]
    rfl
  intro b
  refine ⟨((((mirror_coherent hp).fixed b).live.poly (entire_complete hb a)).subst _).twist _,?_⟩
  filter_upwards [((mirror_coherent hp).fixed b).live_agree hb] with c hh g
  rw [right_value,hh]
  exact congrArg (fun T => value T (g-b • d)) (center_symm hp hb b c)

theorem corner (hp : P.Coherent) (hb : B.Complete) (d : Degrees ι) :
    ∃ m, (edges d P).Corner (planeIndex d P) m := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (fixed_agree hp hb)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (fixed_agree (mirror_coherent hp) hb)
  refine ⟨max m n,fun c hc g b => ?_,fun b hb' g c => ?_⟩
  · rw [left_value,joint_value,hm _ ((le_max_left _ _).trans hc)]
    rfl
  rw [right_value,joint_value,hn _ ((le_max_right _ _).trans hb'),full_symm hp hb,value_subst]
  exact congrArg (value (full P).chi) (reflect_place _ c b)

theorem lower (hp : P.Coherent) (hb : B.Complete) (d : Degrees ι) :
    (edges d P).Lower := by
  obtain ⟨m,hm⟩ := fixed_below hp hb
  obtain ⟨n,hn⟩ := fixed_below (mirror_coherent hp) hb
  refine ⟨min m n,fun i hi => ?_⟩
  simp only [edges,hm _ (lt_of_lt_of_le hi (min_le_left _ _)),hn _ (lt_of_lt_of_le hi (min_le_right _ _))]
  exact ⟨rfl,rfl⟩

theorem finite (hp : P.Coherent) (hb : B.Complete) (d : Degrees ι) :
    (edges d P).FiniteSum :=
  (corner hp hb d).choose_spec.finite (lower hp hb d)

end Board

end
end OctonionRank.RankTwenty.Hilbert
