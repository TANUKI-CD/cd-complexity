module

public import OctonionRank.RankTwenty.ConePull

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {X Y ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {φ : Y → X} {v : Y → E} {o : Y}
  {U : X → Submodule F E} {r : ℕ}

variable {g : Degrees ι} {u : X → E} {x : X} {S : Set X}

variable {h : Degrees ι} {q p : X → F} {y : X}

variable {n : ℤ} {D : Degrees (More ι)} {H : X × E → F} {f : Cone.Above U → F}

namespace Cone

def wide (B : Cone F (Degrees ι) X σ) (a : Basis α F E) :=
  B.extend a (Prod.fst : X × E → X) Prod.snd

def location (t : Above U) := (base t,vec t)

theorem over_wide (B : Cone F (Degrees ι) X σ) (a : Basis α F E) (U : X → Submodule F E) :
    B.over a U = (B.wide a).along (location (U := U)) := by
  unfold over wide along extend
  congr 1
  funext j
  cases j <;> rfl

theorem widen (hf : f ∈ (B.over a U).forms D) :
    ∃ H ∈ (B.wide a).forms D, H ∘ location = f := by
  rw [over_wide] at hf
  exact along_form _ hf

def vertical (ι : Type*) : Degrees (More ι) →+ ℤ :=
  {toFun := fun D => D (.inr ()), map_zero' := rfl, map_add' := fun _ _ => rfl}

def replace (h : Degrees ι) : Degrees (More ι) →+ Degrees ι where
  toFun D := (fun i => D (.inl i)) + D (.inr ()) • h
  map_zero' := by simp; rfl
  map_add' _ _ := by funext i; simp only [Pi.add_apply,add_smul]; abel

theorem replace_grow (g h : Degrees ι) (n : ℤ) : replace h (enlarge ι (g,n)) = g+n • h := rfl

theorem replace_base (h g : Degrees ι) : replace h (baseDeg ι g) = g := by
  change g + (0:ℤ) • h = _
  rw [zero_smul,add_zero]

theorem replace_fiber (h : Degrees ι) : replace h (fiberDeg ι) = h := by
  change 0 + (1:ℤ) • h = _
  rw [one_smul,zero_add]

theorem fiber_form (h : H ∈ (B.wide a).forms D) (x : X) :
    (fun v => H (x,v)) ∈ powers F E (vertical ι D) := by
  have hi : GradedMap (B.wide a) (linearCone F E) (fun v => (x,v)) (vertical ι) := by
    rintro (j|j)
    · exact powers_const (B.coord j x)
    exact powers_linear (a.coord j)
  exact hi.form h

theorem section_form (hH : H ∈ (B.wide a).forms D) (hu : FormV B h u) :
    (fun x => H (x,u x)) ∈ B.forms (replace h D) := by
  have hi : GradedMap (B.wide a) B (fun x => (x,u x)) (replace h) := by
    rintro (j|j)
    · change B.coord j ∈ B.forms (replace h (baseDeg ι (B.deg j)))
      rw [replace_base]
      exact B.variable_mem j
    change (fun x => a.coord j (u x)) ∈ B.forms (replace h (fiberDeg ι))
    rw [replace_fiber]
    exact hu _
  exact hi.form hH

theorem section_reg (hH : H ∈ (B.wide a).forms D) (hu : RegV B x h u) :
    Reg B x (replace h D) (fun t => H (t,u t)) := by
  have hi : RegularAt (B.wide a) B (fun x => (x,u x)) (replace h) x := by
    rintro (j|j)
    · change Reg B x (replace h (baseDeg ι (B.deg j))) (B.coord j)
      rw [replace_base]
      exact reg_coord _ _ _
    change Reg B x (replace h (fiberDeg ι)) (fun t => a.coord j (u t))
    rw [replace_fiber]
    exact hu _
  exact hi.form hH

end Cone

end
end OctonionRank.RankTwenty.Hilbert
