module

public import OctonionRank.RankTwenty.ConeProjection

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

abbrev More (ι : Type*) := ι ⊕ Unit

def enlarge (ι : Type*) : Degrees ι × ℤ ≃+ Degrees (More ι) where
  toFun p := Sum.elim p.1 (fun _ => p.2)
  invFun g := (fun i => g (.inl i),g (.inr ()))
  left_inv _ := rfl
  right_inv g := by funext i; cases i <;> rfl
  map_add' _ _ := by funext i; cases i <;> rfl

def baseDeg (ι : Type*) : Degrees ι →+ Degrees (More ι) :=
  (enlarge ι).toAddMonoidHom.comp (AddMonoidHom.inl _ _)

def fiberDeg (ι : Type*) : Degrees (More ι) := enlarge ι (0,1)

theorem enlarge_apply (p : Degrees ι × ℤ) :
    enlarge ι p = Sum.elim p.1 (fun _ => p.2) := rfl

theorem base_apply (g : Degrees ι) : baseDeg ι g = Sum.elim g (fun _ => 0) := rfl

theorem base_axis [DecidableEq ι] (i : ι) : baseDeg ι (axis i) = axis (Sum.inl i) := by
  funext k
  cases k <;> simp [base_apply,axis,Pi.single_apply]

theorem fiber_axis (ι : Type*) [DecidableEq ι] : fiberDeg ι = axis (.inr ()) := by
  funext k
  cases k <;> simp [fiberDeg,enlarge_apply,axis]

theorem grow_deg (g : Degrees ι) (k : ℤ) :
    enlarge ι (g,k) = baseDeg ι g + k • fiberDeg ι := by
  funext i
  cases i <;> simp [base_apply,fiberDeg,enlarge_apply]

namespace Cone

def extend (B : Cone F (Degrees ι) X σ) (a : Basis α F E) (φ : Y → X) (v : Y → E) :
    Cone F (Degrees (More ι)) Y (σ ⊕ α) where
  deg := Sum.elim (baseDeg ι ∘ B.deg) (fun _ => fiberDeg ι)
  coord := Sum.elim (fun j => B.coord j ∘ φ) (fun j y => a.coord j (v y))

theorem extend_base (B : Cone F (Degrees ι) X σ) (a : Basis α F E) (φ : Y → X) (v : Y → E) :
    Projection B (B.extend a φ v) φ Sum.inl (baseDeg ι) := ⟨fun _ => rfl,fun _ => rfl⟩

theorem extend_vector (B : Cone F (Degrees ι) X σ) [Finite α] (a : Basis α F E)
    (φ : Y → X) (v : Y → E) (o : Y) :
    RegV (B.extend a φ v) o (fiberDeg ι) v := by
  classical
  let _ := Fintype.ofFinite α
  exact RegV.basis a (fun i => reg_coord (B.extend a φ v) o (.inr i))

theorem coord_ne {x : E} (a : Basis α F E) (hx : x ≠ 0) : ∃ j, a.coord j x ≠ 0 := by
  by_contra! h
  exact hx (a.repr.injective (by ext j; rw [map_zero]; exact h j))

variable [DecidableEq ι]

theorem extend_standard (hb : B.Complete) (a : Basis α F E) (φ : Y → X) (v : Y → E) :
    ∀ j, ∃ i, (B.extend a φ v).deg j = axis i := by
  rintro (j|j)
  · obtain ⟨i,he⟩ := hb.standard j
    exact ⟨.inl i,(congrArg _ he).trans (base_axis i)⟩
  exact ⟨.inr (),fiber_axis _⟩

theorem extend_visible (hb : B.Complete) (a : Basis α F E) (φ : Y → X)
    (hv : ∀ y, v y ≠ 0) : ∀ y i, ∃ j, (B.extend a φ v).deg j = axis i ∧
      (B.extend a φ v).point y j ≠ 0 := by
  rintro y (i|_)
  · obtain ⟨j,he,hn⟩ := hb.visible (φ y) i
    exact ⟨.inl j,(congrArg _ he).trans (base_axis i),hn⟩
  obtain ⟨j,hj⟩ := coord_ne a (hv y)
  exact ⟨.inr j,fiber_axis _,hj⟩

end Cone

end
end OctonionRank.RankTwenty.Hilbert
