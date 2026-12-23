module

public import OctonionRank.RankTwenty.GradedSlice

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ]
  {A : Action F (Degrees ι) E σ} {D : Action F (Degrees κ) E τ}
  {M N L : Pieces F (Degrees ι × Degrees κ) E} {g : Degrees ι} {h : Degrees κ}
  {u : E} {c : Together A D}

open Numerical Filter

omit [DecidableEq ι] [DecidableEq κ] in
def merge (ι κ : Type*) : Degrees ι × Degrees κ ≃+ Degrees (ι ⊕ κ) where
  toFun p := Sum.elim p.1 p.2
  invFun a := (fun i => a (.inl i),fun j => a (.inr j))
  left_inv _ := rfl
  right_inv a := funext fun x => by cases x <;> rfl
  map_add' _ _ := funext fun x => by cases x <;> rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem merge_apply (p : Degrees ι × Degrees κ) : merge ι κ p = Sum.elim p.1 p.2 := rfl

theorem standard_pair (ha : Standard A) (hd : Standard D) (c : Together A D) :
    Standard (c.both.regrade (merge ι κ)) := by
  rintro (i|j)
  · obtain ⟨k,hk⟩ := ha i
    refine ⟨.inl k,?_⟩
    change merge ι κ (A.weight i,0) = _
    rw [hk]
    funext x
    cases x <;> simp [merge_apply,axis,Pi.single_apply]
  obtain ⟨k,hk⟩ := hd j
  refine ⟨.inr k,?_⟩
  change merge ι κ (0,D.weight j) = _
  rw [hk]
  funext x
  cases x <;> simp [merge_apply,axis,Pi.single_apply]

variable [Finite ι] [Finite κ]

def BiExtension (f : Degrees ι × Degrees κ → ℤ) (T : Index (Degrees ι × Degrees κ)) :=
  Poly T ∧ ∃ a b, ∀ g h, a ≤ g → b ≤ h → value T (g,h) = (f (g,h) : ℚ)

omit [DecidableEq ι] [DecidableEq κ] [Finite ι] [Finite κ] in
theorem BiExtension.flip {f : Degrees ι × Degrees κ → ℤ}
    {T : Index (Degrees ι × Degrees κ)} (ht : BiExtension f T) :
    BiExtension (fun p : Degrees κ × Degrees ι => f p.swap)
      (subst AddEquiv.prodComm.toAddMonoidHom T) := by
  obtain ⟨ht,a,b,he⟩ := ht
  refine ⟨ht.subst _,b,a,fun g h hg hh => ?_⟩
  rw [value_subst]
  exact he h g hh hg

theorem Fraction.bipolynomial [Finite σ] [Finite τ]
    (hm : Fraction c.both M N) (ha : Standard A) (hd : Standard D) :
    ∃ T, BiExtension (index M N) T := by
  let e := merge ι κ
  have hf : Fraction (c.both.regrade e) (changeGrade e M) (changeGrade e N) :=
    ⟨hm.top.changeGrade e,fun a => hm.sub (e.symm a),hm.stable.changeGrade e⟩
  obtain ⟨T,hT⟩ := hf.polynomial (standard_pair ha hd c)
  obtain ⟨a,hh⟩ := eventually_atTop.mp hT.agree
  refine ⟨subst e.toAddMonoidHom T,hT.poly.subst _,(e.symm a).1,(e.symm a).2,
    fun g h hg hh' => ?_⟩
  have hi : a ≤ e (g,h) := by
    rintro (i|j)
    · exact hg i
    · exact hh' j
  rw [value_subst,AddEquiv.coe_toAddMonoidHom,hh _ hi,series_value]
  rfl

omit [DecidableEq ι] [DecidableEq κ] [Finite ι] [Finite κ] in
def row (T : Index (Degrees ι × Degrees κ)) (h : Degrees κ) :=
  subst (AddMonoidHom.inl (Degrees ι) (Degrees κ)) (twist (t (0,-h)) T)

omit [DecidableEq ι] [DecidableEq κ] [Finite ι] [Finite κ] in
@[simp] theorem value_row (T : Index (Degrees ι × Degrees κ)) (h : Degrees κ)
    (g : Degrees ι) : value (row T h) g = value T (g,h) := by
  rw [row,value_subst,value_shift]
  simp

omit [DecidableEq ι] [DecidableEq κ] [Finite ι] [Finite κ] in
theorem Poly.row {T : Index (Degrees ι × Degrees κ)} (hT : Poly T) (h : Degrees κ) :
    Poly (row T h) := (hT.twist _).subst _

omit [DecidableEq ι] [DecidableEq κ] [Finite ι] [Finite κ] in
theorem BiExtension.rows {f : Degrees ι × Degrees κ → ℤ}
    {T : Index (Degrees ι × Degrees κ)} (ht : BiExtension f T) :
    ∀ᶠ h in atTop, Extension (series fun g => f (g,h)) (row T h) := by
  obtain ⟨ht,a,b,he⟩ := ht
  refine eventually_atTop.mpr ⟨b,fun h hh => ⟨tail_iff.mpr ⟨a,fun g hg => ?_⟩,ht.row h⟩⟩
  change value (row T h) g - value (series fun g => f (g,h)) g = 0
  rw [series_value,value_row,he _ _ hg hh,sub_self]

end
end OctonionRank.RankTwenty.Hilbert
