module

public import OctonionRank.RankTwenty.DoubleIndex

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {ι κ τ : Type*} [Finite ι] [Finite κ]
  {T : Index (Degrees ι × Degrees κ)}
  {P : Index (Degrees ι)} {R : Index (Degrees κ)}
  {f : Degrees ι × Degrees κ → ℤ}
  {L : Degrees κ →+ Degrees ι} {K : Degrees ι →+ Degrees κ}

theorem values_unique {P Q : Index (Degrees ι)} (hp : Poly P) (hq : Poly Q)
    (he : ∀ᶠ a in atTop, value P a = value Q a) : P = Q :=
  hp.unique hq (he.mono fun _ e => sub_eq_zero.mpr e)

omit [Finite ι] [Finite κ] in
theorem Poly.snd (ht : Poly T) (g : Degrees ι) :
    Poly (ofFun fun h => value T (g,h)) := by
  let S := Hilbert.subst AddEquiv.prodComm.toAddMonoidHom T
  have he : ofFun (fun h => value T (g,h)) = Hilbert.row S g := by
    apply index_ext
    intro h
    rw [value_ofFun,value_row]
    exact (value_subst AddEquiv.prodComm.toAddMonoidHom _ (h,g)).symm
  rw [he]
  exact (ht.subst _).row _

theorem BiExtension.descend (ht : BiExtension f T) (hp : Poly P)
    (he : ∀ᶠ h in atTop, Extension (series fun g => f (g,h)) (twist (t (-L h)) P))
    (g : Degrees ι) (h : Degrees κ) : value T (g,h) = value P (g+L h) := by
  have hh : ofFun (fun h => value T (g,h)) = subst L (twist (t (-g)) P) := by
    refine values_unique (ht.1.snd g) ((hp.twist _).subst _) ?_
    filter_upwards [he,ht.rows] with a ha ha'
    rw [value_ofFun,value_subst,value_shift,sub_neg_eq_add,add_comm,← sub_neg_eq_add,
      ← value_shift,← ha'.unique ha,value_row]
  have h' := congrArg (fun S => value S h) hh
  simpa [value_subst,value_shift,add_comm] using h'

theorem BiExtension.compare (ht : BiExtension f T)
    (hp : Poly P) (hr : Poly R)
    (he : ∀ᶠ h in atTop, Extension (series fun g => f (g,h)) (twist (t (-L h)) P))
    (hi : ∀ᶠ g in atTop, Extension (series fun h => f (g,h)) (twist (t (-K g)) R)) :
    P = subst K R := by
  apply index_ext
  intro g
  have a := ht.descend hp he g 0
  have b := ht.flip.descend hr hi 0 g
  rw [value_subst] at b ⊢
  rw [map_zero,add_zero] at a
  rw [zero_add] at b
  exact a.symm.trans b

theorem Fraction.compare [DecidableEq ι] [DecidableEq κ] [Finite σ] [Finite τ]
    {A : Action F (Degrees ι) E σ} {D : Action F (Degrees κ) E τ}
    {M N : Pieces F (Degrees ι × Degrees κ) E} {c : Together A D}
    (hm : Fraction c.both M N) (ha : Standard A) (hd : Standard D)
    (hp : Poly P) (hr : Poly R)
    (he : ∀ᶠ h in atTop, Extension (series (index (Hilbert.slice M h) (Hilbert.slice N h))) (twist (t (-L h)) P))
    (hi : ∀ᶠ g in atTop, Extension (series (index (Hilbert.slice (flipGrade M) g) (Hilbert.slice (flipGrade N) g)))
      (twist (t (-K g)) R)) : P = subst K R := by
  obtain ⟨T,ht⟩ := hm.bipolynomial ha hd
  exact ht.compare hp hr he hi

end
end OctonionRank.RankTwenty.Hilbert
