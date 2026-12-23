module

public import OctonionRank.RankTwenty.PlaneCount

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable [IsAlgClosed F]

theorem Four.impossible (h : Four a b c x I) : False := by
  classical
  let L := I.powerset.filter fun G => Paired a c x I G
  let U := I.filter fun i => FreeAt a c x I i
  have hL (G) : G ∈ L ↔ Paired a c x I G :=
    ⟨fun he => (Finset.mem_filter.mp he).2,
      fun e => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr e.sub,e⟩⟩
  have hU (i) : i ∈ U ↔ FreeAt a c x I i :=
    ⟨fun he => (Finset.mem_filter.mp he).2,fun hi => Finset.mem_filter.mpr ⟨hi.1,hi⟩⟩
  have e : LineSystem I L U := {
    fifteen := h.card
    sub := fun G hg => ((hL G).mp hg).sub
    size := fun G hg => ((hL G).mp hg).card
    meet := fun _ hg _ hh => h.paired_inter ((hL _).mp hg) ((hL _).mp hh)
    triangle := fun _ hg _ hh _ hk =>
      h.paired_triangle ((hL _).mp hg) ((hL _).mp hh) ((hL _).mp hk)
    uncovered := fun i => by simp only [hU,hL,FreeAt]
    nonempty := by obtain ⟨i,hi⟩ := h.exists_free; exact ⟨i,(hU i).mpr hi⟩ }
  have hp (i) : ∃ z y, i ∈ U → FreePlane a b c x z y I i := by
    by_cases hi : i ∈ U
    · obtain ⟨z,y,g⟩ := h.free_plane ((hU i).mp hi)
      exact ⟨z,y,fun _ => g⟩
    exact ⟨0,0,fun hh => (hi hh).elim⟩
  choose Z Y f using hp
  let D := fun i => flat a I (Y i)
  have g : PlaneSystem I L U D := {
    toLineSystem := e
    rows := fun _ _ => flat_sub
    own := fun i hi => (f i hi).own
    lower := fun i hi => (f i hi).lower
    upper := fun i hi => (f i hi).upper
    lines := fun i hi _ hg => (f i hi).paired_meet ((hL _).mp hg)
    one_way := fun i hi j hj => (f i hi).no_mutual (f j hj)
    pair := fun i hi j hj => (f i hi).meet (f j hj)
    arrow := fun i hi j hj => (f i hi).meet_at (f j hj) }
  exact g.impossible

theorem Law.not_four (h : Law a b c) (h₂ : (2 : F) ≠ 0) (hx : Point x) :
    (supp b x).card ≠ 4 := fun he => (h.four_of_weight h₂ hx he).impossible

theorem no_four (h₂ : (2 : F) ≠ 0) : ¬ AtMinimum F 4 := by
  rintro ⟨a,b,c,h,_,x,hx,hs⟩
  exact h.rot.rot.not_four h₂ hx hs

theorem Law.at_least_five (h : Law a b c) (h₂ : (2 : F) ≠ 0) : Lower b 5 := by
  intro x hx
  have := h.not_four h₂ hx
  have := h.rot.four hx.1 hx.2
  omega

/-- In a nineteen-term law over the algebraic closure, every nonzero
null vector in each of the three modes uses at least ten labels. -/
theorem Law.dense (h : Law a b c) (h₂ : (2 : F) ≠ 0) : Floor a b c 10 :=
  h.five_ten h₂ ⟨h.rot.rot.at_least_five h₂,h.at_least_five h₂,h.rot.at_least_five h₂⟩


end
end OctonionRank.RankTwenty
