module

public import OctonionRank.RankTwenty.Ten
public import OctonionRank.RankTwenty.Six

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


variable [Infinite F]

theorem Law.six_seven (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 6) :
    Lower a 7 := by
  intro x hx
  have := hm.first x hx
  by_contra! hlt
  exact no_six h2 ⟨a,b,c,h,hm,x,hx,by omega⟩

/-- If a nineteen-term law has no null input with at most five active
terms, every nonzero null input has at least ten active terms. -/
theorem Law.six_ten (h : Law a b c) (h2 : (2 : F) ≠ 0) (hm : Floor a b c 6) :
    Floor a b c 10 := by
  have hh : Floor a b c 7 := ⟨h.six_seven h2 hm,h.rot.six_seven h2 hm.rot,
    h.rot.rot.six_seven h2 hm.rot.rot⟩
  exact ⟨h.seven_ten h2 hh,h.rot.seven_ten h2 hh.rot,h.rot.rot.seven_ten h2 hh.rot.rot⟩

end
end OctonionRank.RankTwenty
