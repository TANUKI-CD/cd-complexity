module

public import OctonionRank.RankTwenty.BoardTop

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial Edge
namespace Board
variable {T : Index (Γ × ℤ)} {x z u v w : Γ} {L K : List Γ}

theorem point_list (h : OnBase T x z u v w) (hp : Poly T) (hg : Generates x z u v)
    (L : List Γ) (f : Γ → Γ) :
    project T (basePoint x z u v * (L.map (fun i => gap (f i,(1:ℤ)))).prod) =
      project T (basePoint x z u v * gap (0,1) ^ L.length) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ,← mul_assoc,
      map_mul,point_drop h hp hg,← map_mul,mul_right_comm,map_mul,ih,← map_mul,mul_assoc]

theorem point_rest (h : OnBase T x z u v w) (hp : Poly T) (hg : Generates x z u v)
    (d : Γ) (hs : L.length+K.length=32) :
    T (basePoint x z u v * (leftCuts d L * rightCuts K)) =
      T (basePoint x z u v * remove (x,0) (z,0) (u,0) (v,0) (w,0) (0,1)) := by
  have h₁ := point_list h hp hg L (d+·)
  have h₂ := point_list h hp hg K (-·)
  apply project_value
  unfold leftCuts rightCuts
  rw [← mul_assoc,map_mul,h₁,← map_mul,mul_right_comm,map_mul,h₂,← map_mul,mul_assoc,
    mul_comm (gap _ ^ K.length),← pow_add,hs]
  simp only [basePoint,pointTest,remove,map_mul,map_pow,project_topBase,project_varRest,project_gap]
  exact ((SpinIndex.lines h).top_rest hp.nil _).symm

theorem point_send (x z u v : Γ) : send (incl Γ) (pointTest x z u v) = basePoint x z u v := by
  simp only [pointTest,basePoint,topBase,map_pow,map_mul,send_gap]
  rfl

theorem adjust_fixed {r : ℚ} (ht : Leading.Fixed T r) (K : List Γ) :
    Leading.Fixed (twist (adjust K) T) ((-1)^K.length * r) := by
  induction K with
  | nil => simpa [adjust]
  | cons i K ih =>
    intro p
    rw [show adjust (i::K) = -t (-i,1)*adjust K from rfl,twist_mul,List.length_cons,pow_succ]
    have he : value (twist (-t (-i,1)) (twist (adjust K) T)) p =
        -value (twist (t (-i,1)) (twist (adjust K) T)) p := by
      rw [value,value,twist_apply,neg_mul,map_neg]; rfl
    rw [he,value_shift,ih]
    ring

end Board

end
end OctonionRank.RankTwenty.Hilbert
