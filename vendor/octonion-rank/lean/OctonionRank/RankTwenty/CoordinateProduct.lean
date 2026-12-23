module

public import OctonionRank.RankTwenty.CoordinateLists

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Triality
open Initial
variable {x z u v w d : Γ} {l k : List Γ}

variable (f : Γ →+ Δ) (D : Δ)

theorem positive_product (h : InnerList x z u v w l) (hd : u+v+w=x+z) :
    (l.map (fun i => gap (D+f (x+z+i)))).prod =
      gap (D+(f u-f x)) * gap (D+(f v-f x)) * gap (D+(f w-f x)) *
      (gap (D+(f u+f u-f z)) * gap (D+(f v+f v-f z)) * gap (D+(f w+f w-f z))) *
      (gap (D+(f x-f u)) * gap (D+(f x-f v)) * gap (D+(f x-f w))) := by
  obtain ⟨l,k,hl,hk,rfl⟩ := h
  rw [List.map_append,List.prod_append,hl.prod,hk.prod]
  unfold symD
  rw [prod_inclusive (fun i j => gap (D+f (x+z+
    (triple u v w i+triple u v w j+(-(x+z)-z)))))]
  have h₁ (a : Γ) : x+z+(a+0+(-(x+z)-x))=a-x := by abel
  have h₂ (a b : Γ) : x+z+(a+b+(-(x+z)-z))=a+b-z := by abel
  have h₃ : u+v-z=x-w := by rw [show x=u+v+w-z from eq_sub_of_add_eq hd.symm]; abel
  have h₄ : u+w-z=x-v := by rw [show x=u+v+w-z from eq_sub_of_add_eq hd.symm]; abel
  have h₅ : v+w-z=x-u := by rw [show x=u+v+w-z from eq_sub_of_add_eq hd.symm]; abel
  simp only [Fintype.prod_prod_type,Fin.prod_univ_three,Fintype.prod_unique,pointD,h₁,h₂]
  change gap (D+f (u+u-z)) * gap (D+f (u+v-z)) * gap (D+f (u+w-z)) *
    (gap (D+f (v+v-z)) * gap (D+f (v+w-z))) * gap (D+f (w+w-z)) *
    (gap (D+f (u-x)) * gap (D+f (v-x)) * gap (D+f (w-x))) = _
  simp only [h₃,h₄,h₅,map_add,map_sub]
  ac_rfl

theorem negative_product (h : Enumerates k (universalD x z u v w)) :
    (k.map (fun i => gap (D-f i))).prod =
      (gap (D+(f x+f z-f u)) * gap (D+(f x+f z-f v)) * gap (D+(f x+f z-f w)))^8 := by
  rw [h.prod,Fintype.prod_prod_type]
  have he (a : Γ) : D-f (a+0+ -(x+z))=D+(f x+f z-f a) := by
    rw [map_add,map_add,map_zero,map_neg,map_add]; abel
  simp only [universalD,he,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fin.prod_univ_three,
    mul_pow]
  rfl

theorem coordinates_product (hl : InnerList x z u v w l)
    (hk : Enumerates k (universalD x z u v w)) (hd : u+v+w=x+z) :
    (l.map (fun i => gap (D+f (x+z+i)))).prod * (k.map (fun i => gap (D-f i))).prod =
      varProduct (line (f x)) (line (f z)) (line (f u)) (line (f v)) (line (f w)) (line D) := by
  rw [positive_product f D hl hd,negative_product f D hk]
  simp only [varProduct,Initial.triple,← line_add,← line_sub,loss_line]

end Triality

end
end OctonionRank.RankTwenty.Hilbert
