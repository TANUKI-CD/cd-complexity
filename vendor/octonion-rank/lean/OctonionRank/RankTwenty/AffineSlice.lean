module

public import OctonionRank.RankTwenty.AffineZero

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Numerical Filter
variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {x : X} {g h : Degrees ι} {n : ℤ}
  {M : Pieces F (Degrees (More ι)) (X × E → V)}
  {P Q : System (B.wide a) V}
  {u v : X → E → V}

def Cone.verticalBlock (a : Basis α F E) : Cone F ℤ (X × E) α :=
  ⟨fun _ => 1,fun i p => a.coord i p.2⟩

theorem Cone.blocks (B : Cone F (Degrees ι) X σ) (a : Basis α F E) :
    Together ((B.along Prod.fst).action V) ((verticalBlock a).action V) :=
  fun _ _ _ => smul_comm _ _ _

theorem Cone.split_action (B : Cone F (Degrees ι) X σ) (a : Basis α F E) :
    ((B.wide a).action V).regrade (enlarge ι).symm = (B.blocks (V := V) a).both := by
  have ext {A D : Action F (Degrees ι × ℤ) (X × E → V) (σ ⊕ α)}
      (hw : A.weight = D.weight) (ho : A.op = D.op) : A = D := by
    cases A; cases D; congr
  apply ext
  · funext i
    cases i <;> rfl
  funext i
  cases i <;> rfl

def curryAt (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V] :
    (X × E → V) ≃ₗ[F] (X → E → V) where
  toFun := Function.curry
  invFun := Function.uncurry
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pieceAt (M : Pieces F (Degrees (More ι)) (X × E → V)) (n : ℤ) :
    Pieces F (Degrees ι) (X → E → V) :=
  push (curryAt F).toLinearMap (slice (changeGrade (enlarge ι).symm M) n)

omit [AddCommGroup E] [Module F E] in
theorem mem_pieceAt :
    u ∈ pieceAt M n g ↔ Function.uncurry u ∈ M (enlarge ι (g,n)) := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact hv
  exact fun h => ⟨_,h,rfl⟩

omit [AddCommGroup E] [Module F E] in
theorem size_pieceAt (M : Pieces F (Degrees (More ι)) (X × E → V)) (g : Degrees ι) (n : ℤ) :
    size (pieceAt M n) g = size M (enlarge ι (g,n)) := by
  unfold size pieceAt push
  exact congrArg Nat.cast (Submodule.equivMapOfInjective (curryAt F).toLinearMap
    (curryAt F).injective (M (enlarge ι (g,n)))).finrank_eq.symm

theorem FinGen.pieceAt [Finite α] (hm : FinGen ((B.wide a).action V) M) (n : ℤ) :
    FinGen (B.action (E → V)) (pieceAt M n) := by
  have h := hm.changeGrade (enlarge ι).symm
  rw [Cone.split_action] at h
  have hv : Positive ((Cone.verticalBlock (X := X) a).action V) :=
    ⟨AddMonoidHom.id _,fun _ => zero_lt_one⟩
  exact (h.slice hv n).push ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem System.models.fixed (hp : P.models M) (n : ℤ) : (P.fixed n).models (pieceAt M n) := by
  intro x g u
  rw [mem_fixed,hp]
  constructor
  · rintro ⟨d,p,hp,hx,hu⟩
    obtain ⟨h,q,hq,hy,rfl,rfl⟩ := Cone.zero_denominator hp hx
    refine ⟨_,_,hq,hy,mem_pieceAt.mpr ?_⟩
    change Function.uncurry (q • u) ∈ M (Hilbert.enlarge ι (g,n)+Hilbert.enlarge ι (h,0)) at hu
    rwa [← map_add,Prod.mk_add_mk,add_zero] at hu
  rintro ⟨h,q,hq,hy,hu⟩
  refine ⟨_,_,(B.extend_base a Prod.fst Prod.snd).form hq,hy,?_⟩
  change Function.uncurry (q • u) ∈ M (Hilbert.enlarge ι (g,n)+Hilbert.enlarge ι (h,0))
  rw [← map_add,Prod.mk_add_mk,add_zero]
  exact mem_pieceAt.mp hu

theorem System.Coherent.fixed [Finite α] (hp : P.Coherent) (n : ℤ) :
    (P.fixed n).Coherent := by
  obtain ⟨M,hm,he⟩ := hp
  exact ⟨_,hm.pieceAt n,he.fixed n⟩

end
end OctonionRank.RankTwenty.Hilbert
