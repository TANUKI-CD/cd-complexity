module

public import OctonionRank.RankTwenty.RegOperator

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ} {o : X} {g h d : Γ}
  {a b : Three → Vec 8 F} {l m : Form F} {W : Space F}
  {f : Vec 8 F →ₗ[F] E} {i : Three}

abbrev Pack (F E : Type*) [Field F] [AddCommGroup E] [Module F E] :=
  Form F →ₗ[F] Form F →ₗ[F] E

abbrev Maps (F : Type*) [Field F] := Pack F (Vec 8 F)
abbrev Row (F : Type*) [Field F] := Pack F F

def minorPair (a b : Vec 8 F) : Row F :=
  LinearMap.mk₂ F (fun l m => l a * m b - l b * m a)
    (by intros; simp only [LinearMap.add_apply]; ring)
    (by intros; simp only [LinearMap.smul_apply,smul_eq_mul]; ring)
    (by intros; simp only [LinearMap.add_apply]; ring)
    (by intros; simp only [LinearMap.smul_apply,smul_eq_mul]; ring)

def components (a : Three → Vec 8 F) (l m : Form F) (i : Three) :=
  minorPair (a (i+1)) (a (i+2)) l m

theorem minorPair_apply (u v : Vec 8 F) :
    minorPair u v l m = l u * m v - l v * m u := rfl

def assemble (a : Three → Vec 8 F) : (Three → E) →ₗ[F] Pack F E where
  toFun v := LinearMap.mk₂ F (fun l m => ∑ i, components a l m i • v i)
    (by intros; simp only [components,map_add,LinearMap.add_apply,add_smul,Finset.sum_add_distrib])
    (by intros; simp only [components,map_smul,LinearMap.smul_apply,Finset.smul_sum,smul_assoc])
    (by intros; simp only [components,map_add,add_smul,Finset.sum_add_distrib])
    (by intros; simp only [components,map_smul,Finset.smul_sum,smul_assoc])
  map_add' v w := by
    ext l m
    change (∑ i, components a l m i • (v i + w i)) =
      (∑ i, components a l m i • v i) + ∑ i, components a l m i • w i
    simp only [smul_add,Finset.sum_add_distrib]
  map_smul' t v := by
    ext l m
    change (∑ i, components a l m i • t • v i) = t • ∑ i, components a l m i • v i
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

def pack (a : Three → Vec 8 F) : (Vec 8 F →ₗ[F] E) →ₗ[F] Pack F E :=
  assemble a ∘ₗ LinearMap.pi (fun i => LinearMap.applyₗ (a i))

def collection (E : Type*) [AddCommGroup E] [Module F E] (a : Three → Vec 8 F) :
    Submodule F (Pack F E) := (assemble a).range

theorem assemble_apply (v : Three → E) :
    assemble a v l m = ∑ i, components a l m i • v i := rfl

theorem pack_apply : pack a f = assemble a (f ∘ a) := rfl

theorem pack_mem (a : Three → Vec 8 F) (f : Vec 8 F →ₗ[F] E) :
    pack a f ∈ collection E a := ⟨_,rfl⟩

theorem assembly (v : Three → E) :
    assemble a v l m =
      (l (a 1)*m (a 2)-l (a 2)*m (a 1)) • v 0 +
      (l (a 2)*m (a 0)-l (a 0)*m (a 2)) • v 1 +
      (l (a 0)*m (a 1)-l (a 1)*m (a 0)) • v 2 := by
  rw [assemble_apply,Fin.sum_univ_three]
  rfl

end Triality

end
end OctonionRank.RankTwenty.Hilbert
