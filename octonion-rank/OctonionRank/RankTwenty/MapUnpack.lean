module

public import OctonionRank.RankTwenty.MapPack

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

variable {D : Vec 8 F →ₗ[F] (Three → F)} {v : Three → E} {T : Pack F E}

def probe (D : Vec 8 F →ₗ[F] (Three → F)) (i : Three) : Form F :=
  (LinearMap.proj i).comp D

def extract (D : Vec 8 F →ₗ[F] (Three → F)) (i : Three) : Pack F E →ₗ[F] E :=
  (LinearMap.applyₗ (probe D (i+2))).comp (LinearMap.applyₗ (probe D (i+1)))

def resolve (D : Vec 8 F →ₗ[F] (Three → F)) : Pack F E →ₗ[F] Vec 8 F →ₗ[F] E :=
  ∑ i, (columnMap (probe D i)).comp (extract D i)

open scoped Classical in
def dualOf (a : Three → Vec 8 F) :=
  if h : LinearIndependent F a then (exists_dualTo h).choose else 0

def unpack (a : Three → Vec 8 F) : Pack F E →ₗ[F] Vec 8 F →ₗ[F] E := resolve (dualOf a)

theorem dual_of (h : LinearIndependent F a) : DualTo (dualOf a) a := by
  rw [dualOf,dite_eq_left h]
  exact (exists_dualTo h).choose_spec

theorem extract_apply : extract D i T = T (probe D (i+1)) (probe D (i+2)) := rfl

theorem resolve_apply (D : Vec 8 F →ₗ[F] (Three → F)) (T : Pack F E) (u : Vec 8 F) :
    resolve D T u = ∑ i, D u i • extract D i T := by
  rw [resolve,LinearMap.sum_apply,LinearMap.sum_apply]
  rfl

theorem resolve_at (h : DualTo D a) (T : Pack F E) (i : Three) :
    resolve D T (a i) = extract D i T := by
  simp [resolve_apply,h.single,ite_smul]

theorem extract_assemble (h : DualTo D a) (v : Three → E) (i : Three) :
    extract D i (assemble a v) = v i := by
  rw [extract_apply,assembly]
  simp only [probe,LinearMap.comp_apply,LinearMap.proj_apply,h.single]
  fin_cases i <;> norm_num [show (1:Three)+2=0 from rfl,show (2:Three)+1=0 from rfl,
    show (2:Three)+2=1 from rfl,show (1:Three)+1=2 from rfl]

theorem assemble_injective (ha : LinearIndependent F a) :
    Function.Injective (assemble (E := E) a) := by
  intro v w he
  ext i
  rw [← extract_assemble (dual_of ha) v i,he,extract_assemble (dual_of ha)]

theorem collection_dim [FiniteDimensional F E] (ha : LinearIndependent F a) :
    finrank F (collection E a) = 3 * finrank F E := by
  rw [collection,LinearMap.finrank_range_of_inj (assemble_injective ha),
    Module.finrank_pi_fintype]
  simp [Three]

theorem collection_at (ha : LinearIndependent F a) (hT : T ∈ collection E a) :
    pack a (unpack a T) = T := by
  obtain ⟨v,rfl⟩ := hT
  rw [pack_apply]
  apply congrArg (assemble a)
  funext j
  rw [Function.comp_apply,unpack,resolve_at (dual_of ha),extract_assemble (dual_of ha)]

end Triality

end
end OctonionRank.RankTwenty.Hilbert
