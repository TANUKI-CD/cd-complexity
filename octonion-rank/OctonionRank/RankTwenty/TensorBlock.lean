module

public import OctonionRank.RankTwenty.TwoHomotopy

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Numerical
variable {X ρ κ τ : Type*} {B : Cone F Γ X σ}
    {x : X} {g h k : Γ} {P : System B (ρ → F)} {Q : System B E}
    {r : X → ρ → F} {u : X → E} {w : X → ρ → E}


open Hilbert.System

def block (a b c d : E →ₗ[F] V) : E × E →ₗ[F] V × V :=
  (a.coprod b).prod (c.coprod d)

@[simp] theorem block_apply (a b c d : E →ₗ[F] V) (u : E × E) :
    block a b c d u = (a u.1 + b u.2,c u.1 + d u.2) := rfl

theorem Sends.block {A D : System B E} {U W : System B V} {a b c d : X → E →ₗ[F] V}
    (ha : Sends A U x g a) (hb : Sends D U x g b) (hc : Sends A W x g c) (hd : Sends D W x g d) :
    Sends (A.prod D) (U.prod W) x g (fun y => Hilbert.block (a y) (b y) (c y) (d y)) := by
  intro h u hu
  obtain ⟨hu,hv⟩ := mem_prod.mp hu
  exact mem_prod.mpr ⟨Submodule.add_mem _ (ha hu) (hb hv),Submodule.add_mem _ (hc hu) (hd hv)⟩

namespace Tensor

variable [Fintype ρ] [DecidableEq ρ]

def left (E : Type*) [AddCommGroup E] [Module F E] (a : Module.End F (ρ → F)) :
    Module.End F (ρ → E) := lift a LinearMap.id

def right (ρ : Type*) [Fintype ρ] [DecidableEq ρ] (b : Module.End F E) :
    Module.End F (ρ → E) := lift LinearMap.id b

variable {a c : Module.End F (ρ → F)} {b d : Module.End F E} {f : F}

@[simp] theorem left_pure (a : Module.End F (ρ → F)) (r : ρ → F) (u : E) :
    left E a (pureVec r u) = pureVec (a r) u := lift_pure _ _ _ _

@[simp] theorem right_pure (b : Module.End F E) (r : ρ → F) (u : E) :
    right ρ b (pureVec r u) = pureVec r (b u) := lift_pure _ _ _ _

theorem commute (a : Module.End F (ρ → F)) (b : Module.End F E) (v : ρ → E) :
    left E a (right ρ b v) = right ρ b (left E a v) := by
  have he : (left E a).comp (right ρ b) = (right ρ b).comp (left E a) :=
    linear_ext fun r u => by simp
  exact DFunLike.congr_fun he v

theorem left_mul (he : ∀ r, a (c r) = f • r) (v : ρ → E) :
    left E a (left E c v) = f • v := by
  have ht : (left E a).comp (left E c) = f • (LinearMap.id : Module.End F (ρ → E)) := by
    apply linear_ext
    intro r u
    funext i
    simp [he,pureVec,smul_smul]
  exact DFunLike.congr_fun ht v

theorem right_mul (he : ∀ u, b (d u) = f • u) (v : ρ → E) :
    right ρ b (right ρ d v) = f • v := by
  have ht : (right ρ b).comp (right ρ d) = f • (LinearMap.id : Module.End F (ρ → E)) := by
    apply linear_ext
    intro r u
    simp only [comp_apply,right_pure,he,LinearMap.smul_apply,id_apply]
    funext i
    exact smul_comm _ _ _
  exact DFunLike.congr_fun ht v

end Tensor

variable [Fintype ρ] [DecidableEq ρ] {S : Set X}
  {R : System B (ρ → F)} {W : System B E}
  {a : X → Module.End F (ρ → F)} {b : X → Module.End F E}

theorem Sends.left (ha : Sends (P.trim S) (R.trim S) x g a) (Q : System B E) :
    Sends ((P.tensor Q).trim S) ((R.tensor Q).trim S) x g (fun y => Tensor.left E (a y)) :=
  (ha.tensor_trim (Sends.id (Q.trim S) x)).retag (add_zero _)

theorem Sends.right (hb : Sends (Q.trim S) (W.trim S) x g b) (P : System B (ρ → F)) :
    Sends ((P.tensor Q).trim S) ((P.tensor W).trim S) x g (fun y => Tensor.right ρ (b y)) :=
  ((Sends.id (P.trim S) x).tensor_trim hb).retag (zero_add _)

end
end OctonionRank.RankTwenty.Hilbert
