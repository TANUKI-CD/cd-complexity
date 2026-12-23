module

public import OctonionRank.RankTwenty.SectionMap

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace System
variable {P Q R : System B E} {T : System B V} 

open Filter
variable {φ : X → E →ₗ[F] V} {w : X → V}

def meet (P Q : System B E) : System B E := {
    atGrade := fun x g => P x g ⊓ Q x g
    scale := fun hf hu => ⟨P.scale hf hu.1,Q.scale hf hu.2⟩
    germ := fun hu he => ⟨P.germ hu.1 he,Q.germ hu.2 he⟩ }

def join (P Q : System B E) : System B E := {
    atGrade := fun x g => P x g ⊔ Q x g
    scale := by
      intro x g h f u hf hu
      obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
      rw [smul_add]
      exact Submodule.mem_sup.mpr ⟨_,P.scale hf hv,_,Q.scale hf hw,rfl⟩
    germ := by
      intro x g a b ha he
      have hh : b-a ∈ Q x g :=
        Q.germ_zero ((he.symm.sub EventuallyEq.rfl).trans (by rw [sub_self]))
      simpa using Submodule.add_mem _ (Submodule.mem_sup_right hh) ha }

instance : Lattice (System B E) where
  sup := join
  inf := meet
  le_sup_left := fun _ _ _ _ => le_sup_left
  le_sup_right := fun _ _ _ _ => le_sup_right
  sup_le := fun _ _ _ h h' x g => sup_le (h x g) (h' x g)
  inf_le_left := fun _ _ _ _ => inf_le_left
  inf_le_right := fun _ _ _ _ => inf_le_right
  le_inf := fun _ _ _ h h' x g => le_inf (h x g) (h' x g)

theorem models.inf (hp : P.models M) (hq : Q.models N)
    (hm : Stable (B.action E) M) (hn : Stable (B.action E) N) :
    (P ⊓ Q).models (M ⊓ N) := by
  intro x g u
  constructor
  · intro hu
    obtain ⟨a,p,hp',he,hp⟩ := (hp x g u).mp hu.1
    obtain ⟨b,q,hq',he',hq⟩ := (hq x g u).mp hu.2
    refine ⟨_,_,Cone.mul hp' hq',mul_ne_zero he he',?_,?_⟩
    · rw [mul_comm,mul_smul,← add_assoc]
      exact hm.homogeneous hq' hp
    rw [mul_smul,add_comm a,← add_assoc]
    exact hn.homogeneous hp' hq
  rintro ⟨a,p,hp',he,h⟩
  exact ⟨(hp _ _ _).mpr ⟨_,_,hp',he,h.1⟩,(hq _ _ _).mpr ⟨_,_,hp',he,h.2⟩⟩

theorem models.sup (hp : P.models M) (hq : Q.models N)
    (hm : Stable (B.action E) M) (hn : Stable (B.action E) N) :
    (P ⊔ Q).models (M ⊔ N) := by
  intro x g u
  constructor
  · intro hu
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a,p,hp',he,hp⟩ := (hp x g v).mp hv
    obtain ⟨b,q,hq',he',hq⟩ := (hq x g w).mp hw
    exact LocalAt.add ⟨_,_,hp',he,Submodule.mem_sup_left hp⟩
      ⟨_,_,hq',he',Submodule.mem_sup_right hq⟩ (hm.sup hn)
  rintro ⟨a,p,hp',he,h⟩
  obtain ⟨v,hv,w,hw,h⟩ := Submodule.mem_sup.mp h
  exact (P ⊔ Q).unscale (reg_form hp') he
    (Submodule.mem_sup.mpr ⟨v,hp.mem hv x,w,hq.mem hw x,h⟩)

theorem Coherent.inf [Finite σ] (hp : P.Coherent) (hq : Q.Coherent) :
    (P ⊓ Q).Coherent := by
  obtain ⟨M,hm,he⟩ := hp
  obtain ⟨N,hn,hf⟩ := hq
  exact ⟨_,hm.inf hn.stable,he.inf hf hm.stable hn.stable⟩

theorem Coherent.sup (hp : P.Coherent) (hq : Q.Coherent) : (P ⊔ Q).Coherent := by
  obtain ⟨M,hm,he⟩ := hp
  obtain ⟨N,hn,hf⟩ := hq
  exact ⟨_,hm.sup hn,he.sup hf hm.stable hn.stable⟩

def kernel (P : System B E) (φ : X → E →ₗ[F] V) : System B E := P ⊓ (zero B V).pre φ

theorem mem_kernel : u ∈ P.kernel φ x g ↔ u ∈ P x g ∧ act φ u =ᶠ[B.near x] 0 := Iff.rfl

theorem models.kernel (hp : P.models M) (hm : Stable (B.action E) M)
    (φ : X → E →ₗ[F] V) : (P.kernel φ).models (null (act φ) M) := by
  intro x g u
  constructor
  · intro hu
    obtain ⟨hu,he⟩ := mem_kernel.mp hu
    obtain ⟨k,p,hp',hx,hu⟩ := (hp _ _ _).mp hu
    obtain ⟨l,q,hq,hy,he⟩ := he
    refine ⟨_,_,Cone.mul hp' hq,mul_ne_zero hx hy,?_,?_⟩
    · rw [mul_comm,mul_smul,← add_assoc]
      exact hm.homogeneous hq hu
    change act φ ((p*q) • u) = 0
    rw [act_scale]
    funext y
    by_cases h : q y = 0
    · simp [h]
    change (p y*q y) • act φ u y = 0
    rw [show act φ u y = 0 from he y h,smul_zero]
  rintro ⟨k,p,hp',hx,hu⟩
  exact (P.kernel φ).unscale (reg_form hp') hx
    (mem_kernel.mpr ⟨hp.mem hu.1 x,EventuallyEq.of_eq hu.2⟩)

theorem Coherent.kernel [Finite σ] (hp : P.Coherent) (φ : X → E →ₗ[F] V) :
    (P.kernel φ).Coherent := by
  obtain ⟨M,hm,he⟩ := hp
  exact ⟨_,hm.null (intertwine B φ),he.kernel hm.stable φ⟩

end System

end
end OctonionRank.RankTwenty.Hilbert
