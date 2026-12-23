module

public import OctonionRank.RankTwenty.TowerFree

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter Numerical
variable {S D : Set X} {P Q : System B E} {T : System B V} {r : Γ}
  {φ : X → E →ₗ[F] V}

namespace System
variable {a b : X → E × V} {w : X → V}

def prod (P : System B E) (T : System B V) : System B (E × V) where
  atGrade x g := {
    carrier := {a | (fun y => (a y).1) ∈ P x g ∧ (fun y => (a y).2) ∈ T x g}
    zero_mem' := ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
    add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1,Submodule.add_mem _ ha.2 hb.2⟩
    smul_mem' := fun r _ ha => ⟨Submodule.smul_mem _ r ha.1,Submodule.smul_mem _ r ha.2⟩ }
  scale := fun hf ha => ⟨P.scale hf ha.1,T.scale hf ha.2⟩
  germ := fun ha he => ⟨P.germ ha.1 (he.mono fun _ hi => congrArg Prod.fst hi),
    T.germ ha.2 (he.mono fun _ hi => congrArg Prod.snd hi)⟩

theorem mem_prod : a ∈ P.prod T x g ↔
    (fun y => (a y).1) ∈ P x g ∧ (fun y => (a y).2) ∈ T x g := Iff.rfl

theorem prod_mem (hu : u ∈ P x g) (hw : w ∈ T x g) :
    (fun t => (u t,w t)) ∈ P.prod T x g := ⟨hu,hw⟩

theorem prod_eq (P : System B E) (T : System B V) :
    P.prod T = P.range (fun _ => LinearMap.inl F E V) ⊔
      T.range (fun _ => LinearMap.inr F E V) := by
  refine le_antisymm ?_ (sup_le (range_le.mpr fun _ _ _ h => ⟨h,Submodule.zero_mem _⟩)
    (range_le.mpr fun _ _ _ h => ⟨Submodule.zero_mem _,h⟩))
  intro x g a ha
  exact Submodule.mem_sup.mpr ⟨_,P.range_maps _ _ _ _ ha.1,_,T.range_maps _ _ _ _ ha.2,
    by funext y; simp⟩

theorem Coherent.prod (hp : P.Coherent) (ht : T.Coherent) : (P.prod T).Coherent := by
  rw [prod_eq]
  exact (hp.range _).sup (ht.range _)

theorem prod_shift (P : System B E) (T : System B V) (d : Γ) :
    (P.prod T).shift d = (P.shift d).prod (T.shift d) := by
  apply System.ext
  exact fun _ _ _ => Iff.rfl

theorem prod_trim (P : System B E) (T : System B V) (S : Set X) :
    (P.prod T).trim S = (P.trim S).prod (T.trim S) := by
  apply System.ext
  intro x g a
  rw [mem_trim,mem_prod,mem_trim,mem_trim]
  constructor
  · rintro ⟨⟨b,hb,he⟩,ho⟩
    exact ⟨⟨⟨_,hb.1,he.mono fun _ hi h => congrArg Prod.fst (hi h)⟩,
      ho.mono fun _ hi h => congrArg Prod.fst (hi h)⟩,
      ⟨⟨_,hb.2,he.mono fun _ hi h => congrArg Prod.snd (hi h)⟩,
      ho.mono fun _ hi h => congrArg Prod.snd (hi h)⟩⟩
  rintro ⟨⟨⟨u,hu,he⟩,ho⟩,⟨⟨v,hv,hf⟩,hp⟩⟩
  exact ⟨⟨_,prod_mem hu hv,(he.and hf).mono fun _ h hi => Prod.ext (h.1 hi) (h.2 hi)⟩,
    (ho.and hp).mono fun _ h hi => Prod.ext (h.1 hi) (h.2 hi)⟩

theorem range_fst (P : System B E) (T : System B V) :
    (P.prod T).range (fun _ => LinearMap.fst F E V) = P := by
  refine le_antisymm (range_le.mpr fun _ _ _ hu => hu.1) ?_
  intro x g u hu
  exact System.mem_range.mpr ⟨_,prod_mem hu (Submodule.zero_mem _),EventuallyEq.rfl⟩

theorem kernel_fst (P : System B E) (T : System B V) :
    (P.prod T).kernel (fun _ => LinearMap.fst F E V) =
      T.range (fun _ => LinearMap.inr F E V) := by
  refine le_antisymm ?_ (range_le.mpr fun _ _ _ h =>
    mem_kernel.mpr ⟨⟨Submodule.zero_mem _,h⟩,EventuallyEq.rfl⟩)
  intro x g u hu
  obtain ⟨h,he⟩ := mem_kernel.mp hu
  exact System.mem_range.mpr ⟨_,h.2,he.mono fun y hy => Prod.ext hy.symm rfl⟩

theorem kernel_inr (T : System B V) (E : Type*) [AddCommGroup E] [Module F E] :
    T.kernel (fun _ => LinearMap.inr F E V) = zero B V := by
  refine le_antisymm ?_ (zero_le _)
  intro x g u hu
  exact (mem_kernel.mp hu).2.mono fun _ h => congrArg Prod.snd h

end System

end
end OctonionRank.RankTwenty.Hilbert
