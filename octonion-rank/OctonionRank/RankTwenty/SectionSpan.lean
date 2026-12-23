module

public import OctonionRank.RankTwenty.SectionSystem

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

def hull (hm : Stable (B.action E) M) : System B E where
  atGrade x g := {
    carrier := { u | LocalAt B M x g u }
    zero_mem' := local_of_mem (Submodule.zero_mem _)
    add_mem' := fun hu hv => LocalAt.add hu hv hm
    smul_mem' := by
      intro r a h
      obtain ⟨k,p,hp,hx,ha⟩ := h
      exact ⟨_,_,hp,hx,by rw [smul_comm]; exact Submodule.smul_mem _ r ha⟩ }
  scale := fun hf hu => hf.smul hu hm
  germ := fun hu he => LocalAt.congr hu hm he

theorem hull_models (hm : Stable (B.action E) M) : (hull hm).models M :=
  fun _ _ _ => Iff.rfl

theorem models.eq (hp : P.models M) (hm : Stable (B.action E) M) : P = hull hm :=
  ext hp

theorem hull_le (hm : Stable (B.action E) M) : hull hm ≤ P ↔ ∀ x, M ≤ P x :=
  ⟨fun h x g _ hu => h x g (local_of_mem hu),fun h x _ _ hu => P.lift (h x) hu⟩

theorem models.le (hp : P.models M) (h : ∀ x, M ≤ Q x) : P ≤ Q :=
  fun x g u hu => Q.lift (h x) ((hp x g u).mp hu)

def span (B : Cone F Γ X σ) (S : Set (Γ × (X → E))) : System B E :=
  hull (generated_stable (B.action E) S)

variable {S : Set (Γ × (X → E))}

theorem span_coherent (hs : S.Finite) : (span B S).Coherent :=
  ⟨_,generated_fg _ hs,hull_models _⟩

theorem span_le : span B S ≤ P ↔ ∀ x, Includes (P x) S := by
  rw [span,hull_le]
  exact ⟨fun h x _ hp => h x _ (generated_of hp),
    fun h x => generated_le (P.stable x) (h x)⟩

theorem span_mem (hp : (g,u) ∈ S) (x : X) : u ∈ span B S x g :=
  (hull_models (generated_stable (B.action E) S)).mem (generated_of hp) x

theorem Coherent.span (hp : P.Coherent) : ∃ S, S.Finite ∧ P = span B S := by
  obtain ⟨M,hm,he⟩ := hp
  obtain ⟨S,hs,hi,hl⟩ := hm.finite
  have e : M = Generated (B.action E) S := le_antisymm hl (generated_le hm.stable hi)
  subst M
  exact ⟨S,hs,he.eq hm.stable⟩

theorem generate (P : System B E) (h : ∀ x, M ≤ P x) :
    ∀ x g u, LocalAt B M x g u → u ∈ P x g := fun x _ _ => P.lift (h x)

theorem span_induction {D : Γ → (X → E) → Prop} (hu : u ∈ span B S x g)
    (seed : ∀ g u, (g,u) ∈ S → D g u)
    (zero : ∀ g, D g 0)
    (add : ∀ g u v, D g u → D g v → D g (u+v))
    (smul : ∀ g h f u, Reg B x h f → D g u → D (g+h) (f • u))
    (clear : ∀ g h f u, Reg B x h f → f x ≠ 0 → D (g+h) (f • u) → D g u) :
    D g u := by
  obtain ⟨h,f,hf,hx,ha⟩ := (show LocalAt B (Generated _ S) x g u from hu)
  refine clear g h f u (reg_form hf) hx (generated_induction ha seed zero add ?_ ?_)
  · intro k r v hv
    have he := smul k 0 _ v (reg_const r) hv
    rw [add_zero] at he
    exact he
  exact fun i k v hv => smul k _ _ v (reg_coord B x i) hv

end System

end
end OctonionRank.RankTwenty.Hilbert
