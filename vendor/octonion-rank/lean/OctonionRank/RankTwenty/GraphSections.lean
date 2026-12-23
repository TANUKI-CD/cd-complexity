module

public import OctonionRank.RankTwenty.GraphActions

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {X Y ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ]
  {B : Cone F (Degrees ι) X σ} {C : Cone F (Degrees κ) Y τ}
  {P Q : System B E} {R U : System C V}
  {S : Set X} {H : Set Y} {K : Degrees ι ≃+ Degrees κ}
  {g : Degrees ι} {h : Degrees κ}
  {u : X → E} {v : Y → V}
variable {a : Chart B C H K} {b : Chart C B S K.symm}

def Along (P : System B E) (S : Set X) (g : Degrees ι) (u : X → E) :=
  ∀ x ∈ S, u ∈ P x g

/-- Change of coordinates on a neighbourhood of the support. One only
needs a lift of the inverse for the numerator of the quotient. -/
structure Transfer (a : Chart B C H K) (b : Chart C B S K.symm)
    (P Q : System B E) (R U : System C V) where
  op : (X → E) →ₗ[F] (Y → V)
  main : ∀ i u y, y ∈ H → op (B.coord i • u) =ᶠ[C.near y] a.coords i • op u
  other : ∀ j u y, y ∈ H → op (b.coords j • u) =ᶠ[C.near y] C.coord j • op u
  maps : ∀ g u, Along P S g u → Along R H (K g) (op u)
  lower : ∀ g u, Along P S g u → (Along Q S g u ↔ Along U H (K g) (op u))
  lift : ∀ h v, Along R H h v →
    ∃ u, Along P S (K.symm h) u ∧ ∀ y ∈ H, op u =ᶠ[C.near y] v

namespace Transfer
variable (t : Transfer a b P Q R U)

def linked (t : Transfer a b P Q R U) (z : Degrees ι × Degrees κ)
    (p : (X → E) × (Y → V)) : Prop :=
  Along P S (z.1+K.symm z.2) p.1 ∧ ∀ y ∈ H, t.op p.1 =ᶠ[C.near y] p.2

theorem linked_right (ht : t.linked (g,h) (u,v)) : Along R H (h+K g) v := by
  have he : K (g + K.symm h) = h + K g := by rw [map_add,AddEquiv.apply_symm_apply,add_comm]
  intro y hy
  rw [← he]
  exact R.germ (t.maps _ _ ht.1 y hy) (ht.2 y hy)

theorem linked_test (ht : t.linked (g,h) (u,v)) :
    Along Q S (g+K.symm h) u ↔ Along U H (h+K g) v := by
  have he : K (g + K.symm h) = h + K g := by rw [map_add,AddEquiv.apply_symm_apply,add_comm]
  rw [t.lower _ _ ht.1,he]
  exact ⟨fun hv y hy => U.germ (hv y hy) (ht.2 y hy),
    fun hv y hy => U.germ (hv y hy) (ht.2 y hy).symm⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem near_scale {x : X} {u v : X → E} (f : X → F) (he : u =ᶠ[B.near x] v) :
    f • u =ᶠ[B.near x] f • v := he.mono fun y h => congrArg (f y • ·) h

theorem linked_generated {G : Set ((Degrees ι × Degrees κ) × ((X → E) × (Y → V)))}
    (hs : ∀ p ∈ G, t.linked p.1 p.2)
    (hu : (u,v) ∈ Generated (a.commute b).both G (g,h)) : t.linked (g,h) (u,v) := by
  refine generated_induction (P := t.linked) hu (fun z p hp => hs _ hp) ?_ ?_ ?_ ?_
  · intro z
    exact ⟨fun x _ => Submodule.zero_mem _,fun _ _ => EventuallyEq.of_eq (map_zero _)⟩
  · intro z p q hp hq
    refine ⟨fun x hx => Submodule.add_mem _ (hp.1 x hx) (hq.1 x hx),fun y hy => ?_⟩
    exact (EventuallyEq.of_eq (map_add _ _ _)).trans ((hp.2 y hy).add (hq.2 y hy))
  · intro z r p hp
    refine ⟨fun x hx => Submodule.smul_mem _ r (hp.1 x hx),fun y hy => ?_⟩
    rw [Prod.smul_fst,Prod.smul_snd,map_smul]
    filter_upwards [hp.2 y hy] with z hz
    exact congrArg (r • ·) hz
  rintro (i|j) ⟨g,h⟩ ⟨u,v⟩ hp
  · change t.linked (g+B.deg i,h+0) (B.coord i • u,a.coords i • v)
    rw [add_zero]
    refine ⟨fun x hx => ?_,fun y hy =>
      (t.main i u y hy).trans (near_scale _ (hp.2 y hy))⟩
    change B.coord i • u ∈ P x (g+B.deg i+K.symm h)
    rw [add_right_comm]
    exact P.scale (reg_coord B x i) (hp.1 x hx)
  change t.linked (g+0,h+C.deg j) (b.coords j • u,C.coord j • v)
  rw [add_zero]
  refine ⟨fun x hx => ?_,fun y hy =>
    (t.other j u y hy).trans (near_scale _ (hp.2 y hy))⟩
  change b.coords j • u ∈ P x (g+K.symm (h+C.deg j))
  rw [map_add,← add_assoc]
  exact P.scale (b.reg x hx j) (hp.1 x hx)

end Transfer

end
end OctonionRank.RankTwenty.Hilbert
