module

public import OctonionRank.RankTwenty.OpenRegion

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {X Y I J ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ]
  {B : Cone F (Degrees ι) X σ} {C : Cone F (Degrees κ) Y τ}
  {P Q : System B E} {R U : System C V}
  {S : Set X} {H : Set Y} {K : Degrees ι ≃+ Degrees κ}
  {f : I → X} {j : J → Y} {k : J ≃ I}
  {g : Degrees ι} {d : Degrees κ} {u : X → E} {v : Y → V}

def System.Everywhere {B : Cone F Γ X σ} (P : System B E) (g : Γ) (u : X → E) :=
  ∀ x, u ∈ P x g

omit [DecidableEq ι] in
theorem induce_twice {L : Type*} (P : System B E) (f : I → X) (l : L → I) :
    (P.induce f).induce l = P.induce (f ∘ l) := by
  apply System.ext
  intro x g w
  constructor
  · rintro ⟨v,⟨u,hu,he⟩,hh⟩
    exact ⟨u,hu,(he.comp_tendsto ((B.along f).tendsto_along l x)).trans hh⟩
  rintro ⟨u,hu,he⟩
  exact ⟨_,System.induce_mem hu,he⟩

omit [DecidableEq ι] in
theorem along_open (o : OpenPart B (B.along f) f) :
    Along P (Set.range f) g u ↔ (P.induce f).Everywhere g (u ∘ f) := by
  refine ⟨fun h i => System.induce_mem (h _ (Set.mem_range_self i)),?_⟩
  rintro h _ ⟨i,rfl⟩
  obtain ⟨v,hv,he⟩ := System.mem_induce.mp (h i)
  exact P.germ hv (o.germ_iff.mpr he)

omit [DecidableEq ι] [Module F E] [AddCommGroup E] in
theorem OpenPart.close (o : OpenPart B (B.along f) f) {v : X → E}
    (he : u ∘ f = v ∘ f) : ∀ x ∈ Set.range f, u =ᶠ[B.near x] v := by
  rintro _ ⟨i,rfl⟩
  exact o.germ_iff.mpr (Eventually.of_forall (congrFun he))

def spread (j : J → Y) : (J → V) →ₗ[F] (Y → V) := by
  classical
  exact {
    toFun a y := if h : y ∈ Set.range j then a (Classical.choose h) else 0
    map_add' a b := by
      funext y
      simp only [Pi.add_apply]
      split
      · rfl
      exact (zero_add _).symm
    map_smul' r a := by
      funext y
      simp only [Pi.smul_apply,RingHom.id_apply]
      split
      · rfl
      exact (smul_zero _).symm }

theorem spread_apply (hj : Function.Injective j) (a : J → V) (y : J) :
    spread (F := F) j a (j y) = a y := by
  classical
  have h := Set.mem_range_self (f := j) y
  simp only [spread,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left h]
  rw [hj (Classical.choose_spec h)]

def Charted (B : Cone F (Degrees ι) X σ) (C : Cone F (Degrees κ) Y τ)
    (f : I → X) (j : J → Y) (k : J ≃ I) (K : Degrees ι ≃+ Degrees κ) :=
  ∀ y, Cone.RegularAt B (C.along j) (f ∘ k) K.toAddMonoidHom y

def Charted.chart (h : Charted B C f j k K) (hb : B.Complete)
    (o : OpenPart C (C.along j) j) : Chart B C (Set.range j) K where
  coords i := spread (F := F) j (B.coord i ∘ f ∘ k)
  reg := by
    rintro _ ⟨y,rfl⟩ i
    apply o.reg_iff.mpr
    exact (h y i).congr (Eventually.of_forall fun t => (spread_apply o.inj _ t).symm)
  visible := by
    rintro _ ⟨y,rfl⟩ r
    obtain ⟨i,he,hn⟩ := hb.visible (f (k y)) r
    exact ⟨i,he,by rw [spread_apply o.inj]; exact hn⟩

omit [DecidableEq κ] in
theorem Charted.eval (h : Charted B C f j k K) (hb : B.Complete)
    (o : OpenPart C (C.along j) j) (i : σ) (y : J) :
    (h.chart hb o).coords i (j y) = B.coord i (f (k y)) :=
  spread_apply o.inj _ y

end
end OctonionRank.RankTwenty.Hilbert
