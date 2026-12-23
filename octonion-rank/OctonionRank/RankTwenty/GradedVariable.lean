module

public import OctonionRank.RankTwenty.GradedFinite

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {A : Action F Γ E σ} {M N L : Pieces F Γ E} {g h : Γ} {x y : E} {i : σ}


theorem sub_rank (f : E →ₗ[F] V) (P : Submodule F E) [FiniteDimensional F P] :
    finrank F (P.map f) + finrank F ↥(P ⊓ f.ker) = finrank F P := by
  have he : ((f.domRestrict P).ker.map P.subtype) = P ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.2,hv⟩
    · rintro ⟨hu,hk⟩
      exact ⟨⟨x,hu⟩,hk,rfl⟩
  rw [← he, Submodule.finrank_map_subtype_eq, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_add_finrank_ker _

theorem sub_index (f : E →ₗ[F] V) (P : Submodule F E) (Q : Submodule F V)
    [FiniteDimensional F P] [FiniteDimensional F Q] :
    finrank F ↥(Q ⊔ P.map f) + finrank F ↥(P ⊓ Q.comap f) =
      finrank F P + finrank F Q := by
  have hh := sub_rank (Q.mkQ ∘ₗ f) P
  have hg := sub_rank Q.mkQ (Q ⊔ P.map f)
  rw [ker_comp,Submodule.ker_mkQ,Submodule.map_comp] at hh
  have he : Q.map Q.mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨v,hv,rfl⟩
    change v ∈ Q.mkQ.ker
    rwa [Submodule.ker_mkQ]
  rw [Submodule.ker_mkQ,inf_eq_right.mpr le_sup_left,Submodule.map_sup,
    he,bot_sup_eq] at hg
  omega

def image (A : Action F Γ E σ) (M : Pieces F Γ E) (i : σ) : Pieces F Γ E :=
  fun g => (M (g-A.weight i)).map (A.op i)

def inverse (A : Action F Γ E σ) (M : Pieces F Γ E) (i : σ) : Pieces F Γ E :=
  fun g => (M (g+A.weight i)).comap (A.op i)

def Silent (A : Action F Γ E σ) (M N : Pieces F Γ E) (i : σ) : Prop :=
  ∀ g x, x ∈ M g → A.op i x ∈ N (g+A.weight i)

theorem Stable.image (hm : Stable A M) (i : σ) : Stable A (image A M i) := by
  rintro j g _ ⟨a,ha,rfl⟩
  rw [A.comm]
  exact ⟨_,by rw [show g + A.weight j - A.weight i = g - A.weight i + A.weight j by abel]
              exact hm _ _ _ ha,rfl⟩

theorem Stable.inverse (hm : Stable A M) (i : σ) : Stable A (inverse A M i) := by
  intro j g x hx
  change A.op i (A.op j x) ∈ M (g+A.weight j+A.weight i)
  rw [A.comm,add_right_comm]
  exact hm _ _ _ hx

theorem Fraction.cokernel (h : Fraction A M N) (i : σ) :
    Fraction A M (N ⊔ image A M i) := by
  refine ⟨h.top,sup_le h.sub ?_,h.stable.sup (h.top.stable.image i)⟩
  rintro g _ ⟨x,hx,rfl⟩
  simpa using h.top.stable i _ _ hx

theorem Fraction.kernel [Finite σ] (h : Fraction A M N) (i : σ) :
    Fraction A (M ⊓ inverse A N i) N :=
  ⟨h.top.inf (h.stable.inverse i),le_inf h.sub (fun _ _ hx => h.stable i _ _ hx), h.stable⟩

theorem silent_image (A : Action F Γ E σ) (M N : Pieces F Γ E) (i : σ) :
    Silent A M (N ⊔ image A M i) i :=
  fun g x hx => Submodule.mem_sup_right ⟨x,by simpa,rfl⟩

theorem silent_inverse (A : Action F Γ E σ) (M N : Pieces F Γ E) (i : σ) :
    Silent A (M ⊓ inverse A N i) N i :=
  fun _ _ hx => hx.2

theorem Fraction.difference [Finite σ] (h : Fraction A M N) (hp : Positive A) (i : σ) (g : Γ) :
    index M N g - index M N (g-A.weight i) =
      index M (N ⊔ image A M i) g - index (M ⊓ inverse A N i) N (g-A.weight i) := by
  have := h.top.dim hp (g-A.weight i)
  have := h.base.dim hp g
  have hh := sub_index (A.op i) (M (g-A.weight i)) (N g)
  have he : (M ⊓ inverse A N i) (g-A.weight i) =
      M (g-A.weight i) ⊓ (N g).comap (A.op i) := by simp [inverse]
  have hf : (N ⊔ image A M i) g = N g ⊔ (M (g-A.weight i)).map (A.op i) := rfl
  unfold index size
  rw [he,hf]
  omega

end
end OctonionRank.RankTwenty.Hilbert
