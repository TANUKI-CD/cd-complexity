module

public import OctonionRank.RankTwenty.ConeDomain

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {X Y ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {φ : Y → X} {v : Y → E} {o : Y}
  {U : X → Submodule F E} {r : ℕ}

variable {g : Degrees ι} {u : X → E} {x : X} {S : Set X}

theorem sample_points (X : Type*) (P : Submodule F (X → F)) [FiniteDimensional F P]
    (hd : finrank F P = r) :
    ∃ e : Fin r → X, ∀ f ∈ P, (∀ i, f (e i) = 0) → f = 0 := by
  classical
  induction r generalizing P with
  | zero =>
    rw [Submodule.finrank_eq_zero.mp hd]
    exact ⟨Fin.elim0,fun _ h _ => h⟩
  | succ r ih =>
    obtain ⟨u,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot_of_dim (Nat.succ_pos _) hd)
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    let l : Module.Dual F (X → F) := LinearMap.proj x
    have he : P.map l = ⊤ := by
      rw [← range_domRestrict]
      exact range_eq_top.mpr (surj_of_value (f := l.domRestrict P) (x := ⟨u,hu⟩) hx)
    have hk := sub_rank l P
    rw [he,finrank_top,finrank_self,hd] at hk
    obtain ⟨e,he'⟩ := ih (P ⊓ l.ker) (by omega)
    refine ⟨Fin.cons x e,fun f hf hz => he' f ⟨hf,hz 0⟩ fun i => ?_⟩
    simpa using hz i.succ

theorem RegV.clear_columns [FiniteDimensional F E] {e : X → Fin r → E}
    (he : RegularColumns B x (fun _ => 0) e) :
    ∃ h p, p ∈ B.forms h ∧ p x ≠ 0 ∧ ∀ i, FormV B h (fun y => p y • e y i) := by
  let b := finBasis F E
  let L := fun q : Fin r × Fin (finrank F E) =>
    ((0:Degrees ι),fun y => b.coord q.2 (e y q.1))
  obtain ⟨h,p,hp,hx,hl⟩ := System.clear_seeds (Set.finite_range L) B.forms_fg.stable
    (x := x) (by rintro _ ⟨q,rfl⟩; exact he q.1 (b.coord q.2))
  refine ⟨h,p,hp,hx,fun i => FormV.basis b fun j => ?_⟩
  have ht := hl _ (Set.mem_range_self (i,j))
  dsimp only [L] at ht
  rw [zero_add] at ht
  simp only [map_smul]
  exact ht

theorem FormV.lincomb {e : X → Fin r → E} (he : ∀ i, FormV B g (fun y => e y i))
    (t : Fin r → F) : FormV B g (fun y => Fintype.linearCombination F (e y) t) := by
  intro l
  have h : (fun y => l (Fintype.linearCombination F (e y) t)) =
      ∑ i, t i • (fun y => l (e y i)) := by
    funext y
    simp only [Fintype.linearCombination_apply,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
  rw [h]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (he i l))

end
end OctonionRank.RankTwenty.Hilbert
