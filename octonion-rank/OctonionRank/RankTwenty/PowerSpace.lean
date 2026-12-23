module

public import OctonionRank.RankTwenty.ConeOriented

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {f k : E → F} {n m : ℤ} {l : Module.Dual F E} {a : E}
  {X ι α : Type*} {B : Cone F Γ X σ} {g : Γ} {p : X → F}

def linearCone (F E : Type*) [Field F] [AddCommGroup E] [Module F E] :
    Cone F ℤ E (Module.Dual F E) := ⟨fun _ => 1,fun l => l⟩

def powers (F E : Type*) [Field F] [AddCommGroup E] [Module F E] := (linearCone F E).forms

theorem powers_one : (1 : E → F) ∈ powers F E 0 := (linearCone F E).one
theorem powers_const (c : F) : (fun _ : E => c) ∈ powers F E 0 :=
  (linearCone F E).constant c

theorem powers_linear (l : Module.Dual F E) : (⇑l) ∈ powers F E 1 :=
  (linearCone F E).variable_mem l

theorem powers_mul (hf : f ∈ powers F E n) (hk : k ∈ powers F E m) :
    f*k ∈ powers F E (n+m) := Cone.mul hf hk

theorem powers_induction {P : ℤ → (E → F) → Prop} (hf : f ∈ powers F E n)
    (one : P 0 1) (zero : ∀ n, P n 0)
    (add : ∀ n f k, P n f → P n k → P n (f+k))
    (smul : ∀ n (r : F) f, P n f → P n (r • f))
    (mul : ∀ (l : Module.Dual F E) n f, f ∈ powers F E n → P n f → P (n+1) (f*l)) : P n f := by
  refine (generated_induction (P := fun n f => f ∈ powers F E n ∧ P n f) hf
    ?_ (fun n => ⟨Submodule.zero_mem _,zero n⟩) ?_ ?_ ?_).2
  · intro n f hn
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hn)
    exact ⟨powers_one,one⟩
  · rintro n f k ⟨hf,hf'⟩ ⟨hk,hk'⟩
    exact ⟨Submodule.add_mem _ hf hk,add _ _ _ hf' hk'⟩
  · rintro n c f ⟨hf,hf'⟩
    exact ⟨Submodule.smul_mem _ c hf,smul _ _ _ hf'⟩
  rintro l n f ⟨hf,hf'⟩
  rw [Cone.op,smul_eq_mul,mul_comm]
  exact ⟨powers_mul hf (powers_linear l),mul l n f hf hf'⟩

theorem powers_pull (hf : f ∈ powers F E n) (g : V →ₗ[F] E) : f ∘ g ∈ powers F V n := by
  refine powers_induction (P := fun n f => f ∘ g ∈ powers F V n) hf powers_one
    (fun _ => Submodule.zero_mem _) (fun _ _ _ h k => Submodule.add_mem _ h k)
    (fun _ r _ h => Submodule.smul_mem _ r h) ?_
  exact fun l _ _ _ h => powers_mul h (powers_linear (l.comp g))

theorem powers_neg (hf : f ∈ powers F E n) (hn : n < 0) : f = 0 := by
  refine powers_induction (P := fun n f => n < 0 → f = 0) hf (by intro h; omega) (fun _ _ => rfl)
    (fun _ _ _ h k hn => by rw [h hn,k hn,add_zero])
    (fun _ _ _ h hn => by rw [h hn,smul_zero]) ?_ hn
  intro l n f _ h hn
  rw [h (by omega),zero_mul]

theorem powers_degree_zero (hf : f ∈ powers F E 0) (a b : E) : f a = f b := by
  refine powers_induction (P := fun n f => n = 0 → f a = f b) hf (fun _ => rfl)
    (fun _ _ => rfl) ?_ ?_ ?_ rfl
  · intro n f k h h' he
    rw [Pi.add_apply,h he,h' he,Pi.add_apply]
  · intro n r f h he
    rw [Pi.smul_apply,h he,Pi.smul_apply]
  intro l n f hf _ hn
  rw [powers_neg hf (by omega),zero_mul]
  rfl

theorem powers_at_zero (hf : f ∈ powers F E n) (hn : n ≠ 0) : f 0 = 0 := by
  refine powers_induction (P := fun n f => n ≠ 0 → f 0 = 0) hf
    (fun h => (h rfl).elim) (fun _ _ => rfl) ?_ ?_ ?_ hn
  · intro n f k h h' he
    rw [Pi.add_apply,h he,h' he,add_zero]
  · intro n r f h he
    rw [Pi.smul_apply,h he,smul_zero]
  intro l n f _ _ _
  rw [Pi.mul_apply,map_zero,mul_zero]

end
end OctonionRank.RankTwenty.Hilbert
