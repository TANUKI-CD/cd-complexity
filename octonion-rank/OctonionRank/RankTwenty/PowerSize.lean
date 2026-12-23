module

public import OctonionRank.RankTwenty.PowerDivide

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {f k : E → F} {n m : ℤ} {l : Module.Dual F E} {a : E}
  {X ι α : Type*} {B : Cone F Γ X σ} {g : Γ} {p : X → F}

theorem powers_exact (ha : l a = 1) {e : V →ₗ[F] E}
    (he : ∀ u, l u = 0 ↔ ∃ v, e v = u) (n : ℤ) :
    (powersMap n e).ker = (powersTimes n l).range := by
  ext f
  rw [LinearMap.mem_ker]
  constructor
  · intro hf
    have hz : ∀ u, l u = 0 → f.1 u = 0 := by
      intro u hu
      obtain ⟨v,rfl⟩ := (he u).mp hu
      exact congrFun (congrArg Subtype.val hf) v
    obtain ⟨g,hg,h⟩ := powers_divide f.2 ha hz
    exact ⟨⟨g,hg⟩,Subtype.ext h.symm⟩
  rintro ⟨g,rfl⟩
  apply Subtype.ext
  funext v
  change g.1 (e v) * l (e v) = 0
  rw [(he _).mpr ⟨_,rfl⟩,mul_zero]

theorem powers_dim [Infinite F] [FiniteDimensional F E] [FiniteDimensional F V]
    (ha : l a = 1) {e : V →ₗ[F] E} {d : E →ₗ[F] V}
    (he : ∀ u, l u = 0 ↔ ∃ v, e v = u) (hd : Function.LeftInverse d e) (n : ℤ) :
    finrank F (powers F V n) + finrank F (powers F E (n-1)) = finrank F (powers F E n) := by
  have hs : Function.Surjective (powersMap n e) := by
    intro f
    exact ⟨powersMap n d f,Subtype.ext (funext fun v => congrArg f.1 (hd v))⟩
  have h := (powersMap n e).finrank_range_add_finrank_ker
  rwa [range_eq_top.mpr hs,finrank_top,powers_exact ha he,
    finrank_range_of_inj (powersTimes_injective (ha.trans_ne one_ne_zero) _)] at h

def powerSize (F : Type*) [Field F] (r : ℕ) (n : ℤ) := finrank F (powers F (Fin r → F) n)

def tailIn (F : Type*) [Field F] (r : ℕ) : (Fin r → F) →ₗ[F] (Fin (r+1) → F) where
  toFun f := Fin.cons 0 f
  map_add' f k := by funext i; cases i using Fin.cases <;> simp
  map_smul' s f := by funext i; cases i using Fin.cases <;> simp

def tailOut (F : Type*) [Field F] (r : ℕ) : (Fin (r+1) → F) →ₗ[F] (Fin r → F) :=
  LinearMap.pi fun i => LinearMap.proj i.succ

theorem powerSize_succ (F : Type*) [Field F] [Infinite F] (r : ℕ) (n : ℤ) :
    powerSize F (r+1) n = powerSize F r n + powerSize F (r+1) (n-1) := by
  symm
  refine powers_dim (l := LinearMap.proj 0) (a := fun _ => 1) rfl (e := tailIn F r)
    (d := tailOut F r) ?_ ?_ _
  · intro u
    constructor
    · intro h
      refine ⟨fun i => u i.succ,?_⟩
      funext i
      cases i using Fin.cases
      · exact h.symm
      simp [tailIn]
    rintro ⟨v,rfl⟩
    rfl
  intro v
  funext i
  change (tailIn F r v) i.succ = _
  simp [tailIn]

theorem powers_zero (F E : Type*) [Field F] [AddCommGroup E] [Module F E] :
    powers F E 0 = Submodule.span F {1} := by
  refine le_antisymm (fun f hf => Submodule.mem_span_singleton.mpr ⟨f 0,?_⟩)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr powers_one)
  funext a
  rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,powers_degree_zero hf 0 a]

theorem powerSize_one (F : Type*) [Field F] [Infinite F] {n : ℤ} (hn : 0 ≤ n) :
    powerSize F 1 n = 1 := by
  lift n to ℕ using hn
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    rw [powerSize,powers_zero,finrank_span_singleton one_ne_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    have he : powers F (Fin 0 → F) ((n:ℤ)+1) = ⊥ := by
      apply bot_unique
      intro f hf
      change f = 0
      funext a
      rw [Subsingleton.elim a 0]
      exact powers_at_zero hf (by omega)
    have hz : powerSize F 0 ((n:ℤ)+1) = 0 := by rw [powerSize,he,finrank_bot]
    rw [powerSize_succ F 0,hz,zero_add,add_sub_cancel_right,ih]

end
end OctonionRank.RankTwenty.Hilbert
