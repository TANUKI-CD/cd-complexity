module

public import OctonionRank.RankTwenty.LeadingFlag

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


namespace Triality
abbrev Map8 (F : Type*) [Field F] := Vec 8 F →ₗ[F] Vec 8 F
variable {S W U V : Space F} {A B C L M : Map8 F}
  {x y z r u v w p q : Vec 8 F} {i : Labels} {a b c : Factors F} {t : F}

def Aligned (S : Space F) (A B : Map8 F) :=
  ∀ ⦃u v⦄, u ∈ S → v ∈ S → partner (A u) (B v) = partner (A v) (B u)

def Parallel (S : Space F) (A B : Map8 F) (a b : Factors F) :=
  ∀ (i : Labels) ⦃u v⦄, u ∈ S → v ∈ S → a i (A u) * b i (B v) = a i (A v) * b i (B u)

def Injects (S : Space F) (A : Map8 F) := Set.InjOn A (S : Set (Vec 8 F))

theorem Injects.ne (h : Injects S A) (hu : u ∈ S) (hn : u ≠ 0) :
    A u ≠ 0 := fun he => hn (h hu S.zero_mem (he.trans (map_zero _).symm))

theorem Injects.dim (h : Injects S A) : finrank F (S.map A) = finrank F S := by
  have he : S ⊓ A.ker = ⊥ := by
    apply bot_unique
    intro u hu
    exact h hu.1 S.zero_mem ((LinearMap.mem_ker.mp hu.2).trans (map_zero _).symm)
  have ht := sub_rank A S
  rwa [he,finrank_bot,add_zero] at ht

theorem Parallel.aligned (h : Parallel S A B a b) (hl : Law a b c) : Aligned S A B := by
  intro u v hu hv
  apply polar_ext
  intro w
  rw [← cyc_partner_polar,← cyc_partner_polar,cyc_rot,cyc_rot w,hl,hl]
  exact Finset.sum_congr rfl fun i _ => by rw [h i hu hv]

theorem sign_switch (d : Vec 8 F → Vec 8 F → Vec 8 F → Vec 8 F) (h₂ : (2:F) ≠ 0)
    (hs : ∀ ⦃x y z⦄, x ∈ S → y ∈ S → z ∈ S → d x y z = d x z y)
    (hk : ∀ ⦃x y z⦄, x ∈ S → y ∈ S → z ∈ S → d x y z = -d y x z)
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) : d u v w = 0 := by
  have he : d u v w = -d u v w := by
    calc
      _ = d u w v := hs hu hv hw
      _ = -d w u v := hk hu hw hv
      _ = -d w v u := congrArg Neg.neg (hs hw hu hv)
      _ = d v w u := by rw [hk hw hv hu,neg_neg]
      _ = d v u w := hs hv hw hu
      _ = _ := hk hv hu hw
  exact (smul_eq_zero.mp (show (2:F) • d u v w = 0 from by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he)).resolve_left h₂

theorem Aligned.in_P (h : Aligned S A B) (h₂ : (2:F) ≠ 0) (hs : Singular (S.map A))
    (hu : u ∈ S) (hv : v ∈ S) : partner (A u) (B v) ∈ commonP (S.map A) := by
  apply mem_P.mpr
  rintro _ ⟨w,hw,rfl⟩
  apply mem_next.mp
  apply (partner_eq_zero _ _).mp
  exact sign_switch (fun i j k => partner (partner (A j) (B k)) (A i)) h₂
    (fun i _ _ _ hj hk => congrArg (fun l => partner l (A i)) (h hj hk))
    (fun _ _ _ hi hj _ => commuteR hs (Submodule.mem_map_of_mem hj) (Submodule.mem_map_of_mem hi) _)
    hw hu hv

theorem Aligned.in_N (h : Aligned S A B) (h₂ : (2:F) ≠ 0) (hs : Singular (S.map B))
    (hu : u ∈ S) (hv : v ∈ S) : partner (A u) (B v) ∈ commonN (S.map B) := by
  apply mem_N.mpr
  rintro _ ⟨w,hw,rfl⟩
  apply mem_next.mp
  apply (partner_eq_zero _ _).mp
  exact sign_switch (fun i j k => partner (B i) (partner (A k) (B j))) h₂
    (fun i _ _ _ hj hk => congrArg (partner (B i)) (h hk hj))
    (fun _ _ _ hi hj _ => commuteL hs (Submodule.mem_map_of_mem hi) (Submodule.mem_map_of_mem hj) _)
    hw hv hu

end Triality

end
end OctonionRank.RankTwenty.Hilbert
