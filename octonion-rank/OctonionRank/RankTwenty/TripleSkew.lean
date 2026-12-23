module

public import OctonionRank.RankTwenty.FlagSum

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


namespace Triality
variable {S W U V : Space F} {A B C L M : Map8 F}
  {x y z r u v w p q : Vec 8 F} {i : Labels} {a b c : Factors F} {t : F}

abbrev Square8 (F : Type*) [Field F] := TensorSquare F (Vec 8 F)
variable {D : Three → Vec 8 F}

def skewPart (F : Type*) [Field F] (D : Three → Vec 8 F) : Submodule F (Square8 F) :=
  Submodule.span F (Set.range (wedgeFrame F D))

def mixedSpace (W : Space F) (D : Three → Vec 8 F) (r : Vec 8 F) :=
  skewPart F D ⊔ W.map (outer F r)

theorem skew_eq {T : Square8 F} (h : T ∈ skewPart F D) (l m : Form F) :
    coeff₂ l m T + coeff₂ m l T = 0 := by
  have hh : skewPart F D ≤ (coeff₂ l m + coeff₂ m l).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.add_apply,wedgeFrame,coeff₂_apply,coeff₂_apply]
    ring
  exact hh h

theorem skew_diag {T : Square8 F} (h : T ∈ skewPart F D) (l : Form F) :
    coeff₂ l l T = 0 := by
  have hh : skewPart F D ≤ (coeff₂ l l).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [wedgeFrame,coeff₂_apply,mul_comm,sub_self]
  exact hh h

theorem mixed_disjoint (hn : r ≠ 0) (D : Three → Vec 8 F) (W : Space F) :
    Disjoint (skewPart F D) (W.map (outer F r)) := by
  let l : Form F := zornPolarForm.flip (normal r)
  have hl : l r = 1 := normal_one hn
  apply disjoint_iff.mpr
  apply bot_unique
  rintro _ ⟨ht,u,hu,rfl⟩
  have he := skew_diag ht l
  rw [outer_coeff,hl,one_mul] at he
  have hu' : ∀ m : Form F, m u = 0 := by
    intro m
    have hh := skew_eq ht l m
    rw [outer_coeff,outer_coeff,hl,he,one_mul,mul_zero,add_zero] at hh
    exact hh
  have hz := polar_ext (u := u) (v := (0 : Vec 8 F)) (fun w => by
    rw [show zornPolar 0 w = 0 from map_zero (zornPolarForm.flip w)]
    exact hu' (zornPolarForm.flip w))
  rw [hz,map_zero]
  exact Submodule.zero_mem _

theorem outer_inj (hn : r ≠ 0) : Function.Injective (outer F r) := by
  let l : Form F := zornPolarForm.flip (normal r)
  have hl : l r = 1 := normal_one hn
  intro u v he
  have hh : l r • u = l r • v := LinearMap.congr_fun he l
  rwa [hl,one_smul,one_smul] at hh

end Triality

end
end OctonionRank.RankTwenty.Hilbert
