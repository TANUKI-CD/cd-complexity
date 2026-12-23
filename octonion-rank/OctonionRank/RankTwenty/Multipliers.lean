module

public import OctonionRank.RankTwenty.FrameGeometry

@[expose] public section

/-! The evaluated match space. Its elements are the multipliers of the
individual first rows. This description is independent of the choice of
a lift through either common kernel line. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

def times (v : ι → F) : (ι → F) →ₗ[F] (ι → F) where
  toFun u i := u i * v i
  map_add' u w := by funext i; exact add_mul _ _ _
  map_smul' r u := by funext i; exact mul_assoc _ _ _

theorem times_apply (v u : ι → F) (i : ι) : times v u i = u i * v i := rfl

theorem times_inj {v : ι → F} (hv : ∀ i, v i ≠ 0) : Function.Injective (times v) := by
  intro x y h
  funext i
  exact mul_right_cancel₀ (hv i) (congrFun h i)

def scaleRows (a : ι → Dual F V) (d : ι → F) : V →ₗ[F] (ι → F) :=
  LinearMap.pi fun i => d i • a i

theorem scaleRows_apply (a : ι → Dual F V) (d : ι → F) (v : V) (i : ι) :
    scaleRows a d v i = d i * a i v := rfl

def matching (a : ι → Dual F V) (U : Submodule F (ι → F)) : Submodule F (ι → F) where
  carrier := {d | ∀ v, scaleRows a d v ∈ U}
  add_mem' := by
    intro x y hx hy v
    have he : scaleRows a (x+y) v = scaleRows a x v + scaleRows a y v := by
      funext i
      exact add_mul _ _ _
    rw [he]
    exact U.add_mem (hx v) (hy v)
  zero_mem' := by
    intro v
    have he : scaleRows a 0 v = 0 := by funext i; exact zero_mul _
    rw [he]
    exact U.zero_mem
  smul_mem' := by
    intro r x hx v
    have he : scaleRows a (r • x) v = r • scaleRows a x v := by
      funext i
      exact mul_assoc _ _ _
    rw [he]
    exact U.smul_mem _ (hx v)

theorem mem_matching {a : ι → Dual F V} {U : Submodule F (ι → F)} {d : ι → F} :
    d ∈ matching a U ↔ ∀ v, scaleRows a d v ∈ U := Iff.rfl

theorem matching_iff {a : ι → Dual F V} {U : Submodule F (ι → F)} {d : ι → F} :
    d ∈ matching a U ↔ (scaleRows a d).range ≤ U := by
  constructor
  · rintro h _ ⟨x,rfl⟩
    exact mem_matching.mp h x
  · intro h
    exact mem_matching.mpr fun _ => h (mem_range_self _ _)

theorem matching_mono (a : ι → Dual F V) {U U' : Submodule F (ι → F)} (h : U ≤ U') :
    matching a U ≤ matching a U' :=
  fun _ hd => matching_iff.mpr ((matching_iff.mp hd).trans h)

theorem matching_le [Fintype ι] [Infinite F] (a : ι → Dual F V) (U : Submodule F (ι → F))
    (ha : ∀ i, ∃ v, a i v ≠ 0) : finrank F (matching a U) ≤ finrank F U := by
  obtain ⟨v,hv⟩ := avoid_forms a Finset.univ (fun i _ => ha i)
  let D := times (fun i => a i v)
  have hd : Function.Injective D := times_inj (fun i => hv i (Finset.mem_univ i))
  have he : (matching a U).map D ≤ U := by
    rintro _ ⟨d,hd,rfl⟩
    exact mem_matching.mp hd v
  exact (dim_map D hd _).symm.le.trans (Submodule.finrank_mono he)

def restricted (a : ι → Dual F V) (W : Submodule F V) (s : Finset ι) : s → Dual F W :=
  fun i => (a i).domRestrict W

theorem restricted_apply (a : ι → Dual F V) (W : Submodule F V) (s : Finset ι)
    (i : s) (v : W) : restricted a W s i v = a i v := rfl

theorem restricted_live [Fintype ι] (a : ι → Dual F V) (W : Submodule F V) (i : used a W) :
    ∃ w : W, restricted a W (used a W) i w ≠ 0 := by
  obtain ⟨v,hv,h⟩ := mem_used.mp i.property
  exact ⟨⟨v,hv⟩,h⟩

variable {a b c : ι → Form F} {W P : Space F} {s : Finset ι}

def multiplierSpace (a b : ι → Form F) (W P : Space F) (s : Finset ι) :
    Submodule F (s → F) := matching (restricted a W s) (P.map (evaluate b s))

def matchDim (a b : ι → Form F) (W P : Space F) (s : Finset ι) : ℕ :=
  finrank F (multiplierSpace a b W P s)

theorem matchDim_le [Infinite F] [Fintype ι] (a b : ι → Form F) (W P : Space F) :
    matchDim a b W P (used a W) ≤ finrank F (P.map (evaluate b (used a W))) :=
  matching_le _ _ (restricted_live a W)

def multMap (s : Finset ι) (b : ι → Form F) (e : Vec 8 F ≃ₗ[F] Vec 8 F)
    (w : Vec 3 F) (r : s → F) : Cols F →ₗ[F] (s → F) :=
  (times r).comp ((evaluate b s).comp (e.toLinearMap.comp (atInput w)))

theorem multMap_apply (s : Finset ι) (b : ι → Form F) (e : Vec 8 F ≃ₗ[F] Vec 8 F)
    (w : Vec 3 F) (r : s → F) (x : Cols F) (i : s) :
    multMap s b e w r x i = b i (e (atInput w x)) * r i := rfl

theorem match_at {α : s → Vec 3 F} {β : s → Vec 8 F} {x : Cols F}
    (hx : x ∈ matchSpace α β) (w u : Vec 3 F) (i : s) :
    dot (α i) w * dot (β i) (atInput u x) =
      dot (α i) u * dot (β i) (atInput w x) := by
  rw [dot_atInput]
  change _ = (∑ j, α i j * u j) * _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  linear_combination u j * match_evaluation hx w i j

theorem multMap_image (e : Frame W) (f : Vec 8 F ≃ₗ[F] Vec 8 F)
    (hf : four.map f.toLinearMap ≤ P)
    (w : Vec 3 F) (hw : ∀ i : s, a i (e.A w) ≠ 0)
    {x : Cols F} (hx : x ∈ matchSpace (fun i : s => coeff e.A (a i))
      (fun i => coeff f.toLinearMap (b i)))
    (hx' : ∀ u, IsFour (atInput u x)) :
    multMap s b f w (fun i => (a i (e.A w))⁻¹) x ∈ multiplierSpace a b W P s := by
  apply mem_matching.mpr
  intro u
  obtain ⟨v,hv⟩ := e.obtain_A u.property
  refine ⟨f (atInput v x),hf (Submodule.mem_map_of_mem (hx' v)),?_⟩
  funext i
  have he := match_at hx w v i
  simp only [dot_coeff,LinearEquiv.coe_coe,hv] at he
  change b i (f (atInput v x)) = b i (f (atInput w x)) * (a i (e.A w))⁻¹ * a i u
  rw [mul_right_comm, mul_comm (b i (f (atInput w x))), ← he, mul_comm (a i (e.A w)),
    mul_assoc, mul_inv_cancel₀ (hw i), mul_one]

theorem multMap_null (e : Frame W) (f : Vec 8 F ≃ₗ[F] Vec 8 F)
    (w : Vec 3 F) (hw : ∀ i : s, a i (e.A w) ≠ 0)
    {x : Cols F} (hx : x ∈ matchSpace (fun i : s => coeff e.A (a i))
      (fun i => coeff f.toLinearMap (b i)))
    (hz : multMap s b f w (fun i => (a i (e.A w))⁻¹) x = 0) (j : Fin 3) :
    f (x j) ∈ (evaluate b s).ker := by
  apply mem_evaluate_ker.mpr
  intro i hi
  let k : s := ⟨i,hi⟩
  have he := match_evaluation hx w k j
  simp only [dot_coeff,LinearEquiv.coe_coe] at he
  have hh : b k (f (atInput w x)) * (a k (e.A w))⁻¹ = 0 := congrFun hz k
  rw [(mul_eq_zero.mp hh).resolve_right (inv_ne_zero (hw k)),mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (hw k)

theorem raw_le [Infinite F] [Fintype ι] (e : Frame W) (f : Vec 8 F ≃ₗ[F] Vec 8 F)
    (hf : four.map f.toLinearMap ≤ P)
    (hs : s = used a W)
    (hx : ∀ x ∈ matchSpace (fun i : s => coeff e.A (a i))
      (fun i => coeff f.toLinearMap (b i)), ∀ u, IsFour (atInput u x)) :
    finrank F (matchSpace (fun i : s => coeff e.A (a i)) (fun i => coeff f.toLinearMap (b i))) ≤
    matchDim a b W P s + 3 * finrank F (evaluate b s).ker := by
  obtain ⟨v,hv,hav⟩ := generic_input a W
  obtain ⟨w,rfl⟩ := e.obtain_A hv
  have hw (i : s) : a i (e.A w) ≠ 0 :=
    mem_supp.mp (hav.symm.le (hs.le i.property))
  let T := matchSpace (fun i : s => coeff e.A (a i)) (fun i => coeff f.toLinearMap (b i))
  let L := multMap s b f w (fun i => (a i (e.A w))⁻¹)
  have hl : T.map L ≤ multiplierSpace a b W P s := by
    rintro _ ⟨x,hx',rfl⟩
    exact multMap_image e f hf w hw hx' (hx x hx')
  let K := T ⊓ L.ker
  let g : K →ₗ[F] (Fin 3 → (evaluate b s).ker) := {
    toFun x j := ⟨f (x.val j),multMap_null e f w hw x.property.1 x.property.2 j⟩
    map_add' u v := by funext j; apply Subtype.ext; exact map_add f _ _
    map_smul' r v := by funext j; apply Subtype.ext; exact map_smul f _ _ }
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    funext j
    exact f.injective (congrArg Subtype.val (congrFun h j))
  have hk := finrank_le_finrank_of_injective hg
  simp [Module.finrank_pi_fintype] at hk
  have h₁ := Submodule.finrank_mono hl
  have h₂ := dim_map_inf L T
  exact h₂.ge.trans (Nat.add_le_add h₁ hk)

end
end OctonionRank.RankTwenty
