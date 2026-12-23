module

public import OctonionRank.RankTwenty.Twists

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

def difIdeal (Γ : Type*) [AddCommGroup Γ] : Ideal (Twists Γ) :=
  Ideal.span (Set.range gap)

def Poly (T : Index Γ) : Prop := ∃ n, Kills (difIdeal Γ) T n

theorem gap_mem (a : Γ) : gap a ∈ difIdeal Γ := Ideal.subset_span (Set.mem_range_self _)

theorem pow_gap_mem (a : Γ) (n : ℕ) : gap a ^ n ∈ difIdeal Γ ^ n := mono_pow (gap_mem a) n

theorem gap_smul {I : Ideal (Twists Γ)} {a : Γ} (h : gap a ∈ I) (n : ℤ) :
    gap (n • a) ∈ I := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_smul,one_smul,gap_add]
    exact I.add_mem ih (I.mul_mem_left _ h)
  | pred n ih =>
    rw [sub_smul,one_smul,sub_eq_add_neg,gap_add,gap_neg]
    exact I.add_mem ih (I.mul_mem_left _ (I.mul_mem_left _ h))

theorem gap_sum {I : Ideal (Twists Γ)} {f : ι → Γ} (s : Finset ι)
    (h : ∀ i ∈ s, gap (f i) ∈ I) : gap (∑ i ∈ s, f i) ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,gap_add]
    exact I.add_mem (h i (Finset.mem_insert_self _ _))
      (I.mul_mem_left _ (ih fun _ hu => h _ (Finset.mem_insert_of_mem hu)))

theorem dif_le {I : Ideal (Twists Γ)} (h : ∀ a, gap a ∈ I) : difIdeal Γ ≤ I := by
  apply Ideal.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact h a

theorem send_ideal (f : Γ →+ Δ) : Ideal.map (send f) (difIdeal Γ) ≤ difIdeal Δ := by
  rw [Ideal.map_le_iff_le_comap]
  apply dif_le
  intro a
  change send f (gap a) ∈ difIdeal Δ
  rw [send_gap]
  exact gap_mem _

theorem send_ideal_eq {f : Γ →+ Δ} (hf : Function.Surjective f) :
    Ideal.map (send f) (difIdeal Γ) = difIdeal Δ := by
  refine le_antisymm (send_ideal f) (dif_le ?_)
  intro a
  obtain ⟨b,rfl⟩ := hf a
  rw [← send_gap]
  exact Ideal.mem_map_of_mem _ (gap_mem _)

variable {T S : Index Γ}

theorem Poly.add (h : Poly T) (h' : Poly S) : Poly (T+S) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := h'
  refine ⟨n+m,fun r hr => ?_⟩
  rw [LinearMap.add_apply,hn.mono (by omega : n ≤ n+m) _ hr,hm.mono (by omega : m ≤ n+m) _ hr,add_zero]

theorem Poly.sub (h : Poly T) (h' : Poly S) : Poly (T-S) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := h'
  refine ⟨n+m,fun r hr => ?_⟩
  rw [LinearMap.sub_apply,hn.mono (by omega : n ≤ n+m) _ hr,hm.mono (by omega : m ≤ n+m) _ hr,sub_zero]

theorem Poly.twist (h : Poly T) (q : Twists Γ) : Poly (twist q T) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,fun _ hr => hn _ (Ideal.mul_mem_left _ q hr)⟩

abbrev Degrees (ι : Type*) := ι → ℤ

def axis [DecidableEq ι] (i : ι) : Degrees ι := Pi.single i 1

theorem axis_sum [DecidableEq ι] [Fintype ι] (v : Degrees ι) :
    ∑ i, v i • axis i = v := by
  refine Eq.trans ?_ (Finset.univ_sum_single v)
  apply Finset.sum_congr rfl
  intro i _
  funext j
  simp [axis,Pi.single_apply]

theorem dif_axis [DecidableEq ι] [Finite ι] :
    difIdeal (Degrees ι) = Ideal.span (Set.range (fun i : ι => gap (axis i))) := by
  let _ := Fintype.ofFinite ι
  apply le_antisymm
  · apply dif_le
    intro a
    rw [← axis_sum a]
    exact gap_sum _ (fun i _ => gap_smul (a := axis i) (Ideal.subset_span (Set.mem_range_self (f := fun j => gap (axis j)) i)) _)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact gap_mem _

theorem dif_fg (ι : Type*) [Finite ι] : (difIdeal (Degrees ι)).FG := by
  classical
  rw [dif_axis]
  exact Submodule.fg_span (Set.finite_range _)

end
end OctonionRank.RankTwenty.Hilbert
