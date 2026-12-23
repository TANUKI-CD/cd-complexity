module

public import OctonionRank.RankTwenty.GraphView

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {ι κ τ : Type*} [DecidableEq κ]
  {A : Action F (Degrees ι) E σ} {D : Action F (Degrees κ) E τ}
  {M N L : Pieces F (Degrees ι × Degrees κ) E} {g : Degrees ι} {h : Degrees κ}
  {u : E} {c : Together A D}

open Numerical Filter

variable {X : Type*} {B : Cone F (Degrees ι) X σ}
  {S : Set X} {P Q : System B V}
  {L' : Degrees κ →+ Degrees ι} {π : E →ₗ[F] (X → V)}

namespace View
variable (v : View A D B S L' π) {x : X}

def mon (v : View A D B S L' π) (w : List τ) := (w.map v.coord).prod

theorem mon_step (w : List τ) (u : E) : π (D.word w u) = v.mon w • π u := by
  induction w with
  | nil => simp [mon]
  | cons j w ih =>
    rw [Action.word_cons,v.other,ih]
    simp [mon,mul_smul]

theorem mon_reg (hx : x ∈ S) (w : List τ) : Reg B x (L' (D.count w)) (v.mon w) := by
  induction w with
  | nil => simpa [mon] using (reg_one (B := B) (x := x))
  | cons j w ih =>
    rw [Action.count_cons,map_add]
    exact (v.scale x hx j).mul ih

theorem mon_visible [Finite κ] (hx : x ∈ S) (hh : 0 ≤ h) :
    ∃ w, D.count w = h ∧ v.mon w x ≠ 0 := by
  let _ := Fintype.ofFinite κ
  let H := {a | ∃ w, D.count w = a ∧ v.mon w x ≠ 0}
  have hz : (0 : Degrees κ) ∈ H := ⟨[],by simp, by simp [mon]⟩
  have ha {a b : Degrees κ} (ha : a ∈ H) (hb : b ∈ H) : a+b ∈ H := by
    obtain ⟨u,rfl,hu⟩ := ha
    obtain ⟨w,rfl,hw⟩ := hb
    exact ⟨u++w,by simp,by simpa [mon] using mul_ne_zero hu hw⟩
  have hs (j : κ) (n : ℕ) : n • axis j ∈ H := by
    induction n with
    | zero => simpa
    | succ n ih =>
      obtain ⟨i,hi,hx'⟩ := v.visible x hx j
      rw [succ_nsmul]
      exact ha ih ⟨[i],by simp [hi],by simpa [mon] using hx'⟩
  have he (s : Finset κ) : (∑ j ∈ s, h j • axis j) ∈ H := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      apply ha _ ih
      have hj' := hs j (h j).toNat
      rw [← natCast_zsmul,Int.toNat_of_nonneg (show 0 ≤ h j from hh j)] at hj'
      exact hj'
  have h' := he Finset.univ
  rw [axis_sum] at h'
  exact h'

theorem cover_here [Finite κ] (hm : Stable c.both M) (hc : v.Covers M P) (hh : 0 ≤ h)
    (hx : x ∈ S) : P.shift (-L' h) x ≤ System.hull ((hm.slice h).push v.main) x := by
  obtain ⟨K,he,hl⟩ := hc
  obtain ⟨w,hw,hw'⟩ := v.mon_visible hx hh
  have hf := v.mon_reg hx w
  rw [hw] at hf
  intro g u hu
  rw [System.shift_apply,sub_neg_eq_add] at hu
  obtain ⟨a,f,hf',hy,hu⟩ := (he _ _ _).mp hu
  obtain ⟨t,ht,he'⟩ := hl _ hu
  apply System.unscale _ (reg_form hf') hy
  apply System.unscale _ hf hw'
  rw [← he',← v.mon_step,add_right_comm]
  apply local_of_mem
  have hi : D.word w t ∈ M (g + L' h + a,0 + D.count w) := hm.right_word ht w
  rw [zero_add,hw] at hi
  exact ⟨_,hi,rfl⟩

theorem equal_here [Finite κ] (hm : Stable c.both M) (hc : v.Covers M P) (hg : v.Good M P)
    (hh : 0 ≤ h) (hx : x ∈ S) :
    System.hull ((hm.slice h).push v.main) x = P.shift (-L' h) x := by
  refine le_antisymm ?_ (v.cover_here hm hc hh hx)
  intro g u hu
  refine (P.shift (-L' h)).lift (M := push π (slice M h)) ?_ hu
  rintro a _ ⟨w,hw,rfl⟩
  rw [System.shift_apply,sub_neg_eq_add]
  exact hg _ _ _ hw x hx

theorem extension [DecidableEq ι] [Finite σ] [Finite τ] [Finite ι] [Finite κ] [IsAlgClosed F]
    (hm : FinGen c.both M) (ha : Standard A) (hd : Standard D)
    (hb : B.Complete) (hc : v.Covers M P) (hg : v.Good M P)
    (hp : P.Coherent) (hq : Q.Coherent) (hl : Q ≤ P) (hs : P.Supported Q S)
    (hh : 0 ≤ h) : Extension (series (index (slice M h) (slice (v.test M Q) h)))
      (twist (t (-L' h)) (P.delta Q)) := by
  rw [v.slice_index hm ha hd,v.slice_test,← System.delta_shift hp hq hb]
  exact System.detect_extension (hp.shift _) (hq.shift _) hb
    (fun x g => hl x _) (hs.shift _) ((hm.slice hd.positive _).push v.main)
    (fun _ hx => v.equal_here hm.stable hc hg hh hx)

end View

end
end OctonionRank.RankTwenty.Hilbert
