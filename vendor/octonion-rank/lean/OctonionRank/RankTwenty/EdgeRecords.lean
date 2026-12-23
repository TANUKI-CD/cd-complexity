module

public import OctonionRank.RankTwenty.BoardFull

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Edge
variable {A B C D : Edge Γ} {F : Index (Γ × ℤ × ℤ)} {k : ℕ} {g : Γ} {n b c m : ℤ}


abbrev Table (Γ : Type*) := Γ → ℤ → ℤ → ℚ

structure Records (A : Edge Γ) (f : Table Γ) : Prop where
  left : ∀ c, Poly (A.1 c) ∧ ∀ᶠ b in atTop, ∀ g, value (A.1 c) (g,b) = f g b c
  right : ∀ b, Poly (A.2 b) ∧ ∀ᶠ c in atTop, ∀ g, value (A.2 b) (g,c) = f g b c

variable {f h : Table Γ}

theorem Records.sub (ha : A.Records f) (hb : B.Records h) : (A-B).Records (f-h) := by
  constructor
  · intro c
    refine ⟨(ha.left c).1.sub (hb.left c).1,?_⟩
    filter_upwards [(ha.left c).2,(hb.left c).2] with b hp hq g
    exact congrArg₂ (· - ·) (hp g) (hq g)
  intro b
  refine ⟨(ha.right b).1.sub (hb.right b).1,?_⟩
  filter_upwards [(ha.right b).2,(hb.right b).2] with c hp hq g
  exact congrArg₂ (· - ·) (hp g) (hq g)

theorem Records.shift (ha : A.Records f) (u : Γ) (r s : ℤ) :
    (A.shift u r s).Records (fun g b c => f (g-u) (b-r) (c-s)) := by
  constructor
  · intro c
    refine ⟨(ha.left (c-s)).1.twist _,?_⟩
    obtain ⟨m,hm⟩ := eventually_atTop.mp (ha.left (c-s)).2
    filter_upwards [eventually_ge_atTop (m+r)] with b hb g
    rw [Edge.shift,value_shift,Prod.mk_sub_mk,hm _ (by omega)]
  intro b
  refine ⟨(ha.right (b-r)).1.twist _,?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ha.right (b-r)).2
  filter_upwards [eventually_ge_atTop (m+s)] with c hc g
  rw [Edge.shift,value_shift,Prod.mk_sub_mk,hm _ (by omega)]

theorem unique_part [Finite ι] {S T : Index (Degrees ι × ℤ)}
    (hs : Poly S) (ht : Poly T) (he : ∀ᶠ n in atTop, ∀ g, value S (g,n) = value T (g,n)) :
    S = T := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  let r := (enlarge ι).symm.toAddMonoidHom
  have hh : subst r S = subst r T := by
    apply (hs.subst _).unique (ht.subst _)
    unfold TailZero
    filter_upwards [eventually_ge_atTop (enlarge ι (0,m))] with d hd
    rw [value_sub,value_subst,value_subst]
    exact sub_eq_zero.mpr (hm _ (hd (.inr ())) _)
  apply index_ext
  intro p
  have h := congrArg (fun T => value T (enlarge ι p)) hh
  simpa only [value_subst,r,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply] using h

theorem Records.eq [Finite ι] {A B : Edge (Degrees ι)} {f h : Table (Degrees ι)}
    (ha : A.Records f) (hb : B.Records h) (he : ∀ g b c, f g b c = h g b c) : A = B := by
  apply Prod.ext
  · funext c
    apply unique_part (ha.left c).1 (hb.left c).1
    filter_upwards [(ha.left c).2,(hb.left c).2] with b hp hq g
    rw [hp,hq,he]
  funext b
  apply unique_part (ha.right b).1 (hb.right b).1
  filter_upwards [(ha.right b).2,(hb.right b).2] with c hp hq g
  rw [hp,hq,he]

end Edge

end
end OctonionRank.RankTwenty.Hilbert
