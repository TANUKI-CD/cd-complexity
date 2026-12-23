module

public import OctonionRank.RankTwenty.BoardFree

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Numerical Filter Cone

namespace Board

variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {x : X} {g h : Degrees ι} {b c : ℤ}
  {M : Pieces F (Degrees (More (More ι))) ((X × E) × E → V)}
  {P Q : System ((B.wide a).wide a) V}
variable {U W R Y : X → Submodule F E} {f m : X → Module.Dual F E}
  {S D : Set (Site X E)} {k : Grid ι} {l : Site X E → F}

open Hilbert.System

theorem absent_origin (hb : b ≠ 0) :
    center (free B a (fun _ => ⊥) (fun _ => ⊥)) b 0 = zero B (E → E → F) := by
  apply le_antisymm _ (System.zero_le _)
  intro x g u hu
  rw [mem_center,free,mem_trim] at hu
  obtain ⟨⟨v,hv,he⟩,ho⟩ := hu
  have hz := reg_fiber (reg_constant_term (show
    Reg ((B.wide a).wide a) ((x,0),0) (place g b 0) v from hv))
  rw [SameOn,Cone.near_zero_iff,Cone.near_zero_iff] at he
  rw [Off,Cone.near_zero_iff,Cone.near_zero_iff] at ho
  change u =ᶠ[B.near x] 0
  filter_upwards [hz,he,ho] with y hy hh ht
  funext s t
  by_cases hi : ((y,s),t) ∈ domain (fun _ => (⊥ : Submodule F E)) (fun _ => ⊥)
  · obtain ⟨rfl,rfl⟩ : s = 0 ∧ t = 0 := by simpa [domain] using hi
    exact (hh 0 0 hi).symm.trans (powers_at_zero hy hb)
  exact ht s t hi

variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

theorem constant_value (hb : B.Complete) (a : Basis α F E) (U W : X → Submodule F E) :
    (center (free B a U W) 0 0).chi = B.polyIndex := by
  rw [← (center_coherent (free_coherent B a U W) 0 0).rank hb (fun _ => atZero E F),
    constant_range,constant_kernel,chi_zero hb,add_zero,regular_chi hb]

theorem center_step (hb : B.Complete) (hs : D ⊆ S)
    (hh : ∀ x, Coordinate ((B.wide a).wide a) ((x,0),0) S D k l) (b c : ℤ) :
    (center ((regular ((B.wide a).wide a)).trim D) b c).chi +
      (center (((regular ((B.wide a).wide a)).trim S).shift k) b c).chi =
      (center ((regular ((B.wide a).wide a)).trim S) b c).chi := by
  have hp := (regular_coherent ((B.wide a).wide a)).trim S
  have he := center_delta (b := b) (c := c) (hp.shift k) (zero_coherent _)
    (hp.kernel (mask D F)) (zero_coherent _) hb (System.zero_le _) (System.zero_le _)
    (fun x => (hh x).comparison (regular_free _))
  rw [delta,delta,sub_left_inj] at he
  rw [he,center_kernel,← trim_trim (regular _) hs,show ((regular ((B.wide a).wide a)).trim S).trim D =
    ((regular ((B.wide a).wide a)).trim S).range (mask D F) from rfl,center_range]
  exact (center_coherent hp _ _).rank hb _

theorem line_value [FiniteDimensional F E] (hb : B.Complete)
    (hf : CutLine B U (fun _ => ⊥) g f) (hu : Bundled B U)
    (a : Basis α F E) (n : ℤ) (hn : 0 ≤ n) :
    (center (free B a U (fun _ => ⊥)) n 0).chi = twist (t (n • g)) B.polyIndex := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hn
  clear hn
  induction n with
  | zero => simp only [Int.ofNat_zero,zero_smul,t_zero,twist_one]; exact constant_value hb _ _ _
  | succ n ih =>
    have hh := center_step (S := domain U (fun _ => ⊥)) (D := domain (fun _ => ⊥) (fun _ => ⊥)) hb (fun p h => ⟨hf.le _ h.1,h.2⟩)
      (coord_first a (fun _ => ⊥) hf hu) (n+1) 0
    rw [center_shift,sub_zero,add_sub_cancel_right] at hh
    change (center (free B a (fun _ => ⊥) (fun _ => ⊥)) _ _).chi +
      ((center (free B a U (fun _ => ⊥)) _ _).shift _).chi =
      (center (free B a U (fun _ => ⊥)) _ _).chi at hh
    rw [absent_origin (by omega),chi_zero hb,zero_add,
      (center_coherent (free_coherent _ _ _ _) _ _).chi_shift hb,ih,← twist_mul,← t_add] at hh
    rw [Nat.cast_add,Nat.cast_one,← hh,add_smul,one_smul,add_comm g]

end Board

end
end OctonionRank.RankTwenty.Hilbert
