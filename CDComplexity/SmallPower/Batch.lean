import CDComplexity.SmallPower.Alternate

/-!
# Batching with an arbitrary route

Every extra copy used by the route is available throughout the
alternating computation. Rounding to a multiple of the combined
batch size adds at most a factor of two to the final cost.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.SmallPower
open Local (State Slice same Fast link link_id multiplier factors fullTable cube_pad pad_mem)
open MachineProofs.LoopAlgebras Set
universe u

variable {L a b z B m M g : ℕ} {T U : Type}
  {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {S : Set A}

namespace Plan
variable (ρ : Plan L a b z)

def initial : State L a b Unit Unit where
  X := Slice.blank a b
  Y := Slice.blank a b
  old := same Unit Unit
  q := fun _ => ⟨0,ρ.hl⟩
  p := fun _ => ⟨0,ρ.hl⟩

theorem ready : Ready.{u} ρ ρ.initial 0 := by
  refine ⟨?_,blank_good ..,blank_good ..,by simp⟩
  rw [zero_mul]
  exact ⟨Fast.same _ _ _,(Fast.same _ _ _).congr (fun _ _ _ => eq_comm)⟩

theorem initial_size : Fintype.card ρ.initial.Space = 1 := by
  change Fintype.card (Unit × (Fin a → Unit) × (Fin a → Unit)) = 1
  simp

variable [Fintype T]

theorem initial_value (w : Weights A L) (x y : Data A L T) :
    ρ.code.value ρ.initial (fun v i _ => w (v,i)) (fun v t _ => x (v,t))
      (fun v t _ => y (v,t)) = cube w x y := by
  have he (i : Fin L) (h : Unit) (s t : A) :
      ρ.code.entry ρ.initial i h (fun _ => s) (fun _ => t) = s * t := by
    change link (@Eq Unit) (fun _ _ => ∑ _ : Fin a → Unit, ∑ _ : Fin a → Unit, s * t) = _
    rw [link_id]
    simp
  simp only [Code.value,he,Fintype.sum_unique,cube]

def cost (_ρ : Plan L a b z) (g B : ℕ) := multiplier a (a+1) * round L (factors a) (b^2) g (B*loss z a)

theorem full (route : Address.Route.{u} L (factors a) (b^2) M g)
    (h2 : IsUnit (2:R)) (hf : ρ.batch*M ∣ Fintype.card T)
    (hb : fullTable L a b ≤ Fintype.card T)
    (w : Weights A L) (x y : Data A L T)
    (hw : ∀ i, w i ∈ S) (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) :
    Steps R S (ρ.cost g (Fintype.card T)) {cube w x y} := by
  obtain ⟨j,hj⟩ := hf
  let f := 2^(factors a*b^2)*M*j
  have hc : Fintype.card T = ρ.volume 0 (a+1)*f := by rw [hj,batch];unfold f;ring
  rw [←ρ.initial_value w x y]
  exact ρ.ready.run route h2 (show 2^(factors a*b^2)*M ∣ f from dvd_mul_right _ _) (ρ.room hb)
    (by omega) hc (by rw [ρ.initial_size,mul_one]) _ (fun _ _ _ => .use (hw _))
    _ _ (fun _ _ _ => hx _) (fun _ _ _ => hy _)

end Plan

theorem Plan.cube_steps (ρ : Plan L a b z)
    (route : Address.Route.{u} L (factors a) (b^2) M g) (hm : 0 < M)
    (h2 : IsUnit (2:R))
    (hB : ρ.batch*M ≤ 2^m) (hT : fullTable L a b ≤ 2^m) :
    CubeSteps R L m (ρ.cost g (2*2^m)) := by
  intro A _ _ S w x y hw hx hy
  let q := ρ.batch*M
  have hq : 0 < q := Nat.mul_pos ρ.batch_pos hm
  let k := 2^m / q + 1
  have hlo : 2^m ≤ k*q := (Nat.lt_mul_div_succ _ hq).le.trans (by rw [mul_comm])
  have hhi : k*q ≤ 2*2^m := by
    unfold k
    rw [Nat.succ_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) hB
  let T := Fin (k*q)
  have ht : Fintype.card T = k*q := Fintype.card_fin _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Index m) ≤ Fintype.card T by rw [ht];simpa [Index] using hlo)
  rw [cube_pad e w x y]
  have h := (Steps.zero (R := R) (S := S)).chain
    (ρ.full route h2 (ht.symm ▸ dvd_mul_left _ _) ((hT.trans hlo).trans_eq ht.symm)
      w _ _ (fun i => Or.inl (hw i)) (pad_mem e x hx) (pad_mem e y hy))
  rw [zero_add,ht] at h
  apply h.mono
  unfold Plan.cost round
  gcongr

end CDComplexity.SmallPower
