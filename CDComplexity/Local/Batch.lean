import CDComplexity.Local.Alternate
import CDComplexity.Arithmetic.Cut

/-!
# Starting at the weighted cube and padding copies

The initial expression has two trivial blocks and one history. For
an arbitrary sufficiently large copy count we pad the final group
with zero data. All groups share the same weights.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open MachineProofs.LoopAlgebras Set
universe u

variable {L a b z B m : ℕ} {T U : Type}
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
  refine ⟨?_,Slice.blank_good ..,Slice.blank_good ..,by simp⟩
  rw [zero_mul]
  exact ⟨Fast.same _ _ _,(Fast.same _ _ _).congr (fun _ _ _ => eq_comm)⟩

theorem initial_size : Fintype.card ρ.initial.Space = 1 := by
  change Fintype.card (Unit × (Fin a → Unit) × (Fin a → Unit)) = 1
  simp

variable [Fintype T]

theorem initial_value (w : Weights A L) (x y : Data A L T) :
    ρ.initial.value ρ.code (fun v i _ => w (v,i)) (fun v t _ => x (v,t))
      (fun v t _ => y (v,t)) = cube w x y := by
  have he (i : Fin L) (h : Unit) (s t : A) :
      ρ.initial.entry ρ.code i h (fun _ => s) (fun _ => t) = s * t := by
    change link (@Eq Unit) (fun _ _ => ∑ _ : Fin a → Unit, ∑ _ : Fin a → Unit, s * t) = _
    rw [link_id]
    simp
  simp only [State.value,he,Fintype.sum_unique,cube]

def cost (_ρ : Plan L a b z) (B : ℕ) := multiplier a (a+1) * roundCost L (factors a) (b^2) (B*loss z a)

theorem full (h2 : IsUnit (2:R)) (hf : ρ.batch ∣ Fintype.card T)
    (hb : fullTable L a b ≤ Fintype.card T)
    (w : Weights A L) (x y : Data A L T)
    (hw : ∀ i, w i ∈ S) (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) :
    Steps R S (ρ.cost (Fintype.card T)) {cube w x y} := by
  obtain ⟨g,hg⟩ := hf
  let f := 2^(factors a*b^2)*g
  have hc : Fintype.card T = ρ.volume 0 (a+1)*f := by rw [hg,batch];unfold f;ring
  rw [←ρ.initial_value w x y]
  exact ρ.ready.run h2 (show 2^(factors a*b^2) ∣ f from dvd_mul_right _ _) (ρ.room hb)
    (by omega) hc (by rw [ρ.initial_size,mul_one]) _ (fun _ _ _ => .use (hw _))
    _ _ (fun _ _ _ => hx _) (fun _ _ _ => hy _)

end Plan

def pad (e : T ↪ U) (x : Data A L T) : Data A L U :=
  fun i => Function.extend e (fun t => x (i.1,t)) (fun _ => 0) i.2

theorem pad_mem (e : T ↪ U) (x : Data A L T) (hx : ∀ i, x i ∈ S) (i : Index L × U) :
    pad e x i ∈ S ∪ {0} := by
  rcases i with ⟨v,u⟩
  by_cases h : ∃ t, e t = u
  · obtain ⟨t,rfl⟩ := h
    unfold pad
    dsimp only
    rw [e.injective.extend_apply]
    exact Or.inl (hx _)
  · exact Or.inr (Function.extend_apply' _ _ _ h)

theorem cube_pad [Fintype T] [Fintype U] (e : T ↪ U) (w : Weights A L) (x y : Data A L T) :
    cube w x y = cube w (pad e x) (pad e y) := by
  unfold cube
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro k hk
    simp only [pad,Function.extend_apply' _ _ _ hk,zero_mul]
  · intro k
    simp only [pad,e.injective.extend_apply]

theorem Plan.cube_steps (ρ : Plan L a b z) (h2 : IsUnit (2:R))
    (hB : ρ.batch ≤ 2^m) (hT : fullTable L a b ≤ 2^m) :
    CubeSteps R L m (ρ.cost (2*2^m)) := by
  intro A _ _ S w x y hw hx hy
  let g := 2^m / ρ.batch + 1
  have hlo : 2^m ≤ g*ρ.batch := (Nat.lt_mul_div_succ _ ρ.batch_pos).le.trans (by rw [mul_comm])
  have hhi : g*ρ.batch ≤ 2*2^m := by
    unfold g
    rw [Nat.succ_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) hB
  let T := Fin (g*ρ.batch)
  have ht : Fintype.card T = g*ρ.batch := Fintype.card_fin _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Index m) ≤ Fintype.card T by rw [ht];simpa [Index] using hlo)
  rw [cube_pad e w x y]
  have h := (Steps.zero (R := R) (S := S)).chain
    (ρ.full h2 (ht.symm ▸ dvd_mul_left _ _) ((hT.trans hlo).trans_eq ht.symm)
      w _ _ (fun i => Or.inl (hw i)) (pad_mem e x hx) (pad_mem e y hy))
  rw [zero_add,ht] at h
  apply h.mono
  unfold Plan.cost roundCost
  gcongr

end CDComplexity.Local
