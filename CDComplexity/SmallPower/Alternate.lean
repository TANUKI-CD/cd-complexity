import CDComplexity.SmallPower.Programs

/-!
# The alternating construction

Turn an arbitrary ready expression into a straight-line computation.
The induction consumes one new block at each step and keeps the total
number of data coordinates at a vertex fixed.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.SmallPower
open Local (State Coefs Arrays Block Available factors keys Room multiplier)
universe u
variable {L a b z n t f B : ℕ} {P H T : Type} [Fintype P] [Fintype H] [Fintype T]
  {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {S : Set A}
  {M g : ℕ} {ρ : Plan L a b z} {E : State L a b P H}

theorem Ready.run (route : Address.Route.{u} L (factors a) (b^2) M g)
    (h2 : IsUnit (2:R)) (hf : 2^(factors a*b^2)*M ∣ f)
    (room : Room L (factors a) (b^2) (keys L a) (B*loss z a))
    (h : Ready.{u} ρ E t) (ht : t+n = a+1)
    (hc : Fintype.card T = ρ.volume t n * f) (hb : Fintype.card T * Fintype.card E.Space = B)
    (c : Coefs A L H) (ha : Available R S c)
    (x y : Arrays A L T E.Space) (hx : ∀ v s i, x v s i ∈ S) (hy : ∀ v s i, y v s i ∈ S) :
    Steps R S (multiplier a n * round L (factors a) (b^2) g (B*loss z a))
      {ρ.code.value E c x y} := by
  induction n generalizing P H T t with
  | zero =>
    rw [multiplier,one_mul]
    rw [Nat.add_zero] at ht
    subst t
    exact h.last h2 (hc.symm ▸ dvd_mul_of_dvd_right (dvd_of_mul_right_dvd hf) _) hb room c ha x y hx hy
  | succ n ih =>
    have ht' : t ≤ a := by omega
    let k := ρ.volume (t+1) n * f
    have eq : Fintype.card (Fin k × Block a b (ρ.d t)) = Fintype.card T := by
      rw [hc,Plan.volume,Fintype.card_prod,Fintype.card_fin]
      unfold k
      ring
    let e := Fintype.equivOfCardEq eq
    let x' := fun v s => x v (e s)
    let y' := fun v s => y v (e s)
    have hb' : Fintype.card (Fin k) * Fintype.card (Block a b (ρ.d t)) *
        Fintype.card E.Space = B := by rw [←Fintype.card_prod,eq,hb]
    have hf' : 2^(factors a*b^2)*M ∣ Fintype.card (Fin k) := by
      rw [Fintype.card_fin]
      exact dvd_mul_of_dvd_right hf _
    have hm := h.main route room h2 ht' hf' hb' c ha x' y'
      (fun _ _ _ => hx _ _ _) (fun _ _ _ => hy _ _ _)
    rw [ρ.code.reindex E e,Code.step]
    apply Steps.mono _ (step_cost room a n)
    refine hm.minus (Steps.sumOf (fun m => ρ.code.remainder E m c x' y') ?_)
    intro m
    have hn : Fintype.card (Fin k) * Fintype.card (ρ.code.next E (ρ.d t) m).Space = B :=
      (size_next ..).trans hb'
    exact ih (h.next ht' m) (by omega) (Fintype.card_fin k) hn _
      (Code.available_next ha ρ.code m) (ρ.code.nextData E m y') (ρ.code.nextData E m x')
      (fun _ _ _ => hy _ _ _) (fun _ _ _ => hx _ _ _)

end CDComplexity.SmallPower
