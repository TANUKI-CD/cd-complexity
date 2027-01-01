import CDComplexity.Address.Crossing

/-!
# Shared register wiring

The auxiliary registers are sized for one block per pattern and
one common array of monomials. Each crossing on a compatible middle
word acts by the prescribed bit flip in suitable coordinates, uniformly
in all the remaining symbols.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Address
open Walsh Finset Classical
open MachineProofs.LoopAlgebras

variable {C D K : Type} [Fintype C] [Fintype D] [DecidableEq D] [Nonempty D]
  [DecidableEq K] {L : ℕ}

variable (p : C ↪ (D → K)) (x : Fin L ↪ (D → K))

def advance (z : Control D K) (w : Word D K) (m : Memory C D K) : Memory C D K :=
  let r (c : C) := move (p c) w (traceAt (p c) z)
  (m.1 + r,m.2 + fun st => ∑ c, ∑ l,
    bump st.1 st.2 l (traceAt (p c) z) (m.1 c st.1 l) (r c st.1 l))

def rest (a : C) (z : Control D K) (i : Fin L) : Work C D K :=
  fun c => leftover (p a) (p c) (x i) z

def adjust (a : C) (z : Control D K) (u : Work C D K) : Register D K :=
  fun st => ∑ c, ∑ l, correction st.1 st.2 l (traceAt (p c) z)
    (traceAt (p c) (z + delta (p a))) (u c st.1 l)

def action (a : C) (z : Control D K) :=
  travel a (traceAt (p a) z) x (rest p x a z) (adjust p a z)

theorem advance_twice (a : C) (z : Control D K) (i : Fin L) (m : Memory C D K)
    {w : Word D K} (hw : Matches (p a) (x i) w) :
    advance p (z + delta (p a)) w (advance p z w m) = action p x a z (Pi.single i 1) m := by
  rw [action,travel_basis]
  apply Prod.ext
  · simp only [advance,add_assoc]
    congr 1
    funext c s l
    exact move_sum z hw (p c) s l
  · simp only [advance,add_assoc]
    apply congrArg (m.2 + ·)
    funext ⟨S,t⟩
    simp only [Pi.add_apply,←sum_add_distrib]
    simp only [crossing z hw,sum_add_distrib]
    simp only [adjust,rest,jump,Pi.add_apply,p.injective.eq_iff]
    have hf (c : C) :
        (∑ l, if c = a then changeAt S t (m.1 c S l)
          (write (enabled S l (traceAt (p c) z)) (x i)) else 0) =
        if c = a then ∑ l, changeAt S t (m.1 a S l)
          (write (enabled S l (traceAt (p a) z)) (x i)) else 0 := by
      by_cases h : c = a <;> simp [h]
    simp only [hf,Fintype.sum_ite_eq',add_assoc]

omit [Fintype D] [DecidableEq D] [Nonempty D] [DecidableEq K] [Fintype C] in
theorem encode_add (v : G L) (i : Fin L) :
    Walsh.encode L (v + Pi.single i 1) = toggle (Walsh.encode L v) i := by
  funext j
  change boolEquiv (v j + (Pi.single i 1 : G L) j) = _
  by_cases h : j = i
  · subst j
    have e : ∀ b : Bit, boolEquiv (b+1) = !boolEquiv b := by decide
    simp [toggle,e,Walsh.encode]
  · simp [toggle,h,Walsh.encode]

abbrev Physical (L : ℕ) (M : Type) := Index L × M

/-- The wiring depends on the selected slots and the control word,
but is independent of the direction and the other grid letters. -/
theorem wiring (a : C) (z : Control D K) :
    ∃ e : Equiv.Perm (Physical L (Memory C D K)), ∀ i v m w, Matches (p a) (x i) w →
      e (toggle v i,m) = ((e (v,m)).1,advance p (z + delta (p a)) w
        (advance p z w (e (v,m)).2)) := by
  have h : Free (action p x a z) :=
    travel_free _ _ _ _ _ (fun i => leftover_active _ _ _)
  obtain ⟨b,hb⟩ := h.exchange
  let d := (Walsh.encode L).prodCongr (Equiv.refl (Memory C D K))
  refine ⟨d.symm.trans (b.trans d),?_⟩
  intro i v m w hw
  obtain ⟨q,rfl⟩ := (Walsh.encode L).surjective v
  rw [←encode_add,advance_twice p x a z i _ hw]
  simp only [d,Equiv.trans_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,
    Prod.map,Equiv.refl_apply,Equiv.symm_apply_apply,hb]

end CDComplexity.Address
