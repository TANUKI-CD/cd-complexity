module

public import OctonionRank.RankTwenty.SectionReduction

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter
variable {Y H ρ : Type*} [AddCommGroup H] [Module F H] {φ : Y → X} {w : X → V}

theorem Cone.tendsto_along (B : Cone F Γ X σ) (φ : Y → X) (y : Y) :
    Tendsto φ ((B.along φ).near y) (B.near (φ y)) := by
  intro S h
  obtain ⟨a,p,hp,h₁,h₂⟩ := h
  exact ⟨a,p ∘ φ,Cone.form_along φ hp,h₁,fun z hz => h₂ _ hz⟩

theorem Reg.along {y : Y} (hf : Reg B (φ y) g f) : Reg (B.along φ) y g (f ∘ φ) := by
  obtain ⟨a,p,hp,hz,he⟩ := hf
  exact ⟨_,_,Cone.form_along φ hp,hz,Cone.form_along φ he⟩

theorem Reg.pow (hf : Reg B x g f) (n : ℕ) : Reg B x (n • g) (f^n) := by
  induction n with
  | zero => simpa using (reg_one (B := B) (x := x))
  | succ n ih =>
    rw [pow_succ,succ_nsmul]
    exact ih.mul hf

def RegV (B : Cone F Γ X σ) (x : X) (g : Γ) (u : X → E) :=
  ∀ l : E →ₗ[F] F, Reg B x g (fun y => l (u y))

namespace RegV

theorem congr (hu : RegV B x g u) (he : u =ᶠ[B.near x] v) : RegV B x g v :=
  fun l => (hu l).congr (he.mono fun _ h => congrArg l h)

theorem along {y : Y} (hu : RegV B (φ y) g u) :
    RegV (B.along φ) y g (u ∘ φ) := fun l => (hu l).along

theorem zero : RegV B x g (0 : X → E) := fun l => by simp only [Pi.zero_apply,map_zero]; exact reg_zero

theorem const (e : E) : RegV B x 0 (fun _ => e) := fun l => reg_const (l e)

theorem add (hu : RegV B x g u) (hv : RegV B x g v) : RegV B x g (u+v) := by
  intro l
  simpa only [Pi.add_apply,map_add,Pi.add_def] using (hu l).add (hv l)

theorem neg (hu : RegV B x g u) : RegV B x g (-u) := by
  intro l
  simpa only [Pi.neg_apply,map_neg,Pi.neg_def] using (hu l).neg

theorem sub (hu : RegV B x g u) (hv : RegV B x g v) : RegV B x g (u-v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

theorem smul (hf : Reg B x h f) (hu : RegV B x g u) :
    RegV B x (h+g) (f • u) := by
  intro l
  change Reg B x (h+g) (fun y => l (f y • u y))
  simp only [map_smul,smul_eq_mul]
  exact hf.mul (hu l)

theorem scale (hu : RegV B x g u) (r : F) : RegV B x g (r • u) := by
  have ht := smul (reg_const r) hu
  rw [zero_add] at ht
  exact ht

theorem sum {s : Finset ρ} {p : ρ → X → E} (hp : ∀ j ∈ s, RegV B x g (p j)) :
    RegV B x g (∑ j ∈ s, p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (E := E) (B := B) (x := x) (g := g))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hp j (Finset.mem_insert_self _ _)).add (ih fun i h => hp i (Finset.mem_insert_of_mem h))

theorem linear (hu : RegV B x g u) (l : E →ₗ[F] V) : RegV B x g (fun y => l (u y)) :=
  fun t => hu (t.comp l)

theorem scalar : RegV B x g f ↔ Reg B x g f := by
  refine ⟨fun h => h LinearMap.id, fun h l => ?_⟩
  have he : (fun y => l (f y)) = (fun _ => l 1) * f := by
    funext y
    rw [Pi.mul_apply,mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  rw [he]
  simpa using (reg_const (l 1)).mul h

end RegV

end
end OctonionRank.RankTwenty.Hilbert
