module

public import OctonionRank.RankTwenty.PowerFinite

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {f k : E → F} {n m : ℤ} {l : Module.Dual F E} {a : E}
  {X ι α : Type*} {B : Cone F Γ X σ} {g : Γ} {p : X → F}

open Polynomial

def Univar (h : F → F) : Prop := ∃ q : Polynomial F, ∀ s, q.eval s = h s

namespace Univar
variable {h i : F → F}

theorem const (c : F) : Univar (fun _ => c) := ⟨C c,fun _ => eval_C⟩
theorem param : Univar (fun s : F => s) := ⟨Polynomial.X,fun _ => eval_X⟩

theorem mul (hh : Univar h) (hi : Univar i) : Univar (fun s => h s * i s) := by
  obtain ⟨p,hp⟩ := hh
  obtain ⟨q,hq⟩ := hi
  exact ⟨p*q,fun s => by rw [eval_mul,hp,hq]⟩

theorem add (hh : Univar h) (hi : Univar i) : Univar (fun s => h s + i s) := by
  obtain ⟨p,hp⟩ := hh
  obtain ⟨q,hq⟩ := hi
  exact ⟨p+q,fun s => by rw [eval_add,hp,hq]⟩

theorem sub (hh : Univar h) (hi : Univar i) : Univar (fun s => h s - i s) := by
  obtain ⟨p,hp⟩ := hh
  obtain ⟨q,hq⟩ := hi
  exact ⟨p-q,fun s => by rw [eval_sub,hp,hq]⟩

theorem cancel [Infinite F] (hh : Univar h) (hi : Univar i)
    {a : F} (ha : h a ≠ 0) (he : ∀ t, h t ≠ 0 → i t = 0) (s : F) : i s = 0 := by
  obtain ⟨p,hp⟩ := hh
  obtain ⟨q,hq⟩ := hi
  have hh' : p*q = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,hp,hq,eval_zero]
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (he t))
  have hn : p ≠ 0 := fun h => ha (by rw [← hp,h,eval_zero])
  rw [← hq,(mul_eq_zero.mp hh').resolve_left hn,eval_zero]

theorem form {a : F → X} (hp : p ∈ B.forms g) (h : ∀ j, Univar (B.coord j ∘ a)) :
    Univar (p ∘ a) := by
  refine generated_induction (P := fun _ p => Univar (p ∘ a)) hp ?_
    (fun _ => const 0) (fun _ _ _ u v => u.add v)
    (fun _ r _ u => (const r).mul u) (fun i _ _ u => (h i).mul u)
  intro b u hb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hb)
  exact const 1

theorem line (hf : f ∈ powers F E n) (a b : E) :
    Univar (fun s : F => f (a+s • b)) := by
  apply form (B := linearCone F E) (a := fun s => a+s • b) hf
  intro l
  change Univar (fun s : F => l (a+s • b))
  simp only [map_add,map_smul,smul_eq_mul]
  exact (const _).add (param.mul (const _))

end Univar

theorem powers_cancel [Infinite F] (hk : k ∈ powers F E m) (hf : f ∈ powers F E n)
    (ha : k a ≠ 0) (h : ∀ b, k b ≠ 0 → f b = 0) (v : E) : f v = 0 := by
  have he := (Univar.line hk a (v-a)).cancel (Univar.line hf a (v-a))
    (a := 0) (by simpa using ha) (fun s => h _) 1
  simpa using he

theorem powers_eq [Infinite F] (hf : f ∈ powers F E n) (hk : k ∈ powers F E n)
    (l : Module.Dual F E) (ha : l a ≠ 0) (h : ∀ b, l b ≠ 0 → f b = k b) : f = k := by
  funext v
  exact sub_eq_zero.mp (powers_cancel (powers_linear l) (Submodule.sub_mem _ hf hk) ha
    (fun b hb => sub_eq_zero.mpr (h b hb)) v)

end
end OctonionRank.RankTwenty.Hilbert
