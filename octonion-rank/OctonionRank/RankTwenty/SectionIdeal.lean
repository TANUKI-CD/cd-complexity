module

public import OctonionRank.RankTwenty.ConeClosed

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace System
variable {P Q R : System B E} {T : System B V}

variable {J K : System B F} {S : Set X}
open MvPolynomial

def vanishes (J : System B F) (g : Degrees ι) (f : X → F) := ∀ y, f ∈ J y g

def locus (J : System B F) := { x | ∀ g f, f ∈ B.forms g → J.vanishes g f → f x = 0 }

def equations (J : System B F) : Ideal (MvPolynomial σ F) :=
  Cone.localIdeal (detected_stable B.forms_fg.stable J Set.univ) 0 1

section
omit [DecidableEq ι]

theorem vanish_mono (h : J ≤ K) (hv : J.vanishes g f) : K.vanishes g f :=
  fun y => h y _ (hv y)

theorem equations_mono (h : J ≤ K) : J.equations ≤ K.equations := by
  intro p hp g
  obtain ⟨hi,hj⟩ := mem_detected.mp (hp g)
  exact mem_detected.mpr ⟨hi,fun y hy => h y _ (hj y hy)⟩

theorem presents_equation {p : MvPolynomial σ F} (hp : B.Presents g f p) (hf : f ∈ B.forms g) :
    p ∈ J.equations ↔ J.vanishes g f := by
  have he := detected_stable B.forms_fg.stable J Set.univ
  constructor
  · intro h
    have hh := hp.of_local (g := 0) (u := 1) he h
    rw [smul_eq_mul,mul_one,zero_add,mem_detected] at hh
    exact fun y => hh.2 y trivial
  intro h
  apply hp.mem_local
  rw [smul_eq_mul,mul_one,zero_add,mem_detected]
  exact ⟨hf,fun y _ => h y⟩

theorem equations_lt (h : J ≤ K) (hf : f ∈ B.forms g)
    (hv : K.vanishes g f) (hn : ¬J.vanishes g f) : J.equations < K.equations := by
  obtain ⟨p,hp⟩ := Cone.represents hf
  exact lt_of_le_not_ge (equations_mono h) fun h' =>
    hn ((presents_equation hp hf).mp (h' ((presents_equation hp hf).mpr hv)))

theorem locus_closed (J : System B F) : B.Closed J.locus := by
  intro x hx
  unfold locus at hx
  simp only [Set.mem_ofPred_eq] at hx
  push Not at hx
  obtain ⟨g,f,hf,hj,he⟩ := hx
  exact ⟨g,f,hf,he,fun y hy => hy g f hf hj⟩

theorem locus_subset (hj : J.Coherent) (hs : (regular B).Supported J S) :
    J.locus ⊆ S := by
  intro x hx
  by_contra hn
  obtain ⟨k,p,hp,he,h⟩ := clear_at (regular_coherent B) hj (hs x hn).le
  apply he
  apply hx k p hp
  intro y
  simpa [smul_eq_mul] using h y 0 1 (reg_form B.one)

end

theorem block_form (B : Cone F (Degrees ι) X σ)
    (x : X) (t : Finset ι)
    (h : ∀ i, ∃ j, B.deg j = axis i ∧ B.point x j ≠ 0) :
    ∃ k f p, f ∈ B.forms k ∧ f x ≠ 0 ∧ B.Presents k f p ∧ p ∈ ∏ i ∈ t, B.block i := by
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨0,1,1,B.one,one_ne_zero,Cone.one_presents _,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨j,hj,he⟩ := h i
    obtain ⟨k,f,p,hf,hx,hp,hq⟩ := ih
    have h' : MvPolynomial.X j ∈ B.block i := Ideal.subset_span ⟨j,hj,rfl⟩
    rw [Finset.prod_insert hi]
    exact ⟨_,_,_,Cone.mul (B.variable_mem j) hf,mul_ne_zero he hx,
      (B.variable_presents j).prod hp,Ideal.mul_mem_mul h' hq⟩


end System

end
end OctonionRank.RankTwenty.Hilbert
