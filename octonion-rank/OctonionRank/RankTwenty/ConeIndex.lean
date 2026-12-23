module

public import OctonionRank.RankTwenty.ConeWords

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Numerical Filter

theorem LocallyLe.large [Finite ι] [Finite σ] [IsAlgClosed F]
    (hl : LocallyLe B M N) (hb : B.Complete) (hm : FinGen (B.action E) M)
    (hn : Stable (B.action E) N) : ∀ᶠ a in atTop, M a ≤ N a := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨S,hS,hM,hg⟩ := hm.finite
  have hs (p : S) := hb.local_word hn (fun x => hl x _ _ (hM _ p.2))
  choose k hk using hs
  have : Finite S := hS
  let cutoff : S → Degrees ι := fun p i => p.1.1 i + k p
  obtain ⟨b,hb'⟩ := (Set.finite_range cutoff).bddAbove
  refine eventually_atTop.mpr ⟨b,fun a ha => (hg a).trans ?_⟩
  rw [pieces_span,Submodule.span_le]
  rintro _ ⟨p,hp,w,rfl,rfl⟩
  rw [B.action_count] at ha ⊢
  apply hk ⟨p,hp⟩ w
  intro i
  have hh : p.1 i + k ⟨p,hp⟩ ≤ b i := hb' (Set.mem_range_self (⟨p,hp⟩ : S)) i
  have := ha i
  rw [Pi.add_apply] at this
  exact le_of_add_le_add_left (hh.trans this)

def continuation (f : Degrees ι → ℤ) : Index (Degrees ι) := by
  classical
  exact if h : ∃ S, Extension (series f) S then Classical.choose h else 0

omit [DecidableEq ι] in
theorem continuation_spec {f : Degrees ι → ℤ} (h : ∃ S, Extension (series f) S) :
    Extension (series f) (continuation f) := by
  rw [continuation,dite_eq_left h]
  exact Classical.choose_spec h

def euler (M : Pieces F (Degrees ι) E) := continuation (size M)

theorem FinGen.extension [Finite ι] [Finite σ] {A : Action F (Degrees ι) E σ}
    {P : Pieces F (Degrees ι) E} (hp : FinGen A P) (hs : Standard A) :
    Extension (series (size P)) (euler P) := continuation_spec (hp.polynomial hs)

theorem FinGen.euler [Finite ι] [Finite σ] (hm : FinGen (B.action E) M) (hb : B.Complete) :
    Extension (series (size M)) (euler M) := hm.extension hb.standard

theorem LocallyLe.equal_index [Finite ι] [Finite σ] [IsAlgClosed F]
    (hl : LocallyLe B M N) (hl' : LocallyLe B N M) (hb : B.Complete)
    (hm : FinGen (B.action E) M) (hn : FinGen (B.action E) N) :
    euler M = euler N := by
  have eM := hm.euler hb
  have eN := hn.euler hb
  apply eM.poly.unique eN.poly
  unfold TailZero
  filter_upwards [hl.large hb hm hn.stable,hl'.large hb hn hm.stable,eM.agree,eN.agree]
    with a ha ha' hh he
  change value (euler M) a - value (euler N) a = 0
  rw [hh,he,series_value,series_value]
  unfold size
  rw [le_antisymm ha ha',sub_self]

end
end OctonionRank.RankTwenty.Hilbert
