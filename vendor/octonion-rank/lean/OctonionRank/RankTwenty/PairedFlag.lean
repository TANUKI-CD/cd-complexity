module

public import OctonionRank.RankTwenty.PairedLocal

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

open Hilbert.System
variable {τ : Type*} {r : ρ → ℤ} {d : ρ → Γ} {a b : X → ρ → E} {s : Set ρ} {j : ρ}

variable {p : X → E →ₗ[F] V →ₗ[F] F} {U : X → Submodule F E} {P Q : X → Submodule F V}
  {k : Γ} {c : X → τ → V}

def HasLines (B : Cone F Γ X σ) (U : X → Submodule F E) (d : ρ → Γ) :=
  ∃ r a, Filtered B r d a ∧ totalSpace F a = U

def pairedDegrees (d : ρ → Γ) (v : τ → Γ) (k : Γ) :
    τ ⊕ ρ → Γ := Sum.elim v (fun i => k-d i)

theorem HasLines.along (h : HasLines B U d) (φ : Y → X) :
    HasLines (B.along φ) (U ∘ φ) d := by
  obtain ⟨r,a,ha,rfl⟩ := h
  exact ⟨r,a ∘ φ,ha.along φ,rfl⟩

theorem left_part {t : τ → ℤ} {s : τ ⊕ ρ → ℤ} {c : τ → V} (b : ρ → V) (j : τ)
    (hs : ∀ i j, t i < t j → s (.inl i) < s (.inl j)) :
    part F c (before t j) ≤ part F (Sum.elim c b) (before s (.inl j)) :=
  part_le.mpr fun i hi =>
    part_mem F (Sum.elim c b) (s := before s (.inl j)) (i := Sum.inl i) (hs _ _ hi)

theorem HasLines.pair [Fintype ρ] [Fintype τ] [FiniteDimensional F V]
    {v : τ → Γ} (h : HasLines B U d) (hc : HasLines B Q v)
    (hp : PairRegular B p U P k) (hn : ∀ x, PerfectMod (p x) (U x) (P x) (Q x))
    (hg : ∀ x, GeneratedAt B P x) : HasLines B P (pairedDegrees d v k) := by
  classical
  obtain ⟨r,a,ha,rfl⟩ := h
  obtain ⟨t,c,hc,rfl⟩ := hc
  obtain ⟨s,hl,hl',hr⟩ := block_order t r
  choose b hb using fun x => (hn x).basis rfl (ha.independent x)
  have hi x := (hn x).attach rfl (ha.independent x) rfl (hc.independent x) (hb x)
  refine ⟨s,fun x => Sum.elim (c x) (b x),⟨fun x => (hi x).1,?_⟩,funext fun x => (hi x).2⟩
  intro x
  obtain ⟨a',ha',ht⟩ := ha.adapt x
  obtain ⟨c',hc',ht'⟩ := hc.adapt x
  obtain ⟨b',hb',he⟩ := hp.local_pair hn hg ha'
    ((Cone.at_point ht).independent (ha.independent x)) (ht.mono fun _ h => h.full)
  refine ⟨fun y => Sum.elim (c' y) (b' y),?_,?_⟩
  · rintro (i|j)
    · exact hc' i
    exact hb' j
  filter_upwards [ht,ht',he] with y hy hy' he'
  rintro (i|j)
  · exact left_part (b y) i hl' (hy' i)
  exact (hn y).paired_difference rfl rfl (hb y) he' hy hl hr j

end
end OctonionRank.RankTwenty.Hilbert
