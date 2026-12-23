module

public import OctonionRank.RankTwenty.SpinNil

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {x z u v w t e : Rˣ} {X Z U V W D : Grade I}

variable {A : Grade I}

namespace Lines
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable (f : Lines I x z u v w X Z U V W)
include f

theorem generates (hd : Lead I 1 (loss t) D)
    (hg : I ≤ Ideal.span {loss x, loss z, loss u, loss v, loss t}) :
    ∀ a ∈ I, LiesIn I 1 (totalI X Z U V D) a := by
  obtain ⟨hx,hz,hu,hv⟩ := base_imem X Z U V
  have hi : baseI X Z U V ≤ totalI X Z U V D := le_sup_right
  have ht : D ∈ totalI X Z U V D := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  intro a ha
  apply liesIn_span _ (hg ha)
  intro y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl
  · exact ⟨X,hi hx,f.x⟩
  · exact ⟨Z,hi hz,f.z⟩
  · exact ⟨U,hi hu,f.u⟩
  · exact ⟨V,hi hv,f.v⟩
  exact ⟨D,ht,hd⟩

theorem nil [Algebra ℚ R] (hd : Lead I 1 (loss t) D) (hn : ∃ k, I^k = ⊥)
    (hg : I ≤ Ideal.span {loss x, loss z, loss u, loss v, loss t})
    (he : varProduct x z u v w t = 0) : I^45 = ⊥ := by
  obtain ⟨A,p⟩ := f.orthogonal.exists_roots
  have hv := (f.variables_lead p hd).vanish he
  exact from_graded hn (f.generates hd hg) (p.total_nil hv)

theorem calculation [Algebra ℚ R] (hd : Lead I 1 (loss t) D)
    (hn : I^45 = ⊥) (he : varProduct x z u v w t = 0) :
    2*((rowTerm u v w t)^19 * symTest x z u v w * relTest u v w) =
      -1761*(topBase (loss x) (loss z) (loss u) (loss v) * loss t^32) := by
  obtain ⟨A,p⟩ := f.orthogonal.exists_roots
  have hv := (f.variables_lead p hd).vanish he
  have hs := (f.six_lead p hd).scale 2
  have hl := ((f.top_lead.mul (hd.pow 32)).scale 1761).neg
  norm_num only [Nat.cast_ofNat] at hs hl
  have h' := p.residue hv
  rw [mul_assoc (-1761 : Grade I),mul_assoc (2 : Grade I),mul_assoc (2 : Grade I)] at h'
  rw [neg_mul (1761 : Grade I) _] at h'
  have hh := hs.deeper hl h'
  rw [show 44+1 = (45:ℕ) from rfl,hn,Submodule.mem_bot,sub_eq_zero] at hh
  rw [neg_mul]
  exact hh

theorem order [Algebra ℚ R] (hd : Lead I 1 (loss t) D) :
    (rowTerm u v w t)^19 * relTest u v w ∈ I^41 := by
  obtain ⟨A,p⟩ := f.orthogonal.exists_roots
  have h := (((f.rowTerm_lead p hd).pow 19).mul f.relTest_lead).mem
  rw [show 2*19+3 = (41:ℕ) from rfl] at h
  exact h

end Lines

end
end OctonionRank.RankTwenty.Initial
