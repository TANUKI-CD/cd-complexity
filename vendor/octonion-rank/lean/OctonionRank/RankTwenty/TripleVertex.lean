module

public import OctonionRank.RankTwenty.TripleImage

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


namespace Triality
variable {S W U V : Space F} {A B C L M : Map8 F}
  {x y z r u v w p q : Vec 8 F} {i : Labels} {a b c : Factors F} {t : F}

structure Triangle (S : Space F) (A B C : Map8 F) : Prop where
  dim : finrank F S = 3
  ia : Injects S A
  ib : Injects S B
  ic : Injects S C
  ab : Aligned S A B
  bc : Aligned S B C
  ca : Aligned S C A

structure Tripod (S : Space F) (A B C : Map8 F) (r : Vec 8 F) : Prop extends Triangle S A B C where
  vertex : r ∈ S
  ne : r ≠ 0
  fa : NullFlag (S.map A) (B r) (C r)
  fb : NullFlag (S.map B) (C r) (A r)
  fc : NullFlag (S.map C) (A r) (B r)

theorem Triangle.rot (h : Triangle S A B C) : Triangle S B C A :=
  ⟨h.dim,h.ib,h.ic,h.ia,h.bc,h.ca,h.ab⟩

theorem Tripod.rot (h : Tripod S A B C r) : Tripod S B C A r :=
  ⟨h.toTriangle.rot,h.vertex,h.ne,h.fb,h.fc,h.fa⟩

theorem cross_exists (hu : Singular U) (hd : finrank F U = 3)
    (hv : finrank F V = 3) (hz : U ≤ prevKernel z) (hn : z ≠ 0) :
    ∃ u ∈ U, ∃ v ∈ V, partner u v ≠ 0 := by
  by_contra! he
  have hl : V ≤ commonN U := fun v hv => mem_N.mpr fun u hu =>
    mem_next.mp ((partner_eq_zero _ _).mp (he _ hu _ hv))
  have hh := Submodule.finrank_mono hl
  rw [commonN_three hu hd.ge (mem_N_iff.mpr hz) hn,finrank_span_singleton hn,hv] at hh
  omega

namespace Triangle
variable (h : Triangle S A B C) (h₂ : (2:F) ≠ 0) (n : NullFlag (S.map A) x z)
include h h₂ n

theorem common_vertex :
    ∃ r ∈ S, r ≠ 0 ∧ A r ∈ commonP (S.map B) ∧ A r ∈ commonN (S.map C) := by
  have hb := h.ab.right h₂ n
  have hc := h.ca.left h₂ n
  have sb := (prev_singular n.last.1).restrict hb
  have sc := (next_singular n.first.1).restrict hc
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,hn⟩ :=
    cross_exists sb (h.ib.dim.trans h.dim) (h.ic.dim.trans h.dim) hb n.last.1
  obtain ⟨r,hr,he⟩ := n.partner_in (hb (Submodule.mem_map_of_mem hu))
    (hc (Submodule.mem_map_of_mem hv))
  refine ⟨r,hr,fun hh => hn (by rw [← he,hh,map_zero]),?_⟩
  rw [he]
  exact ⟨h.bc.in_P h₂ sb hu hv,h.bc.in_N h₂ sc hu hv⟩

theorem fixed_vertex (hr : r ∈ S) (hn : r ≠ 0)
    (hb : A r ∈ commonP (S.map B)) (hc : A r ∈ commonN (S.map C)) :
    Tripod S A B C r := by
  have hbr : B r ∈ commonN (S.map A) := by
    apply mem_N.mpr
    rintro _ ⟨u,hu,rfl⟩
    rw [← mem_next,← partner_eq_zero,h.ab hu hr,partner_eq_zero,mem_next]
    exact mem_P.mp hb _ (Submodule.mem_map_of_mem hu)
  have hcr : C r ∈ commonP (S.map A) := by
    apply mem_P.mpr
    rintro _ ⟨u,hu,rfl⟩
    rw [← mem_next,← partner_eq_zero,h.ca hr hu,partner_eq_zero,mem_next]
    exact mem_N.mp hc _ (Submodule.mem_map_of_mem hu)
  have hb' := (h.ab.right h₂ n) (Submodule.mem_map_of_mem (f := B) hr)
  have hc' := (h.ca.left h₂ n) (Submodule.mem_map_of_mem (f := C) hr)
  have pa : Point (A r) := ⟨h.ia.ne hr hn,n.sing _ (Submodule.mem_map_of_mem hr)⟩
  have pb : Point (B r) := ⟨h.ib.ne hr hn,prev_singular n.last.1 _ hb'⟩
  have pc : Point (C r) := ⟨h.ic.ne hr hn,next_singular n.first.1 _ hc'⟩
  have fa : NullFlag (S.map A) (B r) (C r) :=
    ⟨pb,pc,mem_N_iff.mp hbr,mem_P_iff.mp hcr,n.dim⟩
  exact ⟨h,hr,hn,fa,⟨pc,pa,h.ab.right h₂ fa,mem_P_iff.mp hb,h.ib.dim.trans h.dim⟩,
    ⟨pa,pb,mem_N_iff.mp hc,h.ca.left h₂ fa,h.ic.dim.trans h.dim⟩⟩

theorem tripod : ∃ r, Tripod S A B C r := by
  obtain ⟨r,hr,hn,hb,hc⟩ := h.common_vertex h₂ n
  exact ⟨_,h.fixed_vertex h₂ n hr hn hb hc⟩

end Triangle

end Triality

end
end OctonionRank.RankTwenty.Hilbert
