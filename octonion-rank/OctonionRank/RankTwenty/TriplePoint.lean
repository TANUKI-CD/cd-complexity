module

public import OctonionRank.RankTwenty.VectorInverse

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


namespace Triality
variable {S W U V : Space F} {A B C L M : Map8 F}
  {x y z r u v w p q : Vec 8 F} {i : Labels} {a b c : Factors F} {t : F}

theorem Triangle.chosen (h : Triangle W LinearMap.id L M) (h₂ : (2:F) ≠ 0)
    (n : NullFlag W x z) (m : NullFlag (W.map L) z y) : Tripod W LinearMap.id L M y := by
  have nn : NullFlag (W.map LinearMap.id) x z := by simpa
  obtain ⟨r,hr⟩ := h.tripod h₂ nn
  have he : Submodule.span F {y} = Submodule.span F {r} := m.lineC.symm.trans hr.fb.lineC
  have hy : y ∈ Submodule.span F {r} := he.le (Submodule.mem_span_singleton_self _)
  apply h.fixed_vertex h₂ nn ((Submodule.span_singleton_le_iff_mem _ _).mpr hr.vertex hy) m.last.1
  · exact m.lineC.ge (Submodule.mem_span_singleton_self _)
  exact hr.fc.lineB.ge hy

theorem Tripod.lines (h : Tripod W LinearMap.id L M y) (n : NullFlag W x z) :
    Submodule.span F {L y} = Submodule.span F {x} ∧
      Submodule.span F {M y} = Submodule.span F {z} := by
  have nn : NullFlag W (L y) (M y) := by simpa using h.fa
  exact ⟨nn.lineB.symm.trans n.lineB,nn.lineC.symm.trans n.lineC⟩

theorem Triangle.right (h : Triangle W LinearMap.id L M) (h₂ : (2:F) ≠ 0)
    (n : NullFlag W x z) : W.map L ≤ prevKernel z :=
  h.ab.right h₂ (x := x) (by simpa)

end Triality

end
end OctonionRank.RankTwenty.Hilbert
