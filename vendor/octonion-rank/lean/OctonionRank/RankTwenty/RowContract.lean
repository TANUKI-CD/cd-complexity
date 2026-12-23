module

public import OctonionRank.RankTwenty.RowDiagram

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ} {S : Set X} {o : X}
  {g h k r e : Γ} {d : Three → Γ} {j : Three}
  {P Q : System B (Vec 3 F)} {s : X → Cols F} {u v w z : X → Vec 3 F}


theorem OnCols.homotopy (hs : OnCols Q S o d s) (hq : DetGrade Q o e)
    (hz : Q.OnSet S o g z) (j : Three) (r : Γ) :
    (Triality.diagram Q d r s).Homotopy S o 0 (total d-e) (total (change d j g)-e)
      (fun y => detCols (Triality.replace (s y) j (z y)))
      (fun y => partialUp j (z y)) (fun y => partialDown (s y) j (z y)) := by
  refine ⟨?_,?_,fun _ _ => adj_partial _ _ _,fun _ _ => partial_adj _ _ _⟩ <;>
    simp only [Triality.diagram,diag_shift,trim_shift]
  · exact (sends_partial_up hz d j).shift (a := r) (b := r)
      (r := total (change d j g)-e-(total d-e)) (by rw [total_change]; abel)
  rw [sub_zero]
  exact (hs.partial_down hq hz j).shift (a := r) (b := r)
    (r := total (change d j g)-e) (add_comm _ _)

theorem OnCols.contracts (hs : OnCols Q S o d s) (hq : DetGrade Q o e)
    (hz : Q.OnSet S o g z) (hn : detCols (Triality.replace (s o) j (z o)) ≠ 0) (r : Γ) :
    (Triality.diagram Q d r s).Contracts S o 0 (total d-e) :=
  ⟨_,_,_,_,hs.homotopy hq hz j r,(hs.replace hz j).det hq,hn⟩

def rowSystem (B : Cone F Γ X σ) (A : X → Three → Vec 8 F) :=
  (fibers B (allMaps F A)).range (fun y => values (A y))

variable {A : X → Three → Vec 8 F} {Y : X → Space F} {m : Three → Γ}

theorem Adapted.detGrade (ha : Adapted B o Y A m) :
    DetGrade (rowSystem B A) o (total m+total m) := by
  intro g h k u v w hu hv hw
  obtain ⟨p,hp,he⟩ := System.mem_range.mp hu
  obtain ⟨q,hq,hf⟩ := System.mem_range.mp hv
  obtain ⟨r,hr,hg⟩ := System.mem_range.mp hw
  apply (ha.volume hp hq hr).congr
  filter_upwards [he,hf,hg] with t ht ht' ht''
  rw [← ht,← ht',← ht'']
  rfl

theorem Adapted.pack_row (ha : Adapted B o Y A m) (l : Form F) :
    (fun t => values (A t) (pack (A t) l)) ∈ rowSystem B A o (total m) := by
  have hh := ha.to_section ((regularMap_const B Y l).atPoint o)
  rw [add_zero] at hh
  exact System.mem_range.mpr ⟨_,hh,EventuallyEq.rfl⟩

theorem Adapted.can_replace (ha : Adapted B o Y A m) (z : Vec 3 F) :
    ∃ v ∈ rowSystem B A o (total m), v o = z := by
  have hh := (Cone.at_point ha.basis).1.independent
  let l := unpack (A o) (assemble (A o) z)
  refine ⟨_,ha.pack_row l,?_⟩
  rw [values_pack hh]
  funext i
  change unpack (A o) (assemble (A o) z) (A o i) = z i
  rw [← values_unpack hh,values_assemble hh]

end Triality

end
end OctonionRank.RankTwenty.Hilbert
