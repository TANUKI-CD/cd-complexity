module

public import OctonionRank.RankTwenty.RegDifference

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Hilbert.System Filter
variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ} {a : Basis α F E} {x : X}
  {g : Degrees (More ι)} {d : Degrees ι} {S : Set X}
  {U W : X → Submodule F E} {f l : X → Module.Dual F E} {v : X → E}
  {u : X × E → F}

def region (S : Set X) (U : X → Submodule F E) : Set (X × E) :=
  {p | p.1 ∈ S ∧ p.2 ∈ U p.1}

def linAt (f : X → Module.Dual F E) (p : X × E) := f p.1 p.2

def removeAt (f : X → Module.Dual F E) (v : X → E) (p : X × E) :=
  (p.1,projectOff (f p.1) (v p.1) p.2)

theorem reg_linAt [Finite α] [FiniteDimensional F E] (a : Basis α F E)
    (hl : RegV B x d l) :
    Reg (B.wide a) (x,0) (enlarge ι (d,1)) (linAt l) := by
  have ht := ((B.extend_base a Prod.fst Prod.snd).vector (y := (x,0)) hl).eval
    (B.extend_vector a Prod.fst Prod.snd (x,0))
  rw [grow_deg,one_smul]
  exact RegV.scalar.mp ht

theorem variation_linAt [Finite α] [FiniteDimensional F E] (a : Basis α F E)
    (hl : RegV B x d l) (hv : RegV B x (-d) v) :
    Variation (B.wide a) (x,0) (removeAt l v) (enlarge ι (d,1)) (linAt l) := by
  refine ⟨by simp [removeAt],reg_linAt a hl,?_⟩
  rintro (i|i)
  · exact ⟨0,reg_zero,fun y => by rw [Pi.zero_apply,mul_zero]; exact sub_self _⟩
  have hc := (B.extend_base a Prod.fst Prod.snd).reg (y := (x,0)) (hv (a.coord i))
  change ∃ q, Reg (B.wide a) (x,0) (fiberDeg ι-enlarge ι (d,1)) q ∧ _
  rw [grow_deg,one_smul,show fiberDeg ι-(baseDeg ι d + fiberDeg ι) = baseDeg ι (-d) by
    rw [map_neg]; abel]
  refine ⟨_,hc,fun y => ?_⟩
  change a.coord i y.2 - a.coord i (projectOff (l y.1) (v y.1) y.2) =
    l y.1 y.2 * a.coord i (v y.1)
  rw [projectOff_apply,map_sub,map_smul,smul_eq_mul,sub_sub_cancel]

theorem CutLine.cancel [Infinite F] (h : CutLine B U W d f)
    (hu : Reg (B.wide a) (x,0) g u) (hz : SameOn (B.wide a) (x,0) (region S U) (linAt f*u) 0) :
    SameOn (B.wide a) (x,0) (region S U) u 0 := by
  obtain ⟨k,p,hp,hx,he⟩ := hu
  obtain ⟨r,q,hq,hy,rfl,rfl⟩ := Cone.zero_denominator hp hx
  rw [SameOn,Cone.near_zero_iff] at hz ⊢
  filter_upwards [Cone.near_nonzero hq hy,hz] with y hh ht v hv
  obtain ⟨z,hz',ht'⟩ := h.rep y
  let L := (f y).comp (U y).subtype
  have ha : L ⟨z,hz'⟩ ≠ 0 := by change f y z ≠ 0; rw [ht']; exact one_ne_zero
  have hu' := powers_pull (Cone.fiber_form he y) (U y).subtype
  have hv' := powers_cancel (powers_linear L) hu' ha (fun w hw => by
    have hz' := ht w ⟨hv.1,w.2⟩
    have he' : u (y,w) = 0 := (mul_eq_zero.mp hz').resolve_left hw
    change q y * u (y,w) = 0
    rw [he',mul_zero]) ⟨v,hv.2⟩
  exact (mul_eq_zero.mp (show q y * u (y,v) = 0 from hv')).resolve_left hh

end
end OctonionRank.RankTwenty.Hilbert
