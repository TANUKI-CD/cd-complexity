module

public import OctonionRank.RankTwenty.SwitchDegrees

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
namespace Triality
open Cone Board
namespace Tower

open CyclicTest
variable {a b c : Factors F}
variable {t s r : Node F}

/-- Change the source of a packed linear map by the inverse on the
three-space, using the new ordered basis for the exterior factor. -/
def route (t s : Node F) : Module.End F (Pack F E) :=
  (pack (frame s.1)).comp (((LinearMap.llcomp F (Vec 8 F) (Vec 8 F) E).flip
    (linear s)).comp (unpack (frame t.1)))

theorem route_eq (t s : Node F) (J : Pack F E) :
    route t s J = pack (frame s.1) ((unpack (frame t.1) J).comp (linear s)) := rfl

theorem route_mem (t s : Node F) (J : Pack F E) : route t s J ∈ collection E (frame s.1) :=
  pack_mem _ _

theorem route_read (t s : Node F) (J : Pack F E) {l : Vec 8 F} (hv : l ∈ W s.1) :
    unpack (frame s.1) (route t s J) l = unpack (frame t.1) J (linear s l) :=
  (frame_spec s.1).1.unpack_pack (flag_pair s.1).dim _ _ hv

theorem Switch.cancel (h : Switch t s) {J : Pack F E} (hJ : J ∈ collection E (frame t.1)) :
    route s t (route t s J) = J := by
  have ha := (frame_spec t.1).1
  refine Eq.trans ?_ (collection_at ha.independent hJ)
  rw [route_eq]
  apply ha.pack_congr
  intro l hl
  rw [comp_apply,route_read _ _ _ (h.into hl),h.back _ hl]

theorem route_values (t s : Node F) (J : Pack F E) :
    values (frame s.1) (route t s J) = unpack (frame t.1) J ∘ linear s ∘ frame s.1 :=
  values_pack (frame_spec s.1).1.independent _

def onRows (t s : Node F) : Module.End F (Vec 3 F) :=
  (values (frame t.1)).comp ((route (E := F) s t).comp (assemble (frame s.1)))

theorem onRows_values (t s : Node F) {J : Row F} (hJ : J ∈ collection F (frame s.1)) :
    onRows t s (values (frame s.1) J) = values (frame t.1) (route s t J) := by
  rw [onRows,comp_apply,comp_apply,assemble_values (frame_spec s.1).1.independent hJ]

theorem Switch.cancel_rows (h : Switch t s) (v : Vec 3 F) :
    onRows t s (onRows s t v) = v := by
  change onRows t s (values (frame s.1) (route t s (assemble (frame t.1) v))) = _
  rw [onRows_values _ _ (route_mem _ _ _),h.cancel (J := assemble (frame t.1) v) ⟨_,rfl⟩,
    values_assemble (frame_spec t.1).1.independent]

theorem Switch.bracket (h : Switch t s) (a b c : Vec 3 F) :
    Triality.bracket (onRows t s a) (onRows t s b) (onRows t s c) = Triality.bracket a b c := by
  let A := frame s.1
  let D := linear t ∘ frame t.1
  have ht := h.tri.symm
  have ha := (frame_spec s.1).1.independent
  have he (v : Vec 3 F) : onRows t s v = values D (assemble A v) := by
    have hh : assemble A v ∈ collection F A := ⟨_,rfl⟩
    have hm := values_pack (ht.independent ha) (unpack A (assemble A v))
    rw [pack_triangle ht,collection_at ha hh] at hm
    exact (route_values s t (assemble A v)).trans hm.symm
  rw [he,he,he]
  have hh := volume_triangle ha ht
    (p := assemble A a) (q := assemble A b) (r := assemble A c) ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩
  refine hh.trans ?_
  unfold A volume₃
  rw [values_assemble ha,values_assemble ha,values_assemble ha]

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
