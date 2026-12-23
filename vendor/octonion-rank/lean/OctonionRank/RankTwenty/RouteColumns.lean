module

public import OctonionRank.RankTwenty.RouteCoordinates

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

def shuffle (F : Type*) [Field F] (n : Three) : Module.End F (Vec 3 F) :=
  LinearMap.pi (fun i => LinearMap.proj (i+n))

theorem shuffle_apply (n : Three) (v : Vec 3 F) (i : Three) :
    shuffle F n v i = v (i+n) := rfl

def rowChange (n : Three) (t s : Node F) : ParityMap F (Vec 3 F) :=
  ⟨shuffle F n,onRows t s⟩

theorem Switch.cancel_change (h : Switch t s) {n m : Three} (he : n+m = 0) :
    (rowChange n t s).Cancels (rowChange m s t) := by
  refine ⟨fun u => funext fun i => ?_,h.cancel_rows⟩
  change u (i+n+m) = u i
  rw [add_assoc,he,add_zero]

theorem Switch.form (h : Switch t s) (l : Form F) :
    onRows t s (l ∘ frame s.1) = l.comp (linear t) ∘ frame t.1 := by
  have ha := (frame_spec s.1).1
  rw [← values_pack ha.independent,onRows_values _ _ (pack_mem _ _),route_values]
  exact funext fun i => ha.unpack_pack (flag_pair s.1).dim l _ (h.into ((frame_spec t.1).1.mem i))

def colsForward (t : Node F) (J : Maps F) (a b c : Factors F) (i : Labels) :=
  columnsAt (frame t.1) (activeMap t) J c a b i

def colsBackward (s : Node F) (J : Maps F) (a b c : Factors F) (i : Labels) :=
  columnsAt (frame s.1) J (activeMap s) a b c i

theorem Switch.columns (h : Switch t s) (J : Maps F) (a b c : Factors F)
    (i : Labels) (j : Three) :
    colsForward t J a b c i j =
      onRows t s (colsBackward s (route t s J) a b c i (j+2)) := by
  rw [colsForward,colsBackward,column_forms (frame_spec t.1).1.independent,
    column_forms (frame_spec s.1).1.independent]
  fin_cases j
  · change (c i) ∘ frame t.1 = onRows t s (((c i).comp (linear s)) ∘ frame s.1)
    rw [h.form]
    funext k
    change c i _ = c i (linear s (linear t _))
    rw [h.back _ ((frame_spec t.1).1.mem k)]
  · exact (h.form (a i)).symm
  change (b i).comp (unpack (frame t.1) J) ∘ frame t.1 =
    onRows t s ((b i).comp (unpack (frame s.1) (route t s J)) ∘ frame s.1)
  rw [h.form]
  funext k
  have hm := (frame_spec t.1).1.mem k
  simp only [Function.comp_apply,comp_apply,route_read _ _ _ (h.into hm),h.back _ hm]

theorem Switch.columns_rev (h : Switch t s) (J : Maps F)
    (hJ : J ∈ collection (Vec 8 F) (frame t.1)) (a b c : Factors F)
    (i : Labels) (j : Three) :
    colsBackward t J a b c i j = onRows t s (colsForward s (route t s J) a b c i (j+1)) := by
  rw [h.symm.columns,h.cancel hJ,h.cancel_rows,
    show j+1+2=j by rw [add_assoc,show (1:Three)+2=0 from rfl,add_zero]]

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
