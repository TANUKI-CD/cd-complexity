import CDComplexity.Walsh.Flatten
import CDComplexity.Walsh.Finite
import CDComplexity.Walsh.Routing

/-! # Combining the spectral calculation with the routed pencils -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix
open scoped Kronecker

def stride (m d : ℕ) := 2 * (m + (d-1))

def calls (m d v w u c e b : ℕ) :=
  9*b*((c*m+e)*(w*(d*2))) + 4*(2*v*u*(m+(d-1)))

variable {R V W U D C F : Type} [CommRing R]
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  [Fintype D] [DecidableEq D] [Fintype C] [Fintype F] {m b : ℕ}

theorem axis_size (o : D) (m : ℕ) :
    Fintype.card (Axis m (Other o)) = m + (Fintype.card D - 1) := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_subtype_compl (fun i => i=o),
    Fintype.card_subtype_eq]

theorem template (h2 : IsUnit (2:R)) (hm : Odd m) (o : D)
    (ρ : Routing R V D C F) (a : Scheme R m b W U) :
    Batch R (stride m (Fintype.card D)) (Fintype.card V * Fintype.card W)
      (calls m (Fintype.card D) (Fintype.card V) (Fintype.card W) (Fintype.card U)
        (Fintype.card C) ρ.free.incidences b) := by
  classical
  have hm₀ : 0 < m := by obtain ⟨k,hk⟩ := hm;omega
  let i : Fin m := ⟨0,hm₀⟩
  let h := a.half
  have hh : h*2=1 := a.twice
  choose A ha using fun v => align o (ρ.axis v) (ρ.norm v)
  have hy : Sized (volume (Ordinary o m)) (Common D i) := by
    rw [←common_volume o i];exact .base _
  have hq := ρ.cost (W := W) hy (transit_charged o i h h2 A)
    (fun r => transit_shared o i h h2 ρ.axis A ha _ _ (fun v hv w hw => ρ.orthogonal r v w hv hw))
    (fun f => (queries hh (Other o) m f).query) (transit_diag o i h hh A)
  have ht := a.run (s := queries hh (Other o) m) hq (table h2 hh)
  have hr := flatten_batch (V := V) (W := W) (I := Axis m (Other o)) hh
    (ht.congr (L := fun f => (1 : Matrix V V R) ⊗ₖ
      ((1 : Matrix W W R) ⊗ₖ full h (Axis m (Other o)) f)) (fun f => by rw [total_eq hh hm];rfl))
  rw [axis_size] at hr
  exact hr

theorem unit_halves : IsUnit (2:Halves) := by
  simpa using (IsLocalization.Away.algebraMap_isUnit (2:ℤ) : IsUnit ((algebraMap ℤ Halves) 2))

instance : Nontrivial Halves :=
  (halfMap (by norm_num : IsUnit (2:ℚ))).domain_nontrivial

end CDComplexity.Walsh
