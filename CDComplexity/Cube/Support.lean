import CDComplexity.Cube.Amplify

/-!
# Active weights at the endpoints of an edge

Each possible scalar weight is indexed by one direction and two points
of the first shell. The index need not be unique. This rough bound has
the required bit length even without counting the short displacements.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube.Cloud
open MachineProofs.LoopAlgebras Matrix
open scoped Kronecker
open Classical
variable {R : Type*} [CommRing R] {t a : R} {L u v d : ℕ}
  (G : Cloud (Fin L) u)

abbrev Active := Fin L × G.A × G.A

def fromSource (ξ : Index L) (s : G.Active) : Weight L :=
  (G.displaced ξ (s.2.1.val - s.2.2.val), s.1)

def fromTarget (η : Index L) (s : G.Active) : Weight L :=
  (toggle (G.displaced η (s.2.1.val - s.2.2.val)) s.1, s.1)

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K]
  (H : Selection G.labels J K a)

omit [Fintype J] in
theorem source_zero (ξ : Index L) (w : Weight L) (hn : ∀ s, w ≠ G.fromSource ξ s) :
    G.rawC H ξ w = 0 := by
  have hz (s : G.B) (y : G.A) (j : Fin L) (z : G.A) : ¬ G.atSource ξ w s y j z :=
    fun b => hn (j,y,z) b.2.2
  ext
  simp [rawC,blocks,sourceBlock,hz]

omit [Fintype J] in
theorem target_zero (η : Index L) (w : Weight L) (hn : ∀ s, w ≠ G.fromTarget η s) :
    G.rawE H η w = 0 := by
  have hz (x : G.A) (s : G.B) (j : Fin L) (z : G.A) : ¬ G.atTarget η w x s j z :=
    fun b => hn (j,x,z) b.2.2
  ext
  simp [rawE,blocks,targetBlock,hz]

variable (D : Cloud G.labels v) (Z : Cloud G.Active d)

abbrev rows := G.Core D.A × Z.A

abbrev pieces :=
  (Index L × ((G.Inside D.B × Z.B) ⊕ (G.Core D.A × Z.B))) ⊕
  (Index L × ((G.Inside D.B × Z.B) ⊕ (G.Core D.A × Z.B)))

def pole (u v d : ℕ) := 6*d + (2*v + 2*u)

set_option synthInstance.maxSize 512 in
theorem scaled_sparse (ht : IsNilpotent t) :
    Factored (atomic R (G.rows D Z) (L := L)) (t^(pole u v d)) (G.pieces D Z) := by
  rw [pole,pow_add,pow_add]
  apply ((G.edge D ht).copies Z.A).factored
  · intro ξ
    apply Z.shared_support ht ((G.edge D ht).C ξ) (G.fromSource ξ)
    intro w hw
    change G.rawC (D.selection ht) ξ w * G.outerRight t D.A = 0
    rw [G.source_zero _ _ _ hw,Matrix.zero_mul]
  · intro η
    have h := Z.shared_support ht (fun w => ((G.edge D ht).E η w)ᵀ) (G.fromTarget η)
      (fun w hw => by
        change (G.outerLeft t D.A * G.rawE (D.selection ht) η w)ᵀ = 0
        rw [G.target_zero _ _ _ hw,Matrix.mul_zero,Matrix.transpose_zero])
    change Factored (fun w => (G.edge D ht).E η w ⊗ₖ (1 : Matrix Z.A Z.A R)) _ _
    simpa only [← Matrix.kroneckerMap_transpose,Matrix.transpose_transpose,Matrix.transpose_one]
      using h.transpose

end CDComplexity.Cube.Cloud
