import CDComplexity.Cube.Geometry

/-!
# Sparse preimages, potentials and the shift of weights (Lemmas 7.2–7.3)

At a left vertex use x−λ, at a right vertex λ−y. Adjacent vertices
then differ by the image of two signed basis vectors. They have the
same set of possible origins in the small ball. Choosing an origin
from this set gives consistent integer potentials without choosing
paths in the bipartite graph.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube.Cloud
open MachineProofs.LoopAlgebras
open Classical
variable {I : Type} [Fintype I] {u : ℕ} (G : Cloud I u)

def reaches (z : Point G.k) : Prop := ∃ c, mass c ≤ G.q ∧ combine G.v c = z

def lift (z : Point G.k) : I → ℤ :=
  if h : G.reaches z then h.choose else 0

theorem lift_spec {z : Point G.k} (h : G.reaches z) :
    mass (G.lift z) ≤ G.q ∧ combine G.v (G.lift z) = z := by
  rw [lift,dite_eq_left h]
  exact h.choose_spec

theorem unique {a b : I → ℤ} (ha : mass a ≤ (G.q:ℤ)+2) (hb : mass b ≤ (G.q:ℤ)+2)
    (he : combine G.v a = combine G.v b) : a = b := by
  apply sub_eq_zero.mp
  exact G.faithful _ ((mass_sub a b).trans (by omega)) (by rw [map_sub,he,sub_self])

theorem lift_eq {z : Point G.k} {c : I → ℤ} (hc : mass c ≤ G.q) (he : combine G.v c = z) :
    G.lift z = c := by
  obtain ⟨h₁,h₂⟩ := G.lift_spec ⟨c,hc,he⟩
  exact G.unique (by omega) (by omega) (h₂.trans he.symm)

@[simp] theorem lift_zero : G.lift 0 = 0 := G.lift_eq (by simp) (map_zero _)
@[simp] theorem reaches_zero : G.reaches 0 := ⟨0,by simp,map_zero _⟩

theorem reaches_neg {z : Point G.k} (h : G.reaches z) : G.reaches (-z) := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨-c,by simpa using hc, by rw [map_neg,he]⟩

theorem lift_neg {z : Point G.k} (h : G.reaches z) : G.lift (-z) = -G.lift z := by
  obtain ⟨hc,he⟩ := G.lift_spec h
  exact G.lift_eq (by simpa using hc) (by rw [map_neg,he])

/-- Moving one edge from r to l preserves reachability from any
origin o in the ball. -/
theorem move {l r o : Point G.k} (hl : energy l ≤ G.radius) (ho : energy o ≤ G.radius)
    {i j : I} (he : l-r = G.v j-G.v i) (hr : G.reaches (r-o)) :
    G.reaches (l-o) ∧ G.lift (l-o) - G.lift (r-o) = basis j - basis i := by
  obtain ⟨hc,hec⟩ := G.lift_spec hr
  let d := basis j - basis i + G.lift (r-o)
  have hed : combine G.v d = l-o := by
    dsimp [d]
    rw [map_add,map_sub,combine_basis,combine_basis,hec,← he]
    abel
  have hd : mass d ≤ G.q := by
    apply G.short
    · refine (mass_add _ _).trans ?_
      have h := mass_sub (basis j) (basis i)
      rw [mass_basis,mass_basis] at h
      omega
    · rw [hed]
      exact (energy_gap l o).trans (by omega)
  refine ⟨⟨d,hd,hed⟩,?_⟩
  rw [G.lift_eq hd hed]
  exact add_sub_cancel_right _ _

def origins (l : Point G.k) : Set (Point G.k) :=
  {o | energy o ≤ G.radius ∧ G.reaches (l-o)}

def origin (l : Point G.k) : Point G.k :=
  if h : (G.origins l).Nonempty then h.some else 0

theorem origins_eq {l r : Point G.k} (hl : energy l ≤ G.radius)
    (hr : energy r ≤ G.radius) {i j : I} (he : l-r = G.v j - G.v i) :
    G.origins l = G.origins r := by
  have he' : r-l = G.v i - G.v j := by rw [← neg_sub,he,neg_sub]
  ext o
  exact ⟨fun ⟨ho,h⟩ => ⟨ho,(G.move hr ho he' h).1⟩,
    fun ⟨ho,h⟩ => ⟨ho,(G.move hl ho he h).1⟩⟩

theorem origin_spec {r : Point G.k} (hr : energy r ≤ G.radius) :
    energy (G.origin r) ≤ G.radius ∧ G.reaches (r-G.origin r) := by
  have h : (G.origins r).Nonempty := ⟨r,hr, by simp⟩
  rw [origin,dite_eq_left h]
  exact h.some_mem

def relative (l : Point G.k) := G.lift (l - G.origin l)

theorem difference {x y z : G.A} {i j : I} (h : G.incidence x y z i j) :
    (x.val-z.val) - (z.val-y.val) = G.v j - G.v i := by
  unfold incidence at h
  rw [show G.v j = x.val + y.val + G.v i - (z.val + z.val) by rw [h,add_sub_cancel_left]]
  abel

theorem relative_difference {x y z : G.A} {i j : I} (h : G.incidence x y z i j) :
    G.relative (x.val-z.val) - G.relative (z.val-y.val) = basis j - basis i := by
  obtain ⟨hl,hr⟩ := G.near h
  obtain ⟨ho,hro⟩ := G.origin_spec hr
  have he := G.difference h
  have he' : G.origin (x.val-z.val) = G.origin (z.val-y.val) := by
    unfold origin
    simp only [G.origins_eq hl hr he]
  rw [relative, relative, he']
  exact (G.move hl ho he hro).2

def leftPotential (j : I) (z x : G.A) : ℤ := -G.relative (x.val-z.val) j

def rightPotential (j : I) (z y : G.A) : ℤ := 1 + G.relative (z.val-y.val) j

theorem potentials {x y z : G.A} {i j : I} (h : G.incidence x y z i j) :
    G.rightPotential j z y + G.leftPotential j z x = if i = j then 1 else 0 := by
  have hd := congrFun (G.relative_difference h) j
  simp only [basis, Pi.sub_apply, Pi.single_apply, ite_true, eq_self] at hd
  unfold leftPotential rightPotential
  split <;> split_ifs at hd <;> first | omega | grind

theorem active_iff {x y z : G.A} {i j : I} (h : G.incidence x y z i j) :
    G.reaches (x.val-z.val) ↔ G.reaches (y.val-z.val) := by
  obtain ⟨hl,hr⟩ := G.near h
  have he := G.origins_eq hl hr (G.difference h)
  have ho : energy (0 : Point G.k) ≤ G.radius := by simp
  have hr' : G.reaches (x.val-z.val) ↔ G.reaches (z.val-y.val) := by
    simpa only [origins,Set.mem_ofPred,ho,true_and,sub_zero] using
      (Set.ext_iff.mp he 0)
  rw [hr']
  constructor <;> intro hr <;> simpa only [neg_sub] using G.reaches_neg hr

theorem lift_sum {x y z : G.A} {i j : I} (h : G.incidence x y z i j)
    (hy : G.reaches (y.val-z.val)) :
    G.lift (x.val-z.val) + G.lift (y.val-z.val) = basis j - basis i := by
  have hr := G.reaches_neg hy
  rw [neg_sub] at hr
  have he := (G.move (o := 0) (G.near h).1 (by simp) (G.difference h) (by simpa using hr)).2
  simpa only [sub_zero,← neg_sub y.val z.val,G.lift_neg hy,sub_neg_eq_add] using he

variable {L : ℕ}

def displaced (G : Cloud (Fin L) u) (ξ : Index L) (p : Point G.k) : Index L :=
  fun i => ξ i ^^ decide (G.lift p i % 2 = 1)

@[simp] theorem displaced_zero (G : Cloud (Fin L) u) (ξ : Index L) :
    G.displaced ξ 0 = ξ := by funext i; simp [displaced]

theorem weight_shift (G : Cloud (Fin L) u) {x y z : G.A} {i j : Fin L}
    (h : G.incidence x y z i j) (hy : G.reaches (y.val-z.val)) (ξ : Index L) :
    toggle (G.displaced (toggle ξ i) (x.val-z.val)) j =
      G.displaced ξ (y.val-z.val) := by
  funext l
  have hd := congrFun (G.lift_sum h hy) l
  simp only [Pi.add_apply,Pi.sub_apply,basis,Pi.single_apply] at hd
  simp only [toggle,displaced]
  split_ifs at hd ⊢ <;> cases ξ l <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

end CDComplexity.Cube.Cloud
