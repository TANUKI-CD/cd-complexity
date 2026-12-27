import CDComplexity.Border.SeriesMap
import OpenTanuki.Border.Degeneration
import OpenTanuki.Border.Flattening

/-!
# Formal border rank

The definition in Section 2 works over an arbitrary commutative ring.
We express regularity and the constant term using Lead. Over a field
this is equivalent to the Laurent degenerations of Open TANUKI and
implies its secant-equation bound on Zariski border rank.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Border OpenTanuki
variable {R S I J K I' J' K' : Type*} [CommRing R] [CommRing S] {r s m n k : ℕ}

/-- A sum of r simple tensors over R((u)), regular with the given constant term. -/
def FormalLE (T : I → J → K → R) (r : ℕ) : Prop :=
  ∃ (a : Fin r → I → LaurentSeries R) (b : Fin r → J → LaurentSeries R)
    (c : Fin r → K → LaurentSeries R),
    ∀ i j o, Lead 0 (∑ l, a l i * b l j * c l o) (T i j o)

namespace FormalLE
variable {T T' : I → J → K → R}

theorem of_sum {L : Type*} [Fintype L] (a : L → I → LaurentSeries R)
    (b : L → J → LaurentSeries R) (c : L → K → LaurentSeries R)
    (h : ∀ i j o, Lead 0 (∑ l, a l i * b l j * c l o) (T i j o)) :
    FormalLE T (Fintype.card L) := by
  let e := (Fintype.equivFin L).symm
  refine ⟨a ∘ e, b ∘ e, c ∘ e, fun i j o => ?_⟩
  have he := h i j o
  rw [← e.sum_comp] at he
  exact he

theorem add (h : FormalLE T r) (h' : FormalLE T' s) :
    FormalLE (fun i j o => T i j o + T' i j o) (r+s) := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨a',b',c',h'⟩ := h'
  refine ⟨Fin.append a a', Fin.append b b', Fin.append c c', fun i j o => ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  exact (h i j o).add (h' i j o)

theorem mono (h : FormalLE T r) (hrs : r ≤ s) : FormalLE T s := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hrs
  have hz : FormalLE (fun (_ : I) (_ : J) (_ : K) => (0 : R)) s :=
    ⟨0,0,0,by simp [Lead.zero]⟩
  simpa only [add_zero] using h.add hz

theorem point (h : FormalLE T r) (x : I' → I) (y : J' → J) (z : K' → K) :
    FormalLE (fun i j o => T (x i) (y j) (z o)) r := by
  obtain ⟨a,b,c,h⟩ := h
  exact ⟨fun l => a l ∘ x,fun l => b l ∘ y,fun l => c l ∘ z,fun _ _ _ => h _ _ _⟩

theorem congr (h : FormalLE T r) (he : ∀ i j k, T i j k = T' i j k) : FormalLE T' r := by
  rwa [show T' = T by funext i j k; exact (he i j k).symm]

theorem map (h : FormalLE T r) (φ : R →+* S) : FormalLE (fun i j k => φ (T i j k)) r := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨fun l => changeRing φ ∘ a l, fun l => changeRing φ ∘ b l,
    fun l => changeRing φ ∘ c l, fun i j k => ?_⟩
  simpa only [map_sum, map_mul, Function.comp_apply] using (h i j k).map φ

theorem scale (h : FormalLE T r) (x : R) : FormalLE (fun i j k => x * T i j k) r := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨fun l i => seriesC x * a l i, b, c, fun i j k => ?_⟩
  simpa only [Finset.mul_sum, mul_assoc] using (Lead.const x).times (h i j k)

theorem exact_sum {L : Type*} [Fintype L] (a : L → I → R) (b : L → J → R) (c : L → K → R)
    (h : ∀ i j k, T i j k = ∑ l, a l i * b l j * c l k) : FormalLE T (Fintype.card L) := by
  refine of_sum (fun l => seriesC ∘ a l) (fun l => seriesC ∘ b l)
    (fun l => seriesC ∘ c l) ?_
  intro i j k
  simp only [h, Function.comp_apply, ← map_mul, ← map_sum]
  exact Lead.const _

theorem of_decomposition {T : Tensor m n k R} (d : Decomposition T r) : FormalLE T r := by
  simpa only [Fintype.card_fin] using exact_sum d.a d.b d.c d.coefficients

theorem over_field {F : Type*} [Field F] {U : Tensor m n k F} :
    FormalLE U r ↔ HasLaurentDegeneration U r := by
  constructor
  · rintro ⟨a,b,c,h⟩
    choose P hp he using fun i j k => (h i j k).to_powerSeries
    exact ⟨P,hp,⟨⟨a,b,c,he⟩⟩⟩
  · rintro ⟨P,hp,⟨d⟩⟩
    refine ⟨d.a,d.b,d.c,fun i j k => ?_⟩
    rw [← d.coefficients, ← hp i j k]
    exact Lead.of_powerSeries _

end FormalLE

def formalRank (T : Tensor m n k R) : ℕ := sInf {r | FormalLE T r}

theorem formal_of_tensor (T : Tensor m n k R) : FormalLE T (tensorRank T) := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  exact FormalLE.of_decomposition d

theorem formalRank_le_iff {T : Tensor m n k R} : formalRank T ≤ r ↔ FormalLE T r := by
  have h : {s | FormalLE T s}.Nonempty := ⟨_, formal_of_tensor T⟩
  exact ⟨fun e => FormalLE.mono (Nat.sInf_mem h) e, fun t => Nat.sInf_le t⟩

theorem formalRank_le_tensorRank (T : Tensor m n k R) : formalRank T ≤ tensorRank T :=
  formalRank_le_iff.mpr (formal_of_tensor T)

theorem formalRank_map (T : Tensor m n k R) (φ : R →+* S) :
    formalRank (fun i j o => φ (T i j o)) ≤ formalRank T :=
  formalRank_le_iff.mpr ((formalRank_le_iff.mp le_rfl).map φ)

theorem borderRank_le_formalRank {F : Type*} [Field F] (T : Tensor m n k F) :
    borderRank T ≤ formalRank T :=
  (FormalLE.over_field.mp (formalRank_le_iff.mp le_rfl)).borderRank_le

/-- A selector of k different input pairs exhibiting an identity
submatrix in the flattening with output rows. -/
def OutputMinor (T : Tensor m n k R) : Prop :=
  ∃ (x : Fin k → Fin m) (y : Fin k → Fin n),
    ∀ i j, T (x j) (y j) i = if i = j then 1 else 0

theorem OutputMinor.map {T : Tensor m n k R} (h : OutputMinor T) (φ : R →+* S) :
    OutputMinor (fun i j o => φ (T i j o)) := by
  obtain ⟨x,y,h⟩ := h
  exact ⟨x,y,by intros; simp [h]⟩

theorem OutputMinor.border {F : Type*} [Field F] {T : Tensor m n k F} (h : OutputMinor T) :
    k ≤ borderRank T := by
  obtain ⟨x,y,h⟩ := h
  let Φ := OpenTanuki.NaturalFlattening.flatThird (m := m) (n := n) (k := k)
  have he : (Φ.toFun T).submatrix id (fun i => (x i,y i)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact h i j
  simpa only [one_mul] using Φ.le_borderRank_of_det_ne_zero T id (fun i => (x i,y i))
    (by rw [he, Matrix.det_one]; exact one_ne_zero)

theorem OutputMinor.formal [Nontrivial R] {T : Tensor m n k R} (h : OutputMinor T) :
    k ≤ formalRank T := by
  obtain ⟨M,hM⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field M
  let φ := Ideal.Quotient.mk M
  exact (h.map φ).border.trans ((borderRank_le_formalRank _).trans (formalRank_map T φ))

end CDComplexity
