module

public import OctonionRank.RankTwenty.SixProjection

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


variable {g : Vec 8 F} {l : Fin 3 → Labels} {r t m : Fin 3 → Vec 8 F} {d : s → F}

structure BValues (a b : Factors F) (z : Vec 8 F) (s : LabelSet) (d : s → F)
    (r m : Fin 3 → Vec 8 F) : Prop where
  mem : ∀ i, m i ∈ prevKernel z
  fit : ∀ i, Fits a b d (r i) (m i)

def bEntry (r m : Fin 3 → Vec 8 F) (g : Vec 8 F) (i j : Fin 3) := cyc (r i) (m j) g

def cDiag (r t : Fin 3 → Vec 8 F) (y : Vec 8 F) (i : Fin 3) := cyc (r i) y (t i)

theorem cyc_sub_end (u y v w : Vec 8 F) : cyc u y (v-w) = cyc u y v - cyc u y w :=
  map_sub (cycForm u y) v w

theorem three_relation {x y z : F} (h₂ : (2 : F) ≠ 0) (h₁ : x + y = 0)
    (h₃ : x + z = 0) (h₄ : y + z = 0) : x = 0 := by
  apply (mul_eq_zero.mp (show 2 * x = 0 by linear_combination h₁ + h₃ - h₄)).resolve_left h₂

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

variable (e : CThree a c W Z x s l r t) (f : BValues a b z s d r m)
include e f

omit [Infinite F] in
theorem symmetric_entry (g : Vec 8 F) (i j : Fin 3) :
    bEntry r m g i j = bEntry r m g j i := by
  have he := (f.fit i).symm_product (f.fit j) h.six.law
    ((supp_subset (e.basis.mem i)).trans h.active.le) ((supp_subset (e.basis.mem j)).trans h.active.le)
  unfold bEntry cyc tri
  rw [he]

theorem column_zero {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) :
    zorn (m i) (t j - t k) = 0 := by
  apply h.six.law.rot.disjoint
  apply Finset.disjoint_left.mpr
  intro n hn hn'
  have hs := h.Z_full.le (supp_subset (e.diff j k) hn')
  have ha : a n (r i) ≠ 0 := by
    intro he
    exact mem_supp.mp hn (by rw [fits_iff.mp (f.fit i) n hs,he,mul_zero])
  have hh (l' : Fin 3) (hne : i ≠ l') : c n (t l') = 0 :=
    (mem_short.mp (e.single l').mem).2 n hs
      (fun hm => ha (group_kill (e.basis.mem i) (e.basis.off hne.symm) hm))
  exact mem_supp.mp hn' (by rw [map_sub,hh j hij,hh k hik,sub_self])

theorem column_eq (hg : zornPolar z g = 1) (hy : zornPolar x y = 1)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    bEntry r m g i i = 0 ∧
    bEntry r m g j i * cDiag r t y k + bEntry r m g k i * cDiag r t y j = 0 := by
  obtain ⟨q,hq⟩ := h.flag.project_zero hg hy (f.mem i) (h.right (e.diff j k))
    (h.C_not_central e hjk) (h.column_zero e f hij hik)
  have he (n : Fin 3) : bEntry r m g n i =
      q * (cyc (r n) y (t j) - cyc (r n) y (t k)) := by
    rw [← cyc_sub_end]
    exact hq _ (e.basis.mem n)
  have h₀ (a b : Fin 3) (hn : a ≠ b) : cyc (r a) y (t b) = 0 :=
    (h.flag.q_zero hy (e.single b).mem.1 (e.basis.mem a)).mpr (h.C_orth e hn.symm)
  constructor
  · rw [he,h₀ i j hij,h₀ i k hik,sub_self,mul_zero]
  rw [he,he,h₀ j k hjk,h₀ k j hjk.symm]
  unfold cDiag
  ring

theorem entry_diag (hg : zornPolar z g = 1) (i : Fin 3) : bEntry r m g i i = 0 := by
  obtain ⟨j,k,hij,hik,hjk⟩ := three_away i
  obtain ⟨y,hy⟩ := exists_polar_eq_one h.flag.first.1
  exact (h.column_eq e f hg hy hij hik hjk).1

theorem entry_mul (hg : zornPolar z g = 1) (hy : zornPolar x y = 1)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    bEntry r m g j i * cDiag r t y k = 0 := by
  have h₁ := (h.column_eq e f hg hy hij hik hjk).2
  have h₂ := (h.column_eq e f hg hy hij.symm hjk hik).2
  have h₃ := (h.column_eq e f hg hy hik.symm hjk.symm hij).2
  rw [h.symmetric_entry e f g i j] at h₂
  rw [h.symmetric_entry e f g i k,h.symmetric_entry e f g j k] at h₃
  exact three_relation h.six.two h₁ h₂ h₃

end SixCut

end
end OctonionRank.RankTwenty
