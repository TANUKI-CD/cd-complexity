module

public import OctonionRank.RankTwenty.SixCPivots

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


/-- Dual vectors in a subspace, for a basis of restricted rows. -/
structure LabelBasis (a : Factors F) (W : Space F) (l : Fin 3 → Labels)
    (r : Fin 3 → Vec 8 F) : Prop where
  mem : ∀ i, r i ∈ W
  unit : ∀ i j, a (l i) (r j) = if i = j then 1 else 0
  total : ∀ u ∈ W, (∀ i, a (l i) u = 0) → u = 0

theorem label_basis (a : Factors F) (W : Space F) (l : Fin 3 → Labels)
    (hd : finrank F W = 3) (ht : ∀ u ∈ W, (∀ i, a (l i) u = 0) → u = 0) :
    ∃ r, LabelBasis a W l r := by
  let f : W →ₗ[F] Vec 3 F := LinearMap.pi (fun i => (a (l i)).domRestrict W)
  have hi : Function.Injective f := by
    rw [← ker_eq_bot,ker_eq_bot']
    intro w hw
    exact Subtype.ext (ht w w.property fun i => congrFun hw i)
  have hs : Function.Surjective f :=
    (injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hd,finrank_fintype_fun_eq_card,Fintype.card_fin])).mp hi
  choose r hr using fun i => hs (Pi.single i 1)
  refine ⟨fun i => r i,fun i => (r i).property,?_,ht⟩
  intro i j
  change f (r j) i = _
  rw [hr,Pi.single_apply]

variable {l : Fin 3 → Labels} {r : Fin 3 → Vec 8 F}

namespace LabelBasis
variable (e : LabelBasis a W l r)
include e

theorem on (i : Fin 3) : a (l i) (r i) ≠ 0 := by simp [e.unit]

theorem off {i j : Fin 3} (hij : i ≠ j) : a (l i) (r j) = 0 := by simp [e.unit,hij]

theorem ne (i : Fin 3) : r i ≠ 0 := fun he => e.on i (by rw [he,map_zero])

theorem active (i : Fin 3) : l i ∈ used a W := mem_used.mpr ⟨_,e.mem _,e.on i⟩

theorem expand (hw : w ∈ W) : w = ∑ i, a (l i) w • r i := by
  apply sub_eq_zero.mp
  apply e.total _ (W.sub_mem hw (W.sum_mem fun i _ => W.smul_mem _ (e.mem i)))
  intro i
  rw [map_sub,map_sum]
  simp [map_smul,e.unit]

theorem span : Submodule.span F (Set.range r) = W := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact e.mem i)
  exact fun w hw => (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨_,(e.expand hw).symm⟩

theorem contains (hr : ∀ i, r i ∈ P) : W ≤ P := by
  rw [← e.span]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact hr i

theorem value_ne {i : Labels} (hi : i ∈ used a W) : ∃ j, a i (r j) ≠ 0 := by
  obtain ⟨w,hw,hn⟩ := mem_used.mp hi
  by_contra! he
  apply hn
  rw [e.expand hw,map_sum]
  simp [he]

end LabelBasis

theorem scale_same_coset (hle : Z ≤ P) (hd : finrank F Z + 1 = finrank F P)
    (hv : v ∈ P) (hn : v ∉ Z) (hu : u ∈ P) (hm : u ∉ Z) :
    ∃ t : F, t ≠ 0 ∧ t • u - v ∈ Z := by
  obtain ⟨m,hm',n,hn',hh⟩ := Submodule.mem_sup.mp ((add_line_eq hle hd hu hm).ge hv)
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hn'
  have he : t • u - v ∈ Z := by rw [← hh,sub_add_cancel_right]; exact Z.neg_mem hm'
  refine ⟨t,?_,he⟩
  intro ht
  rw [ht,zero_smul,zero_sub] at he
  exact hn (Z.neg_mem_iff.mp he)

theorem SingleC.scale (g : SingleC a c W x s i v) {t : F} (ht : t ≠ 0) :
    SingleC a c W x s i (t • v) :=
  ⟨g.active,Submodule.smul_mem _ _ g.mem,by rw [map_smul,smul_eq_mul]; exact mul_ne_zero ht g.nonzero⟩

end
end OctonionRank.RankTwenty
