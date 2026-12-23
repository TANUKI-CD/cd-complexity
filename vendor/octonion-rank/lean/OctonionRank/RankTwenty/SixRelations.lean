module

public import OctonionRank.RankTwenty.SixOpposite

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {l : Fin 3 → Labels} {r t : Fin 3 → Vec 8 F}


/-- The space of scalar relations among the B rows indexed by s. -/
def relations (b : Factors F) (s : LabelSet) : Submodule F (s → F) :=
  (weighted (fun _ : s => (1 : F))).orthogonal (evaluate b s).range

theorem mem_relations {d : s → F} :
    d ∈ relations b s ↔ ∀ u, (∑ i : s, b i u * d i) = 0 := by
  rw [relations,BilinForm.mem_orthogonal_iff]
  constructor
  · intro h u
    simpa only [weighted_apply,evaluate_apply,one_mul] using h _ (mem_range_self _ u)
  rintro h _ ⟨u,rfl⟩
  simpa only [weighted_apply,evaluate_apply,one_mul] using h u

theorem of_orth_relations {f : s → F}
    (he : ∀ d ∈ relations b s, (∑ i : s, d i * f i) = 0) :
    ∃ u, evaluate b s u = f := by
  change f ∈ (evaluate b s).range
  let o : s → F := fun _ => 1
  have hn : (weighted o).Nondegenerate := weighted_nd (fun _ => one_ne_zero)
  have hr : (weighted o).IsRefl := fun x y h => (weighted_symm _ _ _).trans h
  rw [← BilinForm.orthogonal_orthogonal hn hr (evaluate b s).range,BilinForm.mem_orthogonal_iff]
  intro d hd
  simpa only [weighted_apply,o,one_mul] using he d hd

/-- The tensor contractions on three specified rows of the A factor. -/
def rowProducts (a c : Factors F) (Z : Space F) (s : LabelSet) (r : Fin 3 → Vec 8 F) :
    (Fin 3 → Z) →ₗ[F] (s → F) where
  toFun m n := ∑ k, a n (r k) * c n (m k)
  map_add' m m' := by
    funext n
    simp only [Pi.add_apply,Submodule.coe_add,map_add,mul_add,Finset.sum_add_distrib]
  map_smul' t m := by
    funext n
    simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,map_smul,smul_eq_mul,RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

theorem rowProducts_apply (m : Fin 3 → Z) (n : s) :
    rowProducts a c Z s r m n = ∑ k, a n (r k) * c n (m k) := rfl

def pairingDiag (Z : Space F) (r : Fin 3 → Vec 8 F) (y : Vec 8 F) :
    (Fin 3 → Z) →ₗ[F] Vec 3 F :=
  LinearMap.pi fun k => ((cycForm (r k) y).domRestrict Z).comp (LinearMap.proj k)

theorem mem_pairingDiag {m : Fin 3 → Z} :
    m ∈ (pairingDiag Z r y).ker ↔ ∀ k, cyc (r k) y (m k) = 0 :=
  ⟨fun h k => congrFun (mem_ker.mp h) k,fun h => mem_ker.mpr (funext h)⟩

theorem pairingDiag_lower (hd : finrank F Z = 3) :
    6 ≤ finrank F (pairingDiag Z r y).ker := by
  have h := (pairingDiag Z r y).finrank_range_add_finrank_ker
  have hu := (pairingDiag Z r y).range.finrank_le
  rw [finrank_pi_fintype] at h
  simp only [hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at hu
  omega

theorem LabelBasis.on_group (e : LabelBasis a W l r) (m : Fin 3 → Z)
    (n : s) {k : Fin 3} (hn : (n : Labels) ∈ group a W (l k)) :
    rowProducts a c Z s r m n = a n (r k) * c n (m k) := by
  rw [rowProducts_apply]
  apply Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
  intro j _ hj
  rw [group_kill (e.mem j) (e.off hj.symm) hn,zero_mul]

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem rel_dim : finrank F (relations b s) = 6 := by
  rw [relations,BilinForm.finrank_orthogonal (weighted_nd (fun _ => one_ne_zero)),
    finrank_fintype_fun_eq_card,Fintype.card_coe,h.thirteen]
  change 13 - localRank b s = 6
  rw [h.rankB]

omit [Infinite F] in
theorem product_sum (hw : w ∈ W) (u v : Vec 8 F) :
    ∑ i : s, b i u * (a i w * c i v) = cyc w u v := by
  rw [h.six.law.trim w u v s (fun _ hn =>
    Or.inl (notMem_used.mp (fun hm => hn (h.active.le hm)) _ hw)),weighted_apply]
  apply Finset.sum_congr rfl
  intro i _
  change b i u * (a i w * c i v) = a i w * b i u * c i v
  ring

omit [Infinite F] in
theorem products_le (e : LabelBasis a W l r) (hy : zornPolar x y = 1) :
    (pairingDiag Z r y).ker.map (rowProducts a c Z s r) ≤ relations b s := by
  rintro _ ⟨m,hm,rfl⟩
  apply mem_relations.mpr
  intro u
  simp only [rowProducts_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [h.product_sum (e.mem k),pair_scalar h.flag.first (h.flag.left (e.mem k))
    (h.right (m k).property) hy,mem_pairingDiag.mp hm k,mul_zero]


end SixCut

end
end OctonionRank.RankTwenty
