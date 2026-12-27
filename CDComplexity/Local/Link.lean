import CDComplexity.Local.Paired

/-!
# Sums over a relation between two bases

A link is a sum over the nonzero entries of a zero-one matrix. This
notation keeps track of transposes and changes of summation order when
a step exchanges the two sides of the cube.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open Classical

variable {A : Type*} [CommRing A] {I J K I' J' T : Type}

def timesRel (M : I → J → Prop) (N : I' → J' → Prop) :
    I × I' → J × J' → Prop := fun x y => M x.1 y.1 ∧ N x.2 y.2

def meet (M : I → J → Prop) (N : K → J → Prop) : I → K → Prop :=
  fun i k => ∃ j, M i j ∧ N k j

theorem meet_id (M : I → J → Prop) : meet M Eq = M := by
  funext i j; simp [meet]

theorem meet_prod {K' : Type} (M : I → J → Prop) (N : K → J → Prop)
    (M' : I' → J' → Prop) (N' : K' → J' → Prop) :
    meet (timesRel M M') (timesRel N N') = timesRel (meet M N) (meet M' N') := by
  funext i k
  apply propext
  constructor
  · rintro ⟨j,⟨h,g⟩,h',g'⟩
    exact ⟨⟨j.1,h,h'⟩,j.2,g,g'⟩
  · rintro ⟨⟨j,h,h'⟩,j',g,g'⟩
    exact ⟨(j,j'),⟨h,g⟩,h',g'⟩

variable [Fintype I] [Fintype J] [Fintype K] [Fintype T] [Fintype I'] [Fintype J']

def link (M : I → J → Prop) (w : I → J → A) : A :=
  ∑ z : I × J, flag A (M z.1 z.2) * w z.1 z.2

theorem link_transfer (e : T ↪ I) (f : T ↪ J) (w : I → J → A) :
    link (transfer e f) w = ∑ u, w (e u) (f u) := by
  symm
  refine Fintype.sum_of_injective (fun u => (e u,f u))
    (fun i j h => e.injective (congrArg Prod.fst h)) _ _ ?_ ?_
  · intro z hz
    have h : ¬transfer e f z.1 z.2 := by
      rintro ⟨u,hu,hf⟩
      exact hz ⟨u,Prod.ext hu hf⟩
    rw [flag_no h,zero_mul]
  · intro u
    rw [flag_yes (show transfer e f (e u) (f u) from ⟨u,rfl,rfl⟩),one_mul]

theorem link_id (w : I → I → A) : link Eq w = ∑ u, w u u := by
  simpa [link,transfer] using link_transfer (Function.Embedding.refl I)
    (Function.Embedding.refl I) w

theorem link_swap (M : I → J → Prop) (w : J → I → A) :
    link (fun j i => M i j) w = link M (fun i j => w j i) :=
  Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl

theorem link_prod (M : I → J → Prop) (N : I' → J' → Prop)
    (w : I × I' → J × J' → A) :
    link (timesRel M N) w =
      link M (fun i j => link N (fun i' j' => w (i,i') (j,j'))) := by
  unfold link
  rw [← Equiv.sum_comp (cross (C := I) (C' := J) (I := I') (I' := J')),Fintype.sum_prod_type]
  simp only [Finset.mul_sum,timesRel,cross,Equiv.coe_fn_mk,flag_and,mul_assoc]

theorem link_sum (M : I → J → Prop) (w : T → I → J → A) :
    (∑ t, link M (w t)) = link M (fun i j => ∑ t, w t i j) := by
  simp only [link,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem pairing_eq (M : I → J → Prop) (x : I → A) (y : J → A) :
    pairing M x y = link M (fun i j => x i * y j) := by
  simp only [pairing,op_apply,link,Fintype.sum_prod_type,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

omit [Fintype I] [Fintype K] in
theorem meet_sum (M : I → J → Prop) (N : K → J → Prop)
    (hn : Sparse (fun j k => N k j)) (i : I) (k : K) :
    (∑ j, flag A (M i j) * flag A (N k j)) = flag A (meet M N i k) := by
  by_cases h : ∃ j, N k j
  · obtain ⟨j,hj⟩ := h
    have he : meet M N i k ↔ M i j :=
      ⟨by rintro ⟨l,hl,h'⟩; rwa [← hn _ _ _ h' hj],fun e => ⟨j,e,hj⟩⟩
    rw [Fintype.sum_eq_single j]
    · rw [he,flag_yes hj,mul_one]
    · intro l hl
      rw [flag_no (show ¬ N k l from fun e => hl (hn _ l j e hj)),mul_zero]
  · push Not at h
    simp [meet,h]

theorem pairing_meet (M : I → J → Prop) (N : K → J → Prop)
    (hn : Sparse (fun j k => N k j)) (x : I → A) (y : K → A) :
    pairing M x (op A N y) = link (meet M N) (fun i k => x i * y k) := by
  rw [pairing_eq]
  simp only [link,Fintype.sum_prod_type,op_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← meet_sum M N hn,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end CDComplexity.Local
