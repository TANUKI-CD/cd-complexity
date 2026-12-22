module

public import specs.LoopAlgebras.Tensor
public import proofs.LoopAlgebras.CentralProduct
public import proofs.«2609.11588».CoordinateModules
public import proofs.«2609.11588».Bilinear
public import proofs.Arithmetic.CoefficientExtension
public import Mathlib.Tactic

/-! The coefficient-extension identity on literal tensor products and
the standard tensor-coordinate realization of the central signed factor. -/

set_option autoImplicit false

public section
namespace MachineProofs.LoopAlgebras.Proofs
universe u v w
variable {R : Type u} [CommRing R]

theorem tensor_coefficient_extension {A : Type v} {B : Type w}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    Statements.TensorCoefficientExtension (R := R) (A := A) (B := B) := by
  intro f β k L M weights hf U V
  induction U using TensorProduct.inductionOn with
  | add U W hU hW =>
    simp only [map_add,LinearMap.add_apply,hU,hW,TensorProduct.tmul_add,Finset.sum_add_distrib]
  | tmul a b =>
    induction V using TensorProduct.inductionOn with
    | add V W hV hW =>
      simp only [map_add,hV,hW,TensorProduct.tmul_add,Finset.sum_add_distrib]
    | tmul c d =>
      simp only [TensorProduct.map₂_apply_tmul,TensorProduct.map_tmul,tensorExtendLinear,
        LinearMap.comp_apply,TensorProduct.lid_tmul,LinearMap.id_apply,
        LinearEquiv.coe_coe,map_smul,LinearMap.smul_apply]
      rw [hf]
      simp only [TensorProduct.sum_tmul,smul_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm]
      exact TensorProduct.smul_tmul _ _ _

theorem central_tensor_basis : Statements.CentralTensorBasis (R := R) := by
  intro n m p q
  exact Module.Basis.tensorProduct_apply _ _ p q

theorem central_tensor_pure_coordinates : Statements.CentralTensorPureCoordinates (R := R) := by
  intro n m a b p q
  simp [centralTensorCoordinates,centralTensorBasis,LinearEquiv.funCongrLeft,
    CayleyDickson.coordinateModuleBasis,mul_comm]

theorem central_signed_extension : Statements.CentralSignedExtension (R := R) := by
  intro n m f g hf hg U V k
  obtain ⟨⟨kp,kq⟩,rfl⟩ := (centralIndex n m).surjective k
  simp only [Equiv.symm_apply_apply]
  have hb (p r : Index n) : f (Pi.single p 1) (Pi.single r 1) =
      signCoefficient R (twist n p r) • coefficientBasis R n (xorIndex p r) := by
    rw [hf]
    have he (p : Index n) : coefficientBasis R n p = Pi.single p (1 : R) := by
      funext i
      simp [coefficient_basis_apply,Pi.single_apply,eq_comm]
    simpa only [he] using coefficient_basis_product (R := R) n p r
  simp only [Arithmetic.extendBilinear,hb,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [centralSignedProduct,coordinateProductWith]
  rw [← (centralIndex n m).sum_comp]
  simp only [Fintype.sum_prod_type]
  conv_rhs =>
    arg 2
    ext p
    arg 2
    ext q
    rw [← (centralIndex n m).sum_comp]
  simp only [Fintype.sum_prod_type]
  conv_rhs =>
    arg 2
    ext p
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro r _
  simp only [hg,standard_product_convolution,twistedProduct,coefficient_basis_apply]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro s _
  rw [← central_index_xor]
  simp only [Equiv.apply_eq_iff_eq,Equiv.symm_apply_apply,Prod.mk.injEq,centralTwist]
  cases hn : twist n p r <;> cases hm : twist m q s <;>
    by_cases hp : xorIndex p r = kp <;> by_cases hq : xorIndex q s = kq <;>
    simp [hp,hq,signCoefficient] <;> (intro h; exact (hp h.symm).elim)

theorem central_tensor_product : Statements.CentralTensorProduct (R := R) := by
  intro n m f g hf hg U V
  have pure (a c : CayleyDickson.Coordinates R n) (b d : CayleyDickson.Coordinates R m) :
      centralSignedProduct n m
        (centralTensorCoordinates R n m (TensorProduct.tmul R a b))
        (centralTensorCoordinates R n m (TensorProduct.tmul R c d)) =
      centralTensorCoordinates R n m (TensorProduct.tmul R (f a c) (g b d)) := by
    funext k
    obtain ⟨⟨kp,kq⟩,rfl⟩ := (centralIndex n m).surjective k
    rw [← central_signed_extension n m f g hf hg]
    simp only [Equiv.symm_apply_apply,Arithmetic.extendBilinear,central_tensor_pure_coordinates]
    have hfc : f a c kp = ∑ p : Index n, ∑ r : Index n,
        (a p * c r) * f (Pi.single p 1) (Pi.single r 1) kp := by
      conv_lhs => rw [pi_eq_sum_univ' a, pi_eq_sum_univ' c]
      simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro r _
      ring
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (∑ p : Index n, ∑ r : Index n,
      f (Pi.single p 1) (Pi.single r 1) kp * (g (a p • b) (c r • d)) kq) = _
    simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
    rw [hfc,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have extprod (X Y : CentralTensor R n m) :
      centralTensorCoordinates R n m (TensorProduct.map₂ f g X Y) =
        centralSignedProduct n m (centralTensorCoordinates R n m X) (centralTensorCoordinates R n m Y) := by
    induction X using TensorProduct.inductionOn with
    | add X W hX hW =>
      simp only [map_add,LinearMap.add_apply,hX,hW]
      funext k
      simp only [centralSignedProduct,coordinateProductWith,Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      split_ifs <;> ring
    | tmul a b =>
      induction Y using TensorProduct.inductionOn with
      | add Y W hY hW =>
        simp only [map_add,hY,hW]
        funext k
        simp only [centralSignedProduct,coordinateProductWith,Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro q _
        split_ifs <;> ring
      | tmul c d => simpa using (pure a c b d).symm
  exact extprod U V

theorem central_tensor_decomposition : Statements.CentralTensorDecomposition (R := R) := by
  intro half hh n m
  obtain ⟨f,hf⟩ := CayleyDickson.Proofs.multiplication_bilinear_map (fun _ => (-1 : R)) n
  obtain ⟨g,hg⟩ := CayleyDickson.Proofs.multiplication_bilinear_map (fun _ => (-1 : R)) m
  obtain ⟨E,hE,hinv,hmul⟩ := central_decomposition half hh n m
  let T := centralTensorCoordinates R n m
  let F := E.trans (LinearEquiv.prodCongr (LinearEquiv.refl R _) T.symm)
  refine ⟨f,g,F,hf,hg,?_,?_,?_⟩
  · intro x
    simp [F,T,hE]
  · intro z
    simp [F,T,hinv]
  · intro x y
    apply Prod.ext
    · simpa [F,hE] using congrArg Prod.fst (hmul x y)
    · change T.symm (E (centralLoopProduct n m x y)).2 = _
      apply T.injective
      simp only [LinearEquiv.apply_symm_apply]
      rw [central_tensor_product n m f g hf hg]
      simpa [F,T,hE] using congrArg Prod.snd (hmul x y)

theorem central_diagonalized_decomposition : Statements.CentralDiagonalizedDecomposition (R := R) := by
  intro half hh n m
  obtain ⟨f,g,E,hf,hg,hE,hinv,hmul⟩ := central_tensor_decomposition half hh n m
  obtain ⟨H,hH,hHinv,hHmul⟩ := hadamard_linear_equivalence half hh (n+m)
  let F := E.trans (LinearEquiv.prodCongr H (LinearEquiv.refl R _))
  refine ⟨f,g,F,hf,hg,?_,?_,?_⟩
  · intro x
    simp [F,hE,hH]
  · intro z
    simp [F,hinv,hHinv]
  · intro x y
    apply Prod.ext
    · change H (E (centralLoopProduct n m x y)).1 = _
      rw [hmul,hHmul]
      rfl
    · change (E (centralLoopProduct n m x y)).2 = _
      rw [hmul]
      rfl

end MachineProofs.LoopAlgebras.Proofs
