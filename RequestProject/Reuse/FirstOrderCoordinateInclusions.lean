import RequestProject.Reuse.TruncatedPolynomialNilAlgebra
import RequestProject.Reuse.SquareZeroModuleNilEmbedding

/-! First-order coordinate maps into the actual variable ideal modulo its square.
The target multiplication is the original quotient-ideal multiplication. Its
vanishing is proved from the accepted ideal-power theorem. No coordinate
projection, injectivity, basis, or representation assertion is made here. -/
noncomputable section
namespace VasiuICM.TruncatedPolynomialNilAlgebra
universe uA uσ
variable (A : Type uA) [CommRing A] (σ : Type uσ)
attribute [local instance] NilpotentIdealAugmentation.idealScalarTower
  NilpotentIdealAugmentation.idealCommutingScalars

/-- The literal polynomial generator, with its span-membership witness. -/
def variableRepresentative (i : σ) : variableIdeal A σ :=
  ⟨MvPolynomial.X i, Ideal.subset_span (Set.mem_range_self i)⟩

/-- The class of X_i in the genuine first-order image ideal. -/
def generator (i : σ) : object A σ 1 :=
  mkIdeal A σ 1 (variableRepresentative A σ i)

@[simp] theorem generator_coe (i : σ) :
    ((generator A σ i) : quotient A σ 1) =
      Ideal.Quotient.mk ((variableIdeal A σ) ^ (1 + 1)) (MvPolynomial.X i) := rfl

/-- Derive square-zero multiplication from m/m², without replacing the ring. -/
theorem firstOrder_mul_zero (x y : object A σ 1) : x * y = 0 := by
  apply Subtype.ext
  have hxy : (x : quotient A σ 1) * (y : quotient A σ 1) ∈
      (imageIdeal A σ 1) ^ (1 + 1) := by
    change (x : quotient A σ 1) * (y : quotient A σ 1) ∈ (imageIdeal A σ 1) ^ 2
    rw [pow_two (imageIdeal A σ 1)]
    exact Ideal.mul_mem_mul x.property y.property
  rw [imageIdeal_pow_eq_bot A σ 1] at hxy
  exact Ideal.mem_bot.mp hxy

/-- a ↦ a[X_i], from the existing square-zero module construction. -/
def coordinateInclusion (i : σ) :
    squareZeroModuleNilObject A A →ₙₐ[A] object A σ 1 where
  toFun a := VasiuSquareZeroModule.linearEquiv A A a • generator A σ i
  map_zero' := by rw [map_zero, zero_smul]
  map_add' a b := by rw [map_add, add_smul]
  map_smul' a b := by
    rw [map_smul, smul_smul]
    rfl
  map_mul' a b := by
    rw [VasiuSquareZeroModule.mul_eq_zero, map_zero, zero_smul,
      firstOrder_mul_zero A σ]

@[simp] theorem coordinateInclusion_ofModule (i : σ) (a : A) :
    coordinateInclusion A σ i (VasiuSquareZeroModule.ofModule A a) =
      a • generator A σ i := rfl

@[simp] theorem coordinateInclusion_one (i : σ) :
    coordinateInclusion A σ i (VasiuSquareZeroModule.ofModule A 1) =
      generator A σ i := by
  rw [coordinateInclusion_ofModule, one_smul]

theorem coordinateInclusion_coe (i : σ) (a : A) :
    ((coordinateInclusion A σ i (VasiuSquareZeroModule.ofModule A a)) :
      quotient A σ 1) =
      a • Ideal.Quotient.mk ((variableIdeal A σ) ^ (1 + 1)) (MvPolynomial.X i) := rfl

theorem coordinateInclusion_zero (i : σ) :
    coordinateInclusion A σ i 0 = 0 := map_zero _

theorem coordinateInclusion_add (i : σ) (a b : squareZeroModuleNilObject A A) :
    coordinateInclusion A σ i (a + b) =
      coordinateInclusion A σ i a + coordinateInclusion A σ i b := map_add _ _ _

theorem coordinateInclusion_smul (i : σ) (a : A) (b : squareZeroModuleNilObject A A) :
    coordinateInclusion A σ i (a • b) = a • coordinateInclusion A σ i b := map_smul _ _ _

theorem coordinateInclusion_mul (i : σ) (a b : squareZeroModuleNilObject A A) :
    coordinateInclusion A σ i (a * b) =
      coordinateInclusion A σ i a * coordinateInclusion A σ i b := map_mul _ _ _

end VasiuICM.TruncatedPolynomialNilAlgebra

set_option pp.universes true
set_option pp.explicit true
#check @VasiuICM.TruncatedPolynomialNilAlgebra.variableRepresentative
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.variableRepresentative
#check @VasiuICM.TruncatedPolynomialNilAlgebra.generator
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.generator
#check @VasiuICM.TruncatedPolynomialNilAlgebra.generator_coe
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.generator_coe
#check @VasiuICM.TruncatedPolynomialNilAlgebra.firstOrder_mul_zero
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.firstOrder_mul_zero
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion_ofModule
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion_ofModule
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion_one
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion_one
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion_coe
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion_coe
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion_zero
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion_zero
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion_add
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion_add
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion_smul
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion_smul
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion_mul
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateInclusion_mul
