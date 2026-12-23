import RequestProject.Vasiu.ModularCurveShimuraDatum
import RequestProject.Concrete.AffineClosedSubgroup

namespace VasiuICM
namespace ModularCurveDerived

open scoped TensorProduct

abbrev C := GeneralLinearCoordinate.Coordinate (Fin 2) ℚ

noncomputable local instance : HopfAlgebra ℚ C :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

noncomputable def determinantElement : C :=
  algebraMap (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) ℚ) C
    (GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ)

theorem determinantElement_isUnit : IsUnit determinantElement :=
  IsLocalization.Away.algebraMap_isUnit
    (GeneralLinearCoordinate.universalDeterminant (Fin 2) ℚ)

noncomputable def determinantUnit : Cˣ := determinantElement_isUnit.unit

@[simp] theorem determinantUnit_val : (determinantUnit : C) = determinantElement :=
  determinantElement_isUnit.unit_spec

@[simp] theorem universalMatrixUnit_det :
    Matrix.det
      (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ :
        Matrix (Fin 2) (Fin 2) C) = determinantElement := by
  change Matrix.det
      (GeneralLinearCoordinate.matrixOfPoint (Fin 2) ℚ (AlgHom.id ℚ C)) = _
  rw [GeneralLinearCoordinate.det_matrixOfPoint]
  rfl

noncomputable def determinantAlgHom : LaurentPolynomial ℚ →ₐ[ℚ] C :=
  AddMonoidAlgebra.lift ℚ C ℤ
    ((Units.coeHom C).comp (zpowersHom Cˣ determinantUnit))

@[simp] theorem determinantAlgHom_T (n : ℤ) :
    determinantAlgHom (LaurentPolynomial.T n) =
      ((determinantUnit ^ n : Cˣ) : C) := by
  rw [LaurentPolynomial.T, determinantAlgHom, AddMonoidAlgebra.lift_single]
  simp only [one_smul, MonoidHom.comp_apply, Units.coeHom_apply,
    zpowersHom_apply]
  rfl

@[simp] theorem counit_determinantElement :
    GeneralLinearCoordinate.counitAlgHom (Fin 2) ℚ determinantElement = 1 := by
  rw [determinantElement, GeneralLinearCoordinate.counitAlgHom,
    GeneralLinearCoordinate.pointOfMatrix_algebraMap,
    GeneralLinearCoordinate.polynomialEval_universalDeterminant]
  simp

@[simp] theorem comul_determinantElement :
    GeneralLinearCoordinate.comulAlgHom (Fin 2) ℚ determinantElement =
      determinantElement ⊗ₜ[ℚ] determinantElement := by
  rw [determinantElement, GeneralLinearCoordinate.comulAlgHom,
    GeneralLinearCoordinate.pointOfMatrix_algebraMap,
    GeneralLinearCoordinate.polynomialEval_universalDeterminant]
  simp [GeneralLinearCoordinate.productUniversalMatrix,
    GeneralLinearCoordinate.leftUniversalMatrix,
    GeneralLinearCoordinate.rightUniversalMatrix,
    GeneralLinearCoordinate.mapMatrixToLeftTensor,
    GeneralLinearCoordinate.mapMatrixToRightTensor]
  have hleft : Matrix.det
      ((GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ :
        Matrix (Fin 2) (Fin 2) C).map
          (Algebra.TensorProduct.includeLeft : C →ₐ[ℚ] C ⊗[ℚ] C)) =
      (Algebra.TensorProduct.includeLeft : C →ₐ[ℚ] C ⊗[ℚ] C)
        (Matrix.det (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ :
          Matrix (Fin 2) (Fin 2) C)) := by
    symm
    simpa [RingHom.mapMatrix_apply] using!
      RingHom.map_det
        (Algebra.TensorProduct.includeLeft : C →ₐ[ℚ] C ⊗[ℚ] C).toRingHom
        (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ :
          Matrix (Fin 2) (Fin 2) C)
  have hright : Matrix.det
      ((GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ :
        Matrix (Fin 2) (Fin 2) C).map
          (Algebra.TensorProduct.includeRight : C →ₐ[ℚ] C ⊗[ℚ] C)) =
      (Algebra.TensorProduct.includeRight : C →ₐ[ℚ] C ⊗[ℚ] C)
        (Matrix.det (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ :
          Matrix (Fin 2) (Fin 2) C)) := by
    symm
    simpa [RingHom.mapMatrix_apply] using!
      RingHom.map_det
        (Algebra.TensorProduct.includeRight : C →ₐ[ℚ] C ⊗[ℚ] C).toRingHom
        (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ :
          Matrix (Fin 2) (Fin 2) C)
  rw [hleft, hright, universalMatrixUnit_det]
  change (determinantElement ⊗ₜ[ℚ] (1 : C)) *
      ((1 : C) ⊗ₜ[ℚ] determinantElement) =
    determinantElement ⊗ₜ[ℚ] determinantElement
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem determinantAlgHom_counit :
    (Bialgebra.counitAlgHom ℚ C).comp determinantAlgHom =
      Bialgebra.counitAlgHom ℚ (LaurentPolynomial ℚ) := by
  refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _) -- Mathlib v4.34: base-ring part split off
  intro n
  rw [show AddMonoidAlgebra.single n (1 : ℚ) = LaurentPolynomial.T n by rfl]
  rw [AlgHom.comp_apply, determinantAlgHom_T]
  have hunit : Units.map
      (Bialgebra.counitAlgHom ℚ C).toMonoidHom determinantUnit = 1 := by
    apply Units.ext
    change (Bialgebra.counitAlgHom ℚ C) (determinantUnit : C) = (1 : ℚ)
    rw [determinantUnit_val]
    exact counit_determinantElement
  have hleft : (Bialgebra.counitAlgHom ℚ C)
      ((determinantUnit ^ n : Cˣ) : C) = 1 := by
    calc
      (Bialgebra.counitAlgHom ℚ C) ((determinantUnit ^ n : Cˣ) : C) =
          ((Units.map (Bialgebra.counitAlgHom ℚ C).toMonoidHom
            (determinantUnit ^ n) : ℚˣ) : ℚ) := rfl
      _ = ((Units.map (Bialgebra.counitAlgHom ℚ C).toMonoidHom
            determinantUnit) ^ n : ℚˣ) := by rw [map_zpow]
      _ = 1 := by rw [hunit, one_zpow]; rfl
  rw [hleft]
  symm
  change Coalgebra.counit (R := ℚ)
      (AddMonoidAlgebra.single n (1 : ℚ)) = 1
  rw [AddMonoidAlgebra.counit_single (R := ℚ) (A := ℚ)]
  simp

@[simp] theorem laurent_comul_T (n : ℤ) :
    Bialgebra.comulAlgHom ℚ (LaurentPolynomial ℚ) (LaurentPolynomial.T n) =
      LaurentPolynomial.T n ⊗ₜ[ℚ] LaurentPolynomial.T n := by
  change Coalgebra.comul (R := ℚ) (AddMonoidAlgebra.single n (1 : ℚ)) = _
  rw [AddMonoidAlgebra.comul_single]
  rw [show Coalgebra.comul (R := ℚ) (1 : ℚ) =
      ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) by
    exact (map_one (Bialgebra.comulAlgHom ℚ ℚ))]
  rw [TensorProduct.map_tmul]
  rfl

theorem comul_determinantUnit_zpow (n : ℤ) :
    (Bialgebra.comulAlgHom ℚ C) ((determinantUnit ^ n : Cˣ) : C) =
      ((determinantUnit ^ n : Cˣ) : C) ⊗ₜ[ℚ]
        ((determinantUnit ^ n : Cˣ) : C) := by
  let Δ := Bialgebra.comulAlgHom ℚ C
  let ιl : C →ₐ[ℚ] C ⊗[ℚ] C := Algebra.TensorProduct.includeLeft
  let ιr : C →ₐ[ℚ] C ⊗[ℚ] C := Algebra.TensorProduct.includeRight
  have hunit : Units.map Δ.toMonoidHom determinantUnit =
      Units.map ιl.toMonoidHom determinantUnit *
        Units.map ιr.toMonoidHom determinantUnit := by
    apply Units.ext
    change Δ (determinantUnit : C) =
      ιl (determinantUnit : C) * ιr (determinantUnit : C)
    rw [determinantUnit_val]
    change GeneralLinearCoordinate.comulAlgHom (Fin 2) ℚ determinantElement = _
    rw [comul_determinantElement]
    change determinantElement ⊗ₜ[ℚ] determinantElement =
      (determinantElement ⊗ₜ[ℚ] (1 : C)) *
        ((1 : C) ⊗ₜ[ℚ] determinantElement)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  calc
    Δ ((determinantUnit ^ n : Cˣ) : C) =
        ((Units.map Δ.toMonoidHom (determinantUnit ^ n) :
          (C ⊗[ℚ] C)ˣ) : C ⊗[ℚ] C) := rfl
    _ = ((Units.map Δ.toMonoidHom determinantUnit) ^ n :
          (C ⊗[ℚ] C)ˣ) := by rw [map_zpow]
    _ = ((Units.map ιl.toMonoidHom determinantUnit *
          Units.map ιr.toMonoidHom determinantUnit) ^ n :
          (C ⊗[ℚ] C)ˣ) := by rw [hunit]
    _ = ((Units.map ιl.toMonoidHom (determinantUnit ^ n) *
          Units.map ιr.toMonoidHom (determinantUnit ^ n) :
          (C ⊗[ℚ] C)ˣ) : C ⊗[ℚ] C) := by
      apply congrArg Units.val
      calc
        (Units.map ιl.toMonoidHom determinantUnit *
            Units.map ιr.toMonoidHom determinantUnit) ^ n =
            (Units.map ιl.toMonoidHom determinantUnit) ^ n *
              (Units.map ιr.toMonoidHom determinantUnit) ^ n :=
          by
            have hcomm : Commute
                (Units.map ιl.toMonoidHom determinantUnit)
                (Units.map ιr.toMonoidHom determinantUnit) := by
              apply Units.ext
              change ιl (determinantUnit : C) *
                  ιr (determinantUnit : C) =
                ιr (determinantUnit : C) * ιl (determinantUnit : C)
              exact mul_comm _ _
            exact hcomm.mul_zpow n
        _ = Units.map ιl.toMonoidHom (determinantUnit ^ n) *
              Units.map ιr.toMonoidHom (determinantUnit ^ n) := by
          rw [map_zpow, map_zpow]
    _ = ((determinantUnit ^ n : Cˣ) : C) ⊗ₜ[ℚ]
          ((determinantUnit ^ n : Cˣ) : C) := by
      change (((determinantUnit ^ n : Cˣ) : C) ⊗ₜ[ℚ] (1 : C)) *
          ((1 : C) ⊗ₜ[ℚ] ((determinantUnit ^ n : Cˣ) : C)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem determinantAlgHom_comul :
    (Algebra.TensorProduct.map determinantAlgHom determinantAlgHom).comp
        (Bialgebra.comulAlgHom ℚ (LaurentPolynomial ℚ)) =
      (Bialgebra.comulAlgHom ℚ C).comp determinantAlgHom := by
  refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _) -- Mathlib v4.34: base-ring part split off
  intro n
  rw [show AddMonoidAlgebra.single n (1 : ℚ) = LaurentPolynomial.T n by rfl]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, laurent_comul_T,
    Algebra.TensorProduct.map_tmul, determinantAlgHom_T,
    comul_determinantUnit_zpow]

/-- The determinant morphism of the represented modular `GL₂`. -/
noncomputable def determinant :
    AffineGroupHopf.Hom ModularCurveShimura.rationalGroup
      (AffineGroupHopf.multiplicativeGroup ℚ) :=
  BialgHom.ofAlgHom determinantAlgHom determinantAlgHom_counit
    determinantAlgHom_comul

@[simp] theorem determinant_T (n : ℤ) :
    determinant (LaurentPolynomial.T n) =
      ((determinantUnit ^ n : Cˣ) : C) :=
  determinantAlgHom_T n

/-- The represented `SL₂` subgroup of the modular `GL₂`, constructed as the
scheme-theoretic kernel of the actual determinant character. -/
noncomputable def specialLinear :
    ModularCurveShimura.rationalGroup.ClosedSubgroup :=
  AffineGroupHopf.Hom.kernel determinant

theorem mem_specialLinear_points_iff {A : Type} [CommRing A] [Algebra ℚ A]
    (g : ModularCurveShimura.rationalGroup.Points A) :
    g ∈ specialLinear.points A ↔
      AffineGroupHopf.Hom.pointsMap (A := A) determinant g = 1 :=
  AffineGroupHopf.Hom.mem_kernel_points_iff determinant g

end ModularCurveDerived
end VasiuICM
