import RequestProject.Vasiu.ModularCurveCMSpecialReflexField
import RequestProject.Conditional.AE3QuotientBialgBaseChange

/-!
# Descent of the standard CM Hodge cocharacter to Q(i)

Va3 section 2.7 starts from the Hodge cocharacter over its special reflex
field. This module constructs that morphism over the embedded field already
computed in `ModularCurveCMSpecialReflexField`. It factors through the exact
scalar extension of the rational CM torus and proves equality, on the full
rational coordinate algebra, with the cocharacter extracted from the actual
Hodge morphism after extension to complex Laurent polynomials.

The represented reflex norm and the CM reciprocity law are subsequent results.
-/

namespace VasiuICM.CMCocharacterDescent
open scoped TensorProduct
/-- A named carrier for the actual embedded coefficient field. Keeping its
field instances explicit avoids repeated unfolding during tensor calculations. -/
def K : Type := DeligneComplexSplitting.specialCocharacterField
noncomputable instance : Field K :=
  inferInstanceAs (Field DeligneComplexSplitting.specialCocharacterField)
noncomputable instance : Algebra ℚ K :=
  inferInstanceAs (Algebra ℚ DeligneComplexSplitting.specialCocharacterField)
instance : CharZero K :=
  inferInstanceAs (CharZero DeligneComplexSplitting.specialCocharacterField)
instance : Coe K ℂ := ⟨Subtype.val⟩
abbrev L := LaurentPolynomial K
noncomputable local instance : Module K K := Semiring.toModule
noncomputable local instance : Module K L := Algebra.toModule
noncomputable local instance : Module K (L ⊗[K] L) := Algebra.toModule
noncomputable local instance : HopfAlgebra ℚ
    (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ
noncomputable local instance : HopfAlgebra K
    (GeneralLinearCoordinate.Coordinate (Fin 2) K) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) K
noncomputable def imaginary : K :=
  ⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
theorem imaginary_sq : imaginary * imaginary = -1 := by
  apply Subtype.ext
  exact Complex.I_mul_I

noncomputable def x : L := LaurentPolynomial.C (1 / 2 : K) *
  (LaurentPolynomial.T 1 + 1)
noncomputable def y : L := LaurentPolynomial.C (-imaginary / 2) *
  (LaurentPolynomial.T 1 - 1)
noncomputable def matrix : Matrix (Fin 2) (Fin 2) L := !![x, -y; y, x]

noncomputable def complexCoefficients : L →+* LaurentPolynomial ℂ :=
  AddMonoidAlgebra.mapRingHom (M := ℤ)
    DeligneComplexSplitting.specialCocharacterField.subtype

theorem complexCoefficients_injective : Function.Injective complexCoefficients := by
  intro f g h
  ext n
  apply Subtype.ext
  -- Mathlib v4.34: Laurent polynomials are a structure; read coefficients through `.coeff`.
  exact congrArg (fun p : LaurentPolynomial ℂ => p.coeff n) h

@[simp] theorem complexCoefficients_C (a : K) :
    complexCoefficients (LaurentPolynomial.C a) = LaurentPolynomial.C (a : ℂ) := by
  exact AddMonoidAlgebra.mapRingHom_single _ _ _
@[simp] theorem complexCoefficients_T (n : ℤ) :
    complexCoefficients (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  change complexCoefficients (AddMonoidAlgebra.single n 1) = _
  rw [complexCoefficients, AddMonoidAlgebra.mapRingHom_single]
  rfl

@[simp] theorem complexCoefficients_x :
    complexCoefficients x = DeligneComplexSplitting.splitX := by
  simp only [x, map_mul, map_add, map_one, complexCoefficients_C,
    complexCoefficients_T, DeligneComplexSplitting.splitX]
  rfl
@[simp] theorem complexCoefficients_y :
    complexCoefficients y = DeligneComplexSplitting.splitY := by
  simp only [y, map_mul, map_sub, map_one, complexCoefficients_C,
    complexCoefficients_T, DeligneComplexSplitting.splitY]
  rfl

theorem matrix_complex (i j : Fin 2) :
    complexCoefficients (matrix i j) = DeligneComplexSplitting.splitMatrix i j := by
  fin_cases i <;> fin_cases j <;> simp [matrix, DeligneComplexSplitting.splitMatrix]

theorem matrix_det : matrix.det = LaurentPolynomial.T 1 := by
  apply complexCoefficients_injective
  rw [RingHom.map_det, complexCoefficients_T]
  have hm : matrix.map complexCoefficients = DeligneComplexSplitting.splitMatrix := by
    apply Matrix.ext
    intro i j
    exact matrix_complex i j
  change (matrix.map complexCoefficients).det = LaurentPolynomial.T 1
  rw [hm, DeligneComplexSplitting.splitMatrix_det]

noncomputable def matrixUnit : Matrix.GeneralLinearGroup (Fin 2) L :=
  Matrix.GeneralLinearGroup.mk'' matrix (by
    rw [matrix_det]
    exact ⟨LaurentPowerMap.tUnit K, rfl⟩)

noncomputable def ambientPullback :
    GeneralLinearCoordinate.Coordinate (Fin 2) K →ₐ[K] L :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 2) K matrixUnit

@[simp] theorem ambientPullback_entry (i j : Fin 2) :
    ambientPullback (GeneralLinearCoordinate.entry (Fin 2) K i j) = matrix i j :=
  GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) K matrixUnit i j

theorem ambientPullback_counit :
    (Bialgebra.counitAlgHom K L).comp ambientPullback =
      GeneralLinearCoordinate.counitAlgHom (Fin 2) K := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  rw [AlgHom.comp_apply, ambientPullback_entry,
    GeneralLinearCoordinate.counitAlgHom_entry]
  fin_cases i <;> fin_cases j <;>
    simp [matrix, x, y, LaurentPolynomial.counit_T] <;> norm_num

theorem coeff_mul_tmul_coeff_mul (a b : K) (s t : L) :
    (LaurentPolynomial.C a * s) ⊗ₜ[K] (LaurentPolynomial.C b * t) =
      ((a * b) • (s ⊗ₜ[K] t) : L ⊗[K] L) := by
  rw [show LaurentPolynomial.C a = algebraMap K L a by rfl,
    show LaurentPolynomial.C b = algebraMap K L b by rfl,
    ← Algebra.smul_def, ← Algebra.smul_def]
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]
  congr 1
  ring

theorem one_tmul_C_mul (a : K) (z : L ⊗[K] L) :
    ((1 : L) ⊗ₜ[K] LaurentPolynomial.C a) * z = (a • z : L ⊗[K] L) := by
  have hC : LaurentPolynomial.C a = (a • (1 : L) : L) := by
    rw [Algebra.smul_def, mul_one]
    rfl
  rw [hC, TensorProduct.tmul_smul, smul_mul_assoc,
    ← Algebra.TensorProduct.one_def, one_mul]

theorem half_sq : (2⁻¹ : K) * 2⁻¹ = 1 / 4 := by norm_num
theorem imaginary_half_sq : (-imaginary / 2) * (-imaginary / 2) = -1 / 4 := by
  rw [neg_div, neg_mul_neg, div_mul_div_comm, imaginary_sq]
  norm_num
theorem half_mul_imaginary_half : (2⁻¹ : K) * (-imaginary / 2) = -imaginary / 4 := by ring
theorem imaginary_half_mul_half : (-imaginary / 2) * (2⁻¹ : K) = -imaginary / 4 := by ring

theorem ambientPullback_comul :
    (Algebra.TensorProduct.map ambientPullback ambientPullback).comp
        (GeneralLinearCoordinate.comulAlgHom (Fin 2) K) =
      (Bialgebra.comulAlgHom K L).comp ambientPullback := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [AlgHom.comp_apply,
      GeneralLinearCoordinate.comulAlgHom_entry, Fin.sum_univ_two,
      map_add, Algebra.TensorProduct.map_tmul, ambientPullback_entry,
      Bialgebra.comulAlgHom_apply]
  all_goals simp [matrix, x, y, LaurentPolynomial.comul_T]
  all_goals simp only [coeff_mul_tmul_coeff_mul, TensorProduct.add_tmul,
    TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  all_goals rw [one_tmul_C_mul]
  all_goals simp only [half_sq, imaginary_half_sq,
    half_mul_imaginary_half, imaginary_half_mul_half]
  all_goals module

noncomputable def ambientCocharacter :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup K)
      (GeneralLinearCoordinate.affineGroup (Fin 2) K) :=
  BialgHom.ofAlgHom ambientPullback ambientPullback_counit ambientPullback_comul

theorem ambientCocharacter_shape (a : GeneralLinearCoordinate.Coordinate (Fin 2) K)
    (ha : a ∈ ComplexMultiplicationTorus.shapeIdeal K) : ambientCocharacter a = 0 := by
  have hle : ComplexMultiplicationTorus.shapeIdeal K ≤
      RingHom.ker ambientPullback.toRingHom := by
    rw [ComplexMultiplicationTorus.shapeIdeal, Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simp [ComplexMultiplicationTorus.diagonalRelation, matrix]
    · simp [ComplexMultiplicationTorus.offDiagonalRelation, matrix]
  exact hle ha

noncomputable def cocharacter :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup K)
      (ComplexMultiplicationTorus.affineGroup K) :=
  (ComplexMultiplicationTorus.closedSubgroup K).factorMap
    ambientCocharacter ambientCocharacter_shape

theorem inclusion_comp_cocharacter :
    AffineGroupHopf.Hom.comp (ComplexMultiplicationTorus.inclusion K)
      cocharacter = ambientCocharacter :=
  (ComplexMultiplicationTorus.closedSubgroup K).inclusion_comp_factorMap
    ambientCocharacter ambientCocharacter_shape

theorem cocharacter_complex_entry (i j : Fin 2) :
    complexCoefficients (cocharacter (ComplexMultiplicationTorus.inclusion K
      (GeneralLinearCoordinate.entry (Fin 2) K i j))) =
      DeligneComplexSplitting.fromActualHodge
        ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ]
          GeneralLinearCoordinate.entry (Fin 2) ℚ i j)) := by
  change complexCoefficients (ambientPullback _) = _
  rw [ambientPullback_entry, matrix_complex,
    DeligneComplexSplitting.fromActualHodge_entry]
noncomputable def rationalAmbientCocharacter :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup K)
      (ModularCurveShimura.rationalGroup.baseChange K) :=
  BialgHom.comp ambientCocharacter
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ K).toBialgHom

@[simp] theorem rationalAmbientCocharacter_entry (i j : Fin 2) :
    rationalAmbientCocharacter ((1 : K) ⊗ₜ[ℚ]
      GeneralLinearCoordinate.entry (Fin 2) ℚ i j) = matrix i j := by
  change ambientCocharacter
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ K
      ((1 : K) ⊗ₜ[ℚ] GeneralLinearCoordinate.entry (Fin 2) ℚ i j)) = _
  rw [GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul,
    map_one, one_mul, GeneralLinearCoordinate.coordinateMap_entry]
  exact ambientPullback_entry i j

noncomputable abbrev rationalClosedSubgroup :=
  (ComplexMultiplicationTorus.closedSubgroup ℚ).baseChange K

theorem rationalAmbientCocharacter_shape
    (a : (ModularCurveShimura.rationalGroup.baseChange K).Coord)
    (ha : a ∈ rationalClosedSubgroup.ideal.toIdeal) :
    rationalAmbientCocharacter a = 0 := by
  have hle : rationalClosedSubgroup.ideal.toIdeal ≤
      RingHom.ker (AlgHomClass.toAlgHom rationalAmbientCocharacter).toRingHom := by
    rw [AffineGroupHopf.ClosedSubgroup.baseChange_ideal,
      HopfIdeal.baseChange_toIdeal, HopfIdeal.baseChangeIdeal, Ideal.map_le_iff_le_comap]
    change ComplexMultiplicationTorus.shapeIdeal ℚ ≤ _
    rw [ComplexMultiplicationTorus.shapeIdeal, Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · change rationalAmbientCocharacter
        ((1 : K) ⊗ₜ[ℚ] ComplexMultiplicationTorus.diagonalRelation ℚ) = 0
      rw [ComplexMultiplicationTorus.diagonalRelation,
        TensorProduct.tmul_sub, map_sub,
        rationalAmbientCocharacter_entry, rationalAmbientCocharacter_entry]
      simp [matrix]
    · change rationalAmbientCocharacter
        ((1 : K) ⊗ₜ[ℚ] ComplexMultiplicationTorus.offDiagonalRelation ℚ) = 0
      rw [ComplexMultiplicationTorus.offDiagonalRelation,
        TensorProduct.tmul_add, map_add,
        rationalAmbientCocharacter_entry, rationalAmbientCocharacter_entry]
      simp [matrix]
  exact hle ha

noncomputable def quotientCocharacter :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup K)
      rationalClosedSubgroup.toAffineGroup :=
  rationalClosedSubgroup.factorMap rationalAmbientCocharacter
    rationalAmbientCocharacter_shape

/-- The cocharacter on the exact scalar extension of the rational CM torus. -/
noncomputable def descendedCocharacter :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup K)
      (ModularCurveCMSpecialPair.rationalTorus.baseChange K) :=
  BialgHom.comp quotientCocharacter
    (AffineGroupHopf.ClosedSubgroup.baseChangeQuotBialgEquiv
      (ComplexMultiplicationTorus.closedSubgroup ℚ) K).toBialgHom

@[simp] theorem descendedCocharacter_entry (i j : Fin 2) :
    descendedCocharacter ((1 : K) ⊗ₜ[ℚ]
      (ComplexMultiplicationTorus.inclusion ℚ
        (GeneralLinearCoordinate.entry (Fin 2) ℚ i j))) = matrix i j := by
  change quotientCocharacter
    (AffineGroupHopf.ClosedSubgroup.baseChangeQuotForward
      (ComplexMultiplicationTorus.closedSubgroup ℚ) K
      ((1 : K) ⊗ₜ[ℚ] Ideal.Quotient.mk _
        (GeneralLinearCoordinate.entry (Fin 2) ℚ i j))) = _
  rw [AffineGroupHopf.ClosedSubgroup.baseChangeQuotForward_tmul]
  exact rationalAmbientCocharacter_entry i j

theorem descendedCocharacter_complex_entry (i j : Fin 2) :
    complexCoefficients (descendedCocharacter ((1 : K) ⊗ₜ[ℚ]
      (ComplexMultiplicationTorus.inclusion ℚ
        (GeneralLinearCoordinate.entry (Fin 2) ℚ i j)))) =
      DeligneComplexSplitting.fromActualHodge
        ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ]
          GeneralLinearCoordinate.entry (Fin 2) ℚ i j)) := by
  rw [descendedCocharacter_entry, matrix_complex,
    DeligneComplexSplitting.fromActualHodge_entry]

noncomputable def coefficientAlgHom : L →ₐ[ℚ] LaurentPolynomial ℂ :=
  AddMonoidAlgebra.mapAlgHom ℤ
    (show K →ₐ[ℚ] ℂ from DeligneComplexSplitting.specialCocharacterField.val)

noncomputable def descendedRationalPullback :
    ModularCurveShimura.rationalGroup.Coord →ₐ[ℚ] L :=
  ((show (ModularCurveCMSpecialPair.rationalTorus.baseChange K).Coord →ₐ[K] L
      from AlgHomClass.toAlgHom descendedCocharacter).restrictScalars ℚ).comp
    ((Algebra.TensorProduct.includeRight :
      ModularCurveCMSpecialPair.rationalTorus.Coord →ₐ[ℚ]
        (ModularCurveCMSpecialPair.rationalTorus.baseChange K).Coord).comp
      (AlgHomClass.toAlgHom (ComplexMultiplicationTorus.inclusion ℚ)))

noncomputable def actualRationalPullback :
    ModularCurveShimura.rationalGroup.Coord →ₐ[ℚ] LaurentPolynomial ℂ :=
  ((((show (ModularCurveShimura.realBaseChange.baseChange ℂ).Coord →ₐ[ℂ]
      LaurentPolynomial ℂ from AlgHomClass.toAlgHom
        DeligneComplexSplitting.fromActualHodge).restrictScalars ℝ).comp
          Algebra.TensorProduct.includeRight).restrictScalars ℚ).comp
    (ModularCurveShimura.rationalGroup.toBaseChange ℝ)

/-- Equality on the entire rational coordinate algebra, not only points or a
chosen specialization of the Laurent parameter. -/
theorem descendedCocharacter_complex :
    coefficientAlgHom.comp descendedRationalPullback = actualRationalPullback := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  exact descendedCocharacter_complex_entry i j

end VasiuICM.CMCocharacterDescent
