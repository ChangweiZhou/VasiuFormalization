import Mathlib.LinearAlgebra.Complex.Module
import RequestProject.Vasiu.ModularCurveCocharacter
import RequestProject.Vasiu.ModularCurveHodgeMorphism
import RequestProject.Concrete.SplitTorusBaseChange

namespace VasiuICM

open scoped TensorProduct

namespace DeligneComplexSplitting

abbrev L := LaurentPolynomial ℂ

noncomputable local instance : HopfAlgebra ℝ DeligneTorus.A :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℝ

noncomputable def splitX : L :=
  LaurentPolynomial.C (1 / 2 : ℂ) * (LaurentPolynomial.T 1 + 1)

noncomputable def splitY : L :=
  LaurentPolynomial.C (-Complex.I / 2) * (LaurentPolynomial.T 1 - 1)

noncomputable def splitMatrix : Matrix (Fin 2) (Fin 2) L :=
  !![splitX, -splitY; splitY, splitX]

theorem splitMatrix_det : splitMatrix.det = LaurentPolynomial.T 1 := by
  rw [Matrix.det_fin_two]
  change splitX * splitX - (-splitY) * splitY = LaurentPolynomial.T 1
  rw [show -splitY * splitY = -(splitY * splitY) by ring]
  simp only [splitX, splitY]
  calc
    _ = (LaurentPolynomial.C (1 / 2 : ℂ) * LaurentPolynomial.C (1 / 2 : ℂ)) *
          (LaurentPolynomial.T 1 + 1) ^ 2 +
        (LaurentPolynomial.C (-Complex.I / 2) * LaurentPolynomial.C (-Complex.I / 2)) *
          (LaurentPolynomial.T 1 - 1) ^ 2 := by ring
    _ = LaurentPolynomial.C (1 / 4 : ℂ) * (LaurentPolynomial.T 1 + 1) ^ 2 +
        LaurentPolynomial.C (-1 / 4 : ℂ) * (LaurentPolynomial.T 1 - 1) ^ 2 := by
      rw [show LaurentPolynomial.C (1 / 2 : ℂ) * LaurentPolynomial.C (1 / 2 : ℂ) =
      LaurentPolynomial.C (1 / 4 : ℂ) by
        rw [← map_mul]
        congr 1
        ring,
        show LaurentPolynomial.C (-Complex.I / 2) * LaurentPolynomial.C (-Complex.I / 2) =
          LaurentPolynomial.C (-1 / 4 : ℂ) by
            rw [← map_mul]
            congr 1
            rw [neg_div, neg_mul_neg]
            calc
              Complex.I / 2 * (Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
              _ = -1 / 4 := by rw [Complex.I_mul_I]]
    _ = LaurentPolynomial.T 1 := by
      rw [show (-1 / 4 : ℂ) = -(1 / 4) by ring, map_neg]
      have hquarter : LaurentPolynomial.C (1 / 4 : ℂ) * (4 : L) = 1 := by
        rw [show (4 : L) = LaurentPolynomial.C (4 : ℂ) by rfl, ← map_mul]
        norm_num
      calc
        _ = (LaurentPolynomial.C (1 / 4 : ℂ) * 4) *
            LaurentPolynomial.T 1 := by ring
        _ = LaurentPolynomial.T 1 := by rw [hquarter, one_mul]

noncomputable def splitMatrixUnit : Matrix.GeneralLinearGroup (Fin 2) L :=
  Matrix.GeneralLinearGroup.mk'' splitMatrix (by
    rw [splitMatrix_det]
    exact ⟨LaurentPowerMap.tUnit ℂ, rfl⟩)

noncomputable def ambientPullback : DeligneTorus.A →ₐ[ℝ] L :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℝ splitMatrixUnit

@[simp]
theorem ambientPullback_entry (i j : Fin 2) :
    ambientPullback (DeligneTorus.x i j) = splitMatrix i j := by
  rw [ambientPullback, GeneralLinearCoordinate.pointOfMatrix_entry]
  rfl

theorem ambientPullback_shape {a : DeligneTorus.A}
    (ha : a ∈ DeligneTorus.shapeIdeal) : ambientPullback a = 0 := by
  have hle : DeligneTorus.shapeIdeal ≤
      RingHom.ker ambientPullback.toRingHom := by
    rw [DeligneTorus.shapeIdeal, Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simp [DeligneTorus.diagonalRelation, splitMatrix]
    · simp [DeligneTorus.offDiagonalRelation, splitMatrix, splitX, splitY]
  exact hle ha

noncomputable def quotientPullback :
    DeligneTorus.affineGroup.Coord →ₐ[ℝ] L :=
  Ideal.Quotient.liftₐ DeligneTorus.shapeIdeal ambientPullback
    (fun _ ha ↦ ambientPullback_shape ha)

noncomputable def baseChangePullback :
    (DeligneTorus.affineGroup.baseChange ℂ).Coord →ₐ[ℂ] L :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ L) quotientPullback
    (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem baseChangePullback_tmul_mk (z : ℂ) (a : DeligneTorus.A) :
    baseChangePullback (z ⊗ₜ[ℝ] Ideal.Quotient.mk DeligneTorus.shapeIdeal a) =
      LaurentPolynomial.C z * ambientPullback a := by
  rfl

@[simp]
theorem baseChangePullback_one_tmul_entry (i j : Fin 2) :
    baseChangePullback
        ((1 : ℂ) ⊗ₜ[ℝ] DeligneTorus.inclusion
          (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) =
      splitMatrix i j := by
  change baseChangePullback
      ((1 : ℂ) ⊗ₜ[ℝ] Ideal.Quotient.mk DeligneTorus.shapeIdeal
        (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) = _
  rw [baseChangePullback_tmul_mk, ambientPullback_entry]
  simp

theorem baseChangeQuotient_algHom_ext {B : Type*} [CommRing B] [Algebra ℂ B]
    {f g : (DeligneTorus.affineGroup.baseChange ℂ).Coord →ₐ[ℂ] B}
    (h : ∀ i j, f ((1 : ℂ) ⊗ₜ[ℝ] DeligneTorus.inclusion
        (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) =
      g ((1 : ℂ) ⊗ₜ[ℝ] DeligneTorus.inclusion
        (GeneralLinearCoordinate.entry (Fin 2) ℝ i j))) : f = g := by
  apply baseChange_algHom_ext
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  let f' : DeligneTorus.A →ₐ[ℝ] B :=
    (f.restrictScalars ℝ).comp
      ((Algebra.TensorProduct.includeRight :
        DeligneTorus.affineGroup.Coord →ₐ[ℝ]
          (DeligneTorus.affineGroup.baseChange ℂ).Coord).comp
        DeligneTorus.shapeHopfIdeal.mkAlgHom)
  let g' : DeligneTorus.A →ₐ[ℝ] B :=
    (g.restrictScalars ℝ).comp
      ((Algebra.TensorProduct.includeRight :
        DeligneTorus.affineGroup.Coord →ₐ[ℝ]
          (DeligneTorus.affineGroup.baseChange ℂ).Coord).comp
        DeligneTorus.shapeHopfIdeal.mkAlgHom)
  have hfg : f' = g' := by
    apply GeneralLinearCoordinate.algHom_ext_entry
    intro i j
    simpa [f', g'] using! h i j
  simpa [f', g'] using! AlgHom.congr_fun hfg a

theorem baseChangePullback_counit :
    (Bialgebra.counitAlgHom ℂ L).comp baseChangePullback =
      Bialgebra.counitAlgHom ℂ
        (DeligneTorus.affineGroup.baseChange ℂ).Coord := by
  apply baseChangeQuotient_algHom_ext
  intro i j
  simp only [AlgHom.comp_apply, baseChangePullback_one_tmul_entry]
  change Coalgebra.counit (R := ℂ) (splitMatrix i j) = _
  rw [show (Bialgebra.counitAlgHom ℂ
        (DeligneTorus.affineGroup.baseChange ℂ).Coord)
        ((1 : ℂ) ⊗ₜ[ℝ] DeligneTorus.inclusion
          (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) =
      algebraMap ℝ ℂ (Coalgebra.counit (R := ℝ)
        (DeligneTorus.inclusion
          (GeneralLinearCoordinate.entry (Fin 2) ℝ i j))) from
    AffineGroupHopf.counit_toBaseChange DeligneTorus.affineGroup ℂ
      (DeligneTorus.inclusion
        (GeneralLinearCoordinate.entry (Fin 2) ℝ i j))]
  change Coalgebra.counit (R := ℂ) (splitMatrix i j) =
    algebraMap ℝ ℂ
      (DeligneTorus.shapeHopfIdeal.counitQuot
        (DeligneTorus.shapeHopfIdeal.mkAlgHom
          (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)))
  rw [HopfIdeal.counitQuot_mk]
  rw [show Coalgebra.counit (R := ℝ)
      (GeneralLinearCoordinate.entry (Fin 2) ℝ i j) =
        if i = j then 1 else 0 from
    GeneralLinearCoordinate.counitAlgHom_entry (Fin 2) ℝ i j]
  fin_cases i <;> fin_cases j <;>
    simp [splitMatrix, splitX, splitY, LaurentPolynomial.counit_T] <;> norm_num

theorem inclusion_comul_entry (i j : Fin 2) :
    Coalgebra.comul (R := ℝ)
        (DeligneTorus.inclusion
          (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) =
      ∑ r, DeligneTorus.inclusion
          (GeneralLinearCoordinate.entry (Fin 2) ℝ i r) ⊗ₜ[ℝ]
        DeligneTorus.inclusion
          (GeneralLinearCoordinate.entry (Fin 2) ℝ r j) := by
  change DeligneTorus.shapeHopfIdeal.comulQuot
      (DeligneTorus.shapeHopfIdeal.mkAlgHom
        (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) = _
  rw [HopfIdeal.comulQuot_mk]
  change TensorProduct.map DeligneTorus.shapeHopfIdeal.mkLin
      DeligneTorus.shapeHopfIdeal.mkLin
      (GeneralLinearCoordinate.comulAlgHom (Fin 2) ℝ
        (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) = _
  rw [
    GeneralLinearCoordinate.comulAlgHom_entry]
  change (∑ r, DeligneTorus.shapeHopfIdeal.mkAlgHom
      (GeneralLinearCoordinate.entry (Fin 2) ℝ i r) ⊗ₜ[ℝ]
        DeligneTorus.shapeHopfIdeal.mkAlgHom
          (GeneralLinearCoordinate.entry (Fin 2) ℝ r j)) = _
  rfl

theorem baseChange_inclusion_comul_entry (i j : Fin 2) :
    Coalgebra.comul (R := ℂ)
        ((1 : ℂ) ⊗ₜ[ℝ] DeligneTorus.inclusion
          (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) =
      ∑ r, ((1 : ℂ) ⊗ₜ[ℝ] DeligneTorus.inclusion
          (GeneralLinearCoordinate.entry (Fin 2) ℝ i r)) ⊗ₜ[ℂ]
        ((1 : ℂ) ⊗ₜ[ℝ] DeligneTorus.inclusion
          (GeneralLinearCoordinate.entry (Fin 2) ℝ r j)) := by
  rw [TensorProduct.comul_tmul, inclusion_comul_entry]
  simp only [CommSemiring.comul_apply, Fin.sum_univ_two,
    TensorProduct.tmul_add]
  rw [LinearEquiv.map_add]
  rw [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]

theorem coeff_mul_tmul_coeff_mul (a b : ℂ) (x y : L) :
    (LaurentPolynomial.C a * x) ⊗ₜ[ℂ] (LaurentPolynomial.C b * y) =
      (a * b) • (x ⊗ₜ[ℂ] y) := by
  rw [show LaurentPolynomial.C a = algebraMap ℂ L a by rfl,
    show LaurentPolynomial.C b = algebraMap ℂ L b by rfl,
    ← Algebra.smul_def, ← Algebra.smul_def]
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]
  congr 1
  ring

theorem one_tmul_C_mul (a : ℂ) (z : L ⊗[ℂ] L) :
    ((1 : L) ⊗ₜ[ℂ] LaurentPolynomial.C a) * z = a • z := by
  have hC : LaurentPolynomial.C a = a • (1 : L) := by
    rw [Algebra.smul_def, mul_one]
    rfl
  rw [hC]
  rw [TensorProduct.tmul_smul]
  rw [smul_mul_assoc]
  rw [← Algebra.TensorProduct.one_def, one_mul]

theorem half_sq : (2⁻¹ : ℂ) * 2⁻¹ = 1 / 4 := by norm_num

theorem imaginary_half_sq :
    (-Complex.I / 2 : ℂ) * (-Complex.I / 2) = -1 / 4 := by
  rw [neg_div, neg_mul_neg]
  calc
    Complex.I / 2 * (Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
    _ = -1 / 4 := by rw [Complex.I_mul_I]

theorem half_mul_imaginary_half :
    (2⁻¹ : ℂ) * (-Complex.I / 2) = -Complex.I / 4 := by ring

theorem imaginary_half_mul_half :
    (-Complex.I / 2 : ℂ) * 2⁻¹ = -Complex.I / 4 := by ring

theorem baseChangePullback_comul :
    (Algebra.TensorProduct.map baseChangePullback baseChangePullback).comp
        (Bialgebra.comulAlgHom ℂ
          (DeligneTorus.affineGroup.baseChange ℂ).Coord) =
      (Bialgebra.comulAlgHom ℂ L).comp baseChangePullback := by
  apply baseChangeQuotient_algHom_ext
  intro i j
  simp only [AlgHom.comp_apply, baseChangePullback_one_tmul_entry,
    Bialgebra.comulAlgHom_apply]
  erw [show Coalgebra.comul (R := ℂ)
      ((1 : ℂ) ⊗ₜ[ℝ] DeligneTorus.inclusion
        (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) =
      ∑ r, ((1 : ℂ) ⊗ₜ[ℝ] DeligneTorus.inclusion
          (GeneralLinearCoordinate.entry (Fin 2) ℝ i r)) ⊗ₜ[ℂ]
        ((1 : ℂ) ⊗ₜ[ℝ] DeligneTorus.inclusion
          (GeneralLinearCoordinate.entry (Fin 2) ℝ r j)) from
    baseChange_inclusion_comul_entry i j]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two]
  all_goals
    rw [map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul,
      baseChangePullback_one_tmul_entry,
      baseChangePullback_one_tmul_entry,
      baseChangePullback_one_tmul_entry,
      baseChangePullback_one_tmul_entry]
  all_goals
    simp [splitMatrix, splitX, splitY, LaurentPolynomial.comul_T]
  all_goals
    simp only [coeff_mul_tmul_coeff_mul, TensorProduct.add_tmul,
      TensorProduct.sub_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_sub, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg]
  all_goals rw [one_tmul_C_mul]
  all_goals simp only [half_sq, imaginary_half_sq,
    half_mul_imaginary_half, imaginary_half_mul_half]
  all_goals module

/-- The first-factor cocharacter in the complex splitting of the Deligne
torus. -/
noncomputable def firstFactor :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup ℂ)
      (DeligneTorus.affineGroup.baseChange ℂ) :=
  BialgHom.ofAlgHom baseChangePullback baseChangePullback_counit
    baseChangePullback_comul

@[simp]
theorem firstFactor_one_tmul_entry (i j : Fin 2) :
    firstFactor
        ((1 : ℂ) ⊗ₜ[ℝ] DeligneTorus.inclusion
          (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) =
      splitMatrix i j :=
  baseChangePullback_one_tmul_entry i j

/-- The cocharacter obtained from the actual modular-curve Hodge morphism by
complex base change and restriction to the first Deligne-torus factor. -/
noncomputable def fromActualHodge :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup ℂ)
      (ModularCurveShimura.realBaseChange.baseChange ℂ) :=
  AffineGroupHopf.Hom.comp (ModularCurveShimura.h.baseChange ℂ) firstFactor

theorem fromActualHodge_entry (i j : Fin 2) :
    fromActualHodge
        ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ]
          GeneralLinearCoordinate.entry (Fin 2) ℚ i j)) =
      splitMatrix i j := by
  change firstFactor
      ((ModularCurveShimura.h.baseChange ℂ)
        ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ]
          GeneralLinearCoordinate.entry (Fin 2) ℚ i j))) = _
  rw [AffineGroupHopf.Hom.baseChange_tmul,
    ModularCurveShimura.h_tmul_entry,
    firstFactor_one_tmul_entry]

/-- Every specialization `T ↦ z` of the Laurent matrix extracted from the
actual Hodge morphism is the standard complexified Hodge matrix. -/
theorem splitMatrix_specializes_to_complexifiedHodgeMatrix
    (f : L →ₐ[ℂ] ℂ) (z : ℂ)
    (hz : f (LaurentPolynomial.T 1) = z) :
    splitMatrix.map f = ModularCurveCocharacter.complexifiedHodgeMatrix z := by
  have hC (a : ℂ) : f (LaurentPolynomial.C a) = a := by
    change f (algebraMap ℂ L a) = a
    exact f.commutes a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitMatrix, splitX, splitY,
      ModularCurveCocharacter.complexifiedHodgeMatrix, hz, hC] <;> ring

/-- The cocharacter extracted from the actual Hodge morphism is conjugate,
after every Laurent specialization, to the rational representative
`diag(z,1)` used in the reflex-field calculation. -/
theorem rationalMatrix_isConjugate_to_specializedActualHodge
    (f : L →ₐ[ℂ] ℂ) (z : ℂ)
    (hz : f (LaurentPolynomial.T 1) = z) :
    ModularCurveCocharacter.conjugator *
        ModularCurveCocharacter.rationalMatrix z *
        ModularCurveCocharacter.conjugatorInv =
      splitMatrix.map f := by
  rw [ModularCurveCocharacter.complexifiedHodgeMatrix_isConjugate,
    splitMatrix_specializes_to_complexifiedHodgeMatrix f z hz]

end DeligneComplexSplitting
end VasiuICM
