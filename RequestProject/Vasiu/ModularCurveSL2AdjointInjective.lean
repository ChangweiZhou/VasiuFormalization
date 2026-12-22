import RequestProject.Vasiu.ModularCurveSL2SignInvolution

/-!
# `SL₂ → PGL₂` is schematically dominant

Informal source references.

* `Vasiu_integral_models_streamlined.tex`,
  `\begin{theorem}[Vasiu's abelian type]` (`thm:abelian-main`, §1.2) and
  `\begin{proposition}[Good Hodge cover]` (`prop:good-cover`, §6.3): the central
  isogeny `G₁^der → G^der`, realized on the modular (type `A₁`) path by
  `VasiuICM.ModularCurveToricTarget.standardCoverDerivedToAdjoint : SL₂ → PGL₂`.
  An isogeny is in particular faithfully flat, hence schematically dominant;
  this module proves the dominance half for the actual constructed morphism.

## What is proved here

`coordRingHom_injective`: the coordinate map `O(PGL₂) → O(SL₂)` of the
constructed morphism is **injective**.

The proof is the classical square-root trick.  Over the rank-two free extension
`O(GL₂)[s]/(s² − det⁻¹)` the scaled matrix `s·g` has determinant one, so it
defines a `GL₂`-point which factors through `O(SL₂)`; the adjoint
representation does not see the scalar `s`
(`ModularCurveToricTarget.representation_scalar_eq_one`), so on the adjoint
image this point is the identity.  An element of `O(PGL₂)` dying in `O(SL₂)`
therefore dies in the free extension, hence is zero.

No proof holes or new axioms.
-/

noncomputable section

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
namespace ModularCurveSL2AdjointInjective

open Polynomial
open GeneralLinearCoordinate
open ModularCurveSL2FiniteOverAdjoint
open ModularCurveSL2SignInvolution

local notation "C2" => GeneralLinearCoordinate.Coordinate (Fin 2) ℚ
local notation "C3" => GeneralLinearCoordinate.Coordinate (Fin 3) ℚ

noncomputable local instance instHopfC2 : HopfAlgebra ℚ C2 :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

noncomputable local instance instHopfC3 : HopfAlgebra ℚ C3 :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) ℚ

/-! ### A rank-two extension of `O(GL₂)` carrying a square root of `det⁻¹` -/

/-- The inverse of the universal determinant in `O(GL₂)`. -/
def detInv : C2 := ((ModularCurveDerived.determinantUnit⁻¹ : C2ˣ) : C2)

theorem det_mul_detInv :
    ModularCurveDerived.determinantElement * detInv = 1 := by
  rw [detInv, ← ModularCurveDerived.determinantUnit_val]
  exact_mod_cast ModularCurveDerived.determinantUnit.mul_inv

theorem detInv_isUnit : IsUnit detInv :=
  (ModularCurveDerived.determinantUnit⁻¹).isUnit

instance : Nontrivial C2 := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have := congrArg (GeneralLinearCoordinate.counitAlgHom (Fin 2) ℚ) h
  simp at this

/-- The rank-two free extension `O(GL₂)[s]/(s² − det⁻¹)` of `O(GL₂)`. -/
abbrev SqrtRing : Type := AdjoinRoot (X ^ 2 - C detInv)

/-- **`O(GL₂)` embeds into its square-root extension**: the defining polynomial
is monic of degree two, so the extension is free of rank two. -/
theorem algebraMap_sqrtRing_injective :
    Function.Injective (algebraMap C2 SqrtRing) := by
  have hm : (X ^ 2 - C detInv : C2[X]).Monic := monic_X_pow_sub_C detInv (by norm_num)
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h : (X ^ 2 - C detInv : C2[X]) ∣ C x := by
    rw [← AdjoinRoot.mk_eq_zero]
    simpa [AdjoinRoot.algebraMap_eq] using! hx
  have hdeg : (C x : C2[X]).degree < (X ^ 2 - C detInv : C2[X]).degree := by
    have h2 : (X ^ 2 - C detInv : C2[X]).degree = 2 := by compute_degree!
    rw [h2]
    exact lt_of_le_of_lt degree_C_le (by norm_num)
  have h1 : (C x : C2[X]) %ₘ (X ^ 2 - C detInv : C2[X]) = 0 :=
    (modByMonic_eq_zero_iff_dvd hm).mpr h
  have h2 : (C x : C2[X]) %ₘ (X ^ 2 - C detInv : C2[X]) = C x :=
    (modByMonic_eq_self_iff hm).mpr hdeg
  have h3 : (C x : C2[X]) = 0 := by rw [← h2, h1]
  simpa using! congrArg (fun p : C2[X] => p.coeff 0) h3

/-- The adjoined square root of `det⁻¹`. -/
def sqrtElt : SqrtRing := AdjoinRoot.root (X ^ 2 - C detInv)

theorem sqrtElt_sq : sqrtElt ^ 2 = algebraMap C2 SqrtRing detInv := by
  have h := AdjoinRoot.isRoot_root (X ^ 2 - C detInv)
  have h' : sqrtElt ^ 2 - algebraMap C2 SqrtRing detInv = 0 := by
    simpa [sqrtElt, AdjoinRoot.algebraMap_eq] using! h
  linear_combination h'

/-! ### The scaled tautological point -/

/-- The scalar matrix `s·1` over the square-root extension. -/
def sqrtScalarUnit : Matrix.GeneralLinearGroup (Fin 2) SqrtRing :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.scalar (Fin 2) sqrtElt) <| by
    have hdet : Matrix.det (Matrix.scalar (Fin 2) sqrtElt) = sqrtElt ^ 2 := by
      simp [Matrix.scalar_apply, pow_two]
    rw [hdet, sqrtElt_sq]
    exact detInv_isUnit.map (algebraMap C2 SqrtRing)

/-- The structural `ℚ`-algebra map `O(GL₂) → O(GL₂)[s]/(s² − det⁻¹)`. -/
def toSqrtRing : C2 →ₐ[ℚ] SqrtRing := IsScalarTower.toAlgHom ℚ C2 SqrtRing

/-- The image of the universal matrix in the square-root extension. -/
def baseUnit : Matrix.GeneralLinearGroup (Fin 2) SqrtRing :=
  matrixUnitOfPoint (Fin 2) ℚ toSqrtRing

/-- The scaled universal matrix `s·g`, which has determinant one. -/
def scaledUnit : Matrix.GeneralLinearGroup (Fin 2) SqrtRing :=
  sqrtScalarUnit * baseUnit

/-- The scaled tautological `GL₂`-point over the square-root extension. -/
def scalePoint : C2 →ₐ[ℚ] SqrtRing := pointOfMatrix (Fin 2) ℚ scaledUnit

theorem baseUnit_det :
    Matrix.det (baseUnit : Matrix (Fin 2) (Fin 2) SqrtRing) =
      algebraMap C2 SqrtRing ModularCurveDerived.determinantElement := by
  have h := det_matrixOfPoint (Fin 2) ℚ toSqrtRing
  have hmat : (baseUnit : Matrix (Fin 2) (Fin 2) SqrtRing) =
      matrixOfPoint (Fin 2) ℚ toSqrtRing := rfl
  rw [hmat, h]
  rfl

/-- **The scaled point has determinant one.** -/
theorem scalePoint_determinantElement :
    scalePoint ModularCurveDerived.determinantElement = 1 := by
  have hdet := det_matrixOfPoint (Fin 2) ℚ scalePoint
  have hmat : matrixOfPoint (Fin 2) ℚ scalePoint =
      (scaledUnit : Matrix (Fin 2) (Fin 2) SqrtRing) := by
    ext i j
    show scalePoint (entry (Fin 2) ℚ i j) = _
    rw [scalePoint, pointOfMatrix_entry]
  have hval : ModularCurveDerived.determinantElement =
      algebraMap (MatrixPolynomial (Fin 2) ℚ) C2 (universalDeterminant (Fin 2) ℚ) := rfl
  rw [hval, ← hdet, hmat]
  show Matrix.det ((sqrtScalarUnit * baseUnit : Matrix.GeneralLinearGroup (Fin 2) SqrtRing) :
      Matrix (Fin 2) (Fin 2) SqrtRing) = 1
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul]
  have h1 : Matrix.det (sqrtScalarUnit : Matrix (Fin 2) (Fin 2) SqrtRing) =
      algebraMap C2 SqrtRing detInv := by
    show Matrix.det (Matrix.scalar (Fin 2) sqrtElt) = _
    rw [show Matrix.det (Matrix.scalar (Fin 2) sqrtElt) = sqrtElt ^ 2 by
      simp [Matrix.scalar_apply, pow_two], sqrtElt_sq]
  rw [h1, baseUnit_det, ← map_mul]
  rw [mul_comm detInv, det_mul_detInv, map_one]

/-- **The scaled point agrees with the structural embedding on the adjoint
image.**  This is `Ad(s·g) = Ad(g)`: the adjoint representation kills scalars. -/
theorem scalePoint_comp_coordinatePullback :
    scalePoint.comp GL2Adjoint.coordinatePullback =
      toSqrtRing.comp GL2Adjoint.coordinatePullback := by
  have hscalar : GL2Adjoint.representation SqrtRing sqrtScalarUnit = 1 :=
    ModularCurveToricTarget.representation_scalar_eq_one sqrtScalarUnit sqrtElt rfl
  have h1 := matrixUnit_comp_coordinatePullback scalePoint
  have h2 := matrixUnit_comp_coordinatePullback toSqrtRing
  have hmatscale : matrixUnitOfPoint (Fin 2) ℚ scalePoint = scaledUnit := by
    rw [scalePoint, matrixUnitOfPoint_pointOfMatrix]
  have hmat : matrixUnitOfPoint (Fin 3) ℚ (scalePoint.comp GL2Adjoint.coordinatePullback) =
      matrixUnitOfPoint (Fin 3) ℚ (toSqrtRing.comp GL2Adjoint.coordinatePullback) := by
    rw [h1, h2, hmatscale, scaledUnit, map_mul, hscalar, one_mul]
    rfl
  have := congrArg (pointOfMatrix (Fin 3) ℚ) hmat
  rwa [pointOfMatrix_matrixUnitOfPoint, pointOfMatrix_matrixUnitOfPoint] at this

/-! ### Injectivity -/

/-- **An adjoint coordinate function dying in `O(SL₂)` is zero already in
`O(GL₂)`.** -/
theorem coordinatePullback_eq_zero_of_adjointToSL_eq_zero {z : C3}
    (h : adjointToSL z = 0) : GL2Adjoint.coordinatePullback z = 0 := by
  obtain ⟨g, hg⟩ := exists_factor_of_det_eq_one scalePoint scalePoint_determinantElement
  have hz : toSqrtRing (GL2Adjoint.coordinatePullback z) =
      scalePoint (GL2Adjoint.coordinatePullback z) :=
    (congrArg (fun f : C3 →ₐ[ℚ] SqrtRing => f z) scalePoint_comp_coordinatePullback).symm
  have hz2 : scalePoint (GL2Adjoint.coordinatePullback z) = 0 := by
    rw [← hg (GL2Adjoint.coordinatePullback z)]
    show g (adjointToSL z) = 0
    rw [h, map_zero]
  have : algebraMap C2 SqrtRing (GL2Adjoint.coordinatePullback z) = 0 := by
    rw [show algebraMap C2 SqrtRing (GL2Adjoint.coordinatePullback z) =
      toSqrtRing (GL2Adjoint.coordinatePullback z) from rfl, hz, hz2]
  exact algebraMap_sqrtRing_injective (by simpa using! this)

/-- **The constructed `SL₂ → PGL₂` is schematically dominant**: its coordinate
map `O(PGL₂) → O(SL₂)` is injective.

Informal source: the central isogeny `G₁^der → G^der` of `prop:good-cover` and
`thm:abelian-main` in `Vasiu_integral_models_streamlined.tex`. -/
theorem coordRingHom_injective :
    Function.Injective
      (ModularCurveToricTarget.standardCoverDerivedToAdjoint.coordRingHom) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨y', rfl⟩ := (AffineGroupHopf.ClosedSubgroup.whole
    ModularCurveShimura.adjointGroup).ideal.mkAlgHom_surjective y
  obtain ⟨z, rfl⟩ := GL2Adjoint.adjointKernel.mkAlgHom_surjective y'
  rw [coordRingHom_mk_mk] at hy
  have hz : GL2Adjoint.coordinatePullback z = 0 :=
    coordinatePullback_eq_zero_of_adjointToSL_eq_zero hy
  have hker : z ∈ GL2Adjoint.adjointKernel := hz
  rw [GL2Adjoint.adjointKernel.mkAlgHom_eq_zero hker, map_zero]

end ModularCurveSL2AdjointInjective
end VasiuICM

#print axioms VasiuICM.ModularCurveSL2AdjointInjective.algebraMap_sqrtRing_injective

#print axioms VasiuICM.ModularCurveSL2AdjointInjective.scalePoint_comp_coordinatePullback

#print axioms VasiuICM.ModularCurveSL2AdjointInjective.coordinatePullback_eq_zero_of_adjointToSL_eq_zero

#print axioms VasiuICM.ModularCurveSL2AdjointInjective.coordRingHom_injective
