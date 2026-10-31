import RequestProject.Vasiu.PositiveDiagonalNativePeriodMorphism
import RequestProject.Vasiu.AwayOriginalRepresentedPositiveDegreeReadback
import RequestProject.Vasiu.StandardModularAdelicPeriodComparison

/-! Exact non-involutive diagonal convention. Native contravariant parameter
is D_d⁻¹, while normalized RIGHT translation uses D_d. At the original
identity-adelic representative its rational normalization is J↦dτ. This does
NOT assert comparison with the independently constructed canonical cyclic
scheme quotient; that geometric quotient comparison remains separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodCoordinate StandardModularFullLevelReduction
open StandardModularPeriodWeierstrass WeierstrassCubic
local instance positiveDiagonalConventionElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 def positiveDiagonalRationalPoint (d : ℕ) (hd : 0 < d) : RationalGL2 :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
    (positiveRationalDiagonalUnit d hd)

 theorem positiveDiagonalRationalPoint_inverse_real_matrix (d : ℕ) (hd : 0 < d) :
    (rationalToRealGL2 ((positiveDiagonalRationalPoint d hd)⁻¹) : StandardModularHodgePeriod.HodgeMatrix) =
      Matrix.diagonal ![1,(d:ℝ)⁻¹] := by
  rw [rationalToRealGL2_eq_map]
  simp only [positiveDiagonalRationalPoint,map_inv,MulEquiv.apply_symm_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [positiveRationalDiagonalUnit,weightedDiagonalTwo,Matrix.GeneralLinearGroup.map]

 theorem positiveDiagonalRationalPoint_inverse_period (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :
    period (rationalConjugateHodgePoint ((positiveDiagonalRationalPoint d hd)⁻¹) J) =
      (d:ℂ)*period J := by
  rw [period_rational_conjugation,positiveDiagonalRationalPoint_inverse_real_matrix]
  simp [div_inv_eq_mul,mul_comm]

 theorem positiveDiagonalRationalPoint_inverse_hodge (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :
    rationalConjugateHodgePoint ((positiveDiagonalRationalPoint d hd)⁻¹) J =
      positiveDiagonalPeriodHodge J d hd := by
  apply Subtype.ext
  apply Units.ext
  change (_ : StandardModularHodgePeriod.HodgeMatrix) = _
  rw [← coordinateMatrix_period,← coordinateMatrix_period,
    positiveDiagonalRationalPoint_inverse_period,positiveDiagonalPeriodHodge_period]

/-- Actual FULL tower class, before imposing any finite right level. -/
 def positiveDiagonalNormalizedTowerPoint (J : HodgeDomain) : ComplexShimuraTowerPoints :=
  Quotient.mk fullComplexUniformizationSetoid (J,1)

 theorem positiveDiagonal_towerRightTranslate (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :
    towerRightTranslate (rationalToFiniteAdeles (positiveDiagonalRationalPoint d hd))
      (positiveDiagonalNormalizedTowerPoint J) =
    positiveDiagonalNormalizedTowerPoint (positiveDiagonalPeriodHodge J d hd) := by
  change Quotient.mk fullComplexUniformizationSetoid
    (J,1*rationalToFiniteAdeles (positiveDiagonalRationalPoint d hd)) =
      Quotient.mk fullComplexUniformizationSetoid (positiveDiagonalPeriodHodge J d hd,1)
  apply Quotient.sound
  refine ⟨(positiveDiagonalRationalPoint d hd)⁻¹,?_,?_⟩
  · exact congrArg Subtype.val (positiveDiagonalRationalPoint_inverse_hodge J d hd).symm
  · simp only [map_inv,one_mul,inv_mul_cancel]

/-- The native represented parameter is the INVERSE rational diagonal. -/
 theorem positiveDiagonal_native_parameter_matrix
    (p : ℕ) (hp : p.Prime) (d : ℕ) (hd : 0 < d) :
    awayOriginalPositiveDegreeMatrix p hp d hd =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
        ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ)
          ((positiveDiagonalRationalPoint d hd)⁻¹)) := by
  simp only [awayOriginalPositiveDegreeMatrix,positiveDiagonalRationalPoint,
    map_inv,MulEquiv.apply_symm_apply]

/-! The actual native morphism package proves the ordered first label and
[d]-second label for this SAME dτ target. Thus the convention is tested on a
non-self-inverse positive diagonal, not merely on the marked swap. -/
 theorem positiveDiagonal_right_normalization_and_marked_labels
    (J : HodgeDomain) (d : ℕ) (hd : 0 < d) (n : ℕ) (hn : 0 < n) :
    towerRightTranslate (rationalToFiniteAdeles (positiveDiagonalRationalPoint d hd))
      (positiveDiagonalNormalizedTowerPoint J) =
      positiveDiagonalNormalizedTowerPoint (positiveDiagonalPeriodHodge J d hd) ∧
    (affinePointToSection (model J) (uniformizationAddHom J (1/((d:ℂ)*(n:ℂ))))).val ≫
        (positiveDiagonalNativePeriodMorphism J d hd).hom =
      (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
        (uniformizationAddHom (positiveDiagonalPeriodHodge J d hd) (1/(n:ℂ)))).val ∧
    ((affinePointToSection (model J) (uniformizationAddHom J (period J/((d:ℂ)*(n:ℂ))))).val ≫
        (positiveDiagonalNativePeriodMorphism J d hd).hom) ≫
      (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).mulByN d =
      (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
        (uniformizationAddHom (positiveDiagonalPeriodHodge J d hd)
          (period (positiveDiagonalPeriodHodge J d hd)/(n:ℂ)))).val :=
  ⟨positiveDiagonal_towerRightTranslate J d hd,
    (positiveDiagonalNativePeriodMorphism J d hd).ordered_first n hn,
    (positiveDiagonalNativePeriodMorphism J d hd).ordered_second n hn⟩

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonal_towerRightTranslate
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonal_native_parameter_matrix
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonal_right_normalization_and_marked_labels
