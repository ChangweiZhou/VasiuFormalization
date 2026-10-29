import RequestProject.Vasiu.ActualAdjointHomQuotientProjection

/-! Arithmetic complex uniformization of the corrected principal-three
adjoint candidate by the literal full adjoint Deligne-Hom quotient. Its carrier
is the existing cover scheme and the projection square is proved using the
actual adelic quotient bijection. No descent or reciprocity is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularLevelThreeGenericScheme
open GL2Adjoint ModularCurveShimura ModularCurveLiteralSemantics

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local notation "HC" => standardModularCoverPrimeToPFiniteAdelicLevel p hp
  (ModularPrincipalLevelIndex.three p hp hp5)
local notation "HA" => standardModularAdjointPrimeToPFiniteAdelicLevel p hp
  (ModularPrincipalLevelIndex.three p hp hp5)

/-- The forward map is exactly the previously proved actual projection. -/
def principalThreeCoverToAdjointQuotientEquiv :
    AdelicDoubleQuotient gl2 modularRationalHodgeDomain HC ≃
      AdelicDoubleQuotient pgl2 actualAdjointHomRationalHodgeDomain HA :=
  Equiv.ofBijective (actualCoverToAdjointHomQuotient p hp hp5)
    (actualCoverToAdjointHomQuotient_bijective p hp hp5)

/-- Actual arithmetic-point certificate with the original base point and
original cover scheme, justified at this exact adjoint domain and level. -/
def principalThreeAdjointAlgebraicUniformization
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing)) :
    AlgebraicComplexUniformization
      (AdelicDoubleQuotient pgl2 actualAdjointHomRationalHodgeDomain HA)
      (fixedGenericShimuraVariety p hp T) where
  basePoint := fixedGenericComplexBasePoint p hp
  equiv := (principalThreeCoverToAdjointQuotientEquiv p hp hp5).symm.trans
    (fixedGenericAdelicAlgebraicUniformization p hp hp5 T).equiv

/-- The actual cover projection intertwines the two produced comparisons. -/
theorem principalThreeAdjointAlgebraicUniformization_projection
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing))
    (q : AdelicDoubleQuotient gl2 modularRationalHodgeDomain HC) :
    (principalThreeAdjointAlgebraicUniformization p hp hp5 T).equiv
      (actualCoverToAdjointHomQuotient p hp hp5 q) =
      (fixedGenericAdelicAlgebraicUniformization p hp hp5 T).equiv q := by
  change (fixedGenericAdelicAlgebraicUniformization p hp hp5 T).equiv
    ((principalThreeCoverToAdjointQuotientEquiv p hp hp5).symm
      ((principalThreeCoverToAdjointQuotientEquiv p hp hp5) q)) = _
  rw [Equiv.symm_apply_apply]

/-- Exact scheme-point square for the literal identity cover-to-candidate map.
This identity map is validated by the preceding actual-domain projection law. -/
theorem principalThreeAdjointAlgebraicUniformization_projection_schemeMap
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing))
    (q : AdelicDoubleQuotient gl2 modularRationalHodgeDomain HC) :
    (principalThreeAdjointAlgebraicUniformization p hp hp5 T).equiv
      (actualCoverToAdjointHomQuotient p hp hp5 q) =
      GenericShimuraVariety.ComplexPointsOver.map
        (𝟙 (fixedGenericShimuraVariety p hp T).carrier) (Category.id_comp _)
        ((fixedGenericAdelicAlgebraicUniformization p hp hp5 T).equiv q) := by
  rw [principalThreeAdjointAlgebraicUniformization_projection]
  apply Subtype.ext
  exact (Category.comp_id _).symm

@[simp] theorem principalThreeAdjointAlgebraicUniformization_basePoint
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing)) :
    (principalThreeAdjointAlgebraicUniformization p hp hp5 T).basePoint =
      fixedGenericComplexBasePoint p hp := rfl

theorem principalThreeAdjointAlgebraicUniformization_projection_val
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing))
    (q : AdelicDoubleQuotient gl2 modularRationalHodgeDomain HC) :
    ((principalThreeAdjointAlgebraicUniformization p hp hp5 T).equiv
      (actualCoverToAdjointHomQuotient p hp hp5 q)).val =
      ((fixedGenericAdelicAlgebraicUniformization p hp hp5 T).equiv q).val :=
  congrArg Subtype.val (principalThreeAdjointAlgebraicUniformization_projection p hp hp5 T q)

#print axioms principalThreeCoverToAdjointQuotientEquiv
#print axioms principalThreeAdjointAlgebraicUniformization
#print axioms principalThreeAdjointAlgebraicUniformization_projection
#print axioms principalThreeAdjointAlgebraicUniformization_projection_schemeMap
end VasiuICM.StandardModularLevelThreeGenericScheme
