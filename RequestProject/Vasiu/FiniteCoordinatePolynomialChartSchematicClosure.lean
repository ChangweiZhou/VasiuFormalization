import RequestProject.Vasiu.FiniteCoordinatePolynomialProjectiveSpaceProper
import RequestProject.Vasiu.OneChartSchematicClosure

/-! The exact schematic projective closure of ONE closed polynomial-chart
embedding. This does not glue compactifications of different affine charts. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.FiniteCoordinate
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} {ι : Type} [CommRing R] [IsNoetherianRing R] [Finite ι]
  {X : Scheme.{u}} (i : X ⟶ Spec (.of (MvPolynomial ι R))) [IsClosedImmersion i]

def polynomialChartSchematicClosure : Scheme.{u} :=
  (i ≫ optionChartSpecι ι R).image

def polynomialChartSchematicClosureStructure :
    polynomialChartSchematicClosure i ⟶ Spec (.of R) :=
  (i ≫ optionChartSpecι ι R).imageι ≫ polynomialProjectiveSpaceToSpec (Option ι) R

def polynomialChartToSchematicClosure : X ⟶ polynomialChartSchematicClosure i :=
  (i ≫ optionChartSpecι ι R).toImage

instance polynomialChartToSchematicClosure_isOpenImmersion :
    IsOpenImmersion (polynomialChartToSchematicClosure i) :=
  oneChart_schematicClosure_open i (optionChartSpecι ι R)

instance polynomialChartSchematicClosureStructure_isProper :
    IsProper (polynomialChartSchematicClosureStructure i) :=
  oneChart_schematicClosure_proper i (optionChartSpecι ι R)
    (polynomialProjectiveSpaceToSpec (Option ι) R)

instance polynomialChartSchematicClosureStructure_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (polynomialChartSchematicClosureStructure i) :=
  oneChart_schematicClosure_finitePresentation i (optionChartSpecι ι R)
    (polynomialProjectiveSpaceToSpec (Option ι) R)

@[reassoc]
theorem polynomialChartToSchematicClosure_structure :
    polynomialChartToSchematicClosure i ≫ polynomialChartSchematicClosureStructure i =
      i ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial ι R))) := by
  unfold polynomialChartToSchematicClosure polynomialChartSchematicClosureStructure
  rw [← Category.assoc,Scheme.Hom.toImage_imageι,Category.assoc,
    optionChartSpecι_structure]

theorem polynomialChartSchematicClosure_chart_isPullback :
    IsPullback i (polynomialChartToSchematicClosure i) (optionChartSpecι ι R)
      (i ≫ optionChartSpecι ι R).imageι :=
  oneChart_schematicClosure_cartesian i (optionChartSpecι ι R)

end VasiuICM.FiniteCoordinate
#print axioms VasiuICM.FiniteCoordinate.polynomialChartSchematicClosureStructure_isProper
#print axioms VasiuICM.FiniteCoordinate.polynomialChartSchematicClosureStructure_locallyOfFinitePresentation
#print axioms VasiuICM.FiniteCoordinate.polynomialChartSchematicClosure_chart_isPullback
#print axioms VasiuICM.FiniteCoordinate.polynomialChartToSchematicClosure_structure
