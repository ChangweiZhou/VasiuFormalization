import RequestProject.Vasiu.HomogeneousCubicChartFactorization
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The literal cubic quotient chart is a closed subscheme of its actual
projective affine chart. This says nothing about whether the original-family
map TO the quotient chart is an immersion or an isomorphism. -/
instance homogeneousCubicChartToBasicOpen_isClosedImmersion
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R)
    (hF : F.IsHomogeneous 3) (j : Fin 3) :
    IsClosedImmersion (homogeneousCubicChartToBasicOpen F hF j) := by
  unfold homogeneousCubicChartToBasicOpen
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF j)))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  infer_instance

end VasiuICM
#print axioms VasiuICM.homogeneousCubicChartToBasicOpen_isClosedImmersion
