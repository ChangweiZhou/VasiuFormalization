import RequestProject.Vasiu.PolynomialSegrePreimage
import RequestProject.Vasiu.PolynomialSegreChartSurjective
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The actual glued Segre morphism is a closed immersion. Its chart squares
are genuinely cartesian by the exact preimage theorem, and the SAME chart ring
maps are the proved surjections. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra segreCoordinateChartAlgebra
variable (σ τ : Type) (R : Type u) [CommRing R]

theorem polynomialSegre_chart_isPullback (i : σ) (j : τ) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (polynomialSegreChartMap (R := R) i j)))
      (polynomialSegreProductChart (R := R) i j)
      (Proj.awayι (MvPolynomial.homogeneousSubmodule (σ × τ) R) (MvPolynomial.X (i,j))
        (MvPolynomial.isHomogeneous_X R (i,j)) one_pos)
      (polynomialSegre σ τ R) := by
  apply IsOpenImmersion.isPullback
  · exact polynomialSegre_chart σ τ R i j
  · rw [Proj.opensRange_awayι]
    exact polynomialSegre_preimage_basicOpen σ τ R i j

instance polynomialSegre_isClosedImmersion : IsClosedImmersion (polynomialSegre σ τ R) := by
  let C := (polynomialProjectiveCoordinateAffineCover (σ × τ) R).openCover
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) C
  intro ij
  let i := ij.1
  let j := ij.2
  letI : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (polynomialSegreChartMap (R := R) i j))) :=
    IsClosedImmersion.spec_of_surjective _ (polynomialSegreChartMap_surjective (R := R) i j)
  change IsClosedImmersion (pullback.snd (polynomialSegre σ τ R)
    (Proj.awayι (MvPolynomial.homogeneousSubmodule (σ × τ) R) (MvPolynomial.X (i,j))
      (MvPolynomial.isHomogeneous_X R (i,j)) one_pos))
  rw [← (polynomialSegre_chart_isPullback σ τ R i j).flip.isoPullback_inv_snd]
  infer_instance

end VasiuICM
#print axioms VasiuICM.polynomialSegre_chart_isPullback
#print axioms VasiuICM.polynomialSegre_isClosedImmersion
