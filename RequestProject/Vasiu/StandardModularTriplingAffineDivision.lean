import RequestProject.Vasiu.WeierstrassCubicTriplingZeroQuotient
import RequestProject.Vasiu.StandardModularFineLevelThreeGroupScheme
import Mathlib.Algebra.Polynomial.Bivariate

/-! # The actual rational division quotient has the existing torsion presentation

The nested affine polynomial ring is converted by the pinned bivariate
coordinate equivalence. The literal division polynomial is normalized using
the already proved nine-section coefficient identities. All equivalences
retain the original rational moduli coefficient algebra.
-/
noncomputable section
namespace VasiuICM.StandardModularTriplingAffineDivision
open WeierstrassCubic WeierstrassCubic.Tripling
open StandardModularFineLevelThreeScheme

local notation "A₃" => StandardModularFineLevelThreeScheme.CoordinateRing
abbrev rationalCurve : WeierstrassCurve A₃ := curve a1 a3

local instance : DistribMulAction StandardModularFineLevelThreeScheme.AffineRing
    StandardModularFineLevelThreeScheme.AffineRing :=
  (Semiring.toModule : Module StandardModularFineLevelThreeScheme.AffineRing
    StandardModularFineLevelThreeScheme.AffineRing).toDistribMulAction

/-- The proved section identities give the formal polynomial identity after every ring map. -/
theorem psi_split_map {S : Type*} [CommRing S] (f : A₃ →+* S) (x : S) :
    TripleFormula.psi3 (f a1) (f a3) x =
      3 * ∏ k : Fin 4, (x - f (xc k)) := by
  have h1 := congrArg f psi_e1
  have h2 := congrArg f psi_e2
  have h3 := congrArg f psi_e3
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, map_neg] at h1 h2 h3
  rw [Fin.prod_univ_four, xc_zero, map_zero, sub_zero]
  unfold TripleFormula.psi3
  linear_combination x ^ 3 * h1 - (3 * x ^ 2) * h2 + (3 * x) * h3

def psiPolynomial : AffinePolynomialRing (A := A₃) :=
  TripleFormula.psi3 (algebraMap A₃ (AffinePolynomialRing (A := A₃)) a1)
    (algebraMap A₃ (AffinePolynomialRing (A := A₃)) a3) (Polynomial.C Polynomial.X)

def psiPolynomialIdeal : Ideal (AffinePolynomialRing (A := A₃)) :=
  Ideal.span {psiPolynomial}

theorem affineQuotientMap_psiPolynomial :
    affineQuotientMap rationalCurve psiPolynomial = affineTriplingPsi a1 a3 := by
  rfl

theorem psiPolynomialIdeal_map :
    psiPolynomialIdeal.map (Ideal.Quotient.mkₐ A₃ (affineIdeal rationalCurve)) =
      affineDivisionIdeal a1 a3 := by
  rw [psiPolynomialIdeal, Ideal.map_span, Set.image_singleton, affineDivisionIdeal]
  congr 1

private theorem bivariate_cubic :
    Polynomial.Bivariate.equivMvPolynomial A₃ rationalCurve.toAffine.polynomial =
      universalTorsionData.eqPoly := by
  simp only [WeierstrassCurve.Affine.polynomial, map_add, map_mul, map_pow,
    map_zero, zero_mul, add_zero]
  change Polynomial.Bivariate.equivMvPolynomial A₃
      (Polynomial.X ^ 2 +
        (Polynomial.C (Polynomial.C a1) * Polynomial.C Polynomial.X +
          Polynomial.C (Polynomial.C a3)) * Polynomial.X - Polynomial.C Polynomial.X ^ 3) =
    MvPolynomial.X 1 ^ 2 + MvPolynomial.C a1 * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C a3 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3
  let f : AffinePolynomialRing (A := A₃) →+* MvPolynomial (Fin 2) A₃ :=
    (Polynomial.Bivariate.equivMvPolynomial A₃).toRingHom
  have hC (a : A₃) : f (Polynomial.C (Polynomial.C a)) = MvPolynomial.C a :=
    Polynomial.Bivariate.equivMvPolynomial_C_C
  have hx : f (Polynomial.C Polynomial.X) = MvPolynomial.X 0 :=
    Polynomial.Bivariate.equivMvPolynomial_C_X
  have hy : f Polynomial.X = MvPolynomial.X 1 :=
    Polynomial.Bivariate.equivMvPolynomial_X
  change f (Polynomial.X ^ 2 +
    (Polynomial.C (Polynomial.C a1) * Polynomial.C Polynomial.X +
      Polynomial.C (Polynomial.C a3)) * Polynomial.X - Polynomial.C Polynomial.X ^ 3) = _
  simp only [map_sub f, map_add f, map_mul f, map_pow f, hC, hx, hy]
  ring

private theorem bivariate_psi :
    Polynomial.Bivariate.equivMvPolynomial A₃ psiPolynomial =
      universalTorsionData.divPoly := by
  have h := psi_split_map (MvPolynomial.C : A₃ →+* MvPolynomial (Fin 2) A₃)
    (MvPolynomial.X 0)
  simpa only [psiPolynomial, TripleFormula.psi3, map_add, map_mul, map_pow, map_ofNat,
    AlgEquiv.commutes, Polynomial.Bivariate.equivMvPolynomial_C_X,
    ThreeTorsionSplitAlgebra.TorsionData.divPoly, universalTorsionData_xs,
    MvPolynomial.algebraMap_eq] using h

private theorem bivariate_torsionIdeal :
    universalTorsionData.torsionIdeal =
      (affineIdeal rationalCurve ⊔ psiPolynomialIdeal).map
        (Polynomial.Bivariate.equivMvPolynomial A₃).toRingHom := by
  rw [Ideal.map_sup, affineIdeal, psiPolynomialIdeal, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton]
  change universalTorsionData.torsionIdeal =
    Ideal.span {Polynomial.Bivariate.equivMvPolynomial A₃ rationalCurve.toAffine.polynomial} ⊔
      Ideal.span {Polynomial.Bivariate.equivMvPolynomial A₃ psiPolynomial}
  rw [bivariate_cubic, bivariate_psi]
  simp only [ThreeTorsionSplitAlgebra.TorsionData.torsionIdeal, Ideal.span_insert]

/-- The literal affine zero-fibre algebra is the existing rational affine torsion algebra. -/
def affineDivisionEquiv : AffineDivisionRing a1 a3 ≃ₐ[A₃] affineThreeTorsionAlgebra :=
  (Ideal.quotientEquivAlgOfEq A₃ psiPolynomialIdeal_map.symm).trans
    ((DoubleQuot.quotQuotEquivQuotSupₐ A₃ (affineIdeal rationalCurve) psiPolynomialIdeal).trans
      (Ideal.quotientEquivAlg (affineIdeal rationalCurve ⊔ psiPolynomialIdeal)
        universalTorsionData.torsionIdeal (Polynomial.Bivariate.equivMvPolynomial A₃)
        bivariate_torsionIdeal))

end VasiuICM.StandardModularTriplingAffineDivision
#print axioms VasiuICM.StandardModularTriplingAffineDivision.psi_split_map
#print axioms VasiuICM.StandardModularTriplingAffineDivision.affineDivisionEquiv
