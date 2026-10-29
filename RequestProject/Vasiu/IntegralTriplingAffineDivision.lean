import RequestProject.Vasiu.WeierstrassCubicTriplingZeroQuotient
import RequestProject.Vasiu.IntegralThreeTorsionData
import Mathlib.Algebra.Polynomial.Bivariate

/-! The literal integral native affine division quotient, with exact coefficient ring retained. No rational scalar extension or inversion of 2. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTriplingAffineDivision
open WeierstrassCubic WeierstrassCubic.Tripling
open IntegralTorsionSections
variable (R : Type) [CommRing R]

local notation "A₃" => CoordinateRing R
local notation "a1" => a1Coord R
local notation "a3" => a3Coord R
local notation "xc" => xCoordinates R
abbrev integralCurve : WeierstrassCurve A₃ := curve a1 a3

/-- The proved section identities give the formal polynomial identity after every ring map. -/
theorem psi_split_map {S : Type*} [CommRing S] (f : A₃ →+* S) (x : S) :
    TripleFormula.psi3 (f a1) (f a3) x =
      3 * ∏ k : Fin 4, (x - f (xc k)) := by
  have h1 := congrArg f (psi_e1 R)
  have h2 := congrArg f (psi_e2 R)
  have h3 := congrArg f (psi_e3 R)
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, map_neg] at h1 h2 h3
  rw [Fin.prod_univ_four, xc_zero, map_zero, sub_zero]
  unfold TripleFormula.psi3
  linear_combination x ^ 3 * h1 - (3 * x ^ 2) * h2 + (3 * x) * h3

def psiPolynomial : AffinePolynomialRing (A := A₃) :=
  TripleFormula.psi3 (algebraMap A₃ (AffinePolynomialRing (A := A₃)) a1)
    (algebraMap A₃ (AffinePolynomialRing (A := A₃)) a3) (Polynomial.C Polynomial.X)

def psiPolynomialIdeal : Ideal (AffinePolynomialRing (A := A₃)) :=
  Ideal.span {psiPolynomial R}

theorem affineQuotientMap_psiPolynomial :
    affineQuotientMap (integralCurve R) (psiPolynomial R) = affineTriplingPsi a1 a3 := by
  rfl

theorem psiPolynomialIdeal_map :
    (psiPolynomialIdeal R).map (Ideal.Quotient.mkₐ A₃ (affineIdeal (integralCurve R))) =
      affineDivisionIdeal a1 a3 := by
  rw [psiPolynomialIdeal, Ideal.map_span, Set.image_singleton, affineDivisionIdeal]
  congr 1

private theorem bivariate_cubic :
    Polynomial.Bivariate.equivMvPolynomial A₃ (integralCurve R).toAffine.polynomial =
      (universalTorsionData R).eqPoly := by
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
    Polynomial.Bivariate.equivMvPolynomial A₃ (psiPolynomial R) =
      (universalTorsionData R).divPoly := by
  have h := psi_split_map R (MvPolynomial.C : A₃ →+* MvPolynomial (Fin 2) A₃)
    (MvPolynomial.X 0)
  simpa only [psiPolynomial, TripleFormula.psi3, map_add, map_mul, map_pow, map_ofNat,
    AlgEquiv.commutes, Polynomial.Bivariate.equivMvPolynomial_C_X,
    ThreeTorsionSplitAlgebra.TorsionData.divPoly, universalTorsionData_xs,
    MvPolynomial.algebraMap_eq] using h

private theorem bivariate_torsionIdeal :
    (universalTorsionData R).torsionIdeal =
      (affineIdeal (integralCurve R) ⊔ psiPolynomialIdeal R).map
        (Polynomial.Bivariate.equivMvPolynomial A₃).toRingHom := by
  rw [Ideal.map_sup, affineIdeal, psiPolynomialIdeal, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton]
  change (universalTorsionData R).torsionIdeal =
    Ideal.span {Polynomial.Bivariate.equivMvPolynomial A₃ (integralCurve R).toAffine.polynomial} ⊔
      Ideal.span {Polynomial.Bivariate.equivMvPolynomial A₃ (psiPolynomial R)}
  rw [bivariate_cubic, bivariate_psi]
  simp only [ThreeTorsionSplitAlgebra.TorsionData.torsionIdeal, Ideal.span_insert]

/-- The literal affine division algebra is the produced integral split torsion algebra. -/
def affineDivisionEquiv : AffineDivisionRing a1 a3 ≃ₐ[A₃] (universalTorsionData R).Alg :=
  (Ideal.quotientEquivAlgOfEq A₃ (psiPolynomialIdeal_map R).symm).trans
    ((DoubleQuot.quotQuotEquivQuotSupₐ A₃ (affineIdeal (integralCurve R)) (psiPolynomialIdeal R)).trans
      (Ideal.quotientEquivAlg (affineIdeal (integralCurve R) ⊔ psiPolynomialIdeal R)
        (universalTorsionData R).torsionIdeal (Polynomial.Bivariate.equivMvPolynomial A₃)
        (bivariate_torsionIdeal R)))

end VasiuICM.StandardModularIntegralLevelThree.IntegralTriplingAffineDivision
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTriplingAffineDivision.psi_split_map
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTriplingAffineDivision.affineDivisionEquiv
