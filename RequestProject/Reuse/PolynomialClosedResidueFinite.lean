import RequestProject.Vasiu.DVRPolynomialPrimeClassification
import Mathlib.RingTheory.Jacobson.Ring

noncomputable section
open IsLocalRing Polynomial
namespace VasiuICM
variable (O : Type*) [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]

/-- Finite residue at a closed point of the polynomial closed fibre, with its literal localization. -/
theorem polynomialClosedResidue_finite
    (q : Ideal O[X]) [q.IsMaximal]
    (hmq : (maximalIdeal O).map Polynomial.C ≤ q) :
    Finite (ResidueField (Localization.AtPrime q)) := by
  let F : O[X] →+* (ResidueField O)[X] := Polynomial.mapRingHom (residue O)
  have hF : Function.Surjective F := Polynomial.map_surjective _ residue_surjective
  have hk : RingHom.ker F ≤ q := by
    simpa only [F, Polynomial.ker_mapRingHom, ker_residue] using! hmq
  let qbar := q.map F
  letI : qbar.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hF hk
  letI : Field ((ResidueField O)[X] ⧸ qbar) := Ideal.Quotient.field qbar
  letI : Module.Finite (ResidueField O) ((ResidueField O)[X] ⧸ qbar) :=
    finite_of_finite_type_of_isJacobsonRing _ _
  letI : Finite ((ResidueField O)[X] ⧸ qbar) := Module.finite_of_finite (ResidueField O)
  let h : O[X] →+* ((ResidueField O)[X] ⧸ qbar) := (Ideal.Quotient.mk qbar).comp F
  have hh : Function.Surjective h := Ideal.Quotient.mk_surjective.comp hF
  have hker : RingHom.ker h = q := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact (Ideal.comap_map_of_surjective' F hF q).trans (sup_eq_left.mpr hk)
  let e : O[X] ⧸ q ≃+* ((ResidueField O)[X] ⧸ qbar) :=
    (Ideal.quotEquivOfEq hker.symm).trans (h.quotientKerEquivOfSurjective hh)
  let er := (IsLocalization.AtPrime.equivQuotMaximalIdeal q (Localization.AtPrime q)).toRingEquiv.symm.trans e
  exact Finite.of_injective er er.injective
end VasiuICM
#print axioms VasiuICM.polynomialClosedResidue_finite
