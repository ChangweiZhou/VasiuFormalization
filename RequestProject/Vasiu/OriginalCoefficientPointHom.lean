import RequestProject.Vasiu.OriginalLevelThreeCoefficientJacobianUnit
import Mathlib.Tactic.FinCases

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Explicit maps out of the SAME original quotient/localization coefficient ring.
These maps are used to construct the inverse of its standard-etale chart. -/
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
namespace VasiuICM.StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {S : Type*} [CommRing S]

def coefficientPointAffineHom (f : R →+* S) (b c : S)
    (hr : b ^ 3 - (b + c) ^ 3 = 0) : AffineRing R →+* S :=
  Ideal.Quotient.lift (levelIdeal R) (MvPolynomial.eval₂Hom f ![b,c]) (by
    change levelIdeal R ≤ RingHom.ker (MvPolynomial.eval₂Hom f ![b,c])
    rw [levelIdeal, Ideal.span_le]
    rintro x (rfl : x = levelRelation R)
    change MvPolynomial.eval₂Hom f ![b,c] (levelRelation R) = 0
    simpa [levelRelation,bPolynomial,cPolynomial] using! hr)

@[simp] theorem coefficientPointAffineHom_b (f : R →+* S) (b c : S) (hr) :
    coefficientPointAffineHom R f b c hr (bBase R) = b := by
  simp [coefficientPointAffineHom,bBase,bPolynomial]

@[simp] theorem coefficientPointAffineHom_c (f : R →+* S) (b c : S) (hr) :
    coefficientPointAffineHom R f b c hr (cBase R) = c := by
  simp [coefficientPointAffineHom,cBase,cPolynomial]

@[simp] theorem coefficientPointAffineHom_ground (f : R →+* S) (b c : S) (hr) (r : R) :
    coefficientPointAffineHom R f b c hr (algebraMap R (AffineRing R) r) = f r := by
  change coefficientPointAffineHom R f b c hr
    (Ideal.Quotient.mk (levelIdeal R) (MvPolynomial.C r)) = f r
  simp [coefficientPointAffineHom]

def coefficientPointHom (f : R →+* S) (b c : S)
    (hr : b ^ 3 - (b + c) ^ 3 = 0)
    (hd : IsUnit (c * (-3*c^2-b-3*b*c) *
      ((3*c-1)^3-27*(-3*c^2-b-3*b*c)))) : CoordinateRing R →+* S :=
  IsLocalization.Away.lift (denominatorBase R)
    (g := coefficientPointAffineHom R f b c hr) (by
      simpa only [denominatorBase,smoothFactorBase,a1Base,a3Base,map_mul,map_sub,
        map_neg,map_pow,map_ofNat,map_one,coefficientPointAffineHom_b,
        coefficientPointAffineHom_c] using hd)

@[simp] theorem coefficientPointHom_b (f : R →+* S) (b c : S) (hr) (hd) :
    coefficientPointHom R f b c hr hd (bCoord R) = b := by
  simp only [coefficientPointHom,bCoord,IsLocalization.Away.lift_eq,
    coefficientPointAffineHom_b]

@[simp] theorem coefficientPointHom_c (f : R →+* S) (b c : S) (hr) (hd) :
    coefficientPointHom R f b c hr hd (cCoord R) = c := by
  simp only [coefficientPointHom,cCoord,IsLocalization.Away.lift_eq,
    coefficientPointAffineHom_c]

@[simp] theorem coefficientPointHom_ground (f : R →+* S) (b c : S) (hr) (hd) (r : R) :
    coefficientPointHom R f b c hr hd (algebraMap R (CoordinateRing R) r) = f r := by
  rw [IsScalarTower.algebraMap_apply R (AffineRing R) (CoordinateRing R)]
  simp only [coefficientPointHom,IsLocalization.Away.lift_eq,
    coefficientPointAffineHom_ground]

theorem coefficientPointHom_ext (f g : CoordinateRing R →+* S)
    (hR : ∀ r, f (algebraMap R (CoordinateRing R) r) =
      g (algebraMap R (CoordinateRing R) r))
    (hb : f (bCoord R) = g (bCoord R))
    (hc : f (cCoord R) = g (cCoord R)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominatorBase R))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    exact hR r
  · intro i
    fin_cases i
    · exact hb
    · exact hc

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.coefficientPointHom
#print axioms VasiuICM.StandardModularIntegralLevelThree.coefficientPointHom_ext
