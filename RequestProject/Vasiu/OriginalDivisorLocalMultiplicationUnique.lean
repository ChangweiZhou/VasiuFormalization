import RequestProject.Vasiu.BilinearRegularFrameCancellation
import RequestProject.Vasiu.RegularEquationPositiveFrame

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Chart independence of normalized original divisor products. The two
bilinear maps may have been constructed using different frames or different
Cartier parameters. Only their actual effective-unit values are compared. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem identityDivisor_local_bilinear_eq_of_unit_value
    (m n : ℕ) (U : A.carrier.affineOpens)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (μ ν : Γ(A.identityDivisorModule m,U.1) →ₗ[Γ(A.carrier,U.1)]
      Γ(A.identityDivisorModule n,U.1) →ₗ[Γ(A.carrier,U.1)]
      Γ(A.identityDivisorModule (m+n),U.1))
    (he : μ (Hom.app (A.unitToIdentityDivisor m) U.1 (1 : Γ(A.carrier,U.1)))
        (Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier,U.1))) =
      ν (Hom.app (A.unitToIdentityDivisor m) U.1 (1 : Γ(A.carrier,U.1)))
        (Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier,U.1)))) : μ = ν := by
  obtain ⟨ηm,hm,hum⟩ := regularEquation_positiveFrame A.one.ker U t ht hI m
  obtain ⟨ηn,hn,hun⟩ := regularEquation_positiveFrame A.one.ker U t ht hI n
  obtain ⟨ηmn,hmn,_⟩ := regularEquation_positiveFrame A.one.ker U t ht hI (m+n)
  have hv : μ ((t^m) • ηm) ((t^n) • ηn) =
      ν ((t^m) • ηm) ((t^n) • ηn) := by
    change μ (Hom.app (A.one.ker ^ m).unitToDualModules U.1 (1 : Γ(A.carrier,U.1)))
        (Hom.app (A.one.ker ^ n).unitToDualModules U.1 (1 : Γ(A.carrier,U.1))) =
      ν (Hom.app (A.one.ker ^ m).unitToDualModules U.1 (1 : Γ(A.carrier,U.1)))
        (Hom.app (A.one.ker ^ n).unitToDualModules U.1 (1 : Γ(A.carrier,U.1))) at he
    simpa only [hum,hun] using! he
  apply bilinearMap_eq_of_regular_frame_value
    (frameSelfEquiv ηm hm) (frameSelfEquiv ηn hn) (frameSelfEquiv ηmn hmn)
    (t^m) (t^n) ((nonZeroDivisors Γ(A.carrier,U.1)).pow_mem ht m)
    ((nonZeroDivisors Γ(A.carrier,U.1)).pow_mem ht n) μ ν
  change μ ((t^m) • ((1 : Γ(A.carrier,U.1)) • ηm))
      ((t^n) • ((1 : Γ(A.carrier,U.1)) • ηn)) =
    ν ((t^m) • ((1 : Γ(A.carrier,U.1)) • ηm))
      ((t^n) • ((1 : Γ(A.carrier,U.1)) • ηn))
  simpa only [one_smul] using! hv

/-- In particular, any two local product constructions preserving the
original effective section agree, not just products sharing chosen frames. -/
theorem identityDivisor_local_bilinear_product_unique
    (m n : ℕ) (U : A.carrier.affineOpens)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (μ ν : Γ(A.identityDivisorModule m,U.1) →ₗ[Γ(A.carrier,U.1)]
      Γ(A.identityDivisorModule n,U.1) →ₗ[Γ(A.carrier,U.1)]
      Γ(A.identityDivisorModule (m+n),U.1))
    (hμ : μ (Hom.app (A.unitToIdentityDivisor m) U.1 (1 : Γ(A.carrier,U.1)))
        (Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier,U.1))) =
      Hom.app (A.unitToIdentityDivisor (m+n)) U.1 (1 : Γ(A.carrier,U.1)))
    (hν : ν (Hom.app (A.unitToIdentityDivisor m) U.1 (1 : Γ(A.carrier,U.1)))
        (Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier,U.1))) =
      Hom.app (A.unitToIdentityDivisor (m+n)) U.1 (1 : Γ(A.carrier,U.1))) : μ = ν :=
  A.identityDivisor_local_bilinear_eq_of_unit_value m n U t ht hI μ ν (hμ.trans hν.symm)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_local_bilinear_product_unique
