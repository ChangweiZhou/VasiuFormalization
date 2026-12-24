import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Flat.Basic
import RequestProject.Vasiu.StandardModularFineLevelThreeComponentCurve

-- Mathlib Dec 2026: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-!
A nonzero polynomial localization remains a domain under any field extension.
The final theorem applies this to the actual first level-three quotient via
its proved polynomial-localization presentation.
-/

noncomputable section
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open scoped TensorProduct
open Polynomial
namespace VasiuICM.PolynomialLocalizationBaseChange
universe u v
variable (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
-- Mathlib Dec 2026: `MvPolynomial.scalarRTensorAlgEquiv` changed shape; build the same kind of
-- equivalence from `polyEquivTensor` (it is only used for its injectivity below).
def polynomialTensorEquiv : k[X] ⊗[k] K ≃ₐ[k] K[X] :=
  (Algebra.TensorProduct.comm k k[X] K).trans (polyEquivTensor k K).symm
theorem localizationTensor_isDomain (d : k[X]) (hd : d ≠ 0) :
    IsDomain (Localization.Away d ⊗[k] K) := by
  let A := k[X] ⊗[k] K
  let B := Localization.Away d ⊗[k] K
  let f : A →ₐ[k[X]] B := Algebra.TensorProduct.map
    (Algebra.ofId k[X] (Localization.Away d)) (AlgHom.id k K)
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower k[X] A B := IsScalarTower.of_algebraMap_eq
    (fun x => (f.commutes x).symm)
  letI : IsDomain A := Function.Injective.isDomain
    (polynomialTensorEquiv k K) (polynomialTensorEquiv k K).injective
  letI : IsLocalization (Algebra.algebraMapSubmonoid A (Submonoid.powers d)) B :=
    IsLocalization.tensorProduct_tensorProduct k K (Submonoid.powers d)
      (Localization.Away d) (by
        ext x
        change f (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] x
        change (Algebra.TensorProduct.map
          (Algebra.ofId k[X] (Localization.Away d)) (AlgHom.id k K))
            (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] x
        rw [Algebra.TensorProduct.map_tmul, map_one]
        rfl)
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (M :=
    Algebra.algebraMapSubmonoid A (Submonoid.powers d)) B
  rw [Algebra.algebraMapSubmonoid_powers]
  apply powers_le_nonZeroDivisors_of_noZeroDivisors
  have hinj : Function.Injective (algebraMap k[X] A) :=
    Algebra.TensorProduct.includeLeft_injective (S := k[X])
      (RingHom.injective (algebraMap k K))
  intro hz
  apply hd
  apply hinj
  simpa only [map_zero] using! hz
end VasiuICM.PolynomialLocalizationBaseChange

namespace VasiuICM.StandardModularLevelThreeComponentBaseChange
open StandardModularLevelThreeComponentCurve
local instance firstFactorCommRing : CommRing StandardModularLevelThreeComponentCurve.F :=
  inferInstance
local instance firstFactorAlgebra : Algebra ℂ StandardModularLevelThreeComponentCurve.F :=
  inferInstance
theorem firstFactor_baseChange_isDomain (K : Type*) [Field K] [Algebra ℂ K] :
    IsDomain (K ⊗[ℂ] StandardModularLevelThreeComponentCurve.F) := by
  letI : IsDomain (CurveRing ⊗[ℂ] K) :=
    VasiuICM.PolynomialLocalizationBaseChange.localizationTensor_isDomain ℂ K denom denom_ne_zero
  let e := (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[ℂ] K)
    firstFactorEquiv).trans (Algebra.TensorProduct.comm ℂ K CurveRing)
  exact Function.Injective.isDomain e e.injective
end VasiuICM.StandardModularLevelThreeComponentBaseChange

