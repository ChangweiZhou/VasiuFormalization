import RequestProject.Vasiu.RegularEquationPositiveFrame
import RequestProject.Vasiu.ModuleFramePrincipalParts
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Algebra.Bilinear

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! First concrete multiplication producer: on a shared regular Cartier
chart, multiply the coordinates of the actual ideal-dual frames. This does
not yet assert that the products glue across different charts. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem exists_identityDivisor_local_bilinear_product
    (m n : ℕ) (U : A.carrier.affineOpens)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t}) :
    ∃ (ηm : Γ(A.identityDivisorModule m,U.1))
      (ηn : Γ(A.identityDivisorModule n,U.1))
      (ηmn : Γ(A.identityDivisorModule (m+n),U.1))
      (μ : Γ(A.identityDivisorModule m,U.1) →ₗ[Γ(A.carrier,U.1)]
        Γ(A.identityDivisorModule n,U.1) →ₗ[Γ(A.carrier,U.1)]
        Γ(A.identityDivisorModule (m+n),U.1)),
      IsFrameOn ηm U.1 ∧ IsFrameOn ηn U.1 ∧ IsFrameOn ηmn U.1 ∧
      (∀ a b : Γ(A.carrier,U.1), μ (a • ηm) (b • ηn) = (a*b) • ηmn) ∧
      μ (Hom.app (A.unitToIdentityDivisor m) U.1 (1 : Γ(A.carrier,U.1)))
        (Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier,U.1))) =
        Hom.app (A.unitToIdentityDivisor (m+n)) U.1 (1 : Γ(A.carrier,U.1)) := by
  obtain ⟨ηm,hm,hum⟩ := regularEquation_positiveFrame A.one.ker U t ht hI m
  obtain ⟨ηn,hn,hun⟩ := regularEquation_positiveFrame A.one.ker U t ht hI n
  obtain ⟨ηmn,hmn,humn⟩ := regularEquation_positiveFrame A.one.ker U t ht hI (m+n)
  let R := Γ(A.carrier,U.1)
  let em := frameSelfEquiv ηm hm
  let en := frameSelfEquiv ηn hn
  let emn := frameSelfEquiv ηmn hmn
  let μ := ((LinearMap.mul R R).compl₁₂ em.symm.toLinearMap en.symm.toLinearMap).compr₂
    emn.toLinearMap
  have hμ (a b : R) : μ (em a) (en b) = emn (a*b) := by
    change emn (em.symm (em a) * en.symm (en b)) = emn (a*b)
    rw [em.symm_apply_apply,en.symm_apply_apply]
  refine ⟨ηm,ηn,ηmn,μ,hm,hn,hmn,?_,?_⟩
  · intro a b
    exact hμ a b
  · change μ (Hom.app (A.one.ker ^ m).unitToDualModules U.1 (1 : Γ(A.carrier,U.1)))
      (Hom.app (A.one.ker ^ n).unitToDualModules U.1 (1 : Γ(A.carrier,U.1))) =
      Hom.app (A.one.ker ^ (m+n)).unitToDualModules U.1 (1 : Γ(A.carrier,U.1))
    rw [hum,hun,humn]
    exact (hμ (t^m) (t^n)).trans (congrArg emn (pow_add t m n).symm)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_local_bilinear_product
