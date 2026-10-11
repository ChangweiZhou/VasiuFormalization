import RequestProject.Vasiu.IdealDivisorMapInjective
import RequestProject.Vasiu.IdentityDivisorCanonicalSection

/-! # The canonical map into every original positive identity divisor is mono -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The literal powers have regular equations on the original carrier. -/
theorem identity_ideal_power_locally_regular (n : ℕ) (x : A.carrier) :
    ∃ U : A.carrier.affineOpens, x ∈ U.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        (A.one.ker ^ n).ideal U = Ideal.span {t} := by
  obtain ⟨U, hx, t, ht, hI, ξ, hξ, hinc⟩ :=
    A.identity_ideal_power_module_localFrame n x
  refine ⟨U, hx, t ^ n, (nonZeroDivisors Γ(A.carrier, U.1)).pow_mem ht n, ?_⟩
  change (A.one.ker.ideal U) ^ n = Ideal.span {t ^ n}
  rw [hI, Ideal.span_singleton_pow]

/-- Every original evaluated canonical divisor map is injective. -/
theorem unitToIdentityDivisor_app_injective (n : ℕ) (U : A.carrier.Opens) :
    Function.Injective (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U) :=
  (A.one.ker ^ n).unitToDualModules_app_injective_of_locally_regular
    (A.identity_ideal_power_locally_regular n) U

/-- This is monicity of the original module-sheaf map, on an arbitrary base. -/
instance unitToIdentityDivisor_mono (n : ℕ) : Mono (A.unitToIdentityDivisor n) :=
  (A.one.ker ^ n).unitToDualModules_mono_of_locally_regular
    (A.identity_ideal_power_locally_regular n)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.unitToIdentityDivisor_app_injective
#print axioms VasiuICM.AbelianSchemeCore.unitToIdentityDivisor_mono
