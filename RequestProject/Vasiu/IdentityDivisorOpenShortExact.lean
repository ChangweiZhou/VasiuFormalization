import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import RequestProject.Vasiu.IdentityDivisorExactSequence
import RequestProject.Vasiu.ModuleOpenRestrictionTop

/-! # The actual identity-divisor sequence on every original open subscheme

Restriction preserves the actual cokernel, and the canonical map remains
injective on every original subopen. Thus the restricted sequence is genuinely
short exact without a supplied cohomology or local lifting premise.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

local instance (U : A.carrier.Opens) :
    (Scheme.Modules.restrictFunctor U.ι).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

/-- The literal original divisor sequence restricted to the original open. -/
def identityDivisorOpenShortComplex (n : ℕ) (U : A.carrier.Opens) :
    ShortComplex U.toScheme.Modules :=
  (A.identityDivisorShortComplex n).map (Scheme.Modules.restrictFunctor U.ι)

/-- Restriction keeps the original short exact divisor sequence. -/
theorem identityDivisorOpenShortComplex_shortExact (n : ℕ) (U : A.carrier.Opens) :
    (A.identityDivisorOpenShortComplex n U).ShortExact := by
  let F := Scheme.Modules.restrictFunctor U.ι
  have hS := A.identityDivisorShortComplex_shortExact n
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact hS.exact.map_of_epi_of_preservesCokernel F hS.epi_g inferInstance
  · constructor
    intro N f g hfg
    apply Scheme.Modules.hom_ext
    intro W
    apply ConcreteCategory.hom_ext
    intro s
    apply A.unitToIdentityDivisor_app_injective n (U.ι ''ᵁ W)
    exact congrArg (fun k => Scheme.Modules.Hom.app k W s) hfg
  · haveI : Epi (A.identityPrincipalPartsProjection n) := hS.epi_g
    exact CategoryTheory.preserves_epi_of_preservesColimit F
      (A.identityPrincipalPartsProjection n)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityDivisorOpenShortComplex_shortExact
