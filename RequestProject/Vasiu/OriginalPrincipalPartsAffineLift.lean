import RequestProject.Vasiu.ModuleAffineSectionsLift
import RequestProject.Vasiu.UnitModuleAffineH1
import RequestProject.Vasiu.IdentityDivisorExactSequence

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original identity-divisor affine lifting. The actual unit kernel H1
vanishing is produced from affine localization, not supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem identityPrincipalPartsProjection_affine_surjective
    (n : ℕ) {U : A.carrier.Opens} (hU : IsAffineOpen U) :
    Function.Surjective
      (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U) := by
  letI : Subsingleton
      (((SheafOfModules.toSheaf.{u} A.carrier.ringCatSheaf).obj
        (A.identityDivisorShortComplex n).X₁).H' 1 U) :=
    unitModule_affineH1_subsingleton hU
  exact moduleSections_surjective_of_abelianH1
    (A.identityDivisorShortComplex_shortExact n) U

end VasiuICM.AbelianSchemeCore


#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsProjection_affine_surjective
