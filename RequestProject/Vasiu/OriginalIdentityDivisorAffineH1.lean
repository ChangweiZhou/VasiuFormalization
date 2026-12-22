import RequestProject.Vasiu.OriginalIdentityDivisorQuasicoherent
import RequestProject.Vasiu.DonorAffineQuasicoherentLocalization
import RequestProject.Vasiu.AbelianSheafExt

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual affine H1 vanishing for the ORIGINAL identity-divisor sheaf.
Quasicoherence is derived from its produced local frames and localization
from genuine affine denominators. No QC, H1, or global-frame premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open ArithCoh.Projective
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]

theorem identityDivisorModule_localizesOn (n : ℕ)
    {U : A.carrier.Opens} (hU : IsAffineOpen U) :
    LocalizesOn (A.identityDivisorModule n) U := by
  letI := A.identityDivisorModule_isQuasicoherent n
  exact ArithCoh.ProjectiveFiniteness.localizesOn_of_isQuasicoherent
    (A.identityDivisorModule n) hU

theorem identityDivisorModule_affineH1_subsingleton (n : ℕ)
    {U : A.carrier.Opens} (hU : IsAffineOpen U) :
    Subsingleton (((SheafOfModules.toSheaf.{u} A.carrier.ringCatSheaf).obj
      (A.identityDivisorModule n)).H' 1 U) :=
  H1_subsingleton_of_localizesOn (L := A.identityDivisorModule n) hU
    (A.identityDivisorModule_localizesOn n hU)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorModule_localizesOn
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorModule_affineH1_subsingleton
