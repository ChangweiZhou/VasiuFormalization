import RequestProject.Vasiu.OriginalDivisorFiltrationMaps

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual ideal-power filtration in any shared equation frames. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem identityIdealPowerOrderMap_frame {m n : ℕ} (h : m ≤ n)
    (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (ξm : Γ((A.one.ker ^ m).toModules,U.1))
    (ξn : Γ((A.one.ker ^ n).toModules,U.1))
    (hξm : Hom.app (A.one.ker ^ m).toModulesι U.1 ξm = t^m)
    (hξn : Hom.app (A.one.ker ^ n).toModulesι U.1 ξn = t^n) :
    Hom.app (A.identityIdealPowerOrderMap h) U.1 ξn =
      (t^(n-m)) • ξm := by
  apply ((A.one.ker ^ m).toModulesSectionsEquiv U).injective
  apply Subtype.ext
  rw [Scheme.IdealSheafData.toModulesSectionsEquiv_coe,
    Scheme.IdealSheafData.toModulesSectionsEquiv_coe]
  have hc := congrArg (fun f => Hom.app f U.1 ξn)
    (A.identityIdealPowerOrderMap_comp_ι h)
  change Hom.app (A.one.ker ^ m).toModulesι U.1
    (Hom.app (A.identityIdealPowerOrderMap h) U.1 ξn) =
      Hom.app (A.one.ker ^ n).toModulesι U.1 ξn at hc
  rw [hc, hξn, Hom.app_smul, hξm]
  change t^n = t^(n-m) * t^m
  rw [← pow_add, Nat.sub_add_cancel h]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityIdealPowerOrderMap_frame
