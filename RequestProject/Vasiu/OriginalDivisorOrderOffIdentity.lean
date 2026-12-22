import RequestProject.Vasiu.IdentityDivisorOffIdentityFrame
import RequestProject.Vasiu.OriginalDivisorOrderMapInjective

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Away from the actual identity image, every original order inclusion is
bijective on sections. The lift uses the actual effective-unit frames. -/
theorem identityDivisorOrderMap_app_bijective_off_identity {m n : ℕ}
    (h : m ≤ n) (W : A.carrier.Opens)
    (hW : ∀ p ∈ W, p ∉ Set.range A.one.base) :
    Function.Bijective (Hom.app (A.identityDivisorOrderMap h) W) := by
  refine ⟨A.identityDivisorOrderMap_app_injective h W, ?_⟩
  intro s
  obtain ⟨a, ha⟩ := (frameSelfEquiv
    (Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W)))
    (A.identityDivisor_unit_section_frame_off_identity n W hW)).surjective s
  refine ⟨a • Hom.app (A.unitToIdentityDivisor m) W (1 : Γ(A.carrier,W)), ?_⟩
  have hu : Hom.app (A.identityDivisorOrderMap h) W
      (Hom.app (A.unitToIdentityDivisor m) W (1 : Γ(A.carrier,W))) =
      Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W)) :=
    ConcreteCategory.congr_hom
      (congrArg (fun φ => Hom.app φ W) (A.unitToIdentityDivisor_comp_orderMap h))
      (1 : Γ(A.carrier,W))
  rw [Hom.app_smul, hu]
  exact ha

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorOrderMap_app_bijective_off_identity
