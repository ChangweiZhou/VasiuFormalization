import RequestProject.Vasiu.ModuleMayerVietorisCoefficientNaturality
import RequestProject.Vasiu.OriginalPrincipalPartsMayerVietoris
import RequestProject.Vasiu.AbelianCurveDifferentialDerivedObstruction
import RequestProject.Vasiu.OriginalDifferentialMayerVietorisExact

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! SAME supplied global differential and SAME original principal-parts witness.
Only the coefficient morphism changes: no frame or overlap representative is reselected. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (.of K))) [SmoothOfRelativeDimension 1 A.hom]

 theorem PrincipalPartsMVWitness.differential_connecting_class
    (ω : Γ(A.hom.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (n : ℕ) (U V : A.carrier.Opens) (hcover : U ⊔ V = ⊤)
    (z : Γ(A.identityPrincipalPartsModule n,⊤))
    (w : A.PrincipalPartsMVWitness n U V hcover z) :
    moduleExtToAbelianH A.carrier A.hom.kaehler 1
      (A.identityPrincipalPartsDifferentialLinearOfFrame ω hω n z) =
    originalDifferentialMayerVietorisClass A.hom U V hcover
      (Scheme.Modules.Hom.app (Scheme.Modules.unitHomOfTopSection ω) (U ⊓ V) w.overlap) := by
  let F := (SheafOfModules.toSheaf.{u} A.carrier.ringCatSheaf).obj
    (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)
  have hw : moduleExtToAbelianH A.carrier
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) 1
      (A.identityPrincipalPartsDerivedObstruction n z) =
    cast (congrArg (fun W => ↥(F.H' 1 W)) hcover)
      (mayerVietorisSectionClass (_root_.Opens.mayerVietorisSquare U V) F w.overlap) :=
    w.connecting_class
  rw [A.identityPrincipalPartsDifferentialLinearOfFrame_apply,
    moduleExtToAbelianH_postcomp,hw,
    H1_cast_postcomp
      ((SheafOfModules.toSheaf.{u} A.carrier.ringCatSheaf).map
        (Scheme.Modules.unitHomOfTopSection ω)) hcover
      (mayerVietorisSectionClass (_root_.Opens.mayerVietorisSquare U V) F w.overlap),
    mayerVietorisSectionClass_postcomp]
  rfl
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsMVWitness.differential_connecting_class
