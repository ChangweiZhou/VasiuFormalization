import RequestProject.Vasiu.OriginalCoefficientProperCommGroupCertificate
import RequestProject.Vasiu.GeometricallyConnectedBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! An actual abelian core on the SAME assembled coefficient group scheme.
The existing proper/smooth model certificate retains the original carrier
comparison and all three operation readbacks; no operations are reselected. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  {A : AbelianSchemeCore (Spec (.of R))}
  {X0 : Scheme.{u}} {p0 : X0 ⟶ Spec (.of D)}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j k : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j) (h : k ⟶ j)
  (heq : O.CoefficientSixLawEquations h)

def AbelianModelCertificate : Prop :=
  O.ProperSmoothModelCertificate h heq ∧
    HasGeometricallyConnectedFibres (O.coefficientCommGroupOfSixLaws h heq).hom

theorem abelianModelCertificate
    [IsNoetherianRing D] [SmoothOfRelativeDimension 1 p0]
    [LocallyOfFinitePresentation p0] [QuasiCompact p0] [QuasiSeparated p0]
    [IsSeparated p0] [IsProper p0]
    (hconn : HasGeometricallyConnectedFibres p0) :
    O.AbelianModelCertificate h heq := by
  refine ⟨O.properSmoothModelCertificate h heq, ?_⟩
  change HasGeometricallyConnectedFibres
    (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k))
  exact hconn.pullback_snd _

def coefficientAbelianSchemeCore (hc : O.AbelianModelCertificate h heq) :
    AbelianSchemeCore ((finiteCoefficientSpecDiagram D R).obj k) := by
  let G := O.coefficientCommGroupOfSixLaws h heq
  have hs : SmoothOfRelativeDimension 1 G.hom := hc.1.1.2.1
  letI := hs
  exact {
    toCommGroupSchemeOver := G
    smooth_hom := SmoothOfRelativeDimension.smooth (n := 1) _
    isProper_hom := hc.1.2
    connected_fibres := hc.2 }

@[simp] theorem coefficientAbelianSchemeCore_toCommGroup
    (hc : O.AbelianModelCertificate h heq) :
    (O.coefficientAbelianSchemeCore h heq hc).toCommGroupSchemeOver =
      O.coefficientCommGroupOfSixLaws h heq := rfl

theorem coefficientAbelianSchemeCore_original_certificate
    (hc : O.AbelianModelCertificate h heq) :
    O.SmoothSeparatedModelCertificate h heq := hc.1.1

end VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.abelianModelCertificate
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.coefficientAbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.coefficientAbelianSchemeCore_toCommGroup
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.coefficientAbelianSchemeCore_original_certificate
