import RequestProject.Vasiu.OriginalCoefficientCommGroupModelCertificate
import Mathlib.AlgebraicGeometry.Morphisms.Proper

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Properness at the SAME coefficient group stage. The existing complete
carrier and original operation readbacks are retained without fresh choices. -/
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

def ProperSmoothModelCertificate : Prop :=
  O.SmoothSeparatedModelCertificate h heq ∧
    IsProper (O.coefficientCommGroupOfSixLaws h heq).hom

theorem properSmoothModelCertificate
    [IsNoetherianRing D] [SmoothOfRelativeDimension 1 p0]
    [LocallyOfFinitePresentation p0] [QuasiCompact p0] [QuasiSeparated p0]
    [IsSeparated p0] [IsProper p0] :
    O.ProperSmoothModelCertificate h heq := by
  refine ⟨O.smoothSeparatedModelCertificate h heq,?_⟩
  change IsProper (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k))
  infer_instance

end VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.ProperSmoothModelCertificate
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.properSmoothModelCertificate
