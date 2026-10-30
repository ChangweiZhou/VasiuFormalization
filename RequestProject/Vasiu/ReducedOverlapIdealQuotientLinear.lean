import RequestProject.Vasiu.ReducedOverlapIdealCoefficients
import RequestProject.Vasiu.ReducedSquareZeroIdealTensorIdentification
import RequestProject.Vasiu.ExtendedIdealOriginalQuotientModule

/-! The actual coefficient identifications are C/I-linear for the ORIGINAL
quotient action on the extended ideals, not merely C-linear. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u

def quotientScalarLinearEquiv (C : Type u) [CommRing C] (I : Ideal C)
    {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module C M] [Module C N] [Module (C ⧸ I) M] [Module (C ⧸ I) N]
    [IsScalarTower C (C ⧸ I) M] [IsScalarTower C (C ⧸ I) N]
    (e : M ≃ₗ[C] N) : M ≃ₗ[C ⧸ I] N :=
  { e.toAddEquiv with
    map_smul' := by
      intro c x
      obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective c
      change e (algebraMap C (C ⧸ I) c • x) = algebraMap C (C ⧸ I) c • e x
      rw [IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul]
      exact e.map_smul c x }

variable (C S : Type u) [CommRing C] [CommRing S] [Algebra C S] [Module.Flat C S]
variable (I : Ideal C) (hI : I ^ 2 = ⊥)
local instance overlapQuotientLinearBase : Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
  idealReducedBaseAlgebra C S I

def reducedIdealQuotientLinearEquiv :
    letI := squareZeroIdealQuotientModule I hI
    letI := extendedIdealOriginalQuotientModule C S I hI
    (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I ≃ₗ[C ⧸ I]
      I.map (algebraMap C S) := by
  letI := squareZeroIdealQuotientModule I hI
  letI := extendedIdealOriginalQuotientModule C S I hI
  letI : IsScalarTower C (C ⧸ I) I :=
    Module.IsTorsionBySet.isScalarTower (squareZeroIdealTorsion I hI)
  letI := extendedIdealOriginalQuotient_scalarTower C S I hI
  exact quotientScalarLinearEquiv C I
    ((reducedSquareZeroIdealTensorEquiv C S I hI).restrictScalars C)

def reducedOverlapIdealQuotientLinearEquiv :
    letI := squareZeroIdealQuotientModule I hI
    letI := extendedIdealOriginalQuotientModule C (S ⊗[C] S) I hI
    (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I]
      ((S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I) ≃ₗ[C ⧸ I]
      I.map (algebraMap C (S ⊗[C] S)) := by
  letI := squareZeroIdealQuotientModule I hI
  letI := extendedIdealOriginalQuotientModule C (S ⊗[C] S) I hI
  letI : IsScalarTower C (C ⧸ I) I :=
    Module.IsTorsionBySet.isScalarTower (squareZeroIdealTorsion I hI)
  letI := extendedIdealOriginalQuotient_scalarTower C (S ⊗[C] S) I hI
  exact quotientScalarLinearEquiv C I (reducedOverlapIdealEquiv C S I hI)

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.quotientScalarLinearEquiv
#print axioms VasiuICM.EtaleDeformation.reducedOverlapIdealQuotientLinearEquiv
