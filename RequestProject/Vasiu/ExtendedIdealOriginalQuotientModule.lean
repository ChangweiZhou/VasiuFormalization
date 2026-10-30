import RequestProject.Vasiu.IdealQuotientBaseChangePushout
import RequestProject.Vasiu.SquareZeroIdealQuotientModule

/-! The actual extended ideal carries its C/I-action through the literal
quotient scalar map. This action uses no lift of the original test map. -/
noncomputable section
namespace VasiuICM.EtaleDeformation
universe u
variable (C T : Type u) [CommRing C] [CommRing T] [Algebra C T]
variable (I : Ideal C) (hI : I ^ 2 = ⊥)
local instance originalQuotientExtendedIdealAlgebra :
    Algebra (C ⧸ I) (T ⧸ I.map (algebraMap C T)) := idealReducedBaseAlgebra C T I

def extendedIdealOriginalQuotientModule : Module (C ⧸ I) (I.map (algebraMap C T)) :=
  letI := squareZeroIdealQuotientModule (I.map (algebraMap C T))
    (extendedIdeal_squareZero C T I hI)
  Module.compHom (I.map (algebraMap C T))
    (algebraMap (C ⧸ I) (T ⧸ I.map (algebraMap C T)))

@[simp] theorem extendedIdealOriginalQuotient_mk_smul (c : C)
    (y : I.map (algebraMap C T)) :
    letI := extendedIdealOriginalQuotientModule C T I hI
    ((Ideal.Quotient.mk I c) • y : I.map (algebraMap C T)) = c • y := by
  letI := extendedIdealOriginalQuotientModule C T I hI
  letI := squareZeroIdealQuotientModule (I.map (algebraMap C T))
    (extendedIdeal_squareZero C T I hI)
  change (Ideal.Quotient.mk (I.map (algebraMap C T)) (algebraMap C T c) • y :
    I.map (algebraMap C T)) = c • y
  rw [squareZeroIdeal_mk_smul]
  exact IsScalarTower.algebraMap_smul T c y

theorem extendedIdealOriginalQuotient_scalarTower :
    letI := extendedIdealOriginalQuotientModule C T I hI
    IsScalarTower C (C ⧸ I) (I.map (algebraMap C T)) := by
  letI := extendedIdealOriginalQuotientModule C T I hI
  constructor
  intro c q y
  obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective q
  change ((Ideal.Quotient.mk I (c*d)) • y : I.map (algebraMap C T)) = _
  rw [extendedIdealOriginalQuotient_mk_smul, extendedIdealOriginalQuotient_mk_smul]
  exact mul_smul c d y

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.extendedIdealOriginalQuotient_mk_smul
#print axioms VasiuICM.EtaleDeformation.extendedIdealOriginalQuotient_scalarTower
