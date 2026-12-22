import RequestProject.Vasiu.OriginalPrescribedCoefficientFamilyIso
import RequestProject.Vasiu.OriginalPrescribedStageMatrixFamily
import RequestProject.Vasiu.GeneralLinearResidueMapComposition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore

private theorem equalModulusGL_entry_val {n m : ℕ} (h : n = m)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n))
    (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod m))
    (hBA : Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq h) (ZMod n)) B = A)
    (r s : Fin 2) : (B.val r s).val = (A.val r s).val := by
  subst m
  have hentry := congrArg (fun C : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) => C.val r s) hBA
  have hentry' : B.val r s = A.val r s := by simpa using! hentry
  exact congrArg ZMod.val hentry'

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
variable {i : UnitDrinfeldLevel R} {j : UnitDrinfeldLevel S}
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra S j)
  (hn : i.val = j.val)
local notation "phi" => originalPrescribedCoefficientStageRingHom R S D E hn
local notation "b" => Spec.map (CommRingCat.ofHom phi)
local notation "MD" => originalStageMarkedFamily R D
local notation "ME" => originalStageMarkedFamily S E
local notation "e" => originalCoefficientFamilyIso R S D E hn

theorem originalCoefficientFamilyIso_linComb (r s : ℕ) :
    ((ME).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
      (originalStageIntrinsicFirst S E) (originalStageIntrinsicSecond S E) r s).val ≫ (e).hom =
    ((MD).family.localMarkedLiftSection b
      ((MD).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
        (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) r s)).val := by
  rw [localMarkedLiftSection_linComb]
  exact (ME).family.pointedMorphism_linComb ((MD).baseChange phi).family.toCommGroupSchemeOver
    (e).hom (originalCoefficientFamilyIso_over R S D E hn)
    (originalCoefficientFamilyIso_origin R S D E hn)
    (originalStageIntrinsicFirst S E) (originalStageIntrinsicSecond S E)
    ((MD).family.localMarkedLiftSection b (originalStageIntrinsicFirst R D))
    ((MD).family.localMarkedLiftSection b (originalStageIntrinsicSecond R D))
    (originalCoefficientFamilyIso_intrinsicFirst R S D E hn)
    (originalCoefficientFamilyIso_intrinsicSecond R S D E hn) r s

theorem originalCoefficientFamilyIso_matrixFirst
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
    (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
    (hBA : Matrix.GeneralLinearGroup.map
      (ZMod.castHom (dvd_of_eq hn) (ZMod i.val)) B = A) :
    (originalStageMatrixFirst S E B).val ≫ (e).hom =
      ((MD).family.localMarkedLiftSection b (originalStageMatrixFirst R D A)).val := by
  have h0 := equalModulusGL_entry_val hn A B hBA 0 0
  have h1 := equalModulusGL_entry_val hn A B hBA 1 0
  change ((ME).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
    (originalStageIntrinsicFirst S E) (originalStageIntrinsicSecond S E)
    (B.val 0 0).val (B.val 1 0).val).val ≫ (e).hom = _
  rw [h0,h1]
  exact originalCoefficientFamilyIso_linComb R S D E hn _ _

theorem originalCoefficientFamilyIso_matrixSecond
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
    (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
    (hBA : Matrix.GeneralLinearGroup.map
      (ZMod.castHom (dvd_of_eq hn) (ZMod i.val)) B = A) :
    (originalStageMatrixSecond S E B).val ≫ (e).hom =
      ((MD).family.localMarkedLiftSection b (originalStageMatrixSecond R D A)).val := by
  have h0 := equalModulusGL_entry_val hn A B hBA 0 1
  have h1 := equalModulusGL_entry_val hn A B hBA 1 1
  change ((ME).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
    (originalStageIntrinsicFirst S E) (originalStageIntrinsicSecond S E)
    (B.val 0 1).val (B.val 1 1).val).val ≫ (e).hom = _
  rw [h0,h1]
  exact originalCoefficientFamilyIso_linComb R S D E hn _ _

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCoefficientFamilyIso_linComb
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCoefficientFamilyIso_matrixFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCoefficientFamilyIso_matrixSecond
