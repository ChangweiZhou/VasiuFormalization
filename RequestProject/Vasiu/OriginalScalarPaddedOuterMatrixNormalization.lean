import RequestProject.Vasiu.OriginalScalarPaddedMatrixPrefixNativeBasis
import RequestProject.Vasiu.EqualModulusMatrixSectionReadback
import RequestProject.Vasiu.DrinfeldDoubleWeightedSections
import RequestProject.Vasiu.OriginalMarkedFamilyMatrix

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Small matrix-normalization boundaries, with no quotient
expressions: source columns at equal moduli, target columns reduced using
genuine higher torsion, and the resulting literal mod-three marking. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM
namespace StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
variable (H : OriginalPrescribedDrinfeldAlgebra R j)
local instance outerMatrixNormalizationUpperLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
variable (M : ℕ) [NeZero M] (hJM : j.val=M)
variable (PJ : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
local notation "W" => originalStageNativeCurve R H
local notation "G" => projectiveCommGroupScheme W
local notation "A" => originalStageNativeFirst R H
local notation "B" => originalStageNativeSecond R H
local notation "Pnum" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hJM.symm) (ZMod M)) PJ

/-- Equal-modulus normalization preserves literal source matrix columns. -/
theorem originalScalarPaddedOuterMatrix_source_first :
    (G).matrixFirstSection (𝟙 _) A B (Units.val Pnum) =
      (G).matrixFirstSection (𝟙 _) A B PJ.val := by
  exact (G).matrixFirstSection_equalModulus (𝟙 _) hJM A B PJ.val

theorem originalScalarPaddedOuterMatrix_source_second :
    (G).matrixSecondSection (𝟙 _) A B (Units.val Pnum) =
      (G).matrixSecondSection (𝟙 _) A B PJ.val := by
  exact (G).matrixSecondSection_equalModulus (𝟙 _) hJM A B PJ.val

end StandardModularUniversalProjectiveCurve

namespace OriginalMarkedFamily
variable {T : Type} [CommRing T]
variable (J : OriginalMarkedFamily T)
variable {n m : ℕ} [NeZero n] [NeZero m] (hnm : n∣m)
variable (Qfull : Matrix.GeneralLinearGroup (Fin 2) (ZMod m))
variable (Qi : Matrix.GeneralLinearGroup (Fin 2) (ZMod n))
variable (hred : Matrix.GeneralLinearGroup.map (ZMod.castHom hnm (ZMod n)) Qfull=Qi)
variable (U V : SchemeHomOver (𝟙 (Spec (.of T))) J.family.hom)
variable (hU : (schemeHomOverToOverHom U)^n=1)
variable (hV : (schemeHomOverToOverHom V)^n=1)
local notation "G" => J.family.toCommGroupSchemeOver

include hred hU hV in
 theorem outerMatrixNormalization_first :
    (G).matrixFirstSection (𝟙 _) U V Qfull.val =
      (G).matrixFirstSection (𝟙 _) U V Qi.val := by
  have hv : Qfull.val.map (ZMod.castHom hnm (ZMod n))=Qi.val :=
    congrArg Units.val hred
  rw [(G).matrixFirstSection_reduction (𝟙 _) U V hU hV hnm, hv]

include hred hU hV in
 theorem outerMatrixNormalization_second :
    (G).matrixSecondSection (𝟙 _) U V Qfull.val =
      (G).matrixSecondSection (𝟙 _) U V Qi.val := by
  have hv : Qfull.val.map (ZMod.castHom hnm (ZMod n))=Qi.val :=
    congrArg Units.val hred
  rw [(G).matrixSecondSection_reduction (𝟙 _) U V hU hV hnm, hv]

variable (hthree : 3∣n)

include hred in
 theorem outerMatrixNormalization_modThree :
    Matrix.GeneralLinearGroup.map (ZMod.castHom (hthree.trans hnm) (ZMod 3)) Qfull =
      Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) Qi := by
  rw [← hred, ← Matrix.GeneralLinearGroup.map_comp_apply,
    ← Matrix.GeneralLinearGroup.map_comp, ZMod.castHom_comp]

include hred in
 theorem outerMatrixNormalization_markedFamily :
    J.matrix (Matrix.GeneralLinearGroup.map (ZMod.castHom (hthree.trans hnm) (ZMod 3)) Qfull) =
      J.matrix (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) Qi) := by
  exact congrArg (OriginalMarkedFamily.matrix J)
    (outerMatrixNormalization_modThree hnm Qfull Qi hred hthree)

end OriginalMarkedFamily
end VasiuICM
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedOuterMatrix_source_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedOuterMatrix_source_second
#print axioms VasiuICM.OriginalMarkedFamily.outerMatrixNormalization_first
#print axioms VasiuICM.OriginalMarkedFamily.outerMatrixNormalization_second
#print axioms VasiuICM.OriginalMarkedFamily.outerMatrixNormalization_modThree
#print axioms VasiuICM.OriginalMarkedFamily.outerMatrixNormalization_markedFamily
