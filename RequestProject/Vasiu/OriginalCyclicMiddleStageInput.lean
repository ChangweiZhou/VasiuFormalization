import RequestProject.Vasiu.OriginalCyclicOutgoingMatrixPoint
import RequestProject.Vasiu.NativeCyclicMiddleMatrixNormalizedInput
import RequestProject.Vasiu.EqualModulusMatrixSectionReadback
import RequestProject.Vasiu.GeneralLinearResidueMapComposition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual outgoing-then-matrix maps produce the exact normalized middle
classifier and both original projected columns. Equal-index transport is
literal coefficient reduction, not dependent substitution of source data. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j k : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j) (E : OriginalPrescribedDrinfeldAlgebra R k)
local instance middleStageInputTokenNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance middleStageInputTokenNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance middleStageInputTokenGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance middleStageInputTokenGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hj : j.val=e*(3*(d*N))) (hk : k.val=3*(d*N))

variable (hthree : 3 ∣ k.val) (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod k.val))
local instance middleStageLevel : NeZero k.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) k.two_le)⟩
local notation "WD" => originalStageNativeCurve R D
local notation "AD" => originalStageNativeFirst R D
local notation "BD" => originalStageNativeSecond R D
local notation "huD" => originalStageNative_cyclicUpper_isUnit R D e (d*N) hj
local notation "hbD" => originalStageNative_cyclicUpper_basis R D e (d*N) hj
local notation "CN" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hk.symm) (ZMod (3*(d*N)))) C
local notation "M0" => originalCyclicOutgoingFamily R D e (d*N) he hj
local notation "U0" => originalCyclicOutgoingFirst R D e (d*N) he hj
local notation "V0" => originalCyclicOutgoingSecond R D e (d*N) he hj
local notation "G0" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family M0)
local notation "MC" => cyclicMiddleMatrixMarkedSource WD e d N he huD AD BD hbD CN
local notation "UC" => cyclicMiddleMatrixFirst WD e d N he huD AD BD hbD CN
local notation "VC" => cyclicMiddleMatrixSecond WD e d N he huD AD BD hbD CN
local notation "β" => originalCyclicOutgoingMatrixAlgebra R D e (d*N) he hj E hk hthree C
local notation "b" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom β))
local notation "BC3" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_mul_right 3 (d*N)) (ZMod 3)) CN

theorem originalMiddleStage_nativeCoefficient :
    b ≫ E.baseMap = Spec.map (CommRingCat.ofHom
      (OriginalMarkedFamily.classifierAlgHom R MC).toRingHom) := by
  rw [originalCyclicOutgoingMatrixAlgebra_spec]
  change _ = Spec.map (CommRingCat.ofHom (OriginalMarkedFamily.classifierAlgHom R
    (OriginalMarkedFamily.matrix M0 BC3)).toRingHom)
  rw [generalLinearResidueMap_comp (dvd_mul_right 3 (d*N)) (dvd_of_eq hk.symm) hthree C]
  exact (originalCyclicOutgoingMatrix_spec R D e (d*N) he hj E hk hthree C).1

theorem originalMiddleStage_projectedFirst :
    b ≫ E.first.val = (OriginalMarkedFamily.classifierProjectedSection R MC UC).val := by
  rw [originalCyclicOutgoingMatrixAlgebra_spec]
  change _ = (OriginalMarkedFamily.classifierProjectedSection R
    (OriginalMarkedFamily.matrix M0 BC3) ((G0).matrixFirstSection (𝟙 _) U0 V0 (CN).val)).val
  rw [generalLinearResidueMap_comp (dvd_mul_right 3 (d*N)) (dvd_of_eq hk.symm) hthree C]
  letI : NeZero k.val := ⟨by have := k.two_le; omega⟩
  have hcol := (G0).matrixFirstSection_equalModulus (𝟙 _) hk U0 V0 C.val
  change (G0).matrixFirstSection (𝟙 _) U0 V0 (CN).val = _ at hcol
  rw [hcol]
  exact (originalCyclicOutgoingMatrix_spec R D e (d*N) he hj E hk hthree C).2.1

theorem originalMiddleStage_projectedSecond :
    b ≫ E.second.val = (OriginalMarkedFamily.classifierProjectedSection R MC VC).val := by
  rw [originalCyclicOutgoingMatrixAlgebra_spec]
  change _ = (OriginalMarkedFamily.classifierProjectedSection R
    (OriginalMarkedFamily.matrix M0 BC3) ((G0).matrixSecondSection (𝟙 _) U0 V0 (CN).val)).val
  rw [generalLinearResidueMap_comp (dvd_mul_right 3 (d*N)) (dvd_of_eq hk.symm) hthree C]
  letI : NeZero k.val := ⟨by have := k.two_le; omega⟩
  have hcol := (G0).matrixSecondSection_equalModulus (𝟙 _) hk U0 V0 C.val
  change (G0).matrixSecondSection (𝟙 _) U0 V0 (CN).val = _ at hcol
  rw [hcol]
  exact (originalCyclicOutgoingMatrix_spec R D e (d*N) he hj E hk hthree C).2.2

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalMiddleStage_nativeCoefficient
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalMiddleStage_projectedFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalMiddleStage_projectedSecond
