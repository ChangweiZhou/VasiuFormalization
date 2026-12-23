import RequestProject.Vasiu.OriginalClassifierPointMatrixCombinations

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore OriginalMarkedFamily
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
local instance classifierPointMatrixReadbacksGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance classifierPointMatrixReadbacksLevel : NeZero i.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) i.two_le)⟩
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T) (φ : D.carrier →ₐ[R] T)
variable (hc : Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom) =
  Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageCoefficientMap R D)
  (hthree : 3 ∣ i.val) (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
  (U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
  (hU : (classifierProjectedSection R M U).val = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.first.val)
  (hV : (classifierProjectedSection R M V).val = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.second.val)
include hc hU hV

theorem classifierPoint_matrix_first :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageMatrixMap R D hthree B) ≫ D.first.val =
      (classifierProjectedSection R (M.matrix (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) B))
        (M.family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) U V B.val)).val := by
  rw [Category.assoc,(originalStageMatrixMap_spec R D hthree B).2.1]
  exact (classifierPoint_matrix_projectedLinComb R D M φ hc
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) B)
    U V D.first D.second hU hV (B.val 0 0).val (B.val 1 0).val).symm

theorem classifierPoint_matrix_second :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageMatrixMap R D hthree B) ≫ D.second.val =
      (classifierProjectedSection R (M.matrix (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) B))
        (M.family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) U V B.val)).val := by
  rw [Category.assoc,(originalStageMatrixMap_spec R D hthree B).2.2]
  exact (classifierPoint_matrix_projectedLinComb R D M φ hc
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) B)
    U V D.first D.second hU hV (B.val 0 1).val (B.val 1 1).val).symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPoint_matrix_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPoint_matrix_second
