import RequestProject.Vasiu.OriginalClassifierPointMatrixCoefficient
import RequestProject.Vasiu.OriginalClassifierPointMatrixReadbacks
import Mathlib.Algebra.Algebra.Rat

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Morphism-form matrix readbacks over the unchanged rational ground.
The affine algebra map is recovered from the actual Spec morphism; rational
scalar compatibility follows from uniqueness, not an additional premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable {i : UnitDrinfeldLevel ℚ} (D : OriginalPrescribedDrinfeldAlgebra ℚ i)
local instance rationalClassifierMatrixGround : Algebra ℚ D.carrier := outgoingSourceGroundAlgebra ℚ D
variable (M : OriginalMarkedFamily ℂ)
  (f : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of D.carrier))
  (U V : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) M.family.hom)
  (hc : f ≫ D.baseMap = Spec.map (CommRingCat.ofHom (classifierAlgHom ℚ M).toRingHom))
  (hU : f ≫ D.first.val = (classifierProjectedSection ℚ M U).val)
  (hV : f ≫ D.second.val = (classifierProjectedSection ℚ M V).val)
  (hthree : 3 ∣ i.val) (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
include hc hU hV

theorem originalRationalClassifierPoint_matrix_spec :
    let L := M.matrix (Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) B)
    letI : NeZero i.val := ⟨by have := i.two_le; omega⟩
    (f ≫ originalStageMatrixMap ℚ D hthree B) ≫ D.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom ℚ L).toRingHom) ∧
    (f ≫ originalStageMatrixMap ℚ D hthree B) ≫ D.first.val =
      (classifierProjectedSection ℚ L
        (M.family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) U V B.val)).val ∧
    (f ≫ originalStageMatrixMap ℚ D hthree B) ≫ D.second.val =
      (classifierProjectedSection ℚ L
        (M.family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) U V B.val)).val := by
  letI : NeZero i.val := ⟨by have := i.two_le; omega⟩
  let φ : D.carrier →ₐ[ℚ] ℂ :=
    { (Spec.preimage f).hom with commutes' := fun r => RingHom.map_rat_algebraMap _ r }
  have hφ : Spec.map (CommRingCat.ofHom φ.toRingHom)=f := Spec.map_preimage f
  have hc' : Spec.map (CommRingCat.ofHom (classifierAlgHom ℚ M).toRingHom) =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageCoefficientMap ℚ D := by
    rw [hφ]
    exact hc.symm.trans (congrArg (fun a => f ≫ a) D.baseMap_eq_spec)
  have hU' : (classifierProjectedSection ℚ M U).val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.first.val := by rw [hφ]; exact hU.symm
  have hV' : (classifierProjectedSection ℚ M V).val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.second.val := by rw [hφ]; exact hV.symm
  have h0 := classifierPoint_matrix_coefficient ℚ D M φ hc' hthree B
  have h1 := classifierPoint_matrix_first ℚ D M φ hc' hthree B U V hU' hV'
  have h2 := classifierPoint_matrix_second ℚ D M φ hc' hthree B U V hU' hV'
  rw [hφ] at h0 h1 h2
  exact ⟨h0,h1,h2⟩
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalRationalClassifierPoint_matrix_spec
