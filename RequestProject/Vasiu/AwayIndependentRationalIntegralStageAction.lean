import RequestProject.Vasiu.AwayRationalPrescribedDrinfeldDiagram
import RequestProject.Vasiu.AwayIntegralLevelOriginalResidues
import RequestProject.Vasiu.OriginalPrescribedStageMatrixCompatibility
import RequestProject.Vasiu.OriginalPrescribedStageMatrixIdentity
import RequestProject.Vasiu.OriginalPrescribedStageMatrixMultiplication

/-! Direct inverse-residue action on independently constructed rational moduli
stages. No integral-model generic comparison is used in any definition. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime)

 def awayIndependentRationalIntegralResidue (i : AwayRationalDrinfeldIndex p) :
    generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp) →*
      Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val) :=
  (awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime).comp
    (awayIntegralLevelMatrixHom p hp)

 theorem awayIndependentRationalIntegralResidue_reduce
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
    {i j : AwayRationalDrinfeldIndex p} (h : i ≤ j) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod i.val))
      (awayIndependentRationalIntegralResidue p hp j g) =
      awayIndependentRationalIntegralResidue p hp i g :=
  awayIntegralMatrixResidue_reduce p hp i.val j.val _ _ _ _ h
    (awayIntegralLevelMatrixHom p hp g)

 def awayIndependentRationalIntegralStageMap
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
    (i : AwayRationalDrinfeldIndex p) :
    Spec ((awayIndependentRationalRingDiagram p).obj i) ⟶
      Spec ((awayIndependentRationalRingDiagram p).obj i) :=
  originalStageMatrixMap ℚ
    (originalPrescribedDrinfeldAlgebra ℚ i.toRational.val i.toRational.property)
    i.three_dvd (awayIndependentRationalIntegralResidue p hp i g⁻¹)

 theorem awayIndependentRationalIntegralStageMap_compat
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
    {i j : AwayRationalDrinfeldIndex p} (h : i ≤ j) :
    awayIndependentRationalIntegralStageMap p hp g j ≫
      Spec.map ((awayIndependentRationalRingDiagram p).map (homOfLE h)) =
    Spec.map ((awayIndependentRationalRingDiagram p).map (homOfLE h)) ≫
      awayIndependentRationalIntegralStageMap p hp g i := by
  let D := originalPrescribedDrinfeldAlgebra ℚ i.toRational.val i.toRational.property
  let E := originalPrescribedDrinfeldAlgebra ℚ j.toRational.val j.toRational.property
  let tr := originalPrescribedDrinfeldTransition ℚ
    (show i.toRational.val ≤ j.toRational.val from h) i.three_dvd D E
  change originalStageMatrixMap ℚ E j.three_dvd
      (awayIndependentRationalIntegralResidue p hp j g⁻¹) ≫
      Spec.map (CommRingCat.ofHom tr.toRingHom) =
    Spec.map (CommRingCat.ofHom tr.toRingHom) ≫
      originalStageMatrixMap ℚ D i.three_dvd
        (awayIndependentRationalIntegralResidue p hp i g⁻¹)
  dsimp only [tr]

  rw [originalPrescribedDrinfeldTransition_spec]
  exact originalStageMatrixMap_transition ℚ h i.three_dvd
    (originalPrescribedDrinfeldAlgebra ℚ i.toRational.val i.toRational.property)
    (originalPrescribedDrinfeldAlgebra ℚ j.toRational.val j.toRational.property)
    (awayIndependentRationalIntegralResidue p hp i g⁻¹)
    (awayIndependentRationalIntegralResidue p hp j g⁻¹)
    (awayIndependentRationalIntegralResidue_reduce p hp g⁻¹ h)

 theorem awayIndependentRationalIntegralStageMap_one (i : AwayRationalDrinfeldIndex p) :
    awayIndependentRationalIntegralStageMap p hp 1 i = 𝟙 _ := by
  unfold awayIndependentRationalIntegralStageMap
  rw [inv_one, map_one]
  exact originalStageMatrixMap_one ℚ _ i.three_dvd

 theorem awayIndependentRationalIntegralStageMap_mul
    (g h : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
    (i : AwayRationalDrinfeldIndex p) :
    awayIndependentRationalIntegralStageMap p hp (g*h) i =
      awayIndependentRationalIntegralStageMap p hp h i ≫
        awayIndependentRationalIntegralStageMap p hp g i := by
  let D := originalPrescribedDrinfeldAlgebra ℚ i.toRational.val i.toRational.property
  let ρ : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp) →*
      Matrix.GeneralLinearGroup (Fin 2) (ZMod i.toRational.val.val) :=
    awayIndependentRationalIntegralResidue p hp i
  let A : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.toRational.val.val) := ρ h⁻¹
  let B : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.toRational.val.val) := ρ g⁻¹
  change originalStageMatrixMap ℚ D i.three_dvd (ρ (g*h)⁻¹) =
    originalStageMatrixMap ℚ D i.three_dvd A ≫ originalStageMatrixMap ℚ D i.three_dvd B
  have hr : ρ (g*h)⁻¹ = A*B := by
    dsimp only [A, B]
    rw [mul_inv_rev, map_mul]
  rw [hr]
  exact Eq.symm (originalStageMatrixMap_mul ℚ D i.three_dvd A B)

 theorem awayIndependentRationalIntegralStageMap_ground
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
    (i : AwayRationalDrinfeldIndex p) :
    awayIndependentRationalIntegralStageMap p hp g i ≫
      (originalPrescribedDrinfeldAlgebra ℚ i.toRational.val i.toRational.property).baseMap ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ (CoordinateRing ℚ))) =
    (originalPrescribedDrinfeldAlgebra ℚ i.toRational.val i.toRational.property).baseMap ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (CoordinateRing ℚ))) :=
  originalStageMatrixMap_ground ℚ _ i.three_dvd _
end VasiuICM
#print axioms VasiuICM.awayIndependentRationalIntegralStageMap
#print axioms VasiuICM.awayIndependentRationalIntegralStageMap_compat
#print axioms VasiuICM.awayIndependentRationalIntegralStageMap_mul
