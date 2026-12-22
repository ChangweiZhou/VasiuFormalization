import RequestProject.Vasiu.StandardModularUniversalDrinfeldTower
import RequestProject.Vasiu.IntrinsicBasisPrescribedLowerRefinement
import RequestProject.Vasiu.IntegralUniversalIntrinsicDrinfeldBasis

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Refine the ORIGINAL chosen invertible-level representing algebra so its
lowered sections are the ORIGINAL universal level-three sections. No second
choice of the higher-level algebra is made. The cut has a finite algebra and
an all-scheme unique lifting property; nonemptiness and surjectivity are not
asserted. Divisibility by three is retained for the intended lower-level use. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem exists_originalDrinfeld_prescribedThree_refinement
    (i : UnitDrinfeldLevel R) (_hthree : 3 ∣ i.val) :
    let C := (universalDrinfeldPackage R i).B₀
    let G := (universalAbelianScheme R).toCommGroupSchemeOver
    let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C))
    let P := (universalDrinfeldPackage R i).univ.1.1
    let Q := (universalDrinfeldPackage R i).univ.1.2
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra C D) (_ : Module.Finite C D),
      let k := Spec.map (CommRingCat.ofHom (algebraMap C D))
      let PD := schemeHomOverComp k rfl P
      let QD := schemeHomOverComp k rfl Q
      G.IsDrinfeldBasisOver i.val (k ≫ t) PD QD ∧
      (G.toAnthropicRelativeGroupLaw.nsmul (k ≫ t) (i.val/3) PD).val =
        (k ≫ t) ≫ (universalIntrinsicFirst R).val ∧
      (G.toAnthropicRelativeGroupLaw.nsmul (k ≫ t) (i.val/3) QD).val =
        (k ≫ t) ≫ (universalIntrinsicSecond R).val ∧
      ∀ (Z : Scheme) (u : Z ⟶ Spec (CommRingCat.of C)),
        (u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t (i.val/3) P).val =
          (u ≫ t) ≫ (universalIntrinsicFirst R).val ∧
         u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t (i.val/3) Q).val =
          (u ≫ t) ≫ (universalIntrinsicSecond R).val) ↔
        ∃! l : Z ⟶ Spec (CommRingCat.of D), l ≫ k = u := by
  let C := (universalDrinfeldPackage R i).B₀
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C))
  let P := (universalDrinfeldPackage R i).univ.1.1
  let Q := (universalDrinfeldPackage R i).univ.1.2
  have hb : G.IsDrinfeldBasisOver i.val t P Q :=
    (universalDrinfeldPackage R i).univ.2
  letI : IsSeparated G.hom := inferInstance
  exact G.exists_finiteAlgebra_prescribedLowerBasis C t i.val (i.val/3) P Q hb
    (universalIntrinsicFirst R) (universalIntrinsicSecond R)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.exists_originalDrinfeld_prescribedThree_refinement
