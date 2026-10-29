import RequestProject.Vasiu.UniversalThreePowerBasisAlgebraChoice
import RequestProject.Vasiu.IntrinsicBasisPrescribedLowerRefinement
import RequestProject.Vasiu.IntegralUniversalIntrinsicDrinfeldBasis

/-! The actual chosen higher-basis algebra is cut so its lowered sections
are the prescribed ORIGINAL universal level-three sections. This refines the
same universal family, and retains the complete intrinsic higher basis.
No claim of flatness, nonemptiness, or inverse-limit surjectivity is made. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem exists_prescribedThreePower_refinement (r : ℕ) :
    let C := threePowerBasisAlgebra R r
    let G := (universalAbelianScheme R).toCommGroupSchemeOver
    let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.carrier))
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra C.carrier D) (_ : Module.Finite C.carrier D),
      let k := Spec.map (CommRingCat.ofHom (algebraMap C.carrier D))
      let PD := schemeHomOverComp k rfl C.first
      let QD := schemeHomOverComp k rfl C.second
      G.IsDrinfeldBasisOver (3^(r+1)) (k ≫ t) PD QD ∧
      (G.toAnthropicRelativeGroupLaw.nsmul (k ≫ t) (3^r) PD).val =
        (k ≫ t) ≫ (universalIntrinsicFirst R).val ∧
      (G.toAnthropicRelativeGroupLaw.nsmul (k ≫ t) (3^r) QD).val =
        (k ≫ t) ≫ (universalIntrinsicSecond R).val ∧
      ∀ (Z : Scheme) (u : Z ⟶ Spec (CommRingCat.of C.carrier)),
        (u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t (3^r) C.first).val =
          (u ≫ t) ≫ (universalIntrinsicFirst R).val ∧
         u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t (3^r) C.second).val =
          (u ≫ t) ≫ (universalIntrinsicSecond R).val) ↔
        ∃! l : Z ⟶ Spec (CommRingCat.of D), l ≫ k = u := by
  let C := threePowerBasisAlgebra R r
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.carrier))
  letI : IsSeparated G.hom := inferInstance
  exact G.exists_finiteAlgebra_prescribedLowerBasis C.carrier t
    (3^(r+1)) (3^r) C.first C.second C.basis
    (universalIntrinsicFirst R) (universalIntrinsicSecond R)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.exists_prescribedThreePower_refinement
