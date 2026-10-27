import RequestProject.Vasiu.IdentityChartAugmentation
import Mathlib.AlgebraicGeometry.AffineScheme

/-! The actual original chart coefficient map and section augmentation give
literal Spec/fromSpec squares. No tensor-model or section comparison premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.IdentityChart
variable {X S : Scheme.{u}}

theorem structureMap_Spec_fromSpec (p : X ⟶ S)
    (U : X.affineOpens) (V : S.affineOpens) (hUV : U.1 ≤ p ⁻¹ᵁ V.1) :
    Spec.map (CommRingCat.ofHom (structureMap p U V hUV)) ≫ V.2.fromSpec =
      U.2.fromSpec ≫ p := by
  exact IsAffineOpen.SpecMap_appLE_fromSpec p V.2 U.2 hUV

theorem augmentationRingHom_Spec_fromSpec (e : S ⟶ X)
    (U : X.affineOpens) (V : S.affineOpens) (hpre : e ⁻¹ᵁ U.1 = V.1) :
    Spec.map (CommRingCat.ofHom (augmentationRingHom e U V hpre)) ≫ U.2.fromSpec =
      V.2.fromSpec ≫ e := by
  change Spec.map (e.appLE U.1 V.1 (le_of_eq hpre.symm)) ≫ U.2.fromSpec = _
  exact IsAffineOpen.SpecMap_appLE_fromSpec e U.2 V.2 (le_of_eq hpre.symm)

theorem augmentation_Spec_fromSpec (p : X ⟶ S) (e : S ⟶ X) (he : e ≫ p = 𝟙 S)
    (U : X.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ p ⁻¹ᵁ V.1) (hpre : e ⁻¹ᵁ U.1 = V.1) :
    letI := coefficientAlgebra p U V hUV
    Spec.map (CommRingCat.ofHom (augmentation p e he U V hUV hpre).toRingHom) ≫
      U.2.fromSpec = V.2.fromSpec ≫ e := by
  exact augmentationRingHom_Spec_fromSpec e U V hpre
end VasiuICM.IdentityChart
#print axioms VasiuICM.IdentityChart.structureMap_Spec_fromSpec
#print axioms VasiuICM.IdentityChart.augmentation_Spec_fromSpec
