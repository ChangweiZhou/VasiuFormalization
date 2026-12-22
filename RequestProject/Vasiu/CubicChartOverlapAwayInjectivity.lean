import RequestProject.Vasiu.AwayMapInjectiveOfIsoRestriction
import RequestProject.Vasiu.CartesianChartOverlapIsIso
import RequestProject.Vasiu.HomogeneousCubicChartBasicOpen
import RequestProject.Vasiu.CubicChartCoordinateIdealPullback

/-! The literal original chart-two coefficient map is injective away from
its zero coordinate, because that restriction is the SAME map's chart-zero
isomorphism pulled back along the actual target overlap. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Transport literal localization injectivity through an injective coefficient map. -/
theorem awayMap_injective_comp_of_injective
    {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    (θ : R →+* B) (σ : B →+* C) (hσ : Function.Injective σ) (r : R)
    (hθ : Function.Injective (Localization.awayMap θ r)) :
    Function.Injective (Localization.awayMap (σ.comp θ) r) := by
  rw [Localization.awayMap_injective_iff] at hθ ⊢
  intro a ha
  apply hθ a
  apply hσ
  simpa only [RingHom.comp_apply,map_zero] using! ha

theorem cubicChartOriginalSectionMap_away_zero_injective
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (g : X ⟶ HomogeneousCubicScheme F hF)
    (C : X.Opens) (U2 : X.affineOpens)
    (γ0 : C.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF 0)))
    (γ2 : U2.1.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF 2)))
    [IsIso γ0]
    (H0 : IsPullback γ0 C.ι (homogeneousCubicChartToScheme F hF 0) g)
    (H2 : IsPullback γ2 U2.1.ι (homogeneousCubicChartToScheme F hF 2) g) :
    Function.Injective (Localization.awayMap
      (cubicChartOriginalSectionMap U2.1 F hF 2 γ2)
      (homogeneousCubicChartCoordinate F hF 2 0)) := by
  let v := homogeneousCubicChartCoordinate F hF 2 0
  let W : (Spec (.of (HomogeneousCubicChartRing F hF 2))).Opens :=
    PrimeSpectrum.basicOpen v
  have hW : ∀ p ∈ W, homogeneousCubicChartToScheme F hF 2 p ∈
      (homogeneousCubicChartToScheme F hF 0).opensRange := by
    intro p hp
    rw [homogeneousCubicChartToScheme_opensRange]
    change p ∈ homogeneousCubicChartToScheme F hF 2 ⁻¹ᵁ
      (homogeneousCubicSchemeι F hF ⁻¹ᵁ Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X 0))
    rw [homogeneousCubicChartToScheme_preimage_coordinate_open]
    exact hp
  letI : IsAffine U2.1.toScheme := U2.2
  letI : IsIso (γ2 ∣_ W) :=
    isIso_on_overlap_of_cartesian_charts g
      (homogeneousCubicChartToScheme F hF 0) (homogeneousCubicChartToScheme F hF 2)
      C.ι U2.1.ι γ0 γ2 H0 H2 W hW
  have hs := away_nativeCoefficientMap_injective_of_isoRestriction γ2 v
  have hσ : Function.Injective (openRestrictionCoefficientIso U2.1).hom.hom :=
    (openRestrictionCoefficientIso U2.1).commRingCatIsoToRingEquiv.injective
  have ht := awayMap_injective_comp_of_injective
    (((Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF 2))).inv ≫ γ2.appTop).hom)
    (openRestrictionCoefficientIso U2.1).hom.hom hσ v hs
  simpa only [cubicChartOriginalSectionMap,CommRingCat.hom_comp,RingHom.comp_assoc] using! ht

end VasiuICM
#print axioms VasiuICM.cubicChartOriginalSectionMap_away_zero_injective
