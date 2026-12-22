import RequestProject.Vasiu.FilteredCubicInfinityRingReadback
import RequestProject.Vasiu.OpenSectionLiftScalar
import RequestProject.Vasiu.CubicChartStructuralConstants
import RequestProject.Vasiu.OriginalIdentityChartQuotient

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)

/-- Actual pulled-ideal equality kills both literal target coordinates under
original augmentation. Constants are computed from the SAME structural map. -/
theorem cubicChartTwo_augmentation_eq_infinity
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (g : A.carrier ⟶ HomogeneousCubicScheme (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6))
    (hover : g ≫ (homogeneousCubicSchemeι _ _ ≫ threeProjectiveSpaceOverAffine S) = A.hom)
    (U2 : A.carrier.affineOpens) (hU2 : A.one ⁻¹ᵁ U2.1 = ⊤)
    (γ : U2.1.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2)))
    (hγ : γ ≫ homogeneousCubicChartToScheme _ _ 2 = U2.1.ι ≫ g)
    (hI : (homogeneousCubicIdentityChartIdeal
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6)).map
      (cubicChartOriginalSectionMap U2.1 _ _ 2 γ) = A.one.ker.ideal U2) :
    (IdentityChart.augmentationRingHom A.one U2 ⟨⊤,isAffineOpen_top S⟩ hU2).comp
      (cubicChartOriginalSectionMap U2.1 _ _ 2 γ) =
      filteredCubicInfinityCoefficientMap S a1 a2 a3 a4 a6 := by
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  let f := cubicChartOriginalSectionMap U2.1 F hF 2 γ
  let ε := IdentityChart.augmentationRingHom A.one U2 ⟨⊤,isAffineOpen_top S⟩ hU2
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  have hk : RingHom.ker ε = A.one.ker.ideal U2 :=
    IdentityChart.augmentationRingHom_ker A.one U2 ⟨⊤,isAffineOpen_top S⟩ hU2
  have hz (i : Fin 3) (hi : i = 0 ∨ i = 1) :
      ε (f (homogeneousCubicChartCoordinate F hF 2 i)) = 0 := by
    have hm : homogeneousCubicChartCoordinate F hF 2 i ∈
        homogeneousCubicIdentityChartIdeal F hF := by
      rcases hi with rfl | rfl <;> apply Ideal.subset_span <;>
        simp [homogeneousCubicIdentityChartIdeal]
    have hf := Ideal.mem_map_of_mem f hm
    rw [hI,← hk] at hf
    exact hf
  apply filteredCubicChartTwo_ringHom_ext a1 a2 a3 a4 a6
  · intro r
    change ε (f (homogeneousCubicChartConstants F hF 2 r)) = _
    rw [filteredCubicInfinityCoefficientMap_constant]
    have hc := DFunLike.congr_fun
      (cubicChartOriginalSectionMap_comp_constants A.hom U2.1 F hF 2 g hover γ hγ) r
    change f (homogeneousCubicChartConstants F hF 2 r) = _ at hc
    rw [hc]
    exact IdentityChart.augmentationRingHom_structureMap A.hom A.one
      A.toCommGroupSchemeOver.one_hom U2 ⟨⊤,isAffineOpen_top S⟩ (by simp) hU2 r
  · change ε (f (homogeneousCubicChartCoordinate F hF 2 0)) = _
    rw [filteredCubicInfinityCoefficientMap_coordinate]
    exact hz 0 (Or.inl rfl)
  · change ε (f (homogeneousCubicChartCoordinate F hF 2 1)) = _
    rw [filteredCubicInfinityCoefficientMap_coordinate]
    exact hz 1 (Or.inr rfl)

/-- The SAME original identity morphism is the canonical infinity SECTION,
not merely the same underlying point. No model isomorphism is assumed. -/
theorem one_comp_cubic_eq_infinity_of_pulled_identity_ideal
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (g : A.carrier ⟶ HomogeneousCubicScheme (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6))
    (hover : g ≫ (homogeneousCubicSchemeι _ _ ≫ threeProjectiveSpaceOverAffine S) = A.hom)
    (U2 : A.carrier.affineOpens) (hU2 : A.one ⁻¹ᵁ U2.1 = ⊤)
    (γ : U2.1.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2)))
    (hγ : γ ≫ homogeneousCubicChartToScheme _ _ 2 = U2.1.ι ≫ g)
    (hI : (homogeneousCubicIdentityChartIdeal
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6)).map
      (cubicChartOriginalSectionMap U2.1 _ _ 2 γ) = A.one.ker.ideal U2) :
    A.one ≫ g = filteredCubicInfinity S a1 a2 a3 a4 a6 := by
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  have hrange : Set.range A.one.base ⊆ Set.range U2.1.ι.base := by
    rintro _ ⟨s,rfl⟩
    have hs : A.one s ∈ U2.1 := by
      change s ∈ A.one ⁻¹ᵁ U2.1
      rw [hU2]
      trivial
    exact ⟨⟨A.one s,hs⟩,rfl⟩
  let eU := IsOpenImmersion.lift U2.1.ι A.one hrange
  have heU : eU ≫ U2.1.ι = A.one := IsOpenImmersion.lift_fac _ _ _
  have hring := A.cubicChartTwo_augmentation_eq_infinity a1 a2 a3 a4 a6
    g hover U2 hU2 γ hγ hI
  have hnative : eU ≫ γ = filteredCubicInfinityChart S a1 a2 a3 a4 a6 := by
    apply ext_of_isAffine
    apply (cancel_epi (Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF 2))).inv).mp
    rw [Scheme.Hom.comp_appTop,open_lift_appTop_eq_augmentation A.one U2 hU2 eU heU]
    apply CommRingCat.hom_ext
    exact hring
  rw [← heU,Category.assoc,← hγ,← Category.assoc,hnative]
  rfl

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.cubicChartTwo_augmentation_eq_infinity
#print axioms VasiuICM.AbelianSchemeCore.one_comp_cubic_eq_infinity_of_pulled_identity_ideal
