import RequestProject.Vasiu.HomogeneousCubicChartCoefficientMap
import RequestProject.Vasiu.HomogeneousCubicChartBasicOpen

/-! Exact inverse-image charts for a morphism with the actual coefficient
chart readbacks. This receiver will be applied to the produced glued map. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R S : Type u} [CommRing R] [CommRing S]
    (ρ : R →+* S) (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)

 theorem homogeneousCubicCoefficient_preimage_chart
    (f : HomogeneousCubicScheme (MvPolynomial.map ρ F) (hF.map ρ) ⟶ HomogeneousCubicScheme F hF)
    (hf : ∀ j, homogeneousCubicChartToScheme (MvPolynomial.map ρ F) (hF.map ρ) j ≫ f =
      Spec.map (CommRingCat.ofHom (homogeneousCubicChartCoefficientMap ρ F hF j)) ≫
        homogeneousCubicChartToScheme F hF j) (i : Fin 3) :
    f ⁻¹ᵁ (homogeneousCubicChartToScheme F hF i).opensRange =
      (homogeneousCubicChartToScheme (MvPolynomial.map ρ F) (hF.map ρ) i).opensRange := by
  have hchart (j : Fin 3) :
      homogeneousCubicChartToScheme (MvPolynomial.map ρ F) (hF.map ρ) j ⁻¹ᵁ
        (f ⁻¹ᵁ (homogeneousCubicChartToScheme F hF i).opensRange) =
      homogeneousCubicChartToScheme (MvPolynomial.map ρ F) (hF.map ρ) j ⁻¹ᵁ
        (homogeneousCubicChartToScheme (MvPolynomial.map ρ F) (hF.map ρ) i).opensRange := by
    rw [← Scheme.Hom.comp_preimage,hf,Scheme.Hom.comp_preimage,
      homogeneousCubicChartToScheme_opensRange,
      homogeneousCubicChartToScheme_preimage_coordinate_open,
      SpecMap_preimage_basicOpen]
    change PrimeSpectrum.basicOpen ((homogeneousCubicChartCoefficientMap ρ F hF j)
      (homogeneousCubicChartCoordinate F hF j i)) = _
    rw [homogeneousCubicChartCoefficientMap_coordinate,
      homogeneousCubicChartToScheme_opensRange,
      homogeneousCubicChartToScheme_preimage_coordinate_open]
  ext x
  have hx : x ∈ (⨆ j : Fin 3,
      (homogeneousCubicChartToScheme (MvPolynomial.map ρ F) (hF.map ρ) j).opensRange) := by
    rw [homogeneousCubicChartToScheme_cover]
    trivial
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  change x ∈ Set.range (homogeneousCubicChartToScheme (MvPolynomial.map ρ F) (hF.map ρ) j) at hj
  obtain ⟨y,rfl⟩ := hj
  exact (congrArg (fun U => y ∈ U) (hchart j)).to_iff

theorem homogeneousCubicCoefficient_chart_isPullback
    (f : HomogeneousCubicScheme (MvPolynomial.map ρ F) (hF.map ρ) ⟶ HomogeneousCubicScheme F hF)
    (hf : ∀ j, homogeneousCubicChartToScheme (MvPolynomial.map ρ F) (hF.map ρ) j ≫ f =
      Spec.map (CommRingCat.ofHom (homogeneousCubicChartCoefficientMap ρ F hF j)) ≫
        homogeneousCubicChartToScheme F hF j) (i : Fin 3) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (homogeneousCubicChartCoefficientMap ρ F hF i)))
      (homogeneousCubicChartToScheme (MvPolynomial.map ρ F) (hF.map ρ) i)
      (homogeneousCubicChartToScheme F hF i) f := by
  apply IsOpenImmersion.isPullback _ _ _ _ (hf i)
  exact homogeneousCubicCoefficient_preimage_chart ρ F hF f hf i

end VasiuICM
#print axioms VasiuICM.homogeneousCubicCoefficient_preimage_chart
#print axioms VasiuICM.homogeneousCubicCoefficient_chart_isPullback
