import RequestProject.Vasiu.HomogeneousCubicOverlapCoefficientMap
import RequestProject.Vasiu.HomogeneousCubicActualOverlap
import RequestProject.Vasiu.HomogeneousCubicAffineOpenCover
import RequestProject.Vasiu.CommonOverlapCompositionReceiver

/-! The actual scalar coefficient morphism of global cubics, glued from the
literal quotient-chart coefficient maps and their proved overlap squares. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R S : Type u} [CommRing R] [CommRing S]
    (ρ : R →+* S) (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)

def homogeneousCubicCoefficientChart (j : Fin 3) :
    Spec (.of (HomogeneousCubicChartRing (MvPolynomial.map ρ F) (hF.map ρ) j)) ⟶
      HomogeneousCubicScheme F hF :=
  Spec.map (CommRingCat.ofHom (homogeneousCubicChartCoefficientMap ρ F hF j)) ≫
    homogeneousCubicChartToScheme F hF j

theorem homogeneousCubicCoefficientChart_overlap (i j : Fin 3) :
    Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientLeft
      (MvPolynomial.map ρ F) (hF.map ρ) i j)) ≫ homogeneousCubicCoefficientChart ρ F hF i =
    Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientRight
      (MvPolynomial.map ρ F) (hF.map ρ) i j)) ≫ homogeneousCubicCoefficientChart ρ F hF j := by
  have hl := congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (homogeneousCubicOverlapCoefficientMap_left ρ F hF i j)
  have hr := congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (homogeneousCubicOverlapCoefficientMap_right ρ F hF i j)
  simp only [CommRingCat.ofHom_comp,Spec.map_comp] at hl hr
  exact compatible_of_common_overlap _ _ _ _ _ _ _ _ _ hl hr
    (homogeneousCubicOverlapToScheme_comm F hF i j)

theorem homogeneousCubicCoefficientChart_compatible (i j : Fin 3) :
    pullback.fst (homogeneousCubicChartToScheme (MvPolynomial.map ρ F) (hF.map ρ) i)
      (homogeneousCubicChartToScheme (MvPolynomial.map ρ F) (hF.map ρ) j) ≫
        homogeneousCubicCoefficientChart ρ F hF i =
    pullback.snd _ _ ≫ homogeneousCubicCoefficientChart ρ F hF j := by
  let H := homogeneousCubicOverlapToScheme_isPullback
    (MvPolynomial.map ρ F) (hF.map ρ) i j
  apply (cancel_epi H.isoPullback.hom).mp
  simp only [← Category.assoc,H.isoPullback_hom_fst,H.isoPullback_hom_snd]
  exact homogeneousCubicCoefficientChart_overlap ρ F hF i j

def homogeneousCubicCoefficientMap :
    HomogeneousCubicScheme (MvPolynomial.map ρ F) (hF.map ρ) ⟶ HomogeneousCubicScheme F hF :=
  (homogeneousCubicAffineOpenCover (MvPolynomial.map ρ F) (hF.map ρ)).openCover.glueMorphisms
    (homogeneousCubicCoefficientChart ρ F hF) (homogeneousCubicCoefficientChart_compatible ρ F hF)

@[reassoc] theorem homogeneousCubicCoefficientMap_chart (j : Fin 3) :
    homogeneousCubicChartToScheme (MvPolynomial.map ρ F) (hF.map ρ) j ≫
      homogeneousCubicCoefficientMap ρ F hF =
        Spec.map (CommRingCat.ofHom (homogeneousCubicChartCoefficientMap ρ F hF j)) ≫
          homogeneousCubicChartToScheme F hF j :=
  (homogeneousCubicAffineOpenCover (MvPolynomial.map ρ F) (hF.map ρ)).openCover.ι_glueMorphisms _ _ j

end VasiuICM
#print axioms VasiuICM.homogeneousCubicCoefficientChart_compatible
#print axioms VasiuICM.homogeneousCubicCoefficientMap
#print axioms VasiuICM.homogeneousCubicCoefficientMap_chart
