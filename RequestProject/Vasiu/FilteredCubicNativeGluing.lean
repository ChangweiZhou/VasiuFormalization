import RequestProject.Vasiu.FilteredCubicNativeOverlapComparison
import RequestProject.Vasiu.FilteredCubicTwoChartOpenCover
import RequestProject.Vasiu.HomogeneousCubicActualOverlap

/-! The actual global map from the filtered cubic to the native projective
Weierstrass cubic, glued from the proved Z/Y chart equivalences. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open WeierstrassCubic WeierstrassCubicYChart
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R)
local notation "F" => filteredWeierstrassCubic a1 a2 a3 a4 a6
local notation "hF" => filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
local notation "W" => filteredAffineWeierstrassCurve a1 a2 a3 a4 a6
local notation "C" => filteredCubicTwoChartOpenCover a1 a2 a3 a4 a6

def filteredCubicNativeChartZeroMap :
    Spec (CommRingCat.of (HomogeneousCubicChartRing F hF 0)) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom
    (filteredCubicChartZeroEquivNativeZChart a1 a2 a3 a4 a6).symm.toRingHom) ≫
      Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide)

def filteredCubicNativeChartTwoMap :
    Spec (CommRingCat.of (HomogeneousCubicChartRing F hF 2)) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom
    (filteredCubicChartTwoEquivNativeYChart a1 a2 a3 a4 a6).symm.toRingHom) ≫
      Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide)

def filteredCubicNativeChartMap (i : Fin 2) : (C).X i ⟶ projectiveScheme W :=
  Fin.cases (filteredCubicNativeChartZeroMap a1 a2 a3 a4 a6)
    (Fin.cases (filteredCubicNativeChartTwoMap a1 a2 a3 a4 a6) (fun j => Fin.elim0 j)) i

theorem filteredCubicNativeChartMap_overlap :
    Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientLeft F hF 0 2)) ≫
      filteredCubicNativeChartMap a1 a2 a3 a4 a6 0 =
    Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientRight F hF 0 2)) ≫
      filteredCubicNativeChartMap a1 a2 a3 a4 a6 1 := by
  change Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientLeft F hF 0 2)) ≫
      filteredCubicNativeChartZeroMap a1 a2 a3 a4 a6 =
    Spec.map (CommRingCat.ofHom (homogeneousCubicOverlapQuotientRight F hF 0 2)) ≫
      filteredCubicNativeChartTwoMap a1 a2 a3 a4 a6
  simpa only [filteredCubicNativeChartZeroMap,filteredCubicNativeChartTwoMap,
    filteredCubicNativeOverlapZMap,filteredCubicNativeOverlapYMap,
    CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc] using
    filteredCubicNativeOverlap_spec_compatible a1 a2 a3 a4 a6

theorem filteredCubicNativeChartMap_compatible (i j : Fin 2) :
    pullback.fst ((C).f i) ((C).f j) ≫ filteredCubicNativeChartMap a1 a2 a3 a4 a6 i =
    pullback.snd ((C).f i) ((C).f j) ≫ filteredCubicNativeChartMap a1 a2 a3 a4 a6 j := by
  fin_cases i <;> fin_cases j
  · have h : pullback.fst ((C).f (0 : Fin 2)) ((C).f (0 : Fin 2)) = pullback.snd ((C).f (0 : Fin 2)) ((C).f (0 : Fin 2)) :=
      (cancel_mono ((C).f (0 : Fin 2))).mp pullback.condition
    exact congrArg (fun q => q ≫ filteredCubicNativeChartMap a1 a2 a3 a4 a6 (0 : Fin 2)) h
  · change pullback.fst (homogeneousCubicChartToScheme F hF 0)
        (homogeneousCubicChartToScheme F hF 2) ≫ filteredCubicNativeChartMap a1 a2 a3 a4 a6 0 =
      pullback.snd _ _ ≫ filteredCubicNativeChartMap a1 a2 a3 a4 a6 1
    let H := homogeneousCubicOverlapToScheme_isPullback F hF 0 2
    apply (cancel_epi H.isoPullback.hom).mp
    simp only [← Category.assoc,H.isoPullback_hom_fst,H.isoPullback_hom_snd]
    exact filteredCubicNativeChartMap_overlap a1 a2 a3 a4 a6
  · change pullback.fst (homogeneousCubicChartToScheme F hF 2)
        (homogeneousCubicChartToScheme F hF 0) ≫ filteredCubicNativeChartMap a1 a2 a3 a4 a6 1 =
      pullback.snd _ _ ≫ filteredCubicNativeChartMap a1 a2 a3 a4 a6 0
    let H := (homogeneousCubicOverlapToScheme_isPullback F hF 0 2).flip
    apply (cancel_epi H.isoPullback.hom).mp
    simp only [← Category.assoc,H.isoPullback_hom_fst,H.isoPullback_hom_snd]
    exact (filteredCubicNativeChartMap_overlap a1 a2 a3 a4 a6).symm
  · have h : pullback.fst ((C).f (1 : Fin 2)) ((C).f (1 : Fin 2)) = pullback.snd ((C).f (1 : Fin 2)) ((C).f (1 : Fin 2)) :=
      (cancel_mono ((C).f (1 : Fin 2))).mp pullback.condition
    exact congrArg (fun q => q ≫ filteredCubicNativeChartMap a1 a2 a3 a4 a6 (1 : Fin 2)) h

def filteredCubicToNativeProjective : HomogeneousCubicScheme F hF ⟶ projectiveScheme W :=
  (C).glueMorphisms (filteredCubicNativeChartMap a1 a2 a3 a4 a6)
    (filteredCubicNativeChartMap_compatible a1 a2 a3 a4 a6)

@[reassoc] theorem filteredCubicToNativeProjective_chart (i : Fin 2) :
    (C).f i ≫ filteredCubicToNativeProjective a1 a2 a3 a4 a6 =
      filteredCubicNativeChartMap a1 a2 a3 a4 a6 i :=
  (C).ι_glueMorphisms _ _ i

end VasiuICM
#print axioms VasiuICM.filteredCubicToNativeProjective
#print axioms VasiuICM.filteredCubicToNativeProjective_chart
