import RequestProject.Vasiu.PolynomialSegreDoubleProductChart
import RequestProject.Vasiu.SpecTensorPullbackNaturality

/-! Both literal restriction maps of the actual tensor-chart intersection.
The overlap isomorphism is produced from actual open immersions; these
identities identify its projections with the original tensor ring maps. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra segreCoordinateChartAlgebra
  polynomialAwayCoefficientAlgebra
variable {R : Type u} [CommRing R] {σ τ : Type}

@[reassoc] theorem polynomialCoordinateOverlapLeft_chart (i i' : σ) :
    Spec.map (CommRingCat.ofHom (polynomialCoordinateOverlapLeftAlgHom (R := R) i i').toRingHom) ≫
      polynomialCoordinateChartInclusion (R := R) i =
        polynomialCoordinateDoubleChartInclusion (R := R) i i' := by
  exact Proj.SpecMap_awayMap_awayι
    (𝒜 := MvPolynomial.homogeneousSubmodule σ R)
    (f_deg := MvPolynomial.isHomogeneous_X R i) (hm := one_pos)
    (g_deg := MvPolynomial.isHomogeneous_X R i') (hx := rfl)

@[reassoc] theorem polynomialCoordinateOverlapRight_chart (i i' : σ) :
    Spec.map (CommRingCat.ofHom (polynomialCoordinateOverlapRightAlgHom (R := R) i i').toRingHom) ≫
      polynomialCoordinateChartInclusion (R := R) i' =
        polynomialCoordinateDoubleChartInclusion (R := R) i i' := by
  exact Proj.SpecMap_awayMap_awayι
    (𝒜 := MvPolynomial.homogeneousSubmodule σ R)
    (f_deg := MvPolynomial.isHomogeneous_X R i') (hm := one_pos)
    (g_deg := MvPolynomial.isHomogeneous_X R i) (hx := mul_comm _ _)

@[reassoc] theorem polynomialSegreOverlapLeft_chart (i i' : σ) (j j' : τ) :
    Spec.map (CommRingCat.ofHom (polynomialSegreOverlapLeft (R := R) i i' j j').toRingHom) ≫
      polynomialSegreProductChart (R := R) i j =
        polynomialSegreDoubleProductChart (R := R) i i' j j' := by
  unfold polynomialSegreOverlapLeft polynomialSegreProductChart polynomialSegreDoubleProductChart
  rw [← Category.assoc, pullbackSpecIso_inv_tensorMap_naturality, Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc,pullback.map,pullback.lift_fst,
      specAlgebraTensorPullbackMap_fst_assoc,polynomialCoordinateOverlapLeft_chart]
  · simp only [Category.assoc,pullback.map,pullback.lift_snd,
      specAlgebraTensorPullbackMap_snd_assoc,polynomialCoordinateOverlapLeft_chart]

@[reassoc] theorem polynomialSegreOverlapRight_chart (i i' : σ) (j j' : τ) :
    Spec.map (CommRingCat.ofHom (polynomialSegreOverlapRight (R := R) i i' j j').toRingHom) ≫
      polynomialSegreProductChart (R := R) i' j' =
        polynomialSegreDoubleProductChart (R := R) i i' j j' := by
  unfold polynomialSegreOverlapRight polynomialSegreProductChart polynomialSegreDoubleProductChart
  rw [← Category.assoc, pullbackSpecIso_inv_tensorMap_naturality, Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc,pullback.map,pullback.lift_fst,
      specAlgebraTensorPullbackMap_fst_assoc,polynomialCoordinateOverlapRight_chart]
  · simp only [Category.assoc,pullback.map,pullback.lift_snd,
      specAlgebraTensorPullbackMap_snd_assoc,polynomialCoordinateOverlapRight_chart]

@[reassoc] theorem polynomialSegreProductChartOverlapIso_hom_fst (i i' : σ) (j j' : τ) :
    (polynomialSegreProductChartOverlapIso (R := R) i i' j j').hom ≫
      Spec.map (CommRingCat.ofHom (polynomialSegreOverlapLeft (R := R) i i' j j').toRingHom) =
        pullback.fst _ _ := by
  apply (cancel_mono (polynomialSegreProductChart (R := R) i j)).mp
  rw [Category.assoc,polynomialSegreOverlapLeft_chart,
    polynomialSegreProductChartOverlapIso_hom_chart]

@[reassoc] theorem polynomialSegreProductChartOverlapIso_hom_snd (i i' : σ) (j j' : τ) :
    (polynomialSegreProductChartOverlapIso (R := R) i i' j j').hom ≫
      Spec.map (CommRingCat.ofHom (polynomialSegreOverlapRight (R := R) i i' j j').toRingHom) =
        pullback.snd _ _ := by
  apply (cancel_mono (polynomialSegreProductChart (R := R) i' j')).mp
  rw [Category.assoc,polynomialSegreOverlapRight_chart,
    polynomialSegreProductChartOverlapIso_hom_chart]
  exact pullback.condition

end VasiuICM
#print axioms VasiuICM.polynomialSegreOverlapLeft_chart
#print axioms VasiuICM.polynomialSegreOverlapRight_chart
#print axioms VasiuICM.polynomialSegreProductChartOverlapIso_hom_fst
#print axioms VasiuICM.polynomialSegreProductChartOverlapIso_hom_snd
