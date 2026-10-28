import RequestProject.Vasiu.HomogeneousCubicChartTensorEquiv
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Every literal mapped-coefficient cubic chart is the genuine scalar
pullback of the original chart. The two maps are exactly the original
constants and coefficient map, not an unspecified tensor equivalence. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} (S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3)

theorem homogeneousCubicChartScalar_isPushout :
    IsPushout (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (homogeneousCubicChartConstants F hF j))
      (CommRingCat.ofHom (homogeneousCubicChartConstants
        (MvPolynomial.map (algebraMap R S) F) (hF.map _) j))
      (CommRingCat.ofHom (homogeneousCubicChartCoefficientMap (algebraMap R S) F hF j)) := by
  let E := homogeneousCubicChartTensorEquiv S F hF j
  refine (CommRingCat.isPushout_tensorProduct R S (HomogeneousCubicChartRing F hF j)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) E.toRingEquiv.toCommRingCatIso
    (by simp) (by simp; rfl) ?_ ?_
  · ext s
    change E (s ⊗ₜ[R] (1 : HomogeneousCubicChartRing F hF j)) = _
    rw [homogeneousCubicChartTensorEquiv_tmul,map_one,mul_one]
    rfl
  · ext x
    change E ((1 : S) ⊗ₜ[R] x) = _
    rw [homogeneousCubicChartTensorEquiv_tmul,map_one,one_mul]
    rfl

theorem homogeneousCubicChartScalar_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (homogeneousCubicChartConstants
        (MvPolynomial.map (algebraMap R S) F) (hF.map _) j)))
      (Spec.map (CommRingCat.ofHom (homogeneousCubicChartCoefficientMap (algebraMap R S) F hF j)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (homogeneousCubicChartConstants F hF j))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (homogeneousCubicChartScalar_isPushout S F hF j)

end VasiuICM
#print axioms VasiuICM.homogeneousCubicChartScalar_isPushout
#print axioms VasiuICM.homogeneousCubicChartScalar_isPullback
