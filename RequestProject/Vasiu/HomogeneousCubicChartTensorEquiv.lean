import RequestProject.Vasiu.HomogeneousCubicChartTensorMaps

/-! Genuine scalar-basechange equivalence of every actual homogeneous cubic
quotient chart, with the original coefficient map retained literally. -/
noncomputable section
universe u v
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
  (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3)

theorem homogeneousCubicChartTensorInverse_coefficient (x : HomogeneousCubicChartRing F hF j) :
    homogeneousCubicChartTensorInverse S F hF j
      (homogeneousCubicChartCoefficientMap (algebraMap R S) F hF j x) = 1 ⊗ₜ[R] x := by
  let T := S ⊗[R] HomogeneousCubicChartRing F hF j
  let inv := homogeneousCubicChartTensorInverse S F hF j
  let inc : HomogeneousCubicChartRing F hF j →ₐ[R] T := Algebra.TensorProduct.includeRight
  have h : inv.toRingHom.comp (homogeneousCubicChartCoefficientMap (algebraMap R S) F hF j) =
      inc.toRingHom := by
    apply homogeneousCubicChart_ringHom_ext F hF j
    · intro r
      simp only [RingHom.comp_apply,homogeneousCubicChartCoefficientMap_constant]
      change inv (algebraMap S _ (algebraMap R S r)) = inc (algebraMap R _ r)
      rw [inv.commutes,inc.commutes]
      exact (IsScalarTower.algebraMap_apply R S T r).symm
    · intro i
      simp only [RingHom.comp_apply,homogeneousCubicChartCoefficientMap_coordinate]
      exact homogeneousCubicChartTensorInverse_coordinate S F hF j i
  exact DFunLike.congr_fun h x

theorem homogeneousCubicChartTensor_leftInverse :
    Function.LeftInverse (homogeneousCubicChartTensorInverse S F hF j)
      (homogeneousCubicChartTensorForward S F hF j) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s x =>
    rw [homogeneousCubicChartTensorForward_tmul,map_mul,
      homogeneousCubicChartTensorInverse_coefficient]
    change (homogeneousCubicChartTensorInverse S F hF j)
      (algebraMap S _ s) * (1 ⊗ₜ[R] x) = s ⊗ₜ[R] x
    rw [(homogeneousCubicChartTensorInverse S F hF j).commutes,
      Algebra.TensorProduct.algebraMap_apply,Algebra.TensorProduct.tmul_mul_tmul]
    simp only [Algebra.algebraMap_self,mul_one,one_mul,RingHom.id_apply]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem homogeneousCubicChartTensor_rightInverse :
    Function.RightInverse (homogeneousCubicChartTensorInverse S F hF j)
      (homogeneousCubicChartTensorForward S F hF j) := by
  let fw := homogeneousCubicChartTensorForward S F hF j
  let inv := homogeneousCubicChartTensorInverse S F hF j
  have h : fw.toRingHom.comp inv.toRingHom = RingHom.id _ := by
    apply homogeneousCubicChart_ringHom_ext (MvPolynomial.map (algebraMap R S) F)
      (hF.map (algebraMap R S)) j
    · intro s
      change fw (inv (algebraMap S _ s)) = algebraMap S _ s
      rw [inv.commutes,fw.commutes]
    · intro i
      change homogeneousCubicChartTensorForward S F hF j
        (homogeneousCubicChartTensorInverse S F hF j
          (homogeneousCubicChartCoordinate _ _ j i)) = homogeneousCubicChartCoordinate _ _ j i
      rw [homogeneousCubicChartTensorInverse_coordinate,
        homogeneousCubicChartTensorForward_tmul,homogeneousCubicChartCoefficientMap_coordinate,
        map_one,one_mul]
  intro y
  exact DFunLike.congr_fun h y

def homogeneousCubicChartTensorEquiv :
    S ⊗[R] HomogeneousCubicChartRing F hF j ≃ₐ[S]
      HomogeneousCubicChartRing (MvPolynomial.map (algebraMap R S) F)
        (hF.map (algebraMap R S)) j :=
  AlgEquiv.ofBijective (homogeneousCubicChartTensorForward S F hF j)
    ⟨(homogeneousCubicChartTensor_leftInverse S F hF j).injective,
      (homogeneousCubicChartTensor_rightInverse S F hF j).surjective⟩

theorem homogeneousCubicChartTensorEquiv_tmul (s : S) (x : HomogeneousCubicChartRing F hF j) :
    homogeneousCubicChartTensorEquiv S F hF j (s ⊗ₜ[R] x) =
      homogeneousCubicChartConstants (R := S) _ _ j s *
        homogeneousCubicChartCoefficientMap (algebraMap R S) F hF j x :=
  homogeneousCubicChartTensorForward_tmul S F hF j s x
end VasiuICM
#print axioms VasiuICM.homogeneousCubicChartTensorInverse_coefficient
#print axioms VasiuICM.homogeneousCubicChartTensor_leftInverse
#print axioms VasiuICM.homogeneousCubicChartTensor_rightInverse
#print axioms VasiuICM.homogeneousCubicChartTensorEquiv
#print axioms VasiuICM.homogeneousCubicChartTensorEquiv_tmul
