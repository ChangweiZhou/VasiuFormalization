import RequestProject.Vasiu.ProjectiveFormalFreeFiniteFunctionQuotient
import RequestProject.Vasiu.ProjectiveFormalFreeTopReductionDiagram

/-! Native positive-top homology commutes with each coefficient quotient,
via the actual reduction map. This is a finite-level comparison and its
transition square, not H of the completed complex. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R) (q : ℕ) (n : ℤ)

def orderedLaurentPositiveTopHomologyCoefficientEquiv (a : ℕ) :
    (((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)) ⧸
      (I ^ a • (⊤ : Submodule R
        ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1))))) ≃ₗ[R]
      (orderedLaurentWeightReducedCochainComplex R (q+2) n I a).homology (q+1) := by
  let E := negativeLaurentWeights (q+2) n
  letI : Fintype E := (negativeLaurentWeights_finite (q+2) n).fintype
  let e := orderedLaurentPositiveTopHomologyFiniteCoordinates R q n
  have hm : (I ^ a • (⊤ : Submodule R
      ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)))).map e.toLinearMap =
      I ^ a • (⊤ : Submodule R (E → R)) := by
    rw [Submodule.map_smul'',Submodule.map_top,e.range]
  exact (Submodule.Quotient.equiv _ _ e hm).trans
    ((finiteFunctionCoefficientQuotientEquiv R E (I ^ a)).trans
      (orderedLaurentReducedPositiveTopFiniteCoordinates R I a q n).symm)

theorem orderedLaurentPositiveTopHomologyCoefficientEquiv_mk
    (a : ℕ) (x : (orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)) :
    orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n a (Submodule.Quotient.mk x) =
      orderedLaurentNativeHomologyReduction R I (q+2) n a (q+1) x := by
  apply (orderedLaurentReducedPositiveTopFiniteCoordinates R I a q n).injective
  let E := negativeLaurentWeights (q+2) n
  letI : Fintype E := (negativeLaurentWeights_finite (q+2) n).fintype
  change (orderedLaurentReducedPositiveTopFiniteCoordinates R I a q n)
    ((orderedLaurentReducedPositiveTopFiniteCoordinates R I a q n).symm
      (finiteFunctionCoefficientQuotientEquiv R E (I ^ a)
        (Submodule.Quotient.mk (orderedLaurentPositiveTopHomologyFiniteCoordinates R q n x)))) = _
  rw [LinearEquiv.apply_symm_apply]
  funext e
  rw [finiteFunctionCoefficientQuotientEquiv_mk]
  exact (orderedLaurentNativePositiveTopReduction_coordinates R I a q n x e).symm

theorem orderedLaurentPositiveTopHomologyCoefficientEquiv_transition
    {a b : ℕ} (hab : a ≤ b)
    (x : ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)) ⧸
      (I ^ b • (⊤ : Submodule R
        ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1))))) :
    HomologicalComplex.homologyMap
      (orderedLaurentNativeReducedTransition R I (q+2) n hab) (q+1)
      (orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n b x) =
    orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n a
      (Submodule.factorPow I
        ((orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)) hab x) := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro y
  change HomologicalComplex.homologyMap
    (orderedLaurentNativeReducedTransition R I (q+2) n hab) (q+1)
    (orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n b (Submodule.Quotient.mk y)) =
      orderedLaurentPositiveTopHomologyCoefficientEquiv R I q n a (Submodule.Quotient.mk y)
  rw [orderedLaurentPositiveTopHomologyCoefficientEquiv_mk,
    orderedLaurentPositiveTopHomologyCoefficientEquiv_mk]
  exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp
    (orderedLaurentNativeHomologyReduction_transition R I (q+2) n hab (q+1))) y

end VasiuICM
#print axioms VasiuICM.orderedLaurentPositiveTopHomologyCoefficientEquiv_mk
#print axioms VasiuICM.orderedLaurentPositiveTopHomologyCoefficientEquiv_transition
