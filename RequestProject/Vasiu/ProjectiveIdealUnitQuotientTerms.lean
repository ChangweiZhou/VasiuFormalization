import RequestProject.Vasiu.ProjectiveIdealOrderedQuotientMap
import RequestProject.Vasiu.OrderedLaurentUnitShiftedTerm

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

attribute [local instance] quotientCommRing quotientAlgebra quotientModule quotientTermModule

def projectiveIdealUnitQuotientTerm (q : ℕ) :
    OrderedLaurentShiftedTerm R N (fun _ : Unit => 0) 0 (q+1) →ₗ[R]
      ProjectiveIdealQuotientCechTerm N R I q :=
  (projectiveIdealOrderedQuotientMap N R I q).comp
    (orderedLaurentUnitShiftedTermEquiv R N 0 (q+1)).toLinearMap

theorem projectiveIdealUnitQuotientTerm_surjective (q : ℕ) :
    Function.Surjective (projectiveIdealUnitQuotientTerm N R I q) :=
  (projectiveIdealOrderedQuotientMap_surjective N R I q).comp
    (orderedLaurentUnitShiftedTermEquiv R N 0 (q+1)).surjective

theorem projectiveIdealUnitQuotientTerm_differential (q : ℕ)
    (s : OrderedLaurentShiftedTerm R N (fun _ : Unit => 0) 0 (q+1)) :
    projectiveIdealUnitQuotientTerm N R I (q+1)
      (orderedLaurentShiftedDifferential R N (fun _ : Unit => 0) 0 (q+1) s) =
      projectiveIdealQuotientCechDifferential N R I (projectiveIdealUnitQuotientTerm N R I q s) := by
  change projectiveIdealOrderedQuotientMap N R I (q+1)
    (orderedLaurentUnitShiftedTermEquiv R N 0 (q+2)
      (orderedLaurentShiftedDifferential R N (fun _ : Unit => 0) 0 (q+1) s)) = _
  rw [orderedLaurentUnitShiftedTermEquiv_differential]
  exact projectiveIdealOrderedQuotientMap_differential N R I q
    (orderedLaurentUnitShiftedTermEquiv R N 0 (q+1) s)

/-- The kernel is the image of the SAME localized original polynomial
augmentation matrix, with no replaced quotient or supplied exactness. -/
theorem projectiveIdealUnitQuotientTerm_ker_eq_range
    (m : ℕ) (d : Fin m → ℕ) (F : Fin m → MvPolynomial (Fin N) R)
    (hF : ∀ a, (F a).IsHomogeneous (d a))
    (himage : ∀ (J : Finset (Fin N)) (hJ : J.Nonempty) (y : partialLaurentWeightComponent N J R 0),
      y ∈ projectiveIdealLaurentOverlap N J R I hJ ↔
        y ∈ LinearMap.range (partialLaurentAugmentationDegreeMap N J R
          (fun a => (d a : ℤ)) F (fun a => hF a) 0)) (q : ℕ) :
    LinearMap.ker (projectiveIdealUnitQuotientTerm N R I q) =
      LinearMap.range (orderedLaurentShiftedMatrixTerm R N (fun a => (d a : ℤ)) (fun _ : Unit => 0)
        (polynomialFiniteAugmentationMatrix R N m F)
        (polynomialFiniteAugmentationMatrix_homogeneous R N m (fun a => (d a : ℤ)) F
          (fun a => hF a)) 0 (q+1)) := by
  classical
  ext s
  constructor
  · intro hs
    have hx : ∀ S : OrderedLaurentIndex N (q+1), ∃ x,
        partialLaurentAugmentationDegreeMap N (orderedLaurentCoordinateSet S) R
          (fun a => (d a : ℤ)) F (fun a => hF a) 0 x =
            partialLaurentUnitShiftedWeightEquiv R N (orderedLaurentCoordinateSet S) 0 (s S) := by
      intro S
      apply (himage _ (orderedLaurentCoordinateSet_nonempty S) _).mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact congrFun hs S
    choose x hx using hx
    refine ⟨x,?_⟩
    funext S
    apply (partialLaurentUnitShiftedWeightEquiv R N (orderedLaurentCoordinateSet S) 0).injective
    exact (orderedLaurentUnitAugmentation_comparison R N m (fun a => (d a : ℤ)) F
      (fun a => hF a) 0 (q+1) x S).trans (hx S)
  · rintro ⟨x,rfl⟩
    funext S
    change Ideal.Quotient.mk _
      (orderedLaurentUnitShiftedTermEquiv R N 0 (q+1)
        (orderedLaurentShiftedMatrixTerm R N (fun a => (d a : ℤ)) (fun _ : Unit => 0)
          (polynomialFiniteAugmentationMatrix R N m F)
          (polynomialFiniteAugmentationMatrix_homogeneous R N m (fun a => (d a : ℤ)) F
            (fun a => hF a)) 0 (q+1) x) S) = 0
    rw [orderedLaurentUnitAugmentation_comparison R N m (fun a => (d a : ℤ)) F
      (fun a => hF a) 0 (q+1) x S]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (himage _ (orderedLaurentCoordinateSet_nonempty S) _).mpr ⟨x S,rfl⟩

end VasiuICM
#print axioms VasiuICM.projectiveIdealUnitQuotientTerm_surjective
#print axioms VasiuICM.projectiveIdealUnitQuotientTerm_differential
#print axioms VasiuICM.projectiveIdealUnitQuotientTerm_ker_eq_range
