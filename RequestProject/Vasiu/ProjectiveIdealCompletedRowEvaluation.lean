import RequestProject.Vasiu.CoefficientCompletionCochainEvaluation
import RequestProject.Vasiu.ProjectiveIdealInitialShortExact

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] quotientCommRing quotientAlgebra quotientModule quotientTermModule
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (m : ℕ) (d : Fin m → ℕ) (F : Fin m → MvPolynomial (Fin N) R)
variable (hF : ∀ a, (F a).IsHomogeneous (d a))
variable (himage : ∀ (J : Finset (Fin N)) (hJ : J.Nonempty) (y : partialLaurentWeightComponent N J R 0),
  y ∈ projectiveIdealLaurentOverlap N J R I hJ ↔
    y ∈ LinearMap.range (partialLaurentAugmentationDegreeMap N J R
      (fun a => (d a : ℤ)) F (fun a => hF a) 0))

variable (J : Ideal R)

/-- Coordinate evaluation on the SAME original projective ideal row. The
finite-level target is deliberately only a short complex: its left map need
not be monic. -/
def projectiveIdealCompletedInitialRowEvaluation (a : ℕ) :
    (projectiveIdealInitialShortComplex N R I m d F hF himage).map
      ((coefficientCompletionUnderlyingFunctor R J).mapHomologicalComplex (ComplexShape.up ℕ)) ⟶
    (projectiveIdealInitialShortComplex N R I m d F hF himage).map
      ((coefficientAdicQuotientFunctor R J a).mapHomologicalComplex (ComplexShape.up ℕ)) :=
  (projectiveIdealInitialShortComplex N R I m d F hF himage).mapNatTrans
    ((coefficientCompletionEvaluation R J a).mapHomologicalComplex (ComplexShape.up ℕ))

/-- Literal original quotient-row coordinate on every ordered Cech degree. -/
@[simp] theorem projectiveIdealCompletedInitialRowEvaluation_quotient_apply
    (a q : ℕ)
    (x : (coefficientCompletedUnderlyingCochainComplex R J
      (projectiveIdealInitialShortComplex N R I m d F hF himage).X₃).X q) :
    ((projectiveIdealCompletedInitialRowEvaluation N R I m d F hF himage J a).τ₃.f q) x =
      x.val a := rfl

end VasiuICM
#print axioms VasiuICM.projectiveIdealCompletedInitialRowEvaluation
#print axioms VasiuICM.projectiveIdealCompletedInitialRowEvaluation_quotient_apply
