import RequestProject.Vasiu.CoefficientCompletionCochainFunctor
import RequestProject.Vasiu.ProjectiveIdealCompletedInitialRow

/-! The ORIGINAL produced projective-ideal image/free/quotient row becomes
an actual native short exact sequence of completed complexes. The proof
uses its proved degreewise controlled completion, not finiteness of Laurent
terms or a comparison of completed cohomology. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

theorem projectiveIdeal_exists_completed_shortExact_initial_complex (J : Ideal R) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (F : Fin m → MvPolynomial (Fin N) R)
      (hF : ∀ a, (F a).IsHomogeneous (d a))
      (himage : ∀ (K : Finset (Fin N)) (hK : K.Nonempty)
        (y : partialLaurentWeightComponent N K R 0),
        y ∈ projectiveIdealLaurentOverlap N K R I hK ↔
          y ∈ LinearMap.range (partialLaurentAugmentationDegreeMap N K R
            (fun a => (d a : ℤ)) F (fun a => hF a) 0)),
      ((projectiveIdealInitialShortComplex N R I m d F hF himage).map
        ((coefficientCompletionFunctor R J).mapHomologicalComplex (ComplexShape.up ℕ))).ShortExact := by
  obtain ⟨m,d,F,hF,himage,hdegree⟩ :=
    projectiveIdeal_exists_completed_exact_initial_row N R I J
  refine ⟨m,d,F,hF,himage,?_⟩
  exact coefficientCompletion_shortExact_of_degreewise_exact R J
    (projectiveIdealInitialShortComplex N R I m d F hF himage) hdegree

end VasiuICM
#print axioms VasiuICM.projectiveIdeal_exists_completed_shortExact_initial_complex
