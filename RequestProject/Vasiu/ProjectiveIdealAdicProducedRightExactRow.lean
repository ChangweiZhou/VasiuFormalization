import RequestProject.Vasiu.CoefficientAdicShortComplexRightExact
import RequestProject.Vasiu.ProjectiveIdealInitialShortExact
import RequestProject.Vasiu.ProjectiveIdealProducedFinAugmentation

/-! The ORIGINAL projective ideal's actual image/free/quotient row remains
right exact modulo every coefficient ideal power. Its homogeneous matrix
and row exactness are produced, not assumed. Source injectivity modulo a
power is NOT asserted; separate uniform transition control handles defects. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

theorem projectiveIdeal_exists_adic_rightExact_initial_row (J : Ideal R) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (F : Fin m → MvPolynomial (Fin N) R)
      (hF : ∀ a, (F a).IsHomogeneous (d a))
      (himage : ∀ (K : Finset (Fin N)) (hK : K.Nonempty)
        (y : partialLaurentWeightComponent N K R 0),
        y ∈ projectiveIdealLaurentOverlap N K R I hK ↔
          y ∈ LinearMap.range (partialLaurentAugmentationDegreeMap N K R
            (fun a => (d a : ℤ)) F (fun a => hF a) 0)),
      ∀ n, let S := projectiveIdealInitialShortComplex N R I m d F hF himage
      let Q := (coefficientAdicQuotientFunctor R J n).mapHomologicalComplex (ComplexShape.up ℕ)
      (S.map Q).Exact ∧ ∀ q, Function.Surjective ((S.map Q).g.f q) := by
  obtain ⟨m,d,F,hF,hgen,himage⟩ :=
    projectiveIdeal_exists_fin_laurent_augmentation_presentations N R I
  refine ⟨m,d,F,hF,himage,?_⟩
  intro n
  exact coefficientAdic_cochain_shortComplex_rightExact R J n
    (projectiveIdealInitialShortComplex N R I m d F hF himage)
    (projectiveIdealInitialShortComplex_shortExact N R I m d F hF himage)

end VasiuICM
#print axioms VasiuICM.projectiveIdeal_exists_adic_rightExact_initial_row
