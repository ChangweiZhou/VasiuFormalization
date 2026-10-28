import RequestProject.Vasiu.ProjectiveIdealAdicProducedRightExactRow
import RequestProject.Vasiu.ProjectiveAdicImageCochainKernelControl

/-! For the ORIGINAL projective ideal sheaf, one produced homogeneous
presentation gives right-exact actual coefficient-adic rows and a uniform
high-to-low transition killing every left-kernel defect. This is an explicit
degreewise pro-exactness ingredient, not a cohomology inverse-limit theorem. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

theorem projectiveIdeal_exists_adic_initial_row_uniform_kernel_control (J : Ideal R) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (F : Fin m → MvPolynomial (Fin N) R)
      (hF : ∀ a, (F a).IsHomogeneous (d a))
      (himage : ∀ (K : Finset (Fin N)) (hK : K.Nonempty)
        (y : partialLaurentWeightComponent N K R 0),
        y ∈ projectiveIdealLaurentOverlap N K R I hK ↔
          y ∈ LinearMap.range (partialLaurentAugmentationDegreeMap N K R
            (fun a => (d a : ℤ)) F (fun a => hF a) 0)),
      let S := projectiveIdealInitialShortComplex N R I m d F hF himage
      (∀ n,
        let Q := (coefficientAdicQuotientFunctor R J n).mapHomologicalComplex (ComplexShape.up ℕ)
        (S.map Q).Exact ∧ ∀ q, Function.Surjective ((S.map Q).g.f q)) ∧
      ∃ c : ℕ, ∀ (n q : ℕ)
        (z : (coefficientAdicCochainQuotient R J S.X₁ (n+c)).X q),
        (((coefficientAdicQuotientFunctor R J (n+c)).mapHomologicalComplex
          (ComplexShape.up ℕ)).map S.f).f q z = 0 →
        (coefficientAdicCochainTransition R J S.X₁ (Nat.le_add_right n c)).f q z = 0 := by
  obtain ⟨m,d,F,hF,himage,hright⟩ :=
    projectiveIdeal_exists_adic_rightExact_initial_row N R I J
  refine ⟨m,d,F,hF,himage,hright,?_⟩
  obtain ⟨c,hc⟩ := orderedLaurentAdicImageInclusion_kernel_transition_zero R N J
    (fun a => (d a : ℤ)) (fun _ : Unit => 0)
    (polynomialFiniteAugmentationMatrix R N m F)
    (polynomialFiniteAugmentationMatrix_homogeneous R N m (fun a => (d a : ℤ)) F
      (fun a => hF a))
  refine ⟨c,?_⟩
  intro n q z hz
  exact hc 0 q n z hz

end VasiuICM
#print axioms VasiuICM.projectiveIdeal_exists_adic_initial_row_uniform_kernel_control
