import RequestProject.Vasiu.ProjectiveAdicImageCochainFunctorApplication
import RequestProject.Vasiu.CoefficientAdicImageKernelControl

/-! Actual image-row coefficient-adic kernel defects are killed by a uniform
high-to-low transition in every degree of the SAME original Cech complexes.
This is termwise control, not inverse-limit/cohomology exactness. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (N : ℕ)
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem orderedLaurentAdicImageInclusion_kernel_transition_zero
    (I : Ideal R) (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ q x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d q →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e q) :
    ∃ c : ℕ, ∀ (q : ℤ) (m n : ℕ)
      (z : (orderedLaurentAdicImageCochainComplex R N d e f hf q I (n+c)).X m),
      (orderedLaurentAdicImageInclusion R N d e f hf q I (n+c)).f m z = 0 →
      (orderedLaurentAdicImageTransition R N d e f hf q I (Nat.le_add_right n c)).f m z = 0 := by
  obtain ⟨c,hc⟩ := orderedLaurentShiftedMatrixTerm_uniform_adic_lift R N I d e f hf
  refine ⟨c,?_⟩
  intro q m n z hz
  exact coefficientAdic_image_kernel_transition_zero R I
    (ModuleCat.of R (OrderedLaurentShiftedTerm R N d q (m+1)))
    (ModuleCat.of R (OrderedLaurentShiftedTerm R N e q (m+1)))
    (ModuleCat.ofHom (orderedLaurentShiftedMatrixTerm R N d e f hf q (m+1)))
    (Nat.le_add_right n c) (hc q (m+1) n) z hz

end VasiuICM
#print axioms VasiuICM.orderedLaurentAdicImageInclusion_kernel_transition_zero
