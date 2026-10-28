import RequestProject.Vasiu.OrderedLaurentKernelThetaInduction

/-! Canonical theta on the actual image complex, using the proved kernel
comparison and actual completed kernel/free/image row. The free canonical
theta hypothesis remains explicit. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (N : ℕ) (I : Ideal R)
variable (hfree : ∀ (ι : Type) [Fintype ι] (d : ι → ℤ) (n : ℤ) (q : ℕ),
  IsIso (HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R I
    (orderedLaurentShiftedCochainComplex R N d n)) q))

include hfree

theorem orderedLaurentImage_theta_isIso
    {ι κ : Type} [Fintype ι] [Fintype κ] (d : ι → ℤ) (e : κ → ℤ)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
      f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
    (n : ℤ) (q : ℕ) :
    IsIso (HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R I
      (orderedLaurentImageCochainComplex R N d e f hf n)) q) := by
  let S := orderedLaurentImageShortComplex R N d e f hf n
  have hS := orderedLaurentImageShortComplex_shortExact R N d e f hf n
  have hSc := orderedLaurentImageShortComplex_completed_shortExact R N d e f hf n I
  letI : IsIso (HomologicalComplex.homologyMap
      (coefficientTensorCompletionRowMap R I S).τ₁ q) :=
    orderedLaurentKernel_theta_isIso R N I hfree d e f hf n q
  letI : IsIso (HomologicalComplex.homologyMap
      (coefficientTensorCompletionRowMap R I S).τ₂ q) := hfree ι d n q
  apply HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃
    (coefficientTensorCompletionRowMap R I S)
    (coefficientTensorCompletion_cochain_shortExact R I S hS) hSc q inferInstance inferInstance
  · intro j hj
    change q+1 = j at hj
    subst j
    exact orderedLaurentKernel_theta_isIso R N I hfree d e f hf n (q+1)
  · intro j hj
    change q+1 = j at hj
    subst j
    letI : IsIso (HomologicalComplex.homologyMap
        (coefficientTensorCompletionRowMap R I S).τ₂ (q+1)) := hfree ι d n (q+1)
    infer_instance

end VasiuICM
#print axioms VasiuICM.orderedLaurentImage_theta_isIso
