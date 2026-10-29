import RequestProject.Vasiu.RationalDeckUniversalOriginalComparison

/-! Exact equivariance of genuine original marked-family classification for
S: exchanging P and Q. No identification with the conjugated adelic D matrix. -/
noncomputable section
namespace VasiuICM.OriginalMarkedFamily
open StandardModularIntegralLevelThree StandardModularDeckInvolution
variable {T : Type} [CommRing T] [Algebra ℚ T]

theorem classifierAlgHom_universalPullback_swap (phi : CoordinateRing ℚ →ₐ[ℚ] T) :
    classifierAlgHom ℚ (universalPullbackFamily ℚ phi).swap = phi.comp sigmaAlg := by
  rw [← universalNativeFamily_baseChange ℚ phi,← baseChange_swap,
    classifierAlgHom_baseChange]
  exact congrArg (fun f => phi.comp f) classifierAlgHom_rationalNative_swap

theorem classifierAlgHom_swap (A : OriginalMarkedFamily T) :
    classifierAlgHom ℚ A.swap = (classifierAlgHom ℚ A).comp sigmaAlg := by
  have h : IsIsomorphic A (universalPullbackFamily ℚ (classifierAlgHom ℚ A)) :=
    (classifierAlgHom_eq_iff ℚ A _).1
      (classifierAlgHom_universalPullback ℚ (classifierAlgHom ℚ A)).symm
  calc
    _ = classifierAlgHom ℚ (universalPullbackFamily ℚ (classifierAlgHom ℚ A)).swap :=
      (classifierAlgHom_eq_iff ℚ _ _).2 (isIsomorphic_swap h)
    _ = _ := classifierAlgHom_universalPullback_swap (classifierAlgHom ℚ A)

theorem isoclassClassifier_swap (q : Isoclass T) :
    isoclassClassifier ℚ (isoclassSwap q) = (isoclassClassifier ℚ q).comp sigmaAlg := by
  refine Quotient.inductionOn q ?_
  intro A
  exact classifierAlgHom_swap A

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierAlgHom_swap
#print axioms VasiuICM.OriginalMarkedFamily.isoclassClassifier_swap
