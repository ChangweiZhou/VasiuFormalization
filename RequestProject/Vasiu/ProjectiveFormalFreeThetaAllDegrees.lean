import RequestProject.Vasiu.ProjectiveFormalFreeThetaDegrees
import RequestProject.Vasiu.OrderedLaurentH0ThetaIsIso

/-! Actual all-degree single-weight tensor-to-completion comparison,
including the separately proved N=1/H0 boundary case. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (N : ℕ) (n : ℤ) (I : Ideal R)

theorem orderedLaurentTheta_homologyMap_isIso (hN : 0 < N) (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I (orderedLaurentWeightCochainComplex R N n)) k) :=
  orderedLaurentTheta_homologyMap_isIso_of_h0 R N n I
    (orderedLaurentH0Theta_isIso R N n I hN) k

end VasiuICM
#print axioms VasiuICM.orderedLaurentTheta_homologyMap_isIso
