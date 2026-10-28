import RequestProject.Vasiu.ThreeProjectiveCoordinateCover
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Actual standard projective chart inclusions are quasi-compact, supplying
the genuine hypothesis for finite ideal-sheaf gluing over any base ring. -/
instance threeProjectiveChart_ι_quasiCompact (R : Type u) [CommRing R] (j : Fin 3) :
    QuasiCompact (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.X j)).ι := by
  letI : IsAffine (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.X j)).toScheme :=
    Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X R j) (by decide : 0 < (1 : ℕ))
  infer_instance

end VasiuICM
#print axioms VasiuICM.threeProjectiveChart_ι_quasiCompact
