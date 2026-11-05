import RequestProject.Reuse.RootsOfUnityCoordinateBasis
noncomputable section
universe uConsumer
open Polynomial VasiuICM
variable (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n]
example : PowerBasis R (rootsUnityAlgebra R n) := rootsUnityCoordinatePowerBasis R n
example : (rootsUnityCoordinatePowerBasis R n).gen = AdjoinRoot.root ((X : R[X]) ^ n - 1) :=
  rootsUnityCoordinatePowerBasis_gen R n
variable [Nontrivial R]
example : (rootsUnityCoordinatePowerBasis R n).dim = n := rootsUnityCoordinatePowerBasis_dim R n
example : Module.Basis (Fin n) R (rootsUnityAlgebra R n) := rootsUnityCoordinateBasis R n
example (i : Fin n) : rootsUnityCoordinateBasis R n i =
    AdjoinRoot.root ((X : R[X]) ^ n - 1) ^ (i : ℕ) := rootsUnityCoordinateBasis_apply R n i
example : Module.finrank R (rootsUnityAlgebra R n) = n := rootsUnityAlgebra_finrank R n
example (p r : ℕ) [NeZero p] : Module.finrank R (rootsUnityAlgebra R (p ^ r)) = p ^ r :=
  rootsUnityAlgebra_primePower_finrank R p r
