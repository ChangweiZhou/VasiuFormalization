import RequestProject.Reuse.RootsOfUnityAffineGeometry
noncomputable section
universe uConsumer vConsumer
open CategoryTheory AlgebraicGeometry Polynomial VasiuICM
variable (R : Type uConsumer) [CommRing R]
example (n : ℕ) : AdjoinRoot.root ((X : R[X]) ^ n - 1) ^ n = 1 := rootsUnityAlgebra_root_pow R n
example (B : Type vConsumer) [CommRing B] [Algebra R B] (n : ℕ) :
    (rootsUnityAlgebra R n →ₐ[R] B) ≃ {x : B // x ^ n = 1} := rootsUnityAlgebraHomEquiv R B n
example (B : Type vConsumer) [CommRing B] [Algebra R B] (n : ℕ)
    (q : rootsUnityAlgebra R n →ₐ[R] B) :
    (rootsUnityAlgebraHomEquiv R B n q).val = q (AdjoinRoot.root ((X : R[X]) ^ n - 1)) := rfl
example (B : Type vConsumer) [CommRing B] [Algebra R B] (n : ℕ) (x : {x : B // x ^ n = 1}) :
    (rootsUnityAlgebraHomEquiv R B n).symm x (AdjoinRoot.root ((X : R[X]) ^ n - 1)) = x.val :=
  rootsUnityAlgebraHomEquiv_symm_root R B n x
example (n : ℕ) (hn : n ≠ 0) :
    Module.Free R (rootsUnityAlgebra R n) ∧ Module.Finite R (rootsUnityAlgebra R n) ∧
      IsFinite (rootsUnityStructure R n) ∧ Flat (rootsUnityStructure R n) ∧
      LocallyOfFinitePresentation (rootsUnityStructure R n) :=
  rootsUnityStructure_finite_flat_lfp R n hn
example (p r : ℕ) (hp : p ≠ 0) :
    IsFinite (rootsUnityStructure R (p ^ r)) ∧ Flat (rootsUnityStructure R (p ^ r)) ∧
      LocallyOfFinitePresentation (rootsUnityStructure R (p ^ r)) :=
  (rootsUnityStructure_finite_flat_lfp R (p ^ r) (pow_ne_zero r hp)).2.2
