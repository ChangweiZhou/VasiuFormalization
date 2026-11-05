import RequestProject.Reuse.RootsOfUnityDivisibilityInclusion
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry Polynomial VasiuICM
variable (R : Type uConsumer) [CommRing R] {m n : ℕ} (hmn : m ∣ n)
example : rootsUnityAlgebra R n →ₐ[R] rootsUnityAlgebra R m := rootsUnityInclusionAlgHom R hmn
example : rootsUnityInclusionAlgHom R hmn (AdjoinRoot.root ((X : R[X]) ^ n - 1)) =
    AdjoinRoot.root ((X : R[X]) ^ m - 1) := rootsUnityInclusionAlgHom_root R hmn
example : Function.Surjective (rootsUnityInclusionAlgHom R hmn) := rootsUnityInclusionAlgHom_surjective R hmn
example : rootsUnityInclusion R hmn ≫ rootsUnityStructure R n = rootsUnityStructure R m :=
  rootsUnityInclusion_over R hmn
example : IsClosedImmersion (rootsUnityInclusion R hmn) := rootsUnityInclusion_isClosedImmersion R hmn
variable [NeZero m] [NeZero n]
example : (rootsUnityCommGroupScheme R m).overObj ⟶ (rootsUnityCommGroupScheme R n).overObj :=
  rootsUnityInclusionOver R hmn
example (Y : Over (Spec (CommRingCat.of R))) (a : Y ⟶ (rootsUnityCommGroupScheme R m).overObj) :
    (rootsUnitySchemePointEquiv R n Y (a ≫ rootsUnityInclusionOver R hmn)).val.val =
      (rootsUnitySchemePointEquiv R m Y a).val.val := rootsUnityInclusion_point_value R hmn Y a
example : IsMonHom (rootsUnityInclusionOver R hmn) := rootsUnityInclusionOver_isMonHom R hmn
