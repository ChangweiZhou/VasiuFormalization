import RequestProject.Conditional.RootSl2DimensionBoundToTruncatedExponential
import RequestProject.Verified.RootMatrixOneParameter

/-!
# Root-sl₂ construction of a closed matrix one-parameter subgroup

This file connects the root-`sl₂` nilpotence constructor to the matrix result
for the sentence in Proposition `prop:lie-recovery`, §3.2 of
`Vasiu_integral_models_streamlined.tex`.  A caller supplies a finite basis and
the primitive coordinate data; nilpotence is still derived from the root-`sl₂`
dimension bound.
-/

namespace VasiuICM

universe uR uK uΩ uM uL uN

/-- **Based root-`sl₂` closed one-parameter conclusion for Proposition
`prop:lie-recovery`, §3.2.**  The root operator's matrix is formed from the
caller's basis.  Its `p`-nilpotence comes from
`RootVectorNilpotenceData.of_rootSl2DimensionBound`, not from the caller. -/
theorem rootSl2_closedOneParameter
    (R : Type uR) (K : Type uK) (Ω : Type uΩ) (M : Type uM) (L : Type uL)
    (n : Type uN)
    [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [CharZero Ω] [Algebra K Ω]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    [Fintype n] [DecidableEq n]
    [LieRing L] [LieAlgebra Ω L]
    [LieRingModule L (TensorProduct K Ω (TensorProduct R K M))]
    [LieModule Ω L (TensorProduct K Ω (TensorProduct R K M))]
    (classification : IrreducibleRootSl2Nilpotence.{uΩ, uL, max (max uK uM) uΩ})
    (p : ℕ) (hp : Nat.Prime p) (hp2 : 2 ≤ p)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M) (b : Module.Basis n R M)
    (D : RootSl2DecompositionData Ω L (TensorProduct K Ω (TensorProduct R K M)))
    (hpD : D.p = p)
    (action_eq : LinearMap.baseChange Ω (LinearMap.baseChange K X) =
      LieModule.toEnd Ω L (TensorProduct K Ω (TensorProduct R K M)) D.e)
    (coordinate : RootCoordinateData (LinearMap.toMatrix b b X) p)
    (affine : RootMatrixAffineClosedImmersionInterface)
    (openFactor : RootMatrixOpenFactorizationInterface affine) :
    openFactor.ClosedInGL
      (rootMatrixOneParameter_natural (Nat.zero_lt_of_lt hp2) hfac
        (LinearMap.toMatrix b b X)
        (by
          change ((LinearMap.toMatrixAlgEquiv b) X) ^ p = 0
          rw [← map_pow]
          let N := RootVectorNilpotenceData.of_rootSl2DimensionBound R K Ω M L
            classification p hp hfac X D hpD action_eq
          simpa using! congrArg (LinearMap.toMatrixAlgEquiv b) N.rootVector_pow_p))
      (rootMatrixCoordinatePullback hfac (LinearMap.toMatrix b b X)) := by
  let N := RootVectorNilpotenceData.of_rootSl2DimensionBound R K Ω M L
    classification p hp hfac X D hpD action_eq
  have hmatrix : (LinearMap.toMatrix b b X) ^ p = 0 := by
    change ((LinearMap.toMatrixAlgEquiv b) X) ^ p = 0
    rw [← map_pow]
    simpa using! congrArg (LinearMap.toMatrixAlgEquiv b) N.rootVector_pow_p
  exact rootMatrixOneParameter_closedImmersion affine openFactor hp2 hfac
    (LinearMap.toMatrix b b X) hmatrix coordinate

end VasiuICM

#print axioms VasiuICM.rootSl2_closedOneParameter
