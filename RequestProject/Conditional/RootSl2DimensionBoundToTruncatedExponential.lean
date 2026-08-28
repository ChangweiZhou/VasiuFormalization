import RequestProject.Conditional.RootSl2GenericFiberNilpotence
import RequestProject.Verified.EndomorphismNilpotenceDescent
import RequestProject.Conditional.RootOneParameterBaseChange

/-!
# Root-sl₂ dimension bounds to integral root-vector exponentials

This file gives the source-facing constructor for Proposition
`prop:lie-recovery`, §3.2 of `Vasiu_integral_models_streamlined.tex`.  An
integral root-vector endomorphism is extended first to the fraction field and
then to a characteristic-zero field where an explicit irreducible `sl₂`
decomposition is available.  The dimension bound gives nilpotence there;
faithful field extension and torsion-free lattice descent return the integral
equality used by the already verified truncated-exponential API.
-/

namespace VasiuICM

universe uR uK uΩ uM uL

namespace RootVectorNilpotenceData

/-- **Root-`sl₂` dimension-bound constructor for Proposition
`prop:lie-recovery`, §3.2.**  The inputs separately expose the integral
Chevalley root-vector operator, the representation and irreducible
decomposition after a characteristic-zero field extension, the dimension
bound contained in `D`, and the equality identifying the twice-extended
integral operator with the `sl₂` raising action.  Nilpotence is derived first
on the decomposition, then over the fraction field, and finally on the
integral torsion-free lattice. -/
noncomputable def of_rootSl2DimensionBound
    (R : Type uR) (K : Type uK) (Ω : Type uΩ) (M : Type uM) (L : Type uL)
    [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [CharZero Ω] [Algebra K Ω]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    [LieRing L] [LieAlgebra Ω L]
    [LieRingModule L (TensorProduct K Ω (TensorProduct R K M))]
    [LieModule Ω L (TensorProduct K Ω (TensorProduct R K M))]
    (classification : IrreducibleRootSl2Nilpotence)
    (p : ℕ) (hp : Nat.Prime p)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M)
    (D : RootSl2DecompositionData Ω L (TensorProduct K Ω (TensorProduct R K M)))
    (hpD : D.p = p)
    (action_eq : LinearMap.baseChange Ω (LinearMap.baseChange K X) =
      LieModule.toEnd Ω L (TensorProduct K Ω (TensorProduct R K M)) D.e) :
    RootVectorNilpotenceData R M where
  p := p
  pPrime := hp
  factorialUnits := hfac
  rootVector := X
  rootVector_pow_p := by
    apply endomorphism_pow_eq_zero_of_fractionField
      (R := R) (K := K) (M := M) X p
    apply endomorphism_pow_eq_zero_of_faithfullyFlat
      (R := K) (A := Ω) (M := TensorProduct R K M)
    rw [action_eq, ← hpD]
    exact D.raising_pow_eq_zero classification

/-- **Integral one-parameter law obtained from the root-`sl₂` dimension bound
in Proposition `prop:lie-recovery`, §3.2.**  This corollary connects the
source-facing constructor directly to the verified truncated-exponential
multiplication theorem. -/
theorem rootOneParameter_add_of_rootSl2DimensionBound
    (R : Type uR) (K : Type uK) (Ω : Type uΩ) (M : Type uM) (L : Type uL)
    [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [CharZero Ω] [Algebra K Ω]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    [LieRing L] [LieAlgebra Ω L]
    [LieRingModule L (TensorProduct K Ω (TensorProduct R K M))]
    [LieModule Ω L (TensorProduct K Ω (TensorProduct R K M))]
    (classification : IrreducibleRootSl2Nilpotence)
    (p : ℕ) (hp : Nat.Prime p)
    (hfac : ∀ i < p, IsUnit ((i.factorial : ℕ) : R))
    (X : Module.End R M)
    (D : RootSl2DecompositionData Ω L (TensorProduct K Ω (TensorProduct R K M)))
    (hpD : D.p = p)
    (action_eq : LinearMap.baseChange Ω (LinearMap.baseChange K X) =
      LieModule.toEnd Ω L (TensorProduct K Ω (TensorProduct R K M)) D.e)
    (s t : R) :
    (of_rootSl2DimensionBound R K Ω M L classification p hp hfac X D hpD action_eq).rootOneParameter R M s *
        (of_rootSl2DimensionBound R K Ω M L classification p hp hfac X D hpD action_eq).rootOneParameter R M t =
      (of_rootSl2DimensionBound R K Ω M L classification p hp hfac X D hpD action_eq).rootOneParameter R M (s + t) :=
  rootOneParameter_add R M
    (of_rootSl2DimensionBound R K Ω M L classification p hp hfac X D hpD action_eq) s t

end RootVectorNilpotenceData
end VasiuICM

#print axioms VasiuICM.RootVectorNilpotenceData.of_rootSl2DimensionBound
#print axioms VasiuICM.RootVectorNilpotenceData.rootOneParameter_add_of_rootSl2DimensionBound
