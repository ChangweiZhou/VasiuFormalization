import RequestProject.Scratch.SGA3RootBigCellOverclaim

/-!
# Reductive-overlap recovery in corrected AE.3

This file assembles the completed normalized-root-family comparison with the
exact standard SGA 3 big-cell endpoint.  Torus recovery is passed as the output
of the easy- or mixed-range cones; root-family equality is proved internally.
-/

namespace VasiuICM

universe uR uN

variable {R : Type uR} [CommRing R]
variable {n : Type uN} [Fintype n] [DecidableEq n]

/-- **Corrected AE.3 reduced-overlap equality.**  Given the recovered common
represented maximal torus, the common integral Lie root matrices and actual
Chevalley formulas imply equality of every positive and negative root subgroup
functor.  The exact SGA 3 big-cell theorem then identifies the two represented
reductive overlap groups. -/
theorem ae3_reducedOverlap_groups_equal
    (D : AE3NormalizedRootRecoveryData p s R n)
    (B : SGA3RootBigCellInterface
      (∀ α, AE3NormalizedRootRecoveryData.RootSubgroupFunctorEq D α))
    (_commonTorusRecovered : Nonempty B.CommonTorus)
    (hopen₁ : B.IsOpenImmersion₁) (hopen₂ : B.IsOpenImmersion₂)
    (hdense₁ : B.SchematicallyDense₁) (hdense₂ : B.SchematicallyDense₂) :
    B.Group₁ = B.Group₂ := by
  let hroot : ∀ α, AE3NormalizedRootRecoveryData.RootSubgroupFunctorEq D α :=
    fun α => D.normalizedRootSubgroupFunctors_equal α
  apply B.group_ext_of_common_schematicallyDense_open hroot hopen₁ hopen₂ hdense₁ hdense₂
  rfl

end VasiuICM

#print axioms VasiuICM.ae3_reducedOverlap_groups_equal
