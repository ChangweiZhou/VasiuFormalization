import RequestProject.Vasiu.AdjointPointKernelScalarUnits
import RequestProject.Vasiu.AdjointExplicitFieldPointLift
import RequestProject.Vasiu.ModularRationalScalarHodgeAction

/-! The actual adjoint rational action on the modular Hodge domain is descended
from conjugation using the proved rational-point surjection and scalar kernel.
No action or comparison equivalence is supplied as an additional premise. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
open AffineGroupHopf ModularCurveShimura GL2Adjoint StandardModularHodgePeriod

local instance : MulAction (gl2.Points ℚ) HodgeDomain :=
  modularRationalHodgeDomain.rationalPointAction

private theorem adjoint_kernel_fixes_hodge :
    (Hom.pointsMap (A := ℚ) adjointQuotient).ker ≤
      (MulAction.toPermHom (gl2.Points ℚ) HodgeDomain).ker := by
  intro g hg
  obtain ⟨u, rfl⟩ := (adjointPoint_eq_one_iff_scalar ℚ g).mp hg
  apply Equiv.ext
  intro J
  change rationalConjugateHodgePoint (scalarPointHom ℚ u) J = J
  exact modularRationalScalarPoint_conjugate u J

/-- The descended action homomorphism, still acting on the actual Hodge carrier. -/
def adjointRationalHodgePerm : pgl2.Points ℚ →* Equiv.Perm HodgeDomain :=
  (Hom.pointsMap (A := ℚ) adjointQuotient).liftOfSurjective
    (adjointQuotient_fieldPoints_surjective (F := ℚ))
    ⟨MulAction.toPermHom (gl2.Points ℚ) HodgeDomain, adjoint_kernel_fixes_hodge⟩

theorem adjointRationalHodgePerm_quotient (g : gl2.Points ℚ) :
    adjointRationalHodgePerm (Hom.pointsMap adjointQuotient g) =
      MulAction.toPermHom (gl2.Points ℚ) HodgeDomain g := by
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- The rational adjoint Hodge domain with its produced, nontrivial action. -/
def adjointRationalHodgeDomain : RationalHodgeDomain pgl2 where
  carrier := HodgeDomain
  rationalPointAction := {
    smul := fun q J => adjointRationalHodgePerm q J
    one_smul := by
      intro J
      change adjointRationalHodgePerm 1 J = J
      rw [map_one]
      rfl
    mul_smul := by
      intro q r J
      change adjointRationalHodgePerm (q * r) J =
        adjointRationalHodgePerm q (adjointRationalHodgePerm r J)
      rw [map_mul]
      rfl }

/-- Exact compatibility with the original conjugation action. -/
theorem adjointRationalHodgeDomain_quotient_smul (g : gl2.Points ℚ)
    (J : HodgeDomain) :
    @SMul.smul _ _ adjointRationalHodgeDomain.rationalPointAction.toSMul
      (Hom.pointsMap adjointQuotient g) J = rationalConjugateHodgePoint g J := by
  change adjointRationalHodgePerm (Hom.pointsMap adjointQuotient g) J = _
  rw [adjointRationalHodgePerm_quotient]
  rfl

#print axioms adjointRationalHodgePerm_quotient
#print axioms adjointRationalHodgeDomain
#print axioms adjointRationalHodgeDomain_quotient_smul
end VasiuICM
