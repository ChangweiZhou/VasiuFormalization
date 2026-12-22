import RequestProject.Vasiu.ActualAdjointDeligneHomOrbitEquiv
import RequestProject.Vasiu.ModularCurveLiteralBoundary

/-! Exact readback to the independently defined production datum. The
conjugacy carrier is the full algebraic Hom orbit of datumHodge .adjoint,
not a similarly named Hodge carrier or a supplied comparison premise. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
open AffineGroupHopf ModularCurveShimura GL2Adjoint
open ModularCurveLiteralSemantics

/-- The production datum's real group is the actual real scalar extension. -/
theorem literalAdjoint_realGroup_readback : datumRealGroup .adjoint = pgl2Real := rfl

/-- The actual Hom used in the orbit is precisely the original production
Deligne morphism, with its existing quotient factorization. -/
theorem literalAdjoint_hodgeHom_readback :
    datumHodge .adjoint = adjointH := rfl

/-- Equality of the entire actual full-Hom conjugacy sets. -/
theorem literalAdjoint_homOrbit_readback : actualAdjointHomOrbit =
    Set.range (fun g : (datumRealGroup .adjoint).Points ℝ =>
      Hom.comp (innerHom (datumRealGroup .adjoint) g) (datumHodge .adjoint)) := rfl

/-- The proved equivalence now has literally the original datum's full
Deligne-Hom orbit as its target. No datum-token compatibility is assumed. -/
def literalAdjointHodgeHomOrbitEquiv : HodgeDomain ≃
    Set.range (fun g : (datumRealGroup .adjoint).Points ℝ =>
      Hom.comp (innerHom (datumRealGroup .adjoint) g) (datumHodge .adjoint)) :=
  hodgeActualAdjointHomOrbitEquiv

/-- Its forward map is the actual algebraic Hodge morphism already constructed. -/
theorem literalAdjointHodgeHomOrbitEquiv_apply (J : HodgeDomain) :
    (literalAdjointHodgeHomOrbitEquiv J).val = hodgeAdjointHom J := rfl

#print axioms literalAdjoint_hodgeHom_readback
#print axioms literalAdjoint_homOrbit_readback
#print axioms literalAdjointHodgeHomOrbitEquiv
#print axioms literalAdjointHodgeHomOrbitEquiv_apply
end VasiuICM
