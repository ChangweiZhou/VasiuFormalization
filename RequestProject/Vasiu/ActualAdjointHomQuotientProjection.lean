import RequestProject.Vasiu.ActualAdjointDeligneHomRationalDomain
import RequestProject.Vasiu.AdelicQuotientEquivariantDomainEquiv
import RequestProject.Vasiu.AdjointPrincipalThreeQuotientProjection

/-! Actual quotient transport to the full algebraic adjoint Deligne-Hom orbit,
with literal rational conjugation and unchanged finite-adelic coordinates. -/
noncomputable section
namespace VasiuICM
open AffineGroupHopf GL2Adjoint ModularCurveShimura
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local notation "HC" => standardModularCoverPrimeToPFiniteAdelicLevel p hp
  (ModularPrincipalLevelIndex.three p hp hp5)
local notation "HA" => standardModularAdjointPrimeToPFiniteAdelicLevel p hp
  (ModularPrincipalLevelIndex.three p hp hp5)

def actualAdjointHomQuotientEquiv :
    AdelicDoubleQuotient pgl2 adjointRationalHodgeDomain HA ≃
      AdelicDoubleQuotient pgl2 actualAdjointHomRationalHodgeDomain HA :=
  adelicQuotientEquivariantDomainEquiv pgl2 adjointRationalHodgeDomain
    actualAdjointHomRationalHodgeDomain HA hodgeActualAdjointHomOrbitEquiv
    hodgeActualAdjointHomOrbitEquiv_equivariant

@[simp] theorem actualAdjointHomQuotientEquiv_mk
    (J : HodgeDomain) (a : pgl2.Points RationalFiniteAdeleRing) :
    actualAdjointHomQuotientEquiv p hp hp5 (Quotient.mk _ (J,a)) =
      Quotient.mk _ (hodgeActualAdjointHomOrbitEquiv J,a) := rfl

/-- The actual cover projection, not a chosen correspondence of quotient sets. -/
def actualCoverToAdjointHomQuotient :
    AdelicDoubleQuotient gl2 modularRationalHodgeDomain HC →
      AdelicDoubleQuotient pgl2 actualAdjointHomRationalHodgeDomain HA :=
  fun q => actualAdjointHomQuotientEquiv p hp hp5
    (adjointPrincipalThreeQuotientProjection p hp hp5 q)

@[simp] theorem actualCoverToAdjointHomQuotient_mk
    (J : HodgeDomain) (a : gl2.Points RationalFiniteAdeleRing) :
    actualCoverToAdjointHomQuotient p hp hp5 (Quotient.mk _ (J,a)) =
      Quotient.mk _ (hodgeActualAdjointHomOrbitEquiv J,
        Hom.pointsMap adjointQuotient a) := rfl

theorem actualCoverToAdjointHomQuotient_bijective :
    Function.Bijective (actualCoverToAdjointHomQuotient p hp hp5) :=
  (actualAdjointHomQuotientEquiv p hp hp5).bijective.comp
    ⟨adjointPrincipalThreeQuotientProjection_injective p hp hp5,
      adjointPrincipalThreeQuotientProjection_surjective p hp hp5⟩

#print axioms actualAdjointHomQuotientEquiv
#print axioms actualCoverToAdjointHomQuotient_mk
#print axioms actualCoverToAdjointHomQuotient_bijective
end VasiuICM
