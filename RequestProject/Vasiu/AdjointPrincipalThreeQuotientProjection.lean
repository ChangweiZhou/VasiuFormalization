import RequestProject.Vasiu.AdjointPrincipalThreeRelationReflection
import RequestProject.Vasiu.AdjointFiniteAdelePointLift

/-! The actual cover-to-adjoint projection on the two represented adelic
quotients. The adjoint action is the proved descended action; no identification
with another Hodge datum or with the geometric sigma quotient is asserted. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
open AffineGroupHopf GL2Adjoint ModularCurveShimura
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local notation "idx" => ModularPrincipalLevelIndex.three p hp hp5
local notation "HC" => standardModularCoverPrimeToPFiniteAdelicLevel p hp idx
local notation "HA" => standardModularAdjointPrimeToPFiniteAdelicLevel p hp idx

theorem adjointProjectPair_respects
    {x y : HodgeDomain × gl2.Points RationalFiniteAdeleRing}
    (h : adelicEquivalent gl2 modularRationalHodgeDomain HC x y) :
    adelicEquivalent pgl2 adjointRationalHodgeDomain HA
      (adjointProjectPair x) (adjointProjectPair y) := by
  obtain ⟨q, k, hJ, hA⟩ := h
  refine ⟨Hom.pointsMap adjointQuotient q,
    ⟨Hom.pointsMap adjointQuotient k.val,
      standardModularCoverPrimeToPFiniteAdelicLevel_mapsTo_adjoint p hp idx
        ⟨k.val, k.property, rfl⟩⟩, ?_, ?_⟩
  · change y.1 = adjointRationalHodgePerm (Hom.pointsMap adjointQuotient q) x.1
    rw [adjointRationalHodgePerm_quotient]
    exact hJ
  · change Hom.pointsMap adjointQuotient y.2 = _
    rw [hA, map_mul, map_mul, adjointPoint_rationalToAdele]
    rfl

/-- Literal projection on representatives. -/
def adjointPrincipalThreeQuotientProjection :
    AdelicDoubleQuotient gl2 modularRationalHodgeDomain HC →
      AdelicDoubleQuotient pgl2 adjointRationalHodgeDomain HA :=
  Quotient.map adjointProjectPair (fun _ _ h => adjointProjectPair_respects p hp hp5 h)

@[simp] theorem adjointPrincipalThreeQuotientProjection_mk
    (x : HodgeDomain × gl2.Points RationalFiniteAdeleRing) :
    adjointPrincipalThreeQuotientProjection p hp hp5 (Quotient.mk _ x) =
      Quotient.mk _ (adjointProjectPair x) := rfl

theorem adjointPrincipalThreeQuotientProjection_injective :
    Function.Injective (adjointPrincipalThreeQuotientProjection p hp hp5) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  apply Quotient.sound
  exact adjointPrincipalThree_relation_reflects p hp hp5 a b (Quotient.exact h)

theorem adjointPrincipalThreeQuotientProjection_surjective :
    Function.Surjective (adjointPrincipalThreeQuotientProjection p hp hp5) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  obtain ⟨g, hg⟩ := adjointQuotient_finiteAdelePoints_surjective a.2
  refine ⟨Quotient.mk _ (a.1, g), ?_⟩
  change Quotient.mk _ (adjointProjectPair (a.1, g)) = Quotient.mk _ a
  congr 1
  exact Prod.ext rfl hg

/-- A proved equivalence whose forward map is exactly the native projection. -/
def adjointPrincipalThreeQuotientEquiv :
    AdelicDoubleQuotient gl2 modularRationalHodgeDomain HC ≃
      AdelicDoubleQuotient pgl2 adjointRationalHodgeDomain HA :=
  Equiv.ofBijective (adjointPrincipalThreeQuotientProjection p hp hp5)
    ⟨adjointPrincipalThreeQuotientProjection_injective p hp hp5,
      adjointPrincipalThreeQuotientProjection_surjective p hp hp5⟩

#print axioms adjointProjectPair_respects
#print axioms adjointPrincipalThreeQuotientProjection_injective
#print axioms adjointPrincipalThreeQuotientProjection_surjective
#print axioms adjointPrincipalThreeQuotientEquiv
end VasiuICM
