import RequestProject.Vasiu.StandardModularEnlargedPeriodQuotient
import RequestProject.Vasiu.StandardModularAdelicPeriodSection

/-!
# Surjectivity of the explicit enlarged-level point map

The actual fixed-algebra point lift and the existing marked period section,
together with the proved marking equivalence, lift any fixed-algebra complex
point to the explicit ambient quotient. The ambient representative is formed
using the actual direct-product group, with trivial toric coordinate.

The domain is still the cover HodgeDomain with the pulled-back GL2 x Gm
rational action. Its production-domain identification, injectivity, canonical
scheme comparison and final output remain separate unproved steps.
-/

noncomputable section
namespace VasiuICM.StandardModularEnlargedPeriodQuotient

open ModularCurveShimura StandardModularPeriodUniformization
open StandardModularDeckCharacter StandardModularInvariantPointFibres
open StandardModularIntegralAdjointQuotient

private def ambientLift (g : FiniteAdelicGL2) : AmbientGroup :=
  (AffineGroupHopf.pointsDirectProductEquiv
    (G := ModularCurveShimura.rationalGroup)
    (H := AffineGroupHopf.multiplicativeGroup ℚ)
    (A := RationalFiniteAdeleRing)).symm (g, 1)

private theorem coverPointHom_ambientLift (g : FiniteAdelicGL2) :
    coverPointHom (ambientLift g) = g := by
  have h := (AffineGroupHopf.pointsDirectProductEquiv
    (G := ModularCurveShimura.rationalGroup)
    (H := AffineGroupHopf.multiplicativeGroup ℚ)
    (A := RationalFiniteAdeleRing)).apply_symm_apply (g, 1)
  exact congrArg Prod.fst h

/-- The actual ambient product group supplies every principal-level cover
class, with its toric component explicitly retained as the identity. -/
theorem coverPrincipalClass_surjective : Function.Surjective coverPrincipalClass := by
  intro x
  induction x using Quotient.inductionOn with
  | _ x =>
    refine ⟨(x.1, ambientLift x.2), ?_⟩
    change Quotient.mk _ (x.1, coverPointHom (ambientLift x.2)) = Quotient.mk _ x
    rw [coverPointHom_ambientLift]

/-- The actual transported classifier and fixed projection attain every
complex point of the actual fixed algebra. -/
theorem representativeFixedPoint_surjective : Function.Surjective representativeFixedPoint := by
  intro a
  obtain ⟨phi, hphi⟩ := restrictToFixed_surjective a
  obtain ⟨y, hy⟩ := principalThreePeriodClassifyingMap_surjective phi
  let x := markingChangePrincipalEquiv.symm y
  have hx : reMarkedPrincipalThreeClassifyingMap x = phi := by
    change principalThreePeriodClassifyingMap
      (markingChangePrincipalEquiv (markingChangePrincipalEquiv.symm y)) = phi
    rw [markingChangePrincipalEquiv.apply_symm_apply]
    exact hy
  obtain ⟨z, hz⟩ := coverPrincipalClass_surjective x
  refine ⟨z, ?_⟩
  change restrictToFixed (reMarkedPrincipalThreeClassifyingMap (coverPrincipalClass z)) = a
  rw [hz, hx, hphi]

/-- Surjectivity is proved for the descended map on the explicitly defined
pulled-back-domain enlarged quotient. -/
theorem enlargedFixedPointMap_surjective (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Function.Surjective (enlargedFixedPointMap p hp hp5) := by
  intro a
  obtain ⟨x, hx⟩ := representativeFixedPoint_surjective a
  refine ⟨Quotient.mk (adelicSetoid ModularCurveToricTarget.group ambientHodgeDomain
    (enlargedLevel p hp hp5)) x, ?_⟩
  rw [enlargedFixedPointMap_mk]
  exact hx

end VasiuICM.StandardModularEnlargedPeriodQuotient

#print axioms VasiuICM.StandardModularEnlargedPeriodQuotient.coverPrincipalClass_surjective
#print axioms VasiuICM.StandardModularEnlargedPeriodQuotient.enlargedFixedPointMap_surjective
