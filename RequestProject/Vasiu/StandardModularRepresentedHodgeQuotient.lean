import RequestProject.Vasiu.StandardModularTargetHodgeRationalAction
import RequestProject.Vasiu.StandardModularEnlargedPointEquivalence

/-!
# Exact-level adelic quotients on the actual represented target Hodge orbit

The proved rational-equivariant orbit comparison transports the existing
adelic quotient at its unchanged actual subgroup. At correctedCompactOpen,
the resulting equivalence with fixed-algebra complex points retains the
actual invariant projection and the D-to-S marking change. The source now
uses the represented conjugacy orbit of the exact target h. Identification
with an independently supplied canonical-model index, a canonical scheme,
and the final integral-model output remains separate and unproved here.
-/

noncomputable section
namespace VasiuICM.StandardModularTargetHodgeOrbit
open AffineGroupHopf ModularCurveShimura StandardModularHodgePeriod
open StandardModularEnlargedPeriodQuotient StandardModularDeckLift
open StandardModularIntegralAdjointQuotient StandardModularInvariantPointFibres

/-- Change only the domain by the actual orbit equivalence, retaining the
same ambient finite-adelic point. -/
def representativesEquiv :
    representedHodgeDomain.carrier × (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing) ≃
      ambientHodgeDomain.carrier × (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing) :=
  Equiv.prodCongr hodgeDomainEquiv.symm (Equiv.refl _)

/-- The actual rational-equivariance theorem identifies the double-quotient
relations at every exact level; no subgroup is relabeled. -/
theorem representativesEquiv_relation (H : FiniteAdelicLevel ModularCurveToricTarget.group)
    (x y : representedHodgeDomain.carrier × (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing)) :
    adelicEquivalent ModularCurveToricTarget.group representedHodgeDomain H x y ↔
      adelicEquivalent ModularCurveToricTarget.group ambientHodgeDomain H
        (representativesEquiv x) (representativesEquiv y) := by
  constructor
  · rintro ⟨q, k, hD, hA⟩
    refine ⟨q, k, ?_, hA⟩
    change toHodgeDomain y.1 =
      rationalConjugateHodgePoint (rationalCoverPointHom q) (toHodgeDomain x.1)
    rw [hD]
    exact toHodgeDomain_rational q x.1
  · rintro ⟨q, k, hD, hA⟩
    refine ⟨q, k, ?_, hA⟩
    apply hodgeDomainEquiv.symm.injective
    change toHodgeDomain y.1 = toHodgeDomain (q • (x.1 : TargetHodgeOrbit))
    rw [toHodgeDomain_rational]
    exact hD

/-- The represented-orbit and cover-domain adelic quotients are equivalent
at the same actual finite-adelic level. -/
def representedQuotientEquiv (H : FiniteAdelicLevel ModularCurveToricTarget.group) :
    AdelicDoubleQuotient ModularCurveToricTarget.group representedHodgeDomain H ≃
      AdelicDoubleQuotient ModularCurveToricTarget.group ambientHodgeDomain H :=
  Quotient.congr representativesEquiv (representativesEquiv_relation H)

@[simp] theorem representedQuotientEquiv_mk
    (H : FiniteAdelicLevel ModularCurveToricTarget.group)
    (x : representedHodgeDomain.carrier × (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing)) :
    representedQuotientEquiv H
        (Quotient.mk (adelicSetoid ModularCurveToricTarget.group representedHodgeDomain H) x) =
      Quotient.mk (adelicSetoid ModularCurveToricTarget.group ambientHodgeDomain H)
        (toHodgeDomain x.1, x.2) := rfl

/-- Domain transport commutes with the actual transition between exact levels. -/
theorem representedQuotientEquiv_levelMap
    {H₁ H₂ : FiniteAdelicLevel ModularCurveToricTarget.group}
    (hH : H₁.subgroup ≤ H₂.subgroup)
    (x : AdelicDoubleQuotient ModularCurveToricTarget.group representedHodgeDomain H₁) :
    representedQuotientEquiv H₂
        (adelicDoubleQuotientMapOfLE ModularCurveToricTarget.group representedHodgeDomain hH x) =
      adelicDoubleQuotientMapOfLE ModularCurveToricTarget.group ambientHodgeDomain hH
        (representedQuotientEquiv H₁ x) := by
  refine Quotient.inductionOn x ?_
  intro a
  rfl

/-- The actual right-translation square retains its forced conjugate target
level. It does not introduce a full-group action at one fixed level. -/
theorem representedQuotientEquiv_rightTranslate
    (H : FiniteAdelicLevel ModularCurveToricTarget.group)
    (g : ModularCurveToricTarget.group.Points RationalFiniteAdeleRing)
    (x : AdelicDoubleQuotient ModularCurveToricTarget.group representedHodgeDomain H) :
    representedQuotientEquiv (H.conjugate g)
        (adelicDoubleQuotientRightTranslate ModularCurveToricTarget.group representedHodgeDomain H g x) =
      adelicDoubleQuotientRightTranslate ModularCurveToricTarget.group ambientHodgeDomain H g
        (representedQuotientEquiv H x) := by
  refine Quotient.inductionOn x ?_
  intro a
  rfl

/-- Complex points at the actual corrected enlarged subgroup, now on the
represented conjugacy orbit of the exact target h. -/
def representedEnlargedComplexPoints (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :=
  AdelicDoubleQuotient ModularCurveToricTarget.group representedHodgeDomain
    (enlargedLevel p hp hp5)

/-- The actual fixed-algebra complex-point equivalence on the represented
Hodge orbit. This is a point equivalence, not a scheme identification. -/
def representedFixedPointEquiv (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    representedEnlargedComplexPoints p hp hp5 ≃ (adjointSubalgebra ℚ →ₐ[ℚ] ℂ) :=
  (representedQuotientEquiv (enlargedLevel p hp hp5)).trans (enlargedFixedPointEquiv p hp hp5)

/-- The forward map still is the actual marked classifier followed by the
actual fixed-ring inclusion, evaluated on the actual cover projection. -/
@[simp] theorem representedFixedPointEquiv_mk
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (x : representedHodgeDomain.carrier × (ModularCurveToricTarget.group.Points RationalFiniteAdeleRing)) :
    representedFixedPointEquiv p hp hp5
        (Quotient.mk (adelicSetoid ModularCurveToricTarget.group representedHodgeDomain
          (enlargedLevel p hp hp5)) x) =
      representativeFixedPoint (toHodgeDomain x.1, x.2) := rfl

end VasiuICM.StandardModularTargetHodgeOrbit

#print axioms VasiuICM.StandardModularTargetHodgeOrbit.representativesEquiv_relation
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.representedQuotientEquiv
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.representedFixedPointEquiv
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.representedFixedPointEquiv_mk

#print axioms VasiuICM.StandardModularTargetHodgeOrbit.representedQuotientEquiv_rightTranslate
