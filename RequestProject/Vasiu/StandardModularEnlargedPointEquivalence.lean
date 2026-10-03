import RequestProject.Vasiu.StandardModularEnlargedPointSurjective
import RequestProject.Vasiu.StandardModularAdelicPeriodEquivalence
import RequestProject.Vasiu.StandardModularToricClassSet

/-!
# Point equivalence at the explicit enlarged level

The actual toric class decomposition lifts principal cover relations to the
ambient product group. The checked invariant orbit fibres and transported
deck action then prove injectivity of the enlarged fixed-point map.

The domain is explicitly the cover HodgeDomain with pulled-back GL2 x Gm
rational action. Its identification with the production target's Hodge
conjugacy-class domain is not proved here. This point equivalence also does
not assert a canonical scheme comparison or final-output theorem.
-/

noncomputable section
namespace VasiuICM.StandardModularEnlargedPeriodQuotient

open ModularCurveShimura StandardModularHodgePeriod StandardModularPeriodUniformization
open StandardModularDeckCharacter StandardModularDeckLift StandardModularCorrectedCompactOpen
open StandardModularInvariantPointFibres StandardModularIntegralAdjointQuotient
open StandardModularMultiplicativePoints StandardModularToricClassSet

private def torusPointHom : AmbientGroup →*
    (AffineGroupHopf.multiplicativeGroup ℚ).Points RationalFiniteAdeleRing :=
  AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) ModularCurveToricTarget.toTorus

private def rationalTorusPointHom : ModularCurveToricTarget.group.Points ℚ →*
    (AffineGroupHopf.multiplicativeGroup ℚ).Points ℚ :=
  AffineGroupHopf.Hom.pointsMap (A := ℚ) ModularCurveToricTarget.toTorus

private theorem torusPointHom_rational (q : ModularCurveToricTarget.group.Points ℚ) :
    torusPointHom (rationalPointToFiniteAdele ModularCurveToricTarget.group q) =
      ratPointToIdelePoint (rationalTorusPointHom q) := rfl

private theorem ambient_principal_relation_of_cover_eq
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (x y : HodgeDomain × AmbientGroup)
    (h : coverPrincipalClass x = coverPrincipalClass y) :
    adelicEquivalent ModularCurveToricTarget.group ambientHodgeDomain
      (toricTargetPrimeToPFiniteAdelicLevel p hp (ModularPrincipalLevelIndex.three p hp hp5))
      x y := by
  obtain ⟨q, u, hJ, hg⟩ := Quotient.exact h
  obtain ⟨qt, ut, hut, ht⟩ := toric_double_coset_singleton hp hp5
    ((torusPointHom x.2)⁻¹ * torusPointHom y.2)
  let eQ := AffineGroupHopf.pointsDirectProductEquiv
    (G := ModularCurveShimura.rationalGroup)
    (H := AffineGroupHopf.multiplicativeGroup ℚ) (A := ℚ)
  let eA := AffineGroupHopf.pointsDirectProductEquiv
    (G := ModularCurveShimura.rationalGroup)
    (H := AffineGroupHopf.multiplicativeGroup ℚ) (A := RationalFiniteAdeleRing)
  let qa : ModularCurveToricTarget.group.Points ℚ := eQ.symm (q, qt)
  let ka : AmbientGroup := eA.symm (u.val, ut)
  have hcq : rationalCoverPointHom qa = q := congrArg Prod.fst (eQ.apply_symm_apply (q, qt))
  have htq : rationalTorusPointHom qa = qt := congrArg Prod.snd (eQ.apply_symm_apply (q, qt))
  have hck : coverPointHom ka = u.val := congrArg Prod.fst (eA.apply_symm_apply (u.val, ut))
  have htk : torusPointHom ka = ut := congrArg Prod.snd (eA.apply_symm_apply (u.val, ut))
  have hk : ka ∈ (toricTargetPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp hp5)).subgroup := by
    constructor
    · change coverPointHom ka ∈ (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup
      rw [hck, standardModularCoverPrimeToPFiniteAdelicLevel_subgroup_eq_principal]
      exact u.property
    · change torusPointHom ka ∈ multiplicativePrimeToPAssembledPrincipalSubgroup p hp 3
      rw [htk]
      exact hut
  refine ⟨qa, ⟨ka, hk⟩, ?_, ?_⟩
  · change y.1 = rationalConjugateHodgePoint (rationalCoverPointHom qa) x.1
    rw [hcq]
    apply Subtype.ext
    exact hJ
  · apply eA.injective
    apply Prod.ext
    · change coverPointHom y.2 = coverPointHom
        (rationalPointToFiniteAdele ModularCurveToricTarget.group qa * x.2 * ka)
      rw [map_mul, map_mul, coverPointHom_rational, hcq, hck]
      exact hg
    · change torusPointHom y.2 = torusPointHom
        (rationalPointToFiniteAdele ModularCurveToricTarget.group qa * x.2 * ka)
      rw [map_mul, map_mul, torusPointHom_rational, htq, htk]
      calc
        torusPointHom y.2 = torusPointHom x.2 * (ratPointToIdelePoint qt * ut) := by
          rw [← ht]
          group
        _ = (torusPointHom x.2 * ratPointToIdelePoint qt) * ut := by rw [mul_assoc]
        _ = (ratPointToIdelePoint qt * torusPointHom x.2) * ut :=
          congrArg (fun z => z * ut) (points_mul_comm _ _)

private theorem enlarged_relation_of_cover_eq
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (x y : HodgeDomain × AmbientGroup)
    (h : coverPrincipalClass x = coverPrincipalClass y) :
    adelicEquivalent ModularCurveToricTarget.group ambientHodgeDomain
      (enlargedLevel p hp hp5) x y :=
  adelicEquivalent_mono ModularCurveToricTarget.group ambientHodgeDomain
    (H₁ := toricTargetPrimeToPFiniteAdelicLevel p hp (ModularPrincipalLevelIndex.three p hp hp5))
    (H₂ := enlargedLevel p hp hp5) (levelThreeCompactOpen_le p hp hp5)
    (ambient_principal_relation_of_cover_eq p hp hp5 x y h)

private theorem reMarkedPrincipal_injective :
    Function.Injective reMarkedPrincipalThreeClassifyingMap := by
  intro x y h
  apply markingChangePrincipalEquiv.injective
  apply principalThreePeriodClassifyingMap_injective
  exact h

/-- Actual toric class reduction and actual deck orbit fibres prove
injectivity on the explicitly defined enlarged quotient. -/
theorem enlargedFixedPointMap_injective (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Function.Injective (enlargedFixedPointMap p hp hp5) := by
  intro x y h
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      change restrictToFixed (reMarkedPrincipalThreeClassifyingMap (coverPrincipalClass x)) =
        restrictToFixed (reMarkedPrincipalThreeClassifyingMap (coverPrincipalClass y)) at h
      apply Quotient.sound
      rcases (restrictToFixed_eq_iff_rational _ _).mp h with heq | hdeck
      · exact enlarged_relation_of_cover_eq p hp hp5 x y
          (reMarkedPrincipal_injective heq).symm
      · have hc : coverPrincipalClass (x.1, x.2 * deckLift) = coverPrincipalClass y := by
          rw [coverPrincipalClass_deck]
          apply reMarkedPrincipal_injective
          rw [reMarkedPrincipalThreeClassifyingMap_deck]
          exact hdeck.symm
        have hstep : adelicEquivalent ModularCurveToricTarget.group ambientHodgeDomain
            (enlargedLevel p hp hp5) x (x.1, x.2 * deckLift) := by
          refine ⟨1, ⟨deckLift, deckLift_mem p hp hp5⟩, ?_, ?_⟩
          · simp
          · simp
        exact adelicEquivalent_trans ModularCurveToricTarget.group ambientHodgeDomain
          (enlargedLevel p hp hp5) hstep
          (enlarged_relation_of_cover_eq p hp hp5 (x.1, x.2 * deckLift) y hc)

/-- The actual constructed map is bijective on the explicit pulled-back-domain
quotient. This does not identify that domain with an arbitrary production field. -/
theorem enlargedFixedPointMap_bijective (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Function.Bijective (enlargedFixedPointMap p hp hp5) :=
  ⟨enlargedFixedPointMap_injective p hp hp5, enlargedFixedPointMap_surjective p hp hp5⟩

/-- The resulting complex-point equivalence has the previously constructed
actual descended map as its forward map. No equivalence is supplied as data. -/
def enlargedFixedPointEquiv (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    enlargedComplexPoints p hp hp5 ≃ (adjointSubalgebra ℚ →ₐ[ℚ] ℂ) :=
  Equiv.ofBijective (enlargedFixedPointMap p hp hp5) (enlargedFixedPointMap_bijective p hp hp5)

end VasiuICM.StandardModularEnlargedPeriodQuotient

#print axioms VasiuICM.StandardModularEnlargedPeriodQuotient.enlargedFixedPointMap_injective
#print axioms VasiuICM.StandardModularEnlargedPeriodQuotient.enlargedFixedPointEquiv
