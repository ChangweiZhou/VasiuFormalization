import RequestProject.Vasiu.StandardModularVa3PrimeToPProduction
import RequestProject.Vasiu.StandardModularLevelThreeNoExtensionProperty

/-!
# Audit of the level at which the production's integral-canonical-model clause
is taken

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 2), 3), 6): an integral canonical model is the
  **pro-étale limit** `𝓜 = lim_{H^p} 𝓜/H^p` of the finite-level quotients, and
  it is the limit — not an individual finite level — that carries the extension
  property.
* `Va3_src/Va3_2003.tex`, 6.1.2: the Hodge cover `𝓜₁ ⟶ 𝓜`.

## What this module records

`StandardModularVa3PrimeToPProduction.ofPrimeToP` takes the base integral model
of the production to be the actual compact-open quotient `𝓜/H^p_fine` of the
strong prime-to-`p` carrier — this is what makes Va3 6.2.3's quasi-compactness
clause a theorem — and it still takes as an argument the
integral-canonical-model clause `baseModel_isICM` of [Va3, 3.2.3] for that
finite level.

This module makes precise how far that retained clause may be pushed: **it is
refutable as soon as the production level is the level-three level**.  Indeed
the strong carrier identifies `𝓜/H^p(3)` with the fixed integral fine
level-three model over `Spec O_(v)` (`ModularPrimeToPICM.levelThreeIso`,
`levelThreeIso_over`), and `StandardModularLevelThreeNoExtensionProperty`
proves that the latter has no extension property, for any test class and any
generic identification.

Consequently:

* the production level `H^p_fine` of the strong carrier must be *strictly*
  finer than `H^p(3)` for the retained clause to be satisfiable at all — which
  the carrier's own anti-vacuity witness makes possible but does not by itself
  establish;
* no repair internal to a finite level is available: by [Va3, 3.2.3 3), 6)]
  the extension property belongs to the pro-étale limit.  This is exactly why
  `baseModel_isICM` remains a genuine source clause of the production and is
  not derived from the strong carrier, whose own extension clause
  (`ModularPrimeToPICM.levelwiseExtension`) is deliberately restricted to
  `K`-morphisms coming from the full object `𝓜`.
-/

noncomputable section

namespace VasiuICM
namespace StandardModularVa3PrimeToPLevelAudit

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularHeckePrimeToPModel
open StandardModularIntegralLevelThreeProduction
open StandardModularActualProduction

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

omit [Fact p.Prime] in
/-- **The level-three quotient of the strong prime-to-`p` carrier is not an
integral canonical model.**

Informal source: [Va3, 3.2.3 3), 6)] read against the classical fact that full
level-three structure forces only semistable reduction.

The strong carrier identifies `𝓜/H^p(3)` with the fixed integral fine
level-three model over `Spec O_(v)`, and that model has no extension property
(`StandardModularLevelThreeNoExtensionProperty.not_isIntegralCanonicalModel_levelThreeModel`);
integral canonical models are invariant under isomorphism over the base, so the
quotient cannot be one either. -/
theorem not_isIntegralCanonicalModel_levelThreeQuotient (X : ModularPrimeToPICM p hp)
    (five_le_p : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing))
    {Z : Scheme.{0}} (xK : Z ⟶ ICMGeometry.genericBase ((basePrime p hp).localRing))
    (e : ICMGeometry.genericFibre (X.levels X.levelThree).structMor ≅ Z) :
    ¬ ICMGeometry.IsIntegralCanonicalModel T (X.levels X.levelThree).structMor xK e := by
  intro h
  exact StandardModularLevelThreeNoExtensionProperty.not_isIntegralCanonicalModel_levelThreeModel
    p hp five_le_p T xK _ (h.of_iso X.levelThreeIso X.levelThreeIso_over)

omit [Fact p.Prime] in
/-- The same statement for an arbitrary compact open level equal to the
level-three level of the strong carrier. -/
theorem not_isIntegralCanonicalModel_levelQuotient (X : ModularPrimeToPICM p hp)
    (five_le_p : 5 ≤ p) {H : CompactOpenSubgroup (primeToPGroup p hp)}
    (hH : H = X.levelThree)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing))
    {Z : Scheme.{0}} (xK : Z ⟶ ICMGeometry.genericBase ((basePrime p hp).localRing))
    (e : ICMGeometry.genericFibre (X.levels H).structMor ≅ Z) :
    ¬ ICMGeometry.IsIntegralCanonicalModel T (X.levels H).structMor xK e := by
  subst hH
  exact not_isIntegralCanonicalModel_levelThreeQuotient X five_le_p T xK e

omit [Fact p.Prime] in
/-- **The retained clause of the production is refutable at level three.**

If the production level `H^p_fine` of the strong carrier were the level-three
level, the integral-canonical-model argument `baseModel_isICM` of
`StandardModularVa3PrimeToPProduction.ofPrimeToP` would be unsatisfiable.  The
retained clause is therefore a genuine statement about a *strictly finer*
prime-to-`p` level, in accordance with [Va3, 3.2.3 2), 3)]. -/
theorem not_isIntegralCanonicalModel_productionBaseModel_of_fineLevel_eq_levelThree
    (X : ModularPrimeToPICM p hp) (five_le_p : 5 ≤ p)
    (hfl : X.fineLevel = X.levelThree) :
    ¬ (actualModularBoundary (exactModularGenericPackage p hp five_le_p)).IsIntegralCanonicalModel
        ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)
        (productionBaseModel X) := by
  rintro ⟨e, he⟩
  exact not_isIntegralCanonicalModel_levelQuotient X five_le_p hfl _ _ e he

/-! ## Two comparable levels are never both integral canonical models -/

/-- **A morphism between two integral canonical models of the same generic
object, inducing the comparison of their generic-fibre identifications, is an
isomorphism.**

Informal source: [Va3, 3.2.4] (uniqueness of integral canonical models), whose
formal form in this repository is
`ICMGeometry.icm_uniquely_isomorphic`: the unique `O`-morphism realizing the
comparison of generic fibres is invertible, so any morphism realizing that
comparison coincides with it. -/
theorem isIso_of_icm_comparison {O : Type} [CommRing O]
    {T : ICMGeometry.HealthyRegularTestClass O} {M₁ M₂ Z : Scheme.{0}}
    {f₁ : M₁ ⟶ ICMGeometry.baseScheme O} {f₂ : M₂ ⟶ ICMGeometry.baseScheme O}
    {xK : Z ⟶ ICMGeometry.genericBase O}
    {e₁ : ICMGeometry.genericFibre f₁ ≅ Z} {e₂ : ICMGeometry.genericFibre f₂ ≅ Z}
    (h₁ : ICMGeometry.IsIntegralCanonicalModel T f₁ xK e₁)
    (h₂ : ICMGeometry.IsIntegralCanonicalModel T f₂ xK e₂)
    (t : M₁ ⟶ M₂) (ht : t ≫ f₂ = f₁)
    (hgen : ICMGeometry.genericFibreMap t ht =
      (ICMGeometry.compareGenericFibres e₁ e₂).hom) :
    IsIso t := by
  obtain ⟨⟨Φ, hΦ⟩, hΦg, -⟩ := ICMGeometry.icm_uniquely_isomorphic h₁ h₂
  have hEq : t = Φ.hom :=
    h₂.extensionProperty.hom_ext h₁.isHealthyRegular ht hΦ (by rw [hgen, hΦg])
  rw [hEq]
  infer_instance

omit [Fact p.Prime] in
/-- **Two comparable finite levels of the strong prime-to-`p` carrier are never
both integral canonical models of the same generic object.**

Informal source: [Va3, 3.2.3 2), 3.2.4].  If the quotients `𝓜/H^p_fine` and
`𝓜/H^p(3)` both had the integral-canonical-model property of [Va3, 3.2.3 6)]
for one and the same generic object, compatibly with the natural transition
morphism of [Va3, 3.2.3 2)], then that transition would be an isomorphism by
[Va3, 3.2.4] — contradicting the carrier's anti-vacuity theorem
`ModularPrimeToPICM.transition_fineLevel_not_isIso`, i.e. the fact that the
witness element of the prime-to-`p` action moves the finer projection.

So the integral-canonical-model clause retained by the finite-level production
is not a level-independent property that could be repaired by passing to a
finer level while keeping it at the coarser one: at most one level of a
comparable pair can satisfy it. -/
theorem not_icm_at_two_comparable_levels (X : ModularPrimeToPICM p hp)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing))
    {Z : Scheme.{0}} (xK : Z ⟶ ICMGeometry.genericBase ((basePrime p hp).localRing))
    (e₁ : ICMGeometry.genericFibre (X.levels X.fineLevel).structMor ≅ Z)
    (e₂ : ICMGeometry.genericFibre (X.levels X.levelThree).structMor ≅ Z)
    (hgen : ICMGeometry.genericFibreMap (X.levels.transition X.fineLevel_le)
        (X.levels.transition_structMor X.fineLevel_le) =
      (ICMGeometry.compareGenericFibres e₁ e₂).hom)
    (h₁ : ICMGeometry.IsIntegralCanonicalModel T (X.levels X.fineLevel).structMor xK e₁)
    (h₂ : ICMGeometry.IsIntegralCanonicalModel T (X.levels X.levelThree).structMor xK e₂) :
    False :=
  X.transition_fineLevel_not_isIso
    (isIso_of_icm_comparison h₁ h₂ _ (X.levels.transition_structMor X.fineLevel_le) hgen)

#print axioms not_isIntegralCanonicalModel_levelThreeQuotient
#print axioms not_isIntegralCanonicalModel_productionBaseModel_of_fineLevel_eq_levelThree
#print axioms isIso_of_icm_comparison
#print axioms not_icm_at_two_comparable_levels

end StandardModularVa3PrimeToPLevelAudit
end VasiuICM
