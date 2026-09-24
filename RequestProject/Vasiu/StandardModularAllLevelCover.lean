import RequestProject.Vasiu.StandardModularHeckePrimeToPModel
import RequestProject.Conditional.AllLevelCoverWithEP
import RequestProject.Conditional.ExtensiblePairExtension

/-!
# The modular carrier supplies the corrected predicate at its base level

Informal source references: `Va3_src/Va3_2003.tex`, 3.2.3 2), 3) and 3.2.3.2 a).

Audit items 2a/2b of `docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`: the live
production asks for the extension property of a *finite* quotient (`hep`), which is false
for real data.  The corrected predicate (`ICMGeometry.AllLevelCoverWithEP`,
`ModelGeometryBoundary.IsFiniteLevelOfICM`) instead asks for a pro-étale all-level object
over the finite quotient carrying the extension property.

This module shows that the source-faithful carrier `ModularPrimeToPICM` already supplies
that at its base level `H₀`, with **no input beyond the carrier**: the projection
`𝓜 ⟶ 𝓜/H₀` is its pro-étale clause, and the extension property of `𝓜` is the carrier
theorem `model_extensionProperty`.  Consequently `𝓜/H₀` has the finite-level extension
property of [Va3, 3.2.3.2 a)] given that source proposition.

It does **not** yet replace `hep`: the production's finite member is the finer quotient
`𝓜/K(N)^p`, and the carrier records the pro-étale clause only at `H₀`.  Deriving it at
the finer level needs either affine levels (then
`ProEtale.FiniteEtaleTower.limit_hom_flat`/`limit_hom_surjective` apply) or a composition
lemma for Vasiu pro-étale covers.
-/

noncomputable section

namespace VasiuICM
namespace StandardModularHeckePrimeToPModel
namespace ModularPrimeToPICM

open CategoryTheory AlgebraicGeometry ModularCurveLiteralSemantics

variable {p : ℕ} {hp : p.Prime} (X : ModularPrimeToPICM p hp)

/-- **The all-level object over the base-level quotient `𝓜/H₀`**, built from the carrier
alone: the pro-étale projection `𝓜 ⟶ 𝓜/H₀` and the extension property of `𝓜`. -/
def baseLevelAllLevelCover :
    ICMGeometry.AllLevelCoverWithEP
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
      (X.levels X.baseLevel).structMor where
  carrier := X.model.carrier
  proj := (X.levels X.baseLevel).proj
  proj_proEtale := X.isProEtaleAtBaseLevelData
  extensionProperty := by
    rw [(X.levels X.baseLevel).proj_structMor]
    exact X.model_extensionProperty

/-- **The base-level quotient `𝓜/H₀` has the finite-level extension property of
[Va3, 3.2.3.2 a)]**, given that source proposition for the smooth test class.  This is the
finite-level statement the source makes, in place of the extension property of `𝓜/H₀`
itself. -/
theorem baseLevel_hasExtensiblePairExtensionProperty
    (V : ICMGeometry.Va3ExtensiblePairDescent
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)) :
    ICMGeometry.HasExtensiblePairExtensionProperty
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
      (X.levels X.baseLevel).structMor := by
  haveI : Smooth (X.levels X.baseLevel).structMor := X.isSmoothTower.smooth (le_refl _)
  exact X.baseLevelAllLevelCover.hasExtensiblePairExtensionProperty V

end ModularPrimeToPICM
end StandardModularHeckePrimeToPModel
end VasiuICM
