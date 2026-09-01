import RequestProject.Conditional.CorrectedPreabelianTransferSourceData
import RequestProject.Vasiu.StandardModularGL2PrincipalLevel
import RequestProject.Vasiu.ModularCurveLiteralSemantics

/-!
# Exact principal-level indices for the modular canonical model

This file starts the production canonical-model tower at the honest principal
levels `N >= 3`.  The index below records the represented modular `GL₂`, its
actual principal congruence subgroup, the cover Shimura datum, the chosen
reflex prime, and the represented Hodge domain in one dependent object.
-/

namespace VasiuICM
namespace StandardModularCanonicalModel

/-- The represented modular Hodge conjugacy class, with the actual rational
`GL₂(ℚ)` conjugation action. -/
noncomputable def rationalHodgeDomain :
    RationalHodgeDomain ModularCurveShimura.rationalGroup where
  carrier := ModularCurveShimura.HodgeDomain
  rationalPointAction :=
    { smul := fun q J ↦
        ⟨ModularCurveShimura.rationalToRealGL2 q * J.1 *
            (ModularCurveShimura.rationalToRealGL2 q)⁻¹,
          ModularCurveShimura.hodgeConjugacyClass_conjugation_stable J.2
            (ModularCurveShimura.rationalToRealGL2 q)⟩
      one_smul := by
        intro J
        apply Subtype.ext
        change ModularCurveShimura.rationalToRealGL2 1 * J.1 *
            (ModularCurveShimura.rationalToRealGL2 1)⁻¹ = J.1
        rw [map_one]
        simp
      mul_smul := by
        intro q r J
        apply Subtype.ext
        change ModularCurveShimura.rationalToRealGL2 (q * r) * J.1 *
            (ModularCurveShimura.rationalToRealGL2 (q * r))⁻¹ =
          ModularCurveShimura.rationalToRealGL2 q *
            (ModularCurveShimura.rationalToRealGL2 r * J.1 *
              (ModularCurveShimura.rationalToRealGL2 r)⁻¹) *
            (ModularCurveShimura.rationalToRealGL2 q)⁻¹
        rw [map_mul]
        group }

/-- The exact canonical-model complex index for the modular curve at
principal level `N >= 3` and at a chosen rational reflex prime. -/
noncomputable def principalComplexIndex
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex) :
    CanonicalModelComplexIndex ModularCurveLiteralSemantics.boundary where
  group := ModularCurveShimura.rationalGroup
  level := ⟨generalLinearTwoFiniteAdelePrincipalLevel c.1⟩
  datum := ModularCurveLiteralSemantics.Datum.cover
  reflexPrime := ModularCurveLiteralSemantics.basePrime p hp
  hodgeDomain := rationalHodgeDomain

end StandardModularCanonicalModel
end VasiuICM
