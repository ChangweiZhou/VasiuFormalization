import RequestProject.Conditional.CorrectedPreabelianTransferSourceData
import RequestProject.Vasiu.StandardModularPrimeToPLevelNeatness
import RequestProject.Vasiu.ModularCurveLiteralSemantics

/-!
# Exact prime-to-p principal-level indices for the modular canonical model

This file starts the production canonical-model tower at the prime-to-`p`
levels `GL₂(Z_p)K^p(N)`, where `N >= 3` and `Nat.Coprime N p`. The index below
records the represented modular `GL₂`, this exact production level, the cover
Shimura datum, the chosen reflex prime, and the represented Hodge domain in one
dependent object.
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

/-- The exact canonical-model complex index for the modular curve at the
production level `GL₂(Z_p)K^p(N)`, with `N >= 3` prime to `p`. -/
noncomputable def principalComplexIndex
    (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p) :
    CanonicalModelComplexIndex ModularCurveLiteralSemantics.boundary where
  group := ModularCurveShimura.rationalGroup
  level := standardModularCoverPrimeToPFiniteAdelicLevel p hp c
  datum := ModularCurveLiteralSemantics.Datum.cover
  reflexPrime := ModularCurveLiteralSemantics.basePrime p hp
  hodgeDomain := rationalHodgeDomain

/-- The exact level in the production canonical-model index has no
nontrivial rational torsion in any finite-adelic conjugate. -/
theorem principalComplexIndex_level_isConjugateRationallyTorsionFree
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ModularCurveShimura.IsConjugateRationallyTorsionFreeLevel
      (principalComplexIndex p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).level.subgroup := by
  exact standardModularCoverPrimeToPLevelThree_isConjugateRationallyTorsionFree
    p hp hp5

end StandardModularCanonicalModel
end VasiuICM
