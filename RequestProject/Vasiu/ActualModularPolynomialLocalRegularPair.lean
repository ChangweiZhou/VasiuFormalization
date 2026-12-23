import RequestProject.Vasiu.ActualModularPolynomialRegularPair
import RequestProject.Reuse.FlatRegularPair
import RequestProject.Reuse.QuotSMulRegularEq
import Mathlib.RingTheory.Flat.Localization

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial

theorem actualModularPolynomialLocal_exists_regular_pair
    (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (q : Ideal (Polynomial (basePrime p hp).localRing)) [q.IsPrime]
    (hpq : (p : Polynomial (basePrime p hp).localRing) ∈ q)
    (hq : q.height = 2) :
    ∃ f : Polynomial (basePrime p hp).localRing,
      q = Ideal.span {(p : Polynomial (basePrime p hp).localRing), f} ∧
      maximalIdeal (Localization.AtPrime q) = Ideal.span
        {(p : Localization.AtPrime q), algebraMap _ (Localization.AtPrime q) f} ∧
      IsSMulRegular (Localization.AtPrime q) (p : Localization.AtPrime q) ∧
      IsSMulRegular (QuotSMulTop (p : Localization.AtPrime q) (Localization.AtPrime q))
        (algebraMap _ (Localization.AtPrime q) f) := by
  obtain ⟨f, hf, _, hr, hs⟩ := actualModularPolynomial_exists_regular_pair p hp h5 q hpq hq
  have ht := flat_regularPair (Polynomial (basePrime p hp).localRing)
    (Localization.AtPrime q) (p : Polynomial (basePrime p hp).localRing) f hr hs
  have hx : IsSMulRegular (Localization.AtPrime q) (p : Localization.AtPrime q) := by
    simpa only [map_natCast] using! ht.1
  have hy := quotSMulTop_regular_of_eq (Localization.AtPrime q) _ (p : Localization.AtPrime q)
    (algebraMap _ (Localization.AtPrime q) f) (map_natCast _ p) ht.2
  refine ⟨f, hf, ?_, hx, hy⟩
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  have he := congrArg (Ideal.map (algebraMap _ (Localization.AtPrime q))) hf
  simpa only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast] using! he
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularPolynomialLocal_exists_regular_pair
