import RequestProject.Vasiu.IdealModuleVanishingPullback
import RequestProject.Vasiu.AbelianSchemeReducedNoetherianGlobalSections

/-! # Global sections of negative original identity divisors vanish

The actual identity factors through each positive infinitesimal thickening.
Consequently every negative-divisor section has zero identity value. The
proved structural global-function theorem, together with the actual kernel
inclusion, forces the section itself to vanish.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- This uses reducedness of the actual carrier and no cohomology premise. -/
theorem identity_negative_divisor_globalSection_eq_zero
    [AlgebraicGeometry.IsReduced A.carrier] (n : ℕ) (hn : n ≠ 0)
    (s : Γ((A.one.ker ^ n).toModules, ⊤)) : s = 0 := by
  have hpow : A.one.ker ^ n ≤ A.one.ker := by
    intro U
    change (A.one.ker.ideal U) ^ n ≤ A.one.ker.ideal U
    exact Ideal.pow_le_self hn
  have he := (A.one.ker ^ n).appTop_toModulesι_eq_zero A.one hpow s
  have hzero : Scheme.Modules.Hom.app (A.one.ker ^ n).toModulesι ⊤ s = 0 := by
    rw [← A.globalSections_eq_identity_pullback
      (Scheme.Modules.Hom.app (A.one.ker ^ n).toModulesι ⊤ s), he, map_zero]
  apply (A.one.ker ^ n).toModulesι_app_injective ⊤
  simpa only [map_zero] using! hzero

/-- The original negative-divisor H0 vanishes over every integral base. -/
theorem identity_negative_divisor_globalSection_eq_zero_of_integral_base
    [AlgebraicGeometry.IsIntegral S] (n : ℕ) (hn : n ≠ 0)
    (s : Γ((A.one.ker ^ n).toModules, ⊤)) : s = 0 := by
  letI : AlgebraicGeometry.IsReduced A.carrier :=
    smoothScheme_isReduced_of_integral_base A.hom
  exact A.identity_negative_divisor_globalSection_eq_zero n hn s

/-- The same actual H0 vanishing holds over reduced locally noetherian bases. -/
theorem identity_negative_divisor_globalSection_eq_zero_of_reduced_locallyNoetherian_base
    [AlgebraicGeometry.IsReduced S] [IsLocallyNoetherian S]
    (n : ℕ) (hn : n ≠ 0) (s : Γ((A.one.ker ^ n).toModules, ⊤)) : s = 0 := by
  letI : AlgebraicGeometry.IsReduced A.carrier :=
    smoothScheme_isReduced_of_reduced_locallyNoetherian_base A.hom
  exact A.identity_negative_divisor_globalSection_eq_zero n hn s

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identity_negative_divisor_globalSection_eq_zero
#print axioms VasiuICM.AbelianSchemeCore.identity_negative_divisor_globalSection_eq_zero_of_integral_base
#print axioms VasiuICM.AbelianSchemeCore.identity_negative_divisor_globalSection_eq_zero_of_reduced_locallyNoetherian_base
