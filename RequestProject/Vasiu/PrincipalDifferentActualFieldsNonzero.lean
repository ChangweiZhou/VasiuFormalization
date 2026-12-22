import RequestProject.Vasiu.PrincipalDifferentTraceAdjoint

/-! Nonvanishing on the supplied fraction fields, without changing their actions
 to the native FractionRing actions. -/
noncomputable section
universe u v w z
open scoped nonZeroDivisors
namespace VasiuICM
variable (P : Type u) [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
  (B : Type v) [CommRing B] [IsDomain B] [IsDedekindDomain B]
  [Algebra P B] [Module.IsTorsionFree P B]
  (E : Type w) [Field E] [Algebra P E] [IsFractionRing P E]
  (F : Type z) [Field F] [Algebra B F] [IsFractionRing B F]
  [Algebra P F] [IsScalarTower P B F]
  [Algebra E F] [IsScalarTower P E F]
  [Module.Finite E F] [Algebra.IsSeparable E F] [IsIntegralClosure B P F]

include E F in
 theorem differentIdeal_ne_bot_actualFields : differentIdeal P B ≠ ⊥ := by
  intro hz
  have he := coeIdeal_differentIdeal P E F B
  rw [hz] at he
  have hn : (FractionalIdeal.dual P E (1 : FractionalIdeal B⁰ F))⁻¹ ≠ 0 :=
    inv_ne_zero (FractionalIdeal.dual_ne_zero P E one_ne_zero)
  apply hn
  simpa only [FractionalIdeal.coeIdeal_bot] using! he.symm

include E F in
 theorem principalDifferent_generator_ne_zero_actualFields
    (h : B) (hd : differentIdeal P B = Ideal.span {h}) : h ≠ 0 := by
  intro hz
  apply differentIdeal_ne_bot_actualFields P B E F
  simpa only [hz, Ideal.span_singleton_zero] using! hd

end VasiuICM
#print axioms VasiuICM.principalDifferent_generator_ne_zero_actualFields
