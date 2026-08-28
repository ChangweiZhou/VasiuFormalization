import Mathlib.Algebra.Algebra.Tower
import Mathlib.GroupTheory.MonoidLocalization.Away
import Mathlib.RingTheory.Localization.Defs

namespace VasiuICM.Conditional

noncomputable section

variable
  {R B L₁ L₂ : Type*}
  [CommRing R] [CommRing B]
  [CommRing L₁] [CommRing L₂]
  [Algebra R B]
  (π : R)
  [Algebra B L₁] [Algebra B L₂]
  [Algebra R L₁] [Algebra R L₂]
  [Algebra (Localization.Away π) L₁]
  [Algebra (Localization.Away π) L₂]
  [IsScalarTower R B L₁]
  [IsScalarTower R B L₂]
  [IsScalarTower R (Localization.Away π) L₁]
  [IsScalarTower R (Localization.Away π) L₂]

/-- The generic bottom-base restriction lemma requested in the source's
one-step localization argument: a `B`-algebra equivalence between algebras over
`R[1/π]` respects the localized base map whenever both base maps extend the
given `R`-structures. -/
theorem localizationBaseMap_comp_equiv
    (e : L₁ ≃ₐ[B] L₂) :
    e.toRingHom.comp
        (algebraMap (Localization.Away π) L₁)
      =
    algebraMap (Localization.Away π) L₂ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers π)
  ext r
  change e (algebraMap (Localization.Away π) L₁
      (algebraMap R (Localization.Away π) r)) =
    algebraMap (Localization.Away π) L₂
      (algebraMap R (Localization.Away π) r)
  calc
    e (algebraMap (Localization.Away π) L₁
        (algebraMap R (Localization.Away π) r)) =
      e (algebraMap B L₁ (algebraMap R B r)) := by
        rw [← IsScalarTower.algebraMap_apply R (Localization.Away π) L₁]
        rw [← IsScalarTower.algebraMap_apply R B L₁]
    _ = algebraMap B L₂ (algebraMap R B r) := by
      exact e.commutes (algebraMap R B r)
    _ = algebraMap (Localization.Away π) L₂
        (algebraMap R (Localization.Away π) r) := by
      rw [← IsScalarTower.algebraMap_apply R (Localization.Away π) L₂]
      rw [← IsScalarTower.algebraMap_apply R B L₂]

/-- The packaged generic restriction construction requested in the source's
bottom-base localization argument. -/
noncomputable def AlgEquiv.restrictScalarsLocalizationOfTower
    (e : L₁ ≃ₐ[B] L₂) :
    L₁ ≃ₐ[Localization.Away π] L₂ := by
  exact AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (by
    intro x
    exact DFunLike.congr_fun
      (localizationBaseMap_comp_equiv (π := π) e) x)

end

end VasiuICM.Conditional
