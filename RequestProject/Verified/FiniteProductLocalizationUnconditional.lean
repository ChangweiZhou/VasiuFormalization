import RequestProject.Conditional.LocalizedProductFactor

/-!
# Localization of a finite product is the product of the localizations

`RequestProject/Conditional/LocalizedProductFactor.lean` isolated, as the named hypothesis
`VasiuICM.Conditional.FiniteProductLocalizationPackage`, the standard statement that
localizing a finite product of `R`-algebras at (the image of) a single element `π : R`
gives the product of the localizations of the factors:

> `(∏ j, F j)[1/π] ≃ ∏ j, (F j)[1/π]`, compatibly with the maps from `∏ j, F j`.

This file proves it and discharges the package.

Main results:

* `VasiuICM.Verified.isLocalization_pi_away` — the product of the localized factors *is* a
  localization of the product at the powers of the image of `π`;
* `VasiuICM.Verified.finiteProductLocalizationPackage` — the project's package, discharged.

This is the product-localization step of §7 of `Vasiu_integral_models_streamlined.tex`
(the selected-factor argument inside Proposition `prop:downward-descent`).
-/

universe u v w

namespace VasiuICM
namespace Verified

open VasiuICM.Conditional

section

variable (R : Type u) (ι : Type v) (F : ι → Type w)
variable [CommRing R] [Fintype ι] [∀ j, CommRing (F j)] [∀ j, Algebra R (F j)] (π : R)

/-- **The product of the localized factors is a localization of the product.**

For a finite family of `R`-algebras `F j` and `π : R`, the product
`∏ j, (F j)[1/π]` is a localization of `∏ j, F j` at the powers of the image of `π`.
This is the ring-theoretic content of
`VasiuICM.Conditional.FiniteProductLocalizationPackage`. -/
theorem isLocalization_pi_away :
    IsLocalization (Submonoid.powers (algebraMap R (∀ j, F j) π))
      (∀ j, Localization.Away (algebraMap R (F j) π)) := by
  have hmap : ∀ i, (Submonoid.powers (algebraMap R (∀ j, F j) π)).map (Pi.evalRingHom F i)
      = Submonoid.powers (algebraMap R (F i) π) := by
    intro i
    rw [Submonoid.map_powers]
    rfl
  haveI : ∀ i, IsLocalization
      ((Submonoid.powers (algebraMap R (∀ j, F j) π)).map (Pi.evalRingHom F i))
      (Localization.Away (algebraMap R (F i) π)) := by
    intro i; rw [hmap i]; infer_instance
  exact (IsLocalization.iff_map_piEvalRingHom F _ _).mpr inferInstance

/-- The comparison map of `VasiuICM.Conditional.FiniteProductLocalizationPackage`, as an
isomorphism of `∏ j, F j`-algebras. -/
noncomputable def piAwayAlgEquiv :
    Localization.Away (algebraMap R (∀ j, F j) π) ≃ₐ[∀ j, F j]
      (∀ j, Localization.Away (algebraMap R (F j) π)) :=
  haveI := isLocalization_pi_away R ι F π
  IsLocalization.algEquiv (Submonoid.powers (algebraMap R (∀ j, F j) π)) _ _

/-- **The finite-product localization package, discharged.**

`VasiuICM.Conditional.FiniteProductLocalizationPackage` — the atomic product-localization
interface of §7 of `Vasiu_integral_models_streamlined.tex` — is a theorem. -/
noncomputable def finiteProductLocalizationPackage :
    FiniteProductLocalizationPackage R ι F π := by
  letI algP : Algebra (Localization.Away π)
      (Localization.Away (algebraMap R (∀ j, F j) π)) :=
    (Localization.awayMap (algebraMap R (∀ j, F j)) π).toAlgebra
  letI algF : ∀ j, Algebra (Localization.Away π)
      (Localization.Away (algebraMap R (F j) π)) := fun j =>
    (Localization.awayMap (algebraMap R (F j)) π).toAlgebra
  have hcomm : ∀ x : Localization.Away π,
      piAwayAlgEquiv R ι F π (algebraMap (Localization.Away π)
        (Localization.Away (algebraMap R (∀ j, F j) π)) x)
        = algebraMap (Localization.Away π)
            (∀ j, Localization.Away (algebraMap R (F j) π)) x := by
    have key : ((piAwayAlgEquiv R ι F π).toRingEquiv.toRingHom.comp
          (algebraMap (Localization.Away π)
            (Localization.Away (algebraMap R (∀ j, F j) π))))
        = (algebraMap (Localization.Away π)
            (∀ j, Localization.Away (algebraMap R (F j) π))) := by
      refine IsLocalization.ringHom_ext (Submonoid.powers π) (RingHom.ext fun r => ?_)
      simp only [RingHom.coe_comp, Function.comp_apply]
      have h1 : algebraMap (Localization.Away π)
          (Localization.Away (algebraMap R (∀ j, F j) π))
          (algebraMap R (Localization.Away π) r)
          = algebraMap R (Localization.Away (algebraMap R (∀ j, F j) π)) r :=
        (awayMap_algebraMap_compat (B := ∀ j, F j) π r).symm
      have h2 : algebraMap (Localization.Away π)
          (∀ j, Localization.Away (algebraMap R (F j) π))
          (algebraMap R (Localization.Away π) r)
          = algebraMap R (∀ j, Localization.Away (algebraMap R (F j) π)) r := by
        funext j
        exact (awayMap_algebraMap_compat (B := F j) π r).symm
      rw [h1, h2]
      have : algebraMap R (Localization.Away (algebraMap R (∀ j, F j) π)) r
          = algebraMap (∀ j, F j) (Localization.Away (algebraMap R (∀ j, F j) π))
              (algebraMap R (∀ j, F j) r) :=
        (IsScalarTower.algebraMap_apply R (∀ j, F j) _ r)
      rw [this]
      show piAwayAlgEquiv R ι F π _ = _
      rw [AlgEquiv.commutes]
      rfl
    intro x
    exact congrArg (fun f : Localization.Away π →+* _ => f x) key
  exact
    { localizationEquiv :=
        AlgEquiv.ofRingEquiv (f := (piAwayAlgEquiv R ι F π).toRingEquiv) hcomm
      localizationEquiv_algebraMap := by
        intro x j
        show (piAwayAlgEquiv R ι F π
          (algebraMap (∀ j, F j) (Localization.Away (algebraMap R (∀ j, F j) π)) x)) j = _
        rw [AlgEquiv.commutes]
        rfl }

end

end Verified
end VasiuICM
