import Mathlib
import RequestProject.Conditional.CompletedInvariantBaseChange

/-!
# Canonical generic normalization for the completed local kernel

This file implements the canonical normalization architecture required in the
long-run continuation of the finite `2`-group argument.  Normalization is the
integral closure of the completed generic tensor algebra, rather than an
arbitrary normal algebra equipped with an extension-of-automorphisms field.
The action on the integral closure is obtained from Mathlib's
`AlgEquiv.mapIntegralClosure`.
-/

namespace VasiuICM.Conditional

set_option synthInstance.maxHeartbeats 100000

open scoped TensorProduct

/-- **Long-run §2 (canonical generic algebra):** for an `R`-algebra `C`, this is
`Frac(R) ⊗[R] C`. -/
abbrev CompletedGenericAlgebra (R C : Type*) [CommRing R] [CommRing C]
    [Algebra R C] : Type _ := CompletedBaseChange R (FractionRing R) C

/-- **Long-run §2 (canonical normalization):** the integral closure of `R`
inside `Frac(R) ⊗[R] C`. -/
abbrev CanonicalCompletedNormalization (R C : Type*) [CommRing R] [CommRing C]
    [Algebra R C] : Type _ := integralClosure R (CompletedGenericAlgebra R C)

variable {R C Q : Type*} [CommRing R] [IsDomain R] [CommRing C] [Algebra R C]
  [Group Q]

/-- **Long-run §3:** the quotient action on `C` extends to the generic tensor
algebra by acting on its second factor. -/
noncomputable def completedGenericAction (ρ : Q →* (C ≃ₐ[R] C)) :
    Q →* (CompletedGenericAlgebra R C ≃ₐ[FractionRing R]
      CompletedGenericAlgebra R C) :=
  completedAdjacentAction (A := R) (R := FractionRing R) ρ

/-- **Long-run §3, pure-tensor formula:** the generic action fixes the fraction
field factor and acts by `ρ` on `C`.
-/
@[simp]
theorem completedGenericAction_tmul (ρ : Q →* (C ≃ₐ[R] C))
    (q : Q) (r : FractionRing R) (c : C) :
    completedGenericAction ρ q (r ⊗ₜ[R] c) = r ⊗ₜ[R] ρ q c := by
  convert completedAdjacentAction_tmul ρ q r c using 1
  all_goals rfl

/-- The generic action, regarded as an `R`-algebra action. -/
noncomputable def completedGenericActionRestrict (ρ : Q →* (C ≃ₐ[R] C)) :
    Q →* (CompletedGenericAlgebra R C ≃ₐ[R] CompletedGenericAlgebra R C) where
  toFun q := (completedGenericAction ρ q).restrictScalars R
  map_one' := by ext x; simp [completedGenericAction]
  map_mul' q₁ q₂ := by ext x; simp [completedGenericAction]

/-- **Long-run §4:** if the original order-two action has invariant ring `R`,
then the fixed algebra of the generic tensor action is `FractionRing R`.
-/
theorem completedGeneric_isInvariant [Fintype Q]
    (ρ : Q →* (C ≃ₐ[R] C))
    (hInv : letI : MulSemiringAction Q C := MulSemiringAction.compHom _ ρ;
      Algebra.IsInvariant R C Q)
    (hcard : Fintype.card Q = 2)
    (hTwo : IsUnit (2 : FractionRing R)) :
    letI : MulSemiringAction Q (CompletedGenericAlgebra R C) :=
      MulSemiringAction.compHom _ (completedGenericAction ρ)
    Algebra.IsInvariant (FractionRing R) (CompletedGenericAlgebra R C) Q := by
  exact isInvariant_baseChange_orderTwo ρ hInv hcard hTwo

/-- **Long-run §5:** an automorphism of the generic algebra canonically
restricts to its integral closure.  This is precisely
`AlgEquiv.mapIntegralClosure`, with scalars restricted from `FractionRing R` to
`R`; no extension datum is assumed. -/
noncomputable def canonicalNormalizationAut
    (σ : CompletedGenericAlgebra R C ≃ₐ[FractionRing R]
      CompletedGenericAlgebra R C) :
    CanonicalCompletedNormalization R C ≃ₐ[R]
      CanonicalCompletedNormalization R C :=
  (σ.restrictScalars R).mapIntegralClosure

/-- **Long-run §5:** the canonical automorphisms assemble into an action on the
canonical normalization. -/
noncomputable def canonicalNormalizationAction (ρ : Q →* (C ≃ₐ[R] C)) :
    Q →* (CanonicalCompletedNormalization R C ≃ₐ[R]
      CanonicalCompletedNormalization R C) where
  toFun q := canonicalNormalizationAut (completedGenericAction ρ q)
  map_one' := by
    ext x
    simp [canonicalNormalizationAut, completedGenericAction]
  map_mul' q₁ q₂ := by
    ext x
    simp [canonicalNormalizationAut, completedGenericAction]

/-- **Long-run §5, inclusion compatibility:** inclusion of the integral closure
into the generic algebra intertwines the canonical and generic actions.
-/
@[simp]
theorem canonicalNormalizationAction_coe
    (ρ : Q →* (C ≃ₐ[R] C)) (q : Q)
    (x : CanonicalCompletedNormalization R C) :
    ((canonicalNormalizationAction ρ q x : CanonicalCompletedNormalization R C) :
      CompletedGenericAlgebra R C) = completedGenericAction ρ q x := by
  convert AlgEquiv.coe_mapIntegralClosure _ _ using 1
  all_goals rfl

/-- **Long-run §6 (narrow excellence input):** only standard finiteness,
normality, and faithfulness facts for the canonical integral closure and its
generic algebra.  It contains no action, invariant-ring identity, factor count,
quadratic data, parity, or étaleness conclusion. -/
structure ExcellentGenericNormalizationPackage (R C : Type*) [CommRing R]
    [IsDomain R] [CommRing C] [Algebra R C] where
  /-- The canonical normalization is module-finite over `R`. -/
  finite : Module.Finite R (CanonicalCompletedNormalization R C)
  /-- The canonical normalization is normal. -/
  normal : IsIntegrallyClosed (CanonicalCompletedNormalization R C)
  /-- The canonical normalization is faithful over `R`. -/
  faithful : FaithfulSMul R (CanonicalCompletedNormalization R C)
  /-- The generic tensor algebra is faithful over `FractionRing R`; equivalently,
  its structural map from the fraction field is injective. -/
  genericFaithful : FaithfulSMul (FractionRing R) (CompletedGenericAlgebra R C)

/-- **Long-run §7, integrality reflection helper:** if the image in the generic
algebra of a fraction is integral over `R`, injectivity of the generic structural
map implies that fraction is integral over `R`.
-/
theorem integral_fraction_element_of_integral_image
    [FaithfulSMul (FractionRing R) (CompletedGenericAlgebra R C)]
    (y : FractionRing R)
    (hy : IsIntegral R
      (algebraMap (FractionRing R) (CompletedGenericAlgebra R C) y)) :
    IsIntegral R y := by
  exact IsIntegral.tower_bot
    (FaithfulSMul.algebraMap_injective (FractionRing R)
      (CompletedGenericAlgebra R C)) hy

/-- **Long-run §7:** the fixed ring of the canonical normalization is proved to
be `R`.  A fixed integral element is fixed in the generic tensor algebra, hence
comes from a fraction `y`; injectivity reflects integrality to `y`, and integral
closedness of `R` puts `y` back in `R`.
-/
theorem canonicalNormalization_isInvariant [Fintype Q]
    [IsIntegrallyClosed R]
    (ρ : Q →* (C ≃ₐ[R] C))
    (hInv : letI : MulSemiringAction Q C := MulSemiringAction.compHom _ ρ;
      Algebra.IsInvariant R C Q)
    (hcard : Fintype.card Q = 2)
    (hTwo : IsUnit (2 : FractionRing R))
    (P : ExcellentGenericNormalizationPackage R C) :
    letI : MulSemiringAction Q (CanonicalCompletedNormalization R C) :=
      MulSemiringAction.compHom _ (canonicalNormalizationAction ρ)
    Algebra.IsInvariant R (CanonicalCompletedNormalization R C) Q := by
  letI : MulSemiringAction Q (CanonicalCompletedNormalization R C) :=
    MulSemiringAction.compHom _ (canonicalNormalizationAction ρ)
  letI := P.genericFaithful
  apply Algebra.IsInvariant.mk
  intro b hb
  obtain ⟨y, hy⟩ : ∃ y : FractionRing R,
      algebraMap (FractionRing R) (CompletedGenericAlgebra R C) y = b := by
    apply (completedGeneric_isInvariant ρ hInv hcard hTwo).isInvariant
    intro g
    exact congr_arg Subtype.val (hb g)
  have hy_integral : IsIntegral R y := by
    apply integral_fraction_element_of_integral_image (R := R) (C := C) y
    exact hy.symm ▸ b.2
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy_integral
  use r
  apply Subtype.ext
  simpa [← hr] using! hy

end VasiuICM.Conditional