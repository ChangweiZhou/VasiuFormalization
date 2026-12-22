import RequestProject.Vasiu.StandardModularIntegralLevelThreeModel
import RequestProject.Vasiu.StandardModularLevelThreeGenericScheme

/-!
# The integral fine level-three model at the exact modular arithmetic base

This module specializes
`RequestProject/Vasiu/StandardModularIntegralLevelThreeModel.lean` to the
arithmetic base actually used by the production, namely the local ring
`O = O_(v)` of the fixed modular reflex prime `v` (`basePrime p hp`), and
identifies the generic fibre of the resulting integral model with the **already
fixed** rational fine level-three modular scheme of
`StandardModularFineLevelThreeScheme`.

Contents.

* `ratAlgebra`, `isFractionRing_rat` — the modular reflex-prime local ring is a
  subring of `ℚ` with fraction field `ℚ`.  This closes the gap recorded in
  `StandardModularVa3ComparisonBase`: "the honest next step is to establish the
  fraction-ring structure of the modular reflex-prime local ring explicitly,
  mirroring `instIsFractionRingIntLocalizedAtRat`".
* `modularIntegralLevelThreeModel` — the actual `IntegralModelScheme` over
  `Spec O_(v)` given by the level-three presentation over `O_(v)`.
* `genericFibreIsoFixed`, `genericFibreIsoFixed_over` — its actual generic
  fibre is isomorphic, **as a scheme over `Spec Frac(O_(v))`**, to the fixed
  rational fine level-three modular scheme, i.e. to the carrier of
  `StandardModularLevelThreeGenericScheme.fixedGenericShimuraVariety`.

What is *not* claimed: smoothness, faithful flatness and the extension property
[Va3, 3.2.3 3)] of this model are not proved here, so no
`IsIntegralCanonicalModel` statement is asserted.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularIntegralLevelThreeProduction

open CategoryTheory AlgebraicGeometry
open StandardModularIntegralLevelThree StandardModularIntegralLevelThreeModel
open ModularCurveLiteralSemantics StandardModularLevelThreeGenericScheme
open StandardModularIntegralComponentBase

-- `Mathlib.RingTheory.DedekindDomain.Instances` supplies a second, Dedekind-theoretic
-- `Algebra O (FractionRing O)` instance for a localization at a prime, which forms a
-- diamond with the standard localization one used by `ICMGeometry.genericBase`.
-- We de-prioritize it so that all fraction-field structure maps below are the standard ones.
attribute [local instance 0] instAlgebraAtPrimeFractionRing

variable (p : ℕ) (hp : p.Prime)

/-- The modular reflex-prime local ring `O_(v)` as a subring of `ℚ`. -/
instance ratAlgebra : Algebra ((basePrime p hp).localRing) ℚ :=
  (localRingToRat p hp).toAlgebra

theorem algebraMap_rat_eq : algebraMap ((basePrime p hp).localRing) ℚ = localRingToRat p hp := rfl

/-- **`ℚ` is the fraction field of the modular reflex-prime local ring.** -/
instance isFractionRing_rat : IsFractionRing ((basePrime p hp).localRing) ℚ := by
  letI : FaithfulSMul ((basePrime p hp).localRing) ℚ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (localRingToRat_injective p hp)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x, y, -, hxy⟩ := IsFractionRing.div_surjective (A := ℤ) z
  refine ⟨(modularBasePrimeRingEquiv p hp).symm (algebraMap ℤ (IntLocalizedAt p hp) x),
    (modularBasePrimeRingEquiv p hp).symm (algebraMap ℤ (IntLocalizedAt p hp) y), ?_⟩
  have hx : algebraMap ((basePrime p hp).localRing) ℚ
      ((modularBasePrimeRingEquiv p hp).symm (algebraMap ℤ (IntLocalizedAt p hp) x))
      = (x : ℚ) := by
    show (intLocalizedAtToRat p hp) ((modularBasePrimeRingEquiv p hp)
      ((modularBasePrimeRingEquiv p hp).symm (algebraMap ℤ (IntLocalizedAt p hp) x))) = _
    rw [RingEquiv.apply_symm_apply]
    simp
  have hy : algebraMap ((basePrime p hp).localRing) ℚ
      ((modularBasePrimeRingEquiv p hp).symm (algebraMap ℤ (IntLocalizedAt p hp) y))
      = (y : ℚ) := by
    show (intLocalizedAtToRat p hp) ((modularBasePrimeRingEquiv p hp)
      ((modularBasePrimeRingEquiv p hp).symm (algebraMap ℤ (IntLocalizedAt p hp) y))) = _
    rw [RingEquiv.apply_symm_apply]
    simp
  rw [hx, hy]
  simpa using! hxy.symm

/-- **The integral fine level-three model at the exact modular arithmetic
base.** -/
def modularIntegralLevelThreeModel : IntegralModelScheme ((basePrime p hp).localRing) where
  carrier := StandardModularIntegralLevelThreeModel.scheme ((basePrime p hp).localRing)
  structureMorphism :=
    StandardModularIntegralLevelThreeModel.structureMorphism ((basePrime p hp).localRing)

theorem genericBaseToRat_algebraMap (o : (basePrime p hp).localRing) :
    genericBaseToRat p hp (algebraMap ((basePrime p hp).localRing)
      (FractionRing ((basePrime p hp).localRing)) o) = algebraMap _ ℚ o :=
  IsFractionRing.lift_algebraMap (localRingToRat_injective p hp) o

/-- **The generic fibre of the integral level-three model at the modular
arithmetic base is the fixed rational fine level-three modular scheme.**
This is the instance at `Q = ℚ`, `b = genericBaseToRat` of
`StandardModularIntegralLevelThreeModel.genericFibreIsoOfFractionField`;
the target is the carrier of `fixedGenericShimuraVariety` because
`CoordinateRing ℚ` is definitionally the fixed rational level-three
coordinate ring (`coordinateRing_rat`). -/
def genericFibreIsoFixed :
    ICMGeometry.genericFibre (modularIntegralLevelThreeModel p hp).structureMorphism ≅
      StandardModularFineLevelThreeScheme.scheme.left :=
  genericFibreIsoOfFractionField ((basePrime p hp).localRing) ℚ

/-- The fixed rational level-three structure morphism, viewed over the modular
arithmetic generic base, is `Spec` of the composite ring map. -/
theorem fixedGenericStructureMorphism_eq :
    fixedGenericStructureMorphism p hp
      = Spec.map (CommRingCat.ofHom
          ((algebraMap ℚ (CoordinateRing ℚ)).comp (genericBaseToRat p hp))) := by
  show Spec.map (CommRingCat.ofHom
      (algebraMap ℚ StandardModularFineLevelThreeScheme.CoordinateRing)) ≫
      Spec.map (CommRingCat.ofHom (genericBaseToRat p hp)) = _
  rw [← Spec.map_comp]
  rfl

/-- **The identification is one of `Frac(O_(v))`-schemes**, for the structure
morphism `fixedGenericStructureMorphism` under which the fixed rational scheme
is a scheme over the modular arithmetic generic base.  This is exactly the
datum `e` required by `ICMGeometry.IsIntegralCanonicalModel` at the fixed
modular generic scheme. -/
theorem genericFibreIsoFixed_over :
    (genericFibreIsoFixed p hp).hom ≫ fixedGenericStructureMorphism p hp
      = ICMGeometry.genericFibreStruct
          (modularIntegralLevelThreeModel p hp).structureMorphism := by
  rw [fixedGenericStructureMorphism_eq]
  exact genericFibreIsoOfFractionField_over ((basePrime p hp).localRing) ℚ
    (genericBaseToRat p hp) (genericBaseToRat_algebraMap p hp)

/-! ## The integral canonical model property at the fixed modular objects -/

/-- **`3` is a unit of the modular reflex-prime local ring** when `p ≥ 5`:
`p` does not divide `3`. -/
theorem three_isUnit (five_le_p : 5 ≤ p) : IsUnit (3 : (basePrime p hp).localRing) := by
  have hmem : (3 : ℤ) ∈ intPrimeCompl p hp := by
    rw [mem_intPrimeCompl_iff]
    intro hdvd
    have hle : (p : ℤ) ≤ 3 := Int.le_of_dvd (by norm_num) hdvd
    omega
  have h1 : IsUnit (algebraMap ℤ (IntLocalizedAt p hp) 3) :=
    IsLocalization.map_units (IntLocalizedAt p hp) ⟨3, hmem⟩
  rw [map_ofNat] at h1
  have h2 := h1.map (modularBasePrimeRingEquiv p hp).symm
  rwa [map_ofNat] at h2

/-- **The integral fine level-three model is smooth over `Spec O_(v)`.** -/
theorem modularIntegralLevelThreeModel_smooth :
    Smooth (modularIntegralLevelThreeModel p hp).structureMorphism :=
  StandardModularIntegralLevelThreeModel.smooth_structureMorphism _

/-- **The integral fine level-three model is surjective onto `Spec O_(v)`.** -/
theorem modularIntegralLevelThreeModel_surjective (five_le_p : 5 ≤ p) :
    Surjective (modularIntegralLevelThreeModel p hp).structureMorphism :=
  StandardModularIntegralLevelThreeModel.surjective_structureMorphism _ (three_isUnit p hp five_le_p)

/-- **The retained classical input: the extension property of the fine
level-three modular curve at the fixed reflex prime** [Va3, 3.2.3 3)].

This is the single narrow classical theorem that Part A of the modular
production cannot derive: every `Frac(O_(v))`-morphism from the generic fibre
of a healthy regular `O_(v)`-scheme to the generic fibre of the level-three
model extends uniquely over `O_(v)`.  Note that it is stated *at the already
fixed objects*: the arithmetic base is the fixed modular reflex-prime local
ring, the model is the actual integral fine level-three model constructed
above, and the test class is the one attached to that base.  No scheme, level
or morphism is chosen by this premise. -/
structure Va3LevelThreeExtensionProperty
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing)) : Prop where
  /-- [Va3, 3.2.3 3)] at the fixed integral level-three model. -/
  hasExtensionProperty : ICMGeometry.HasExtensionProperty T
    (modularIntegralLevelThreeModel p hp).structureMorphism

/-- **The integral canonical model theorem at the fixed modular generic
scheme.**

Given the extension property [Va3, 3.2.3 3)] — the one clause that is a
classical Néron–Ogg–Shafarevich-type statement about the level-three modular
curve and is *stated here at the exact fixed morphism*, not at a
caller-selected one — the actual integral fine level-three model over the
actual modular arithmetic base `Spec O_(v)` is an actual integral canonical
model of the actual fixed rational fine level-three modular scheme, i.e. of
the carrier of `fixedGenericShimuraVariety`.

The other three clauses are proved, not assumed:

* smoothness [Va3, 3.2.3 2)] from the standard-smooth presentation;
* surjectivity (with flatness, "faithfully flat" of [Va3, 3.2.3 1)]) from the
  nonempty geometric fibres;
* the generic-fibre identification from `genericFibreIsoFixed_over`. -/
theorem modularIntegralLevelThreeModel_isIntegralCanonicalModel (five_le_p : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing))
    (hEP : Va3LevelThreeExtensionProperty p hp T) :
    ICMGeometry.IsIntegralCanonicalModel T
      (modularIntegralLevelThreeModel p hp).structureMorphism
      (fixedGenericStructureMorphism p hp)
      (genericFibreIsoFixed p hp) where
  smooth := modularIntegralLevelThreeModel_smooth p hp
  surjective := modularIntegralLevelThreeModel_surjective p hp five_le_p
  genericIso_over := genericFibreIsoFixed_over p hp
  extensionProperty := hEP.hasExtensionProperty

end StandardModularIntegralLevelThreeProduction
end VasiuICM
