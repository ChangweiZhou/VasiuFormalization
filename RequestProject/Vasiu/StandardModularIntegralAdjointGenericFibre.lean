import RequestProject.Vasiu.StandardModularIntegralAdjointLocalization
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Generic base change of the concrete integral deck quotient

Va3 §3.4.5 describes a finite quotient of an integral level and its generic
quotient. For the repository's explicit order-two deck algebra, the needed
base-change assertion follows from localization of invariants. These are
cartesian squares for the actual coordinate maps, so the resulting generic
identification also identifies the quotient projection.

The concrete quotient is `Spec` of the fixed coordinate algebra, with the
inclusion of that algebra as projection. Its identification with a particular
adelic level is a separate assertion. No finite-level extension property or
Shimura-level identification is assumed or concluded here.
-/

noncomputable section

namespace VasiuICM.StandardModularIntegralAdjointBaseChange

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open StandardModularIntegralLevelThree StandardModularIntegralAdjointQuotient

variable (R : Type) [CommRing R]

/-- The concrete cover and quotient structure maps. -/
abbrev coverStructure := Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))

abbrev quotientStructure :=
  Spec.map (CommRingCat.ofHom (algebraMap R (adjointSubalgebra R)))

/-- The quotient projection is the spectrum of the actual fixed-ring inclusion. -/
abbrev quotientProjection := Spec.map (CommRingCat.ofHom
  (algebraMap (adjointSubalgebra R) (CoordinateRing R)))

@[reassoc (attr := simp)]
theorem quotientProjection_structure :
    quotientProjection R ≫ quotientStructure R = coverStructure R := by
  rw [quotientProjection, quotientStructure, coverStructure, ← Spec.map_comp]
  congr 1

variable (K : Type) [CommRing K] [Algebra R K]

abbrev baseMap := Spec.map (CommRingCat.ofHom (algebraMap R K))

abbrev coverMap := Spec.map (CommRingCat.ofHom (coordMap R K))

abbrev quotientMap := Spec.map (CommRingCat.ofHom (adjointCoordMap R K))

/-- Localizing the actual cover coordinate algebra gives its cartesian base square. -/
theorem cover_isPullback (M : Submonoid R) [IsLocalization M K] :
    IsPullback (coverMap R K) (coverStructure K) (coverStructure R) (baseMap R K) := by
  letI : Algebra (CoordinateRing R) (CoordinateRing K) := instAlgebraCoordinateRing R K
  haveI : IsLocalization (M.map (algebraMap R (CoordinateRing R))) (CoordinateRing K) := by
    simpa only [Algebra.algebraMapSubmonoid] using! isLocalization_coordinateRing R M K
  apply isPullback_SpecMap_of_isPushout
  apply CommRingCat.isPushout_of_isLocalization _ _ ?_ M
  exact RingHom.ext fun r => (coordMap_algebraMap R K r).symm

/-- The invariant algebra of the localized cover is the actual base change
of the integral invariant algebra. -/
theorem quotient_isPullback (M : Submonoid R) [IsLocalization M K]
    (h2 : IsUnit (2 : R)) :
    IsPullback (quotientMap R K) (quotientStructure K)
      (quotientStructure R) (baseMap R K) := by
  letI : Algebra (adjointSubalgebra R) (adjointSubalgebra K) := algebraAdjointLocalization R K
  haveI : IsLocalization (M.map (algebraMap R (adjointSubalgebra R)))
      (adjointSubalgebra K) := by
    simpa only [Algebra.algebraMapSubmonoid] using! isLocalization_adjointSubalgebra R K M h2
  apply isPullback_SpecMap_of_isPushout
  apply CommRingCat.isPushout_of_isLocalization _ _ ?_ M
  exact RingHom.ext fun r => (adjointCoordMap_algebraMap R K r).symm

/-- Actual generic base change of the cover. -/
def coverGenericFibreIso (M : Submonoid R) [IsLocalization M K] :
    pullback (coverStructure R) (baseMap R K) ≅ Spec (CommRingCat.of (CoordinateRing K)) :=
  (cover_isPullback R K M).isoPullback.symm

/-- Actual generic base change of the quotient, without a supplied comparison. -/
def quotientGenericFibreIso (M : Submonoid R) [IsLocalization M K]
    (h2 : IsUnit (2 : R)) :
    pullback (quotientStructure R) (baseMap R K) ≅
      Spec (CommRingCat.of (adjointSubalgebra K)) :=
  (quotient_isPullback R K M h2).isoPullback.symm

@[reassoc (attr := simp)]
theorem coverGenericFibreIso_hom_structure (M : Submonoid R) [IsLocalization M K] :
    (coverGenericFibreIso R K M).hom ≫ coverStructure K = pullback.snd _ _ :=
  (cover_isPullback R K M).isoPullback_inv_snd

@[reassoc (attr := simp)]
theorem quotientGenericFibreIso_hom_structure (M : Submonoid R) [IsLocalization M K]
    (h2 : IsUnit (2 : R)) :
    (quotientGenericFibreIso R K M h2).hom ≫ quotientStructure K = pullback.snd _ _ :=
  (quotient_isPullback R K M h2).isoPullback_inv_snd

/-- The coordinate localization and the actual quotient inclusion commute. -/
theorem quotientProjection_localization :
    quotientProjection K ≫ quotientMap R K = coverMap R K ≫ quotientProjection R := by
  rw [quotientProjection, quotientMap, coverMap, ← Spec.map_comp, ← Spec.map_comp]
  congr 1

/-- The base change of the actual integral quotient projection. -/
def baseChangedQuotientProjection :
    pullback (coverStructure R) (baseMap R K) ⟶
      pullback (quotientStructure R) (baseMap R K) :=
  pullback.map _ _ _ _ (quotientProjection R) (𝟙 _) (𝟙 _)
    (by simp) (by simp)

/-- The generic isomorphisms identify the base-changed integral projection
with the quotient projection on the generic coordinate rings. -/
theorem genericFibre_projection_square (M : Submonoid R) [IsLocalization M K]
    (h2 : IsUnit (2 : R)) :
    baseChangedQuotientProjection R K ≫ (quotientGenericFibreIso R K M h2).hom =
      (coverGenericFibreIso R K M).hom ≫ quotientProjection K := by
  apply (cancel_mono (quotientGenericFibreIso R K M h2).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · simp only [baseChangedQuotientProjection, pullback.map, pullback.lift_fst,
      Category.assoc, quotientGenericFibreIso, Iso.symm_inv,
      IsPullback.isoPullback_hom_fst]
    rw [quotientProjection_localization, ← Category.assoc]
    exact congrArg (fun f => f ≫ quotientProjection R)
      (cover_isPullback R K M).isoPullback_inv_fst.symm
  · simp [baseChangedQuotientProjection, quotientGenericFibreIso,
      coverGenericFibreIso, Category.assoc]

/-- Over the actual arithmetic base `ℤ_(p)` for `p ≥ 5`, base change to its
fraction field `ℚ` is the rational fixed-ring quotient. -/
def modularQuotientGenericFibreIso (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    pullback (quotientStructure (IntLocalizedAt p hp)) (baseMap (IntLocalizedAt p hp) ℚ) ≅
      Spec (CommRingCat.of (adjointSubalgebra ℚ)) :=
  quotientGenericFibreIso (IntLocalizedAt p hp) ℚ
    (nonZeroDivisors (IntLocalizedAt p hp)) (isUnit_two_intLocalizedAt p hp hp5)

/-- The rational quotient's structure map to the canonical fraction-field
base, using the uniquely compatible fraction-field equivalence. -/
def rationalQuotientCanonicalStructure (p : ℕ) (hp : p.Prime) :
    Spec (CommRingCat.of (adjointSubalgebra ℚ)) ⟶
      Spec (CommRingCat.of (FractionRing (IntLocalizedAt p hp))) :=
  Spec.map (CommRingCat.ofHom ((algebraMap ℚ (adjointSubalgebra ℚ)).comp
    (IsLocalization.algEquiv (nonZeroDivisors (IntLocalizedAt p hp))
      (FractionRing (IntLocalizedAt p hp)) ℚ).toRingHom))

/-- The same genuine cartesian quotient square over the canonical fraction
field. This checks the base identification rather than treating rational
specialization as the canonical generic fibre. -/
theorem modularQuotient_canonical_isPullback (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsPullback (quotientMap (IntLocalizedAt p hp) ℚ)
      (rationalQuotientCanonicalStructure p hp) (quotientStructure (IntLocalizedAt p hp))
      (baseMap (IntLocalizedAt p hp) (FractionRing (IntLocalizedAt p hp))) := by
  letI : Algebra (adjointSubalgebra (IntLocalizedAt p hp)) (adjointSubalgebra ℚ) :=
    algebraAdjointLocalization (IntLocalizedAt p hp) ℚ
  haveI : IsLocalization ((nonZeroDivisors (IntLocalizedAt p hp)).map
      (algebraMap (IntLocalizedAt p hp) (adjointSubalgebra (IntLocalizedAt p hp))))
      (adjointSubalgebra ℚ) := by
    simpa only [Algebra.algebraMapSubmonoid] using!
      isLocalization_adjointSubalgebra (IntLocalizedAt p hp) ℚ
        (nonZeroDivisors (IntLocalizedAt p hp)) (isUnit_two_intLocalizedAt p hp hp5)
  apply isPullback_SpecMap_of_isPushout
  apply CommRingCat.isPushout_of_isLocalization _ _ ?_
    (nonZeroDivisors (IntLocalizedAt p hp))
  apply RingHom.ext
  intro r
  change algebraMap ℚ (adjointSubalgebra ℚ)
      ((IsLocalization.algEquiv (nonZeroDivisors (IntLocalizedAt p hp))
        (FractionRing (IntLocalizedAt p hp)) ℚ)
          (algebraMap (IntLocalizedAt p hp) (FractionRing (IntLocalizedAt p hp)) r)) =
    adjointCoordMap (IntLocalizedAt p hp) ℚ (algebraMap _ _ r)
  rw [AlgEquiv.commutes]
  exact (adjointCoordMap_algebraMap (IntLocalizedAt p hp) ℚ r).symm

/-- The actual arithmetic quotient has the rational fixed-ring quotient
as its canonical generic fibre. -/
def modularQuotientCanonicalGenericFibreIso (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    pullback (quotientStructure (IntLocalizedAt p hp))
      (baseMap (IntLocalizedAt p hp) (FractionRing (IntLocalizedAt p hp))) ≅
        Spec (CommRingCat.of (adjointSubalgebra ℚ)) :=
  (modularQuotient_canonical_isPullback p hp hp5).isoPullback.symm

@[reassoc (attr := simp)]
theorem modularQuotientCanonicalGenericFibreIso_over
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (modularQuotientCanonicalGenericFibreIso p hp hp5).hom ≫
      rationalQuotientCanonicalStructure p hp = pullback.snd _ _ :=
  (modularQuotient_canonical_isPullback p hp hp5).isoPullback_inv_snd

end VasiuICM.StandardModularIntegralAdjointBaseChange

#print axioms VasiuICM.StandardModularIntegralAdjointBaseChange.quotient_isPullback
#print axioms VasiuICM.StandardModularIntegralAdjointBaseChange.quotientGenericFibreIso
#print axioms VasiuICM.StandardModularIntegralAdjointBaseChange.genericFibre_projection_square
#print axioms VasiuICM.StandardModularIntegralAdjointBaseChange.modularQuotientGenericFibreIso
#print axioms VasiuICM.StandardModularIntegralAdjointBaseChange.modularQuotientCanonicalGenericFibreIso
