import RequestProject.Vasiu.StandardModularReflexPrimeBase
import RequestProject.Vasiu.StandardModularRepresentedHodgeSchemePoints

/-!
# The actual integral fixed quotient at the existing modular reflex prime

The existing basePrime and its proved localization equivalence transport the
actual integral cover and fixed-algebra quotient from Z_(p) to O_(v). The
fraction-field map is proved to agree with the one used in the constructed
scheme-valued complex uniformization. Pasting actual pullback squares gives
the canonical generic-fibre isomorphism and preserves the quotient projection.
No canonical-model identity, healthiness or extension property is assumed.
-/

noncomputable section
attribute [local instance 0] instAlgebraAtPrimeFractionRing
namespace VasiuICM.StandardModularTargetHodgeOrbit
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ModularCurveLiteralSemantics StandardModularIntegralComponentBase
open StandardModularIntegralLevelThree StandardModularIntegralAdjointQuotient
open StandardModularIntegralAdjointBaseChange

/-- The actual localization equivalence induces a fraction-field equivalence
with Q, retaining the canonical algebra map from the local ring. -/
def localizedReflexFractionRatEquiv (p : ℕ) (hp : p.Prime) :
    FractionRing (basePrime p hp).localRing ≃+* ℚ :=
  IsFractionRing.ringEquivOfRingEquiv
    (K := FractionRing (basePrime p hp).localRing) (L := ℚ) (modularBasePrimeRingEquiv p hp)

/-- The arithmetic and represented-Hodge constructions give exactly the
same fraction-field identification. Ring maps Q -> Q are unique. -/
theorem localizedReflexFractionRatEquiv_eq (p : ℕ) (hp : p.Prime) :
    localizedReflexFractionRatEquiv p hp = reflexPrimeFractionRatEquiv (basePrime p hp) := by
  apply RingEquiv.ext
  intro x
  have h : (localizedReflexFractionRatEquiv p hp).toRingHom.comp
      (reflexPrimeFractionRatEquiv (basePrime p hp)).symm.toRingHom = RingHom.id ℚ :=
    Subsingleton.elim _ _
  have hx := congrArg (fun f : ℚ →+* ℚ => f (reflexPrimeFractionRatEquiv (basePrime p hp) x)) h
  change localizedReflexFractionRatEquiv p hp
    ((reflexPrimeFractionRatEquiv (basePrime p hp)).symm
      (reflexPrimeFractionRatEquiv (basePrime p hp) x)) = _ at hx
  simpa only [RingEquiv.symm_apply_apply] using! hx

/-- The generic field map really extends the existing prime-local ring map. -/
theorem reflexFractionRat_algebraMap (p : ℕ) (hp : p.Prime)
    (x : (basePrime p hp).localRing) :
    reflexPrimeFractionRatEquiv (basePrime p hp)
        (algebraMap (basePrime p hp).localRing (FractionRing (basePrime p hp).localRing) x) =
      algebraMap (IntLocalizedAt p hp) ℚ (modularBasePrimeRingEquiv p hp x) := by
  rw [← localizedReflexFractionRatEquiv_eq]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K := FractionRing (basePrime p hp).localRing) (L := ℚ) (modularBasePrimeRingEquiv p hp) x

/-- The actual map of arithmetic bases induced by the existing localization
isomorphism. -/
def reflexLocalBaseMap (p : ℕ) (hp : p.Prime) :
    Spec (CommRingCat.of (IntLocalizedAt p hp)) ⟶ ICMGeometry.baseScheme (basePrime p hp).localRing :=
  Spec.map (CommRingCat.ofHom (modularBasePrimeRingEquiv p hp).toRingHom)

instance reflexLocalBaseMap_isIso (p : ℕ) (hp : p.Prime) :
    IsIso (reflexLocalBaseMap p hp) := by
  change IsIso ((Scheme.Spec.mapIso (modularBasePrimeRingEquiv p hp).toCommRingCatIso.op).hom)
  infer_instance

instance rationalToReflexPrimeBase_isIso (w : ReflexPrimeDatum ModularCurveShimura.adjointReflexField) :
    IsIso (rationalToReflexPrimeBase w) := by
  change IsIso (reflexPrimeGenericBaseRatIso w).inv
  infer_instance

/-- The arithmetic square relating Q/Z_(p) to Frac(O_v)/O_v is cartesian,
with commutativity proved from the actual localization map. -/
theorem reflexArithmetic_isPullback (p : ℕ) (hp : p.Prime) :
    IsPullback (baseMap (IntLocalizedAt p hp) ℚ)
      (rationalToReflexPrimeBase (basePrime p hp)) (reflexLocalBaseMap p hp)
      (ICMGeometry.genericInclusion (basePrime p hp).localRing) := by
  apply IsPullback.of_vert_isIso
  constructor
  rw [baseMap, reflexLocalBaseMap, rationalToReflexPrimeBase, ICMGeometry.genericInclusion,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact (reflexFractionRat_algebraMap p hp x).symm

/-- The existing integral cover, with its actual structure map to O_v. -/
def reflexCoverStructure (p : ℕ) (hp : p.Prime) :=
  coverStructure (IntLocalizedAt p hp) ≫ reflexLocalBaseMap p hp

/-- The existing integral fixed quotient, with its actual structure map to O_v. -/
def reflexFixedIntegralModel (p : ℕ) (hp : p.Prime) :
    IntegralModelScheme (basePrime p hp).localRing where
  carrier := Spec (CommRingCat.of (adjointSubalgebra (IntLocalizedAt p hp)))
  structureMorphism := quotientStructure (IntLocalizedAt p hp) ≫ reflexLocalBaseMap p hp

/-- The integral quotient projection remains a morphism over the exact prime. -/
@[reassoc (attr := simp)] theorem reflexQuotientProjection_over (p : ℕ) (hp : p.Prime) :
    quotientProjection (IntLocalizedAt p hp) ≫ (reflexFixedIntegralModel p hp).structureMorphism =
      reflexCoverStructure p hp := by
  change quotientProjection (IntLocalizedAt p hp) ≫
    (quotientStructure (IntLocalizedAt p hp) ≫ reflexLocalBaseMap p hp) = _
  rw [← Category.assoc, quotientProjection_structure]
  rfl

/-- The actual cover generic-fibre square after transport to O_v. -/
theorem reflexCover_isPullback (p : ℕ) (hp : p.Prime) :
    IsPullback (coverMap (IntLocalizedAt p hp) ℚ)
      (coverStructure ℚ ≫ rationalToReflexPrimeBase (basePrime p hp))
      (reflexCoverStructure p hp) (ICMGeometry.genericInclusion (basePrime p hp).localRing) :=
  (cover_isPullback (IntLocalizedAt p hp) ℚ (nonZeroDivisors (IntLocalizedAt p hp))).paste_vert
    (reflexArithmetic_isPullback p hp)

/-- The quotient generic fibre is the constructed fixed-ring candidate over
the very same arithmetic base used by its algebraic complex uniformization. -/
theorem reflexFixed_isPullback (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass (basePrime p hp).localRing) :
    IsPullback (quotientMap (IntLocalizedAt p hp) ℚ)
      (enlargedFixedGenericObject (basePrime p hp) T).structureMorphism
      (reflexFixedIntegralModel p hp).structureMorphism
      (ICMGeometry.genericInclusion (basePrime p hp).localRing) :=
  (quotient_isPullback (IntLocalizedAt p hp) ℚ (nonZeroDivisors (IntLocalizedAt p hp))
    (isUnit_two_intLocalizedAt p hp hp5)).paste_vert (reflexArithmetic_isPullback p hp)

def reflexCoverGenericFibreIso (p : ℕ) (hp : p.Prime) :
    ICMGeometry.genericFibre (reflexCoverStructure p hp) ≅
      Spec (CommRingCat.of (CoordinateRing ℚ)) :=
  (reflexCover_isPullback p hp).isoPullback.symm

/-- Constructed canonical generic-fibre comparison at the original basePrime. -/
def reflexFixedGenericFibreIso (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass (basePrime p hp).localRing) :
    ICMGeometry.genericFibre (reflexFixedIntegralModel p hp).structureMorphism ≅
      (enlargedFixedGenericObject (basePrime p hp) T).carrier :=
  (reflexFixed_isPullback p hp hp5 T).isoPullback.symm

@[reassoc (attr := simp)] theorem reflexFixedGenericFibreIso_over
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass (basePrime p hp).localRing) :
    (reflexFixedGenericFibreIso p hp hp5 T).hom ≫
      (enlargedFixedGenericObject (basePrime p hp) T).structureMorphism =
      ICMGeometry.genericFibreStruct (reflexFixedIntegralModel p hp).structureMorphism :=
  (reflexFixed_isPullback p hp hp5 T).isoPullback_inv_snd

@[reassoc (attr := simp)] theorem reflexFixedGenericFibreIso_projection
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass (basePrime p hp).localRing) :
    (reflexFixedGenericFibreIso p hp hp5 T).hom ≫ quotientMap (IntLocalizedAt p hp) ℚ =
      ICMGeometry.genericFibreProj (reflexFixedIntegralModel p hp).structureMorphism :=
  (reflexFixed_isPullback p hp hp5 T).isoPullback_inv_fst

/-- Base change of the actual integral quotient projection over O_v. -/
def reflexGenericQuotientProjection (p : ℕ) (hp : p.Prime) :
    ICMGeometry.genericFibre (reflexCoverStructure p hp) ⟶
      ICMGeometry.genericFibre (reflexFixedIntegralModel p hp).structureMorphism :=
  pullback.map _ _ _ _ (quotientProjection (IntLocalizedAt p hp)) (𝟙 _) (𝟙 _)
    (by simp) (by simp)

/-- The generic comparisons identify the base-changed integral projection
with the actual rational invariant projection. -/
theorem reflexGenericQuotientProjection_square
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (T : ICMGeometry.HealthyRegularTestClass (basePrime p hp).localRing) :
    reflexGenericQuotientProjection p hp ≫ (reflexFixedGenericFibreIso p hp hp5 T).hom =
      (reflexCoverGenericFibreIso p hp).hom ≫ quotientProjection ℚ := by
  apply (cancel_mono (reflexFixedGenericFibreIso p hp hp5 T).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · simp only [reflexGenericQuotientProjection, pullback.map, pullback.lift_fst,
      Category.assoc, reflexFixedGenericFibreIso, Iso.symm_inv,
      IsPullback.isoPullback_hom_fst]
    rw [quotientProjection_localization, ← Category.assoc]
    exact congrArg (fun f => f ≫ quotientProjection (IntLocalizedAt p hp))
      (reflexCover_isPullback p hp).isoPullback_inv_fst.symm
  · simp [reflexGenericQuotientProjection, reflexFixedGenericFibreIso,
      reflexCoverGenericFibreIso, enlargedFixedGenericObject, Category.assoc]

end VasiuICM.StandardModularTargetHodgeOrbit

#print axioms VasiuICM.StandardModularTargetHodgeOrbit.reflexFractionRat_algebraMap
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.reflexFixed_isPullback
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.reflexFixedGenericFibreIso
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.reflexGenericQuotientProjection_square
