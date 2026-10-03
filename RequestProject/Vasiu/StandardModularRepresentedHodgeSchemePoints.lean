import RequestProject.Vasiu.StandardModularRepresentedHodgeQuotient
import RequestProject.Vasiu.StandardModularIntegralAdjointGenericFibre

/-!
# Scheme-valued complex uniformization over the actual reflex-prime base

The fraction field of any prime localization in the computed modular reflex
field is explicitly identified with Q. The fixed-algebra spectrum is then
placed over this exact generic arithmetic base, and its fibre of scheme-valued
complex points is identified with the represented-orbit enlarged quotient.
The representative map is the actual marked classifier followed by the
actual invariant quotient projection.

The only independent parameter besides the prime and level is the test class
of the arithmetic base; it does not select a scheme or a comparison map.
The constructed fixed-algebra candidate is not identified here with an
independently supplied canonical model or the old level-erasing boundary.
No reciprocity, integral extension property or final output is asserted.
-/

noncomputable section
namespace VasiuICM.StandardModularTargetHodgeOrbit
open CategoryTheory AlgebraicGeometry
open ModularCurveShimura StandardModularIntegralAdjointQuotient
open StandardModularIntegralAdjointBaseChange StandardModularEnlargedPeriodQuotient
open StandardModularPeriodUniformization StandardModularInvariantPointFibres

/-- The computed reflex field, not an independently chosen number field,
has its proved rational realization. -/
def computedReflexRatEquiv : adjointReflexField.field ≃+* ℚ := by
  rw [adjointReflexField_eq_rat]
  exact (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).toRingEquiv

/-- The actual prime-local fraction field is identified through its ring
of integers with the already computed rational reflex field. -/
def reflexPrimeFractionRatEquiv (w : ReflexPrimeDatum adjointReflexField) :
    FractionRing w.localRing ≃+* ℚ :=
  w.localFractionEquiv.trans
    ((FractionRing.algEquiv (NumberField.RingOfIntegers adjointReflexField.field)
      adjointReflexField.field).toRingEquiv.trans computedReflexRatEquiv)

/-- The exact generic arithmetic base is related to Spec Q by an actual
constructed scheme isomorphism. -/
def reflexPrimeGenericBaseRatIso (w : ReflexPrimeDatum adjointReflexField) :
    ICMGeometry.genericBase w.localRing ≅ Spec (CommRingCat.of ℚ) :=
  (Scheme.Spec.mapIso (reflexPrimeFractionRatEquiv w).toCommRingCatIso.op).symm

/-- The actual structure map from Spec Q to the generic arithmetic base. -/
def rationalToReflexPrimeBase (w : ReflexPrimeDatum adjointReflexField) :
    Spec (CommRingCat.of ℚ) ⟶ ICMGeometry.genericBase w.localRing :=
  Spec.map (CommRingCat.ofHom (reflexPrimeFractionRatEquiv w).toRingHom)

/-- The fixed-algebra candidate over the exact reflex-prime generic base.
The base test class is retained explicitly and implies no healthiness result. -/
def enlargedFixedGenericObject (w : ReflexPrimeDatum adjointReflexField)
    (T : ICMGeometry.HealthyRegularTestClass w.localRing) :
    GenericShimuraVariety adjointReflexField w where
  testClass := T
  carrier := Spec (CommRingCat.of (adjointSubalgebra ℚ))
  structureMorphism := quotientStructure ℚ ≫ rationalToReflexPrimeBase w

/-- The complex geometric point of the same arithmetic base. -/
def representedComplexBasePoint (w : ReflexPrimeDatum adjointReflexField) :
    Spec (CommRingCat.of ℂ) ⟶ ICMGeometry.genericBase w.localRing :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)) ≫ rationalToReflexPrimeBase w

/-- An actual algebra point gives its actual spectrum morphism and the
proved arithmetic structure triangle. -/
def fixedAlgebraSchemePoint (w : ReflexPrimeDatum adjointReflexField)
    (T : ICMGeometry.HealthyRegularTestClass w.localRing)
    (φ : adjointSubalgebra ℚ →ₐ[ℚ] ℂ) :
    (enlargedFixedGenericObject w T).ComplexPointsOver (representedComplexBasePoint w) :=
  ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      (quotientStructure ℚ ≫ rationalToReflexPrimeBase w) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)) ≫ rationalToReflexPrimeBase w
    rw [← Category.assoc]
    congr 1
    rw [quotientStructure, ← Spec.map_comp]
    congr 1
    ext q
    exact φ.commutes q⟩

/-- The affine spectrum correspondence is bijective on this exact complex
fibre. Rational linearity is forced by every ring map, not supplied as data. -/
theorem fixedAlgebraSchemePoint_bijective (w : ReflexPrimeDatum adjointReflexField)
    (T : ICMGeometry.HealthyRegularTestClass w.localRing) :
    Function.Bijective (fixedAlgebraSchemePoint w T) := by
  constructor
  · intro φ ψ h
    have hh := Spec.map_inj.mp (congrArg Subtype.val h)
    apply AlgHom.ext
    intro a
    exact congrArg (fun f : CommRingCat.of (adjointSubalgebra ℚ) ⟶ CommRingCat.of ℂ => f.hom a) hh
  · intro x
    obtain ⟨φ, hφ⟩ := Spec.map_surjective x.val
    refine ⟨{ φ.hom with commutes' := fun q => φ.hom.map_rat_algebraMap q }, ?_⟩
    apply Subtype.ext
    exact hφ

/-- The actual algebra-point to scheme-point equivalence over the recorded
reflex-prime base point. -/
def fixedAlgebraSchemePointEquiv (w : ReflexPrimeDatum adjointReflexField)
    (T : ICMGeometry.HealthyRegularTestClass w.localRing) :
    (adjointSubalgebra ℚ →ₐ[ℚ] ℂ) ≃
      (enlargedFixedGenericObject w T).ComplexPointsOver (representedComplexBasePoint w) :=
  Equiv.ofBijective (fixedAlgebraSchemePoint w T) (fixedAlgebraSchemePoint_bijective w T)

/-- Constructed algebraic complex uniformization of the explicit fixed-ring
candidate on the actual represented h-orbit, at the exact enlarged level. -/
def representedEnlargedAlgebraicUniformization
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (w : ReflexPrimeDatum adjointReflexField)
    (T : ICMGeometry.HealthyRegularTestClass w.localRing) :
    AlgebraicComplexUniformization (representedEnlargedComplexPoints p hp hp5)
      (enlargedFixedGenericObject w T) where
  basePoint := representedComplexBasePoint w
  equiv := (representedFixedPointEquiv p hp hp5).trans (fixedAlgebraSchemePointEquiv w T)

/-- The actual scheme-valued representative map preserves the classifier and
invariant projection; it is not an arbitrary bijection of complex points. -/
theorem representedEnlargedAlgebraicUniformization_projection
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (w : ReflexPrimeDatum adjointReflexField)
    (T : ICMGeometry.HealthyRegularTestClass w.localRing)
    (x : representedHodgeDomain.carrier ×
      ModularCurveToricTarget.group.Points RationalFiniteAdeleRing) :
    ((representedEnlargedAlgebraicUniformization p hp hp5 w T).equiv
      (Quotient.mk (adelicSetoid ModularCurveToricTarget.group representedHodgeDomain
        (enlargedLevel p hp hp5)) x)).val =
      Spec.map (CommRingCat.ofHom
        (reMarkedPrincipalThreeClassifyingMap
          (coverPrincipalClass (toHodgeDomain x.1, x.2))).toRingHom) ≫
        quotientProjection ℚ := by
  change Spec.map (CommRingCat.ofHom
    (representativeFixedPoint (toHodgeDomain x.1, x.2)).toRingHom) = _
  rw [quotientProjection, ← Spec.map_comp]
  rfl

end VasiuICM.StandardModularTargetHodgeOrbit

#print axioms VasiuICM.StandardModularTargetHodgeOrbit.reflexPrimeFractionRatEquiv
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.fixedAlgebraSchemePoint_bijective
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.representedEnlargedAlgebraicUniformization
#print axioms VasiuICM.StandardModularTargetHodgeOrbit.representedEnlargedAlgebraicUniformization_projection
