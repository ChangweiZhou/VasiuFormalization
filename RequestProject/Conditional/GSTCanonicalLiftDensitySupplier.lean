import RequestProject.Conditional.GSTFiniteLevelFromWittDensity

/-!
# The theorem-sized supplier chain in GST §8.2.1–8.2.2

This file separates the torus reciprocity input of GST Lemma 8.2.1 from the
canonical-lift assembly of GST Proposition 8.2.2.  In particular, density is a
conclusion, not a field of one broad “canonical geometry” package.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified
open PrimeSpectrum

noncomputable section

universe uV uA uB uR uG uLower uUpper uKernel uPoint

/-- **GST Lemma 8.2.1, source interface.**  This records the lower, upper, and
kernel tori; surjectivity and hyperspecial compatibility; the rational/local
double-coset identification (equation (33)); and precisely the external
reciprocity/class-field-theory lifting assertion used in the last paragraph of
GST §8.2.1. -/
structure GSTTorusLiftSourceData
    (LowerTorus : Type uLower) (UpperTorus : Type uUpper)
    (KernelTorus : Type uKernel) (LowerPoint : Type uPoint)
    where
  /-- The lower torus `T₃` of GST Lemma 8.2.1. -/
  lowerTorus : LowerTorus
  /-- The upper torus `T₂` of GST Lemma 8.2.1. -/
  upperTorus : UpperTorus
  /-- The kernel torus `T₁` of GST Lemma 8.2.1. -/
  kernelTorus : KernelTorus
  /-- The source assertion that `T₂ → T₃` is surjective. -/
  upper_surjects_lower : Prop
  /-- Compatibility of `T₂,p`, `T₃,p`, and the unique hyperspecial `T₁,p`. -/
  localHyperspecialCompatibility : Prop
  /-- Equation (33) in the proof of GST Lemma 8.2.1. -/
  rational_local_doubleCoset_identification : Prop

/- The source torus package above records the hypotheses used by the external
   reciprocity theorem.  The actual lift witness is kept separate, so the
   point-lifting theorem does not receive unused proposition-valued fields. -/
structure GSTTorusLiftData
    (LowerPoint : Type uPoint) (UpperPoint : Type*) where
  /-- The named external reciprocity/class-field-theory step in GST Lemma 8.2.1:
each lower point lifts over an extension unramified above `p`, hence over
`B(F)` because that field has no nontrivial finite unramified extension. -/
  reciprocity_unramified_lift : LowerPoint → UpperPoint
  /-- The lifted point maps to the given lower point. -/
  lift_maps_to : UpperPoint → LowerPoint
  /-- Compatibility of the preceding lift with the torus Shimura morphism. -/
  lift_maps_to_specified : ∀ x, lift_maps_to (reciprocity_unramified_lift x) = x

/-- Combined source evidence for GST Lemma 8.2.1.  The external source import
is explicit, while the lift witness consumed by the pointwise theorem remains
a separate typed package. -/
structure GSTTorusLiftEvidence
    (LowerTorus : Type uLower) (UpperTorus : Type uUpper)
    (KernelTorus : Type uKernel) (LowerPoint : Type uPoint)
    (UpperPoint : Type*) where
  source : GSTTorusLiftSourceData LowerTorus UpperTorus KernelTorus LowerPoint
  lift : GSTTorusLiftData LowerPoint UpperPoint

/-- **Conclusion of GST Lemma 8.2.1.**  The torus special point has a lift over
`B(F)`.  The proof uses only the named reciprocity lift and its compatibility;
it does not assert that a canonical lift already lies on the normalization. -/
theorem torusSpecialPoint_lifts_over_BF
    {LowerPoint : Type uPoint} {UpperPoint : Type*}
    (D : GSTTorusLiftData LowerPoint UpperPoint)
    (x : LowerPoint) : ∃ x₁ : UpperPoint, D.lift_maps_to x₁ = x := by
  exact ⟨D.reciprocity_unramified_lift x, D.lift_maps_to_specified x⟩

namespace GSTTorusLiftData

theorem lift_maps_to_rightInverse
    {LowerPoint : Type uPoint} {UpperPoint : Type*}
    (D : GSTTorusLiftData LowerPoint UpperPoint) :
    Function.LeftInverse D.lift_maps_to D.reciprocity_unramified_lift :=
  D.lift_maps_to_specified

theorem reciprocity_unramified_lift_injective
    {LowerPoint : Type uPoint} {UpperPoint : Type*}
    (D : GSTTorusLiftData LowerPoint UpperPoint) :
    Function.Injective D.reciprocity_unramified_lift :=
  D.lift_maps_to_rightInverse.injective

theorem lift_maps_to_surjective
    {LowerPoint : Type uPoint} {UpperPoint : Type*}
    (D : GSTTorusLiftData LowerPoint UpperPoint) :
    Function.Surjective D.lift_maps_to :=
  D.lift_maps_to_rightInverse.surjective

end GSTTorusLiftData

/-- **Source-sized inputs for GST Proposition 8.2.2.**  The five stages are
separate fields: Theorem 1.6.1 density and the canonical lift of each ordinary
point, Theorem 1.6.3(a) CM for that canonical lift, Lemma 8.2.1 torus lifting,
and extension to the normalization.  There is deliberately no field asserting
the desired density conclusion.

The CM and normalization clauses are indexed by an ordinary point.  This is
important: GST asserts them for the Sh-canonical lifts, not for every arbitrary
Witt-valued point of `Spec A`. -/
structure GSTCanonicalLiftDensityData
    (V : Type uV) (A : Type uA) [CommRing V] [CommRing A] [Algebra V A]
    (π : V) where
  /-- Sh-ordinary points in the special fibre (GST Theorem 1.6.1). -/
  ordinaryLocus : Set (PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}))
  /-- Zariski density part of GST Theorem 1.6.1. -/
  ordinaryLocusDense : Dense ordinaryLocus
  /-- Generic special/CM points attached to canonical lifts. -/
  GenericSpecialPoint : Type*
  /-- Points on the upper torus Shimura variety supplied by GST Lemma 8.2.1. -/
  UpperTorusPoint : Type*
  /-- Witt-valued points of the upper normalization. -/
  UpperWittPoint : Type*
  /-- The Sh-canonical Witt lift of an ordinary point (GST Theorem 1.6.1). -/
  canonicalLift : ∀ y, y ∈ ordinaryLocus → Open.WittLiftPointData V A
  /-- The canonical lift reduces to the ordinary point from which it came. -/
  canonicalLift_reduces : ∀ y hy,
    y.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) =
      (Ideal.span {π}).comap (canonicalLift y hy).mapToDVR.toRingHom
  /-- GST Theorem 1.6.3(a): the generic fibre of each Sh-canonical lift has CM.
  The point and its ordinary-locus proof index the actual canonical lift; no
  assertion is made about unrelated Witt-valued points. -/
  canonicalLift_hasCM : ∀ y, y ∈ ordinaryLocus → GenericSpecialPoint
  /-- Pullback to the Mumford–Tate torus and GST Lemma 8.2.1. -/
  torusLift : GenericSpecialPoint → UpperTorusPoint
  /-- Normalization/extension property: the lifted generic point extends to a
Witt-valued point of the upper normalization. -/
  normalization_extension : UpperTorusPoint → UpperWittPoint
  /-- Forgetting the upper point recovers a lower Witt-valued point. -/
  lowerWittPoint : UpperWittPoint → Open.WittLiftPointData V A
  /-- The normalization extension lies over the original canonical lift. -/
  extension_lies_over_canonical : ∀ y hy,
    lowerWittPoint
        (normalization_extension (torusLift (canonicalLift_hasCM y hy))) =
      canonicalLift y hy

/-- The existence formulation of GST Theorem 1.6.1 is a consequence of the
chosen canonical-lift family; it is no longer a separate supplier field. -/
theorem GSTCanonicalLiftDensityData.canonicalLift_exists
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π)
    (y : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}))
    (hy : y ∈ D.ordinaryLocus) :
    ∃ z : Open.WittLiftPointData V A,
      y.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) =
        (Ideal.span {π}).comap z.mapToDVR.toRingHom :=
  ⟨D.canonicalLift y hy, D.canonicalLift_reduces y hy⟩

/-- The ordinary points for which the supplier carries canonical lifts. -/
abbrev GSTCanonicalLiftDensityData.OrdinaryPoint
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π) :=
  {y : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}) // y ∈ D.ordinaryLocus}

/-- The actual canonical Witt lift selected at an ordinary point. -/
noncomputable def canonicalWittLift
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π) (y : D.OrdinaryPoint) :
    Open.WittLiftPointData V A :=
  D.canonicalLift y.1 y.2

/-- The actual composite supplied by the canonical-lift/CM/torus/normalization
chain, defined on the ordinary locus on which GST's CM theorem applies. -/
noncomputable def canonicalNormalizationExtension
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π) :
    D.OrdinaryPoint → D.UpperWittPoint :=
  fun y => D.normalization_extension (D.torusLift (D.canonicalLift_hasCM y.1 y.2))

@[simp]
theorem lowerWittPoint_canonicalNormalizationExtension
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π)
    (y : D.OrdinaryPoint) :
    D.lowerWittPoint (canonicalNormalizationExtension D y) =
      canonicalWittLift D y :=
  D.extension_lies_over_canonical y.1 y.2

/-- Canonical lifts distinguish ordinary points.  Their closed reductions are
the original special-fibre primes, and contraction along the surjective
quotient map is injective on ideals. -/
theorem canonicalWittLift_injective
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π) :
    Function.Injective (canonicalWittLift D) := by
  intro y₁ y₂ h
  apply Subtype.ext
  apply PrimeSpectrum.ext
  apply Ideal.comap_injective_of_surjective
    (Ideal.Quotient.mk (Ideal.span {algebraMap V A π}))
    Ideal.Quotient.mk_surjective
  rw [D.canonicalLift_reduces y₁.1 y₁.2,
    D.canonicalLift_reduces y₂.1 y₂.2]
  change (Ideal.span {π}).comap (canonicalWittLift D y₁).mapToDVR.toRingHom =
    (Ideal.span {π}).comap (canonicalWittLift D y₂).mapToDVR.toRingHom
  rw [h]

/-- Distinct ordinary points give distinct upper-normalization Witt points.
Equality upstairs descends to equality of their canonical Witt lifts and then
to equality of the original ordinary points. -/
theorem canonicalNormalizationExtension_injective
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π) :
    Function.Injective (canonicalNormalizationExtension D) := by
  intro y₁ y₂ h
  apply canonicalWittLift_injective D
  rw [← lowerWittPoint_canonicalNormalizationExtension D y₁,
    ← lowerWittPoint_canonicalNormalizationExtension D y₂, h]

/-- **GST Proposition 8.2.2, canonical normalization witness.**  The
Sh-canonical Witt lift of every ordinary point has an upper-normalization Witt
point lying over it. -/
theorem gst82_canonical_lift_has_normalization_extension
  {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π)
    (y : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}))
    (hy : y ∈ D.ordinaryLocus) :
    ∃ w : D.UpperWittPoint,
      D.lowerWittPoint w = D.canonicalLift y hy := by
  let y' : D.OrdinaryPoint := ⟨y, hy⟩
  exact ⟨canonicalNormalizationExtension D y',
    lowerWittPoint_canonicalNormalizationExtension D y'⟩

/-- **GST Proposition 8.2.2, pointwise normalization witness.**  For every
ordinary special-fibre point, the supplier chain produces a canonical Witt
lift and an upper-normalization Witt point lying over that lift. -/
theorem gst82_ordinary_point_has_normalization_lift
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π)
    (y : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}))
    (hy : y ∈ D.ordinaryLocus) :
    ∃ z : Open.WittLiftPointData V A, ∃ w : D.UpperWittPoint,
      D.lowerWittPoint w = z ∧
        y.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) =
          (Ideal.span {π}).comap z.mapToDVR.toRingHom := by
  let z := D.canonicalLift y hy
  obtain ⟨w, hw⟩ := gst82_canonical_lift_has_normalization_extension D y hy
  exact ⟨z, w, hw, D.canonicalLift_reduces y hy⟩

/-- **GST Proposition 8.2.2, pointwise assembly.**  Every ordinary special-fibre
point is the reduction of a Witt point coming from the upper normalization, via
CM, the pulled-back Mumford–Tate torus, GST Lemma 8.2.1, and normalization
extension. -/
theorem gst82_ordinary_subset_wittReductions
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π) :
    D.ordinaryLocus ⊆ Open.wittReductionSet V A π := by
  intro y hy
  obtain ⟨z, upper, hupper, hz⟩ := gst82_ordinary_point_has_normalization_lift D y hy
  let z' := D.lowerWittPoint upper
  refine ⟨z', ?_⟩
  simpa [z', hupper] using! hz

/-- **GST Proposition 8.2.2, density conclusion.**  Dense ordinary points are
contained in the reductions of upper-normalization Witt points, so those
reductions are dense. -/
theorem GSTCanonicalLiftReductionsDense.of_GST82
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π) :
    Open.GSTCanonicalLiftReductionsDense V A π := by
  exact D.ordinaryLocusDense.mono (gst82_ordinary_subset_wittReductions D)

/-- **Preferred finite-level theorem from GST §8.2.**  GST Proposition 8.2.2 is
assembled above and then fed to the already verified Va3 §6.8.1 finite-level
kernel; the remaining inputs are the actual global two-group tower, local branch
comparison geometry, generic étaleness, and the named Zariski–Nagata purity
consequence.  Finite étaleness is a conclusion, never a structure field. -/
theorem gst_preabelian_finiteLevel_from_GST82
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [IsDomain A] [IsNoetherianRing A]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.FinitePresentation A B]
    (π : V) (hπirr : Irreducible π) (hπ : algebraMap V A π ≠ 0)
    (Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR})
    (T : TwoGroupTower B G) (hTwoV : IsUnit (2 : V))
    (supplier : GSTCanonicalLiftDensityData V A π)
    (D : FiniteGaloisAlgebraData A B G)
    (hGeometry : ∀ z : Open.WittLiftPointData V A,
      (∃ x : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}),
        x ∈ Open.wittReductionSet V A π ∧
        x.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) =
          z.closedPrime π) →
      Nonempty (CanonicalWittLiftGeometry.{uV, uA, uB, uR, uG}
        D.toFiniteGroupQuotientData T π hπirr z Pdesc
        (isUnit_two_base hTwoV)))
    (hGeneric : GenericallyEtaleAwayUniformizer V A B π)
    (hPurity : ZariskiNagataPurityConsequence V A B π) :
    IsFiniteEtaleAlgebra A B := by
  exact gst_preabelian_finiteLevel_sourceDerived π hπirr hπ Pdesc T hTwoV
    (GSTCanonicalLiftReductionsDense.of_GST82 supplier) D hGeometry hGeneric hPurity

/-- The GST finite-level consumer with finite presentation derived from the
module-finite Galois datum.  Over the noetherian base `A`, the existing
finite-type-to-finite-presentation theorem removes a redundant interface
hypothesis without changing the geometric inputs. -/
theorem gst_preabelian_finiteLevel_from_GST82_of_finite
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    (π : V) (hπirr : Irreducible π) (hπ : algebraMap V A π ≠ 0)
    (Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR})
    (T : TwoGroupTower B G) (hTwoV : IsUnit (2 : V))
    (supplier : GSTCanonicalLiftDensityData V A π)
    (D : FiniteGaloisAlgebraData A B G)
    (hGeometry : ∀ z : Open.WittLiftPointData V A,
      (∃ x : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}),
        x ∈ Open.wittReductionSet V A π ∧
        x.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) =
          z.closedPrime π) →
      Nonempty (CanonicalWittLiftGeometry.{uV, uA, uB, uR, uG}
        D.toFiniteGroupQuotientData T π hπirr z Pdesc
        (isUnit_two_base hTwoV)))
    (hGeneric : GenericallyEtaleAwayUniformizer V A B π)
    (hPurity : ZariskiNagataPurityConsequence V A B π) :
    IsFiniteEtaleAlgebra A B := by
  letI : Module.Finite A B := D.finite
  letI : Algebra.FinitePresentation A B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact gst_preabelian_finiteLevel_from_GST82 π hπirr hπ Pdesc T hTwoV
    supplier D hGeometry hGeneric hPurity

end

end VasiuICM.Conditional
