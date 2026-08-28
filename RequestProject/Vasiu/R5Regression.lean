import RequestProject.Conditional.GSTCanonicalLiftDensitySupplier

/-!
# R5 GST canonical-lift supplier regression

This fixture checks the pointwise edge from an ordinary special-fibre point to
an upper-normalization Witt point.  It does not identify the normalization with
an inverse limit or assert the later pro-étale transfer.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified
open PrimeSpectrum

noncomputable section

universe uV uA

theorem gst821_supplier_exposes_torus_lift_consequences
    {LowerPoint : Type}
    {UpperPoint : Type*}
    (D : GSTTorusLiftData LowerPoint UpperPoint) :
    Function.LeftInverse D.lift_maps_to D.reciprocity_unramified_lift ∧
      Function.Injective D.reciprocity_unramified_lift ∧
      Function.Surjective D.lift_maps_to :=
  ⟨D.lift_maps_to_rightInverse,
    D.reciprocity_unramified_lift_injective,
    D.lift_maps_to_surjective⟩

theorem gst_finite_level_exposes_canonical_special_fibre_component
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    [IsNoetherianRing A] (π : V) (p : Ideal A)
    (hp : p ∈ (Ideal.span {algebraMap V A π}).minimalPrimes) :
    specialFibreComponent π p ∈
        irreducibleComponents
          (PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π})) ∧
      (specialFibreMinimalPrime π p).comap
          (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) = p :=
  ⟨specialFibreComponent_isIrreducibleComponent π p hp,
    specialFibreMinimalPrime_comap π p hp⟩

theorem gst82_supplier_exposes_canonical_normalization_extension
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π)
    (y : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}))
    (hy : y ∈ D.ordinaryLocus) :
    ∃ w : D.UpperWittPoint,
      D.lowerWittPoint w = D.canonicalLift y hy :=
  gst82_canonical_lift_has_normalization_extension D y hy

theorem gst82_supplier_exposes_canonical_normalization_injective
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π) :
    Function.Injective (canonicalNormalizationExtension D) :=
  canonicalNormalizationExtension_injective D

theorem gst82_supplier_exposes_normalization_lift
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π)
    (y : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}))
    (hy : y ∈ D.ordinaryLocus) :
    ∃ z : Open.WittLiftPointData V A, ∃ w : D.UpperWittPoint,
      D.lowerWittPoint w = z := by
  obtain ⟨z, w, hw, _⟩ := gst82_ordinary_point_has_normalization_lift D y hy
  exact ⟨z, w, hw⟩

theorem gst82_supplier_density_is_derived_from_ordinary_density
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π) :
    Open.GSTCanonicalLiftReductionsDense V A π :=
  GSTCanonicalLiftReductionsDense.of_GST82 D

theorem gst82_supplier_exposes_ordinary_reduction_subset
    {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]
    {π : V} (D : GSTCanonicalLiftDensityData V A π) :
    D.ordinaryLocus ⊆ Open.wittReductionSet V A π :=
  gst82_ordinary_subset_wittReductions D

theorem gst82_supplier_feeds_finite_level_kernel
    {V : Type uV} {A : Type uA} {B : Type*} {G : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [IsDomain A] [IsNoetherianRing A]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.FinitePresentation A B]
    (π : V) (hπirr : Irreducible π) (hπ : algebraMap V A π ≠ 0)
    (Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage)
    (T : TwoGroupTower B G) (hTwoV : IsUnit (2 : V))
    (supplier : GSTCanonicalLiftDensityData V A π)
    (D : FiniteGaloisAlgebraData A B G)
    (hGeometry : ∀ z : Open.WittLiftPointData V A,
      (∃ x : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}),
        x ∈ Open.wittReductionSet V A π ∧
        x.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) =
          z.closedPrime π) →
      Nonempty (CanonicalWittLiftGeometry D.toFiniteGroupQuotientData T π
        hπirr z Pdesc (isUnit_two_base hTwoV)))
    (hGeneric : GenericallyEtaleAwayUniformizer V A B π)
    (hPurity : ZariskiNagataPurityConsequence V A B π) :
    IsFiniteEtaleAlgebra A B :=
  gst_preabelian_finiteLevel_from_GST82 π hπirr hπ Pdesc T hTwoV supplier D
    hGeometry hGeneric hPurity

theorem gst82_source_derived_geometry_feeds_finite_level_kernel
    {V : Type uV} {A : Type uA} {B : Type*} {G : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [IsDomain A] [IsNoetherianRing A]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.FinitePresentation A B]
    (π : V) (hπirr : Irreducible π) (hπ : algebraMap V A π ≠ 0)
    (Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage)
    (T : TwoGroupTower B G) (hTwoV : IsUnit (2 : V))
    (hDense : Open.GSTCanonicalLiftReductionsDense V A π)
    (D : FiniteGaloisAlgebraData A B G)
    (hGeometry : ∀ z : Open.WittLiftPointData V A,
      (∃ x : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}),
        x ∈ Open.wittReductionSet V A π ∧
        x.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) =
          z.closedPrime π) →
      Nonempty (CanonicalWittLiftGeometry D.toFiniteGroupQuotientData T π
        hπirr z Pdesc (isUnit_two_base hTwoV)))
    (hGeneric : GenericallyEtaleAwayUniformizer V A B π)
    (hPurity : ZariskiNagataPurityConsequence V A B π) :
    IsFiniteEtaleAlgebra A B :=
  gst_preabelian_finiteLevel_sourceDerived π hπirr hπ Pdesc T hTwoV hDense D
    hGeometry hGeneric hPurity

end

end VasiuICM.Conditional
