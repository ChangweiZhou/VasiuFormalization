import RequestProject.Conditional.CanonicalWittLiftGeometry
import RequestProject.Verified.EtaleGeneralization
import RequestProject.Verified.GoingUpSpecialization
import RequestProject.Conditional.GSTFiniteLevel
import RequestProject.Foundations.NoetherianTopology
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Finite-level GST cover from Witt-lift density

This is the preferred density-to-purity route.  The special-fibre
minimal-prime/irreducible-component correspondence is now **internalized**
(new-prompt Prompt 3): it is constructed directly from the pinned affine-spectrum
API (`Ideal.comap_minimalPrimes_eq_of_surjective`,
`PrimeSpectrum.zeroLocus_minimalPrimes`, `Ideal.map_le_iff_le_comap`), so the
preferred finite-level theorem no longer takes a `SpecialFibreComponentPackage`
parameter.  The former package survives only in `namespace Historical`.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified
open PrimeSpectrum

noncomputable section

universe uV uA uB uR uGroup uG

/-!
## Internalized special-fibre component correspondence (Prompt 3)

For `I = (algebraMap V A π)` and a prime `p` minimal over `I`, the canonical
irreducible component of the special fibre `Spec (A ⧸ I)` is the zero locus of
the pushforward `p.map (Ideal.Quotient.mk I)`, which is exactly the minimal prime
of `A ⧸ I` contracting to `p`.
-/

variable {V : Type uV} {A : Type uA} [CommRing V] [CommRing A] [Algebra V A]

/-- **Quotient minimal prime attached to `p` (Prompt 3, §1).**  The pushforward
of a prime `p` minimal over `I = (algebraMap V A π)` along the quotient map; this
is the minimal prime of `A ⧸ I` whose contraction is `p`. -/
def specialFibreMinimalPrime (π : V) (p : Ideal A) :
    Ideal (A ⧸ Ideal.span {algebraMap V A π}) :=
  p.map (Ideal.Quotient.mk (Ideal.span {algebraMap V A π}))

/-- **`specialFibreMinimalPrime` is a minimal prime of the quotient (Prompt 3,
§1).**  Uses the surjective minimal-prime correspondence
`Ideal.comap_minimalPrimes_eq_of_surjective`. -/
theorem specialFibreMinimalPrime_mem (π : V) (p : Ideal A)
    (hp : p ∈ (Ideal.span {algebraMap V A π}).minimalPrimes) :
    specialFibreMinimalPrime π p ∈
      minimalPrimes (A ⧸ Ideal.span {algebraMap V A π}) := by
  set I := Ideal.span {algebraMap V A π}
  have hsurj := Ideal.Quotient.mk_surjective (I := I)
  have hcorr := Ideal.comap_minimalPrimes_eq_of_surjective hsurj (⊥ : Ideal (A ⧸ I))
  have hk : Ideal.comap (Ideal.Quotient.mk I) (⊥ : Ideal (A ⧸ I)) = I := by
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  rw [hk] at hcorr
  rw [hcorr] at hp
  obtain ⟨pbar, hpbar, hpc⟩ := hp
  have hpm : specialFibreMinimalPrime π p = pbar := by
    rw [specialFibreMinimalPrime, ← hpc, Ideal.map_comap_of_surjective _ hsurj]
  rw [hpm]
  simpa [minimalPrimes] using! hpbar

/-- **Contraction formula for `specialFibreMinimalPrime` (Prompt 3, §1).**  The
quotient minimal prime contracts back to `p`. -/
theorem specialFibreMinimalPrime_comap (π : V) (p : Ideal A)
    (hp : p ∈ (Ideal.span {algebraMap V A π}).minimalPrimes) :
    (specialFibreMinimalPrime π p).comap
        (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) = p := by
  set I := Ideal.span {algebraMap V A π}
  have hsurj := Ideal.Quotient.mk_surjective (I := I)
  have hIle : I ≤ p := hp.1.2
  rw [specialFibreMinimalPrime, Ideal.comap_map_of_surjective _ hsurj,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIle]

/-- **Canonical special-fibre irreducible component (Prompt 3, §2).**  The zero
locus of the quotient minimal prime. -/
def specialFibreComponent (π : V) (p : Ideal A) :
    Set (PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π})) :=
  PrimeSpectrum.zeroLocus (specialFibreMinimalPrime π p)

/-- **`specialFibreComponent` is an irreducible component (Prompt 3, §2).**
Uses `PrimeSpectrum.zeroLocus_minimalPrimes`. -/
theorem specialFibreComponent_isIrreducibleComponent (π : V) (p : Ideal A)
    (hp : p ∈ (Ideal.span {algebraMap V A π}).minimalPrimes) :
    specialFibreComponent π p ∈
      irreducibleComponents (PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π})) := by
  rw [specialFibreComponent, ← PrimeSpectrum.zeroLocus_minimalPrimes]
  exact ⟨specialFibreMinimalPrime π p, specialFibreMinimalPrime_mem π p hp, rfl⟩

/-- **Exact membership formula (Prompt 3, §3).**  A point of the special fibre
lies in the component iff its contracted quotient point contains `p`. -/
theorem mem_specialFibreComponent_iff (π : V) (p : Ideal A)
    (x : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π})) :
    x ∈ specialFibreComponent π p ↔
      p ≤ x.asIdeal.comap
        (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) := by
  rw [specialFibreComponent, mem_zeroLocus, SetLike.coe_subset_coe,
    specialFibreMinimalPrime, Ideal.map_le_iff_le_comap]

/-- **Density supplies a Witt point on every minimal-prime component of the
special fibre.**  This theorem concludes only prime containment, not étaleness.
Prompt 3: the component data are now internalized, not supplied by a package. -/
theorem wittLift_meets_minimalPrimeComponent
    {V : Type uV} {A : Type uA}
    [CommRing V] [CommRing A] [Algebra V A] [IsNoetherianRing A]
    (π : V)
    (hDense : Open.GSTCanonicalLiftReductionsDense V A π) :
    ∀ p, p ∈ (Ideal.span {algebraMap V A π}).minimalPrimes →
      ∃ z : Open.WittLiftPointData V A,
        (∃ x : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}),
          x ∈ Open.wittReductionSet V A π ∧
          x.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) =
            z.closedPrime π) ∧
        p ≤ Open.WittLiftPointData.closedPrime z π := by
  intro p hp
  obtain ⟨x, hxW, hxC⟩ := Foundations.dense_meets_irreducibleComponent hDense
    (specialFibreComponent_isIrreducibleComponent π p hp)
  obtain ⟨z, hz⟩ := hxW
  refine ⟨z, ⟨x, ⟨z, hz⟩, hz⟩, ?_⟩
  · change p ≤ (Ideal.span {π}).comap z.mapToDVR.toRingHom
    rw [← hz]
    exact (mem_specialFibreComponent_iff π p x).mp hxC

/-- **Historical compatibility theorem using an already assembled Witt adapter.**
Going-up specializes a branch to the Witt reduction point; Galois propagation
proves étaleness there; openness generalizes it back. -/
theorem allVerticalBranchesEtale_of_density_and_wittLifts
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [IsDomain A] [IsNoetherianRing A]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.FinitePresentation A B]
    (π : V) (hπ : Irreducible π)
    (Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR})
    (hDense : Open.GSTCanonicalLiftReductionsDense V A π)
    (hTower : ∀ z : Open.WittLiftPointData V A,
      (∃ x : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}),
        x ∈ Open.wittReductionSet V A π ∧
        x.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) =
          z.closedPrime π) →
      Nonempty (WittLiftToCoverData.{uV, uA, uB, uR, uGroup}
        V A B π hπ z Pdesc))
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π)
    (D : Verified.FiniteGaloisAlgebraData A B G) :
    Verified.LiftedEtaleLocusMeetsEveryVerticalComponent V A B π := by
  intro p hp q hqprime hq
  letI : p.IsPrime := hp.1.1
  obtain ⟨z, hzW, hpz⟩ := wittLift_meets_minimalPrimeComponent π hDense p hp
  letI := z.closedPrime_isPrime π hπ
  letI : Module.Finite A B := D.finite
  letI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  obtain ⟨q', hqq', hq'prime, hq'⟩ :=
    Verified.exists_prime_over_specialization hpz q hq
  letI : q'.IsPrime := hq'prime
  obtain ⟨W⟩ := hTower z hzW
  have hEtale' : Verified.EtaleAtPrime A B q' :=
    all_primesOver_etale_of_wittLift D W hGeneric q' hq'
  exact Verified.etaleAtPrime_of_le hqq' hEtale'

/-- **Historical compatibility theorem using an already assembled Witt adapter.**
Density provides a Witt point per component, the supplied adapter proves its
local branches étale, and purity yields a finite étale cover. -/
theorem gst_preabelian_finiteLevel_of_density_wittLifts_and_purity
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [IsDomain A] [IsNoetherianRing A]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.FinitePresentation A B]
    (π : V) (hπirr : Irreducible π) (hπ : algebraMap V A π ≠ 0)
    (Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR})
    (hDense : Open.GSTCanonicalLiftReductionsDense V A π)
    (hTower : ∀ z : Open.WittLiftPointData V A,
      (∃ x : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}),
        x ∈ Open.wittReductionSet V A π ∧
        x.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) =
          z.closedPrime π) →
      Nonempty (WittLiftToCoverData.{uV, uA, uB, uR, uGroup}
        V A B π hπirr z Pdesc))
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π)
    (hPurity : ZariskiNagataPurityConsequence V A B π)
    (D : Verified.FiniteGaloisAlgebraData A B G) :
    Verified.IsFiniteEtaleAlgebra A B :=
  { finite := D.finite
    etale := Verified.etale_of_purity_and_all_vertical_branches_etale
      hπ hGeneric hPurity
      (allVerticalBranchesEtale_of_density_and_wittLifts
        π hπirr Pdesc hDense hTower hGeneric D) }

/-- **All vertical generic branches are étale from density and primitive
canonical Witt-lift geometry.**  The canonical adapter, including its raw tower
and terminal comparison, is constructed internally from the global two-group
tower and the supplied primitive geometry. -/
theorem allVerticalBranchesEtale_of_density_and_canonicalWittGeometry
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [IsDomain A] [IsNoetherianRing A]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.FinitePresentation A B]
    (π : V) (hπ : Irreducible π)
    (Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR})
    (T : TwoGroupTower B G) (hTwoV : IsUnit (2 : V))
    (hDense : Open.GSTCanonicalLiftReductionsDense V A π)
    (D : Verified.FiniteGaloisAlgebraData A B G)
    (hGeometry : ∀ z : Open.WittLiftPointData V A,
      (∃ x : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}),
        x ∈ Open.wittReductionSet V A π ∧
        x.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) =
          z.closedPrime π) →
      Nonempty (CanonicalWittLiftGeometry.{uV, uA, uB, uR, uG}
        D.toFiniteGroupQuotientData T π hπ z Pdesc
        (isUnit_two_base hTwoV)))
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π) :
    Verified.LiftedEtaleLocusMeetsEveryVerticalComponent V A B π := by
  intro p hp q hqprime hq
  letI : p.IsPrime := hp.1.1
  obtain ⟨z, hzW, hpz⟩ := wittLift_meets_minimalPrimeComponent π hDense p hp
  letI := z.closedPrime_isPrime π hπ
  letI : Module.Finite A B := D.finite
  letI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  obtain ⟨q', hqq', hq'prime, hq'⟩ :=
    Verified.exists_prime_over_specialization hpz q hq
  letI : q'.IsPrime := hq'prime
  obtain ⟨Geom⟩ := hGeometry z hzW
  let W := Geom.toWittLiftToCoverData
  have hEtale' : Verified.EtaleAtPrime A B q' :=
    all_primesOver_etale_of_wittLift D W hGeneric q' hq'
  exact Verified.etaleAtPrime_of_le hqq' hEtale'

/-- **Frozen source-derived finite-level GST theorem.**  Starting with one
source global index-two tower and primitive canonical-lift geometry, this theorem
internally derives the raw completed tower, terminal comparison, formal-étale
local branches, Galois propagation, and the special-fibre component argument;
Zariski--Nagata purity then gives the finite étale cover. -/
theorem gst_preabelian_finiteLevel_sourceDerived
    {V : Type uV} {A : Type uA} {B : Type uB} {G : Type uG}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [IsDomain A] [IsNoetherianRing A]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.FinitePresentation A B]
    (π : V) (hπirr : Irreducible π) (hπ : algebraMap V A π ≠ 0)
    (Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{uA, uB, uR})
    (T : TwoGroupTower B G) (hTwoV : IsUnit (2 : V))
    (hDense : Open.GSTCanonicalLiftReductionsDense V A π)
    (D : Verified.FiniteGaloisAlgebraData A B G)
    (hGeometry : ∀ z : Open.WittLiftPointData V A,
      (∃ x : PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}),
        x ∈ Open.wittReductionSet V A π ∧
        x.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap V A π})) =
          z.closedPrime π) →
      Nonempty (CanonicalWittLiftGeometry.{uV, uA, uB, uR, uG}
        D.toFiniteGroupQuotientData T π hπirr z Pdesc
        (isUnit_two_base hTwoV)))
    (hGeneric : Verified.GenericallyEtaleAwayUniformizer V A B π)
    (hPurity : ZariskiNagataPurityConsequence V A B π) :
    Verified.IsFiniteEtaleAlgebra A B :=
  { finite := D.finite
    etale := Verified.etale_of_purity_and_all_vertical_branches_etale
      hπ hGeneric hPurity
      (allVerticalBranchesEtale_of_density_and_canonicalWittGeometry
        π hπirr Pdesc T hTwoV hDense D hGeometry hGeneric) }

namespace Historical

/-- **(Historical) Standard affine special-fibre component correspondence.**
This three-field package is **superseded** (new-prompt Prompt 3) by the
internalized construction `specialFibreComponent`,
`specialFibreComponent_isIrreducibleComponent`, and
`mem_specialFibreComponent_iff`.  It is retained here only for reference; the
preferred finite-level theorem no longer consumes it. -/
structure SpecialFibreComponentPackage
    (V A : Type*) [CommRing V] [CommRing A] [Algebra V A] (π : V) where
  /-- Component corresponding to a minimal prime over the special fibre. -/
  component : ∀ p : Ideal A,
    p ∈ (Ideal.span {algebraMap V A π}).minimalPrimes →
      Set (PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}))
  /-- The supplied subset is an irreducible component. -/
  component_isIrreducibleComponent : ∀ p hp,
    component p hp ∈ irreducibleComponents
      (PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π}))
  /-- Membership translates to containment of the minimal prime in the
  contracted quotient-spectrum point. -/
  mem_component_iff : ∀ p hp x,
    x ∈ component p hp ↔
      p ≤ x.asIdeal.comap
        (Ideal.Quotient.mk (Ideal.span {algebraMap V A π}))

/-- **(Historical) The internalized construction realizes the former package.**
Demonstrates that the direct Prompt-3 construction supplies exactly the three
fields the superseded `SpecialFibreComponentPackage` demanded. -/
def specialFibreComponentPackage
    {V A : Type*} [CommRing V] [CommRing A] [Algebra V A] (π : V) :
    SpecialFibreComponentPackage V A π where
  component p _ := specialFibreComponent π p
  component_isIrreducibleComponent p hp :=
    specialFibreComponent_isIrreducibleComponent π p hp
  mem_component_iff p _ x := mem_specialFibreComponent_iff π p x

end Historical

end

end VasiuICM.Conditional
