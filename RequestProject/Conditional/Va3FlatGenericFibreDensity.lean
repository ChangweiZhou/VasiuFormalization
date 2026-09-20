import RequestProject.Conditional.Va3NormalFlatClopenExtensionFromInputs
import RequestProject.Foundations.FlatGenericDensitySchemes
import RequestProject.Foundations.RegularLocalRing

/-!
# Density of the generic fibre of a flat scheme over an arithmetic base

`CURRENT_FRONTIER.md` (revision 5.24) records, as the next item after Va3 6.2.3's
field `N`, the two remaining hypotheses of
`VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass`:

* "smooth over a discrete valuation ring ⇒ domain stalks", and
* "flat over a discrete valuation ring ⇒ dense generic fibre", whose affine core
  is `VasiuICM.Foundations.dense_basicOpen_algebraMap_of_flat` and whose
  globalisation "needs the affine-local transfer of the `Flat` morphism
  property".

This file performs that globalisation and thereby **removes the density input**:
for any flat morphism `f : Y ⟶ Spec O` over a discrete valuation ring `O`, the
projection `Y_K ⟶ Y` of the generic fibre has dense range (Va3 3.2.1 2): the
flatness of a healthy regular test scheme over the arithmetic base rules out
irreducible components inside the special fibre.

As a consequence, Va3 6.2.3's field `N` for the smooth test class over an
arithmetic discrete valuation ring now needs only the *regularity* input (domain
stalks); the flatness input is a theorem.

No `sorry`, no new axiom.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.Limits

namespace VasiuICM

namespace ICMGeometry

/-- **The generic fibre of a flat scheme over an arithmetic discrete valuation ring
is dense** (Va3 3.2.1 2): the flatness half of the geometric input of Va3 6.2.3's
field `N`.

The range of the projection `Y_K ⟶ Y` is the preimage under `f` of the open
generic point `D(ϖ) ⊆ Spec O`, i.e. the basic open of the pullback of a
uniformizer `ϖ`; that basic open is dense because on every affine open `Spec A`
of `Y` the ring `A` is flat over `O`
(`AlgebraicGeometry.HasRingHomProperty.appLE` for the `Flat` morphism property),
so the image of the nonzerodivisor `ϖ` is a nonzerodivisor of `A` and in
particular not nilpotent
(`VasiuICM.Foundations.not_isNilpotent_map_of_flat`). -/
theorem denseRange_genericFibreProj_of_flat {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {Y : Scheme.{0}} (f : Y ⟶ baseScheme O) [Flat f] :
    DenseRange (genericFibreProj f).base := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖ0 : ϖ ∈ nonZeroDivisors O := mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero
  haveI : IsOpenImmersion (genericInclusion O) := genericInclusion_isOpenImmersion O
  -- the range of the projection is the preimage of the generic locus `D(ϖ)`
  have hrange : Set.range (genericFibreProj f).base =
      ((f ⁻¹ᵁ (genericInclusion O).opensRange : Y.Opens) : Set Y) :=
    IsOpenImmersion.range_pullbackFst (genericInclusion O) f
  -- the generic locus is the basic open of a uniformizer
  have hgen : (genericInclusion O).opensRange =
      (baseScheme O).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ) := by
    have hb : (baseScheme O).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ) =
        PrimeSpectrum.basicOpen ϖ := basicOpen_eq_of_affine (R := CommRingCat.of O) ϖ
    refine TopologicalSpace.Opens.ext ?_
    rw [hb]
    show Set.range (genericInclusion O).base = _
    letI : Algebra O (FractionRing O) := OreLocalization.instAlgebra
    haveI : IsFractionRing O (FractionRing O) :=
      Localization.isLocalization (R := O) (M := nonZeroDivisors O)
    have hle : Submonoid.powers ϖ ≤ nonZeroDivisors O :=
      powers_le_nonZeroDivisors_of_noZeroDivisors hϖ.ne_zero
    have hdvd : ∀ n ∈ nonZeroDivisors O, ∃ m ∈ Submonoid.powers ϖ, n ∣ m := by
      intro n hn
      have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
      obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn0 hϖ
      refine ⟨ϖ ^ k, ⟨k, rfl⟩, ⟨((u⁻¹ : Oˣ) : O), ?_⟩⟩
      rw [mul_comm ((u : O)) (ϖ ^ k), mul_assoc]
      simp
    haveI : IsLocalization.Away ϖ (FractionRing O) :=
      (IsLocalization.iff_of_le_of_exists_dvd (M := Submonoid.powers ϖ)
        (S := FractionRing O) (nonZeroDivisors O) hle hdvd).2 inferInstance
    exact PrimeSpectrum.localization_away_comap_range (FractionRing O) ϖ
  rw [DenseRange, hrange, hgen, Scheme.preimage_basicOpen]
  exact Foundations.dense_basicOpen_appTop_of_flat f hϖ0

/-- **Va3 6.2.3's field `N` for the smooth test class over an arithmetic discrete
valuation ring, with only the regularity input.**

This strengthens
`VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass`: the
density hypothesis (flatness of Va3's healthy regular test schemes over the
arithmetic base) is now discharged by
`denseRange_genericFibreProj_of_flat`, since a smooth morphism is flat.  The only
remaining input is that the test schemes have domain stalks, i.e. Va3's
regularity, which pinned Mathlib cannot supply. -/
theorem normalFlatGenericClopenExtension_smoothTestClass_of_domainStalks (O : Type) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O]
    (hStalk : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O), Smooth fY →
      ∀ y : Y, IsDomain (Y.presheaf.stalk y)) :
    NormalFlatGenericClopenExtensionTheorem (HealthyRegularTestClass.smoothTestClass O) := by
  refine normalFlatGenericClopenExtension_smoothTestClass O hStalk ?_
  intro Y fY hfY
  haveI : Smooth fY := hfY
  haveI : Flat fY := inferInstance
  exact denseRange_genericFibreProj_of_flat fY

/-- **Va3 6.2.3's field `N` for the smooth test class over an arithmetic discrete
valuation ring, from Va3's own regularity hypothesis.**

This replaces the "domain stalks" input of
`normalFlatGenericClopenExtension_smoothTestClass_of_domainStalks` by the
literal regularity of [Va3, 3.2.1 2)]: the only remaining hypothesis is that the
local rings of a smooth test scheme are *regular* (their Krull dimension equals
their embedding dimension), which is what Va3 assumes of healthy regular test
schemes.  That they are then domains is
`VasiuICM.Foundations.IsRegularLocalRing.isDomain`, and the density of the
generic fibre is `denseRange_genericFibreProj_of_flat`. -/
theorem normalFlatGenericClopenExtension_smoothTestClass_of_regularStalks (O : Type) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O]
    (hReg : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O), Smooth fY → ∀ y : Y,
      ringKrullDim (Y.presheaf.stalk y)
        = (Foundations.embDim (Y.presheaf.stalk y) : WithBot ℕ∞)) :
    NormalFlatGenericClopenExtensionTheorem (HealthyRegularTestClass.smoothTestClass O) := by
  refine normalFlatGenericClopenExtension_smoothTestClass_of_domainStalks O ?_
  intro Y fY hfY y
  haveI : Smooth fY := hfY
  haveI : IsLocallyNoetherian (baseScheme O) :=
    (isLocallyNoetherian_Spec (R := CommRingCat.of O)).2 inferInstance
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian fY
  haveI : IsNoetherianRing (Y.presheaf.stalk y) := inferInstance
  haveI : Foundations.IsRegularLocalRing (Y.presheaf.stalk y) := ⟨hReg fY hfY y⟩
  exact Foundations.IsRegularLocalRing.isDomain _

end ICMGeometry

end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.ICMGeometry.denseRange_genericFibreProj_of_flat
#print axioms VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_of_domainStalks
#print axioms VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_of_regularStalks
