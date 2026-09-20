import RequestProject.Conditional.Va3ComponentNormalization
import RequestProject.Foundations.GenericClopenGrouping

/-!
# Va3 6.2.3's field `N` from separated regularity/flatness inputs

`CURRENT_FRONTIER.md` records Va3 6.2.3's field `N` — the normal-flat
generic-clopen extension theorem
`VasiuICM.ICMGeometry.NormalFlatGenericClopenExtensionTheorem` of
`RequestProject/Conditional/Va3ComponentNormalization.lean` — as blocked on the
missing scheme-theoretic infrastructure

> "normal locally noetherian scheme = disjoint union of integral schemes".

That infrastructure is now available
(`RequestProject/Foundations/NormalSchemeComponents.lean` and
`RequestProject/Foundations/GenericClopenGrouping.lean`), and this file uses it to
**prove `N`** from the source-level properties of Va3's healthy regular test
schemes, each stated separately:

* `hOpenGeneric` — `Spec K ⟶ Spec O` is an open immersion (true for the
  arithmetic discrete valuation rings of Va3 3.2.3, where the generic point is the
  complement of the closed point);
* `hNoeth`, `hStalk` — a healthy regular test scheme is locally noetherian with
  domain stalks (Va3 3.2.1 2): healthy regular schemes are regular, hence normal
  and locally noetherian);
* `hDense` — its generic fibre is dense (flatness over the arithmetic base, Va3
  3.2.1 2));
* `hRestrict` — the class of healthy regular tests is stable under passing to open
  subschemes.

Pinned Mathlib defines none of Va3's healthy regularity (it quantifies over
abelian schemes), so these four remain inputs; what is *no longer* an input is the
geometric argument itself — the decomposition of the test scheme into clopen
integral components and their grouping along the given generic morphism to a
coproduct, which is now proved.

No `sorry`, no new axiom.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.Limits

namespace VasiuICM

namespace ICMGeometry

/-- **Va3 6.2.3's field `N` (the normal-flat generic-clopen extension theorem)
proved from separated inputs.**

Given that the generic point of the arithmetic base is open, that healthy regular
test schemes are locally noetherian with domain stalks (regularity ⇒ normality),
that their generic fibres are dense (flatness), and that the test class is stable
under open subschemes, every morphism from the generic fibre of a healthy regular
test scheme to a coproduct of schemes is induced by a pairwise disjoint open cover
of the test scheme itself.

The construction: the test scheme is the disjoint union of its clopen integral
components (`VasiuICM.Foundations.isOpen_irreducibleComponent`,
`VasiuICM.Foundations.irreducibleComponentOpen_isIntegral`); the generic part of
each component is nonempty (density) and preconnected (irreducibility), hence is
carried into a single summand
(`VasiuICM.Foundations.exists_index_of_isPreconnected`); grouping the components
by that summand index gives the required cover
(`VasiuICM.Foundations.GenericGroupingData.groupOpen`). -/
theorem normalFlatGenericClopenExtension_of_inputs {O : Type} [CommRing O]
    (T : HealthyRegularTestClass O)
    (hOpenGeneric : IsOpenImmersion (genericInclusion O))
    (hNoeth : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
      IsLocallyNoetherian Y)
    (hStalk : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
      ∀ y : Y, IsDomain (Y.presheaf.stalk y))
    (hDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
      DenseRange (genericFibreProj fY).base)
    (hRestrict : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
      ∀ U : Y.Opens, T.IsHealthyRegular (U.ι ≫ fY)) :
    NormalFlatGenericClopenExtensionTheorem T := by
  haveI := hOpenGeneric
  refine ⟨?_⟩
  intro Y fY hY ι X u
  haveI : IsLocallyNoetherian Y := hNoeth fY hY
  haveI hproj : IsOpenImmersion (genericFibreProj fY) := by
    show IsOpenImmersion (pullback.fst fY (genericInclusion O))
    infer_instance
  let D : Foundations.GenericGroupingData Y (genericFibre fY) X :=
    { domainStalks := hStalk fY hY
      q := genericFibreProj fY
      openImmersion := hproj
      dense := hDense fY hY
      u := u }
  refine ⟨fun i => D.groupOpen i, D.groupOpen_isOpenCover, ?_, ?_, ?_⟩
  · intro i j hij
    exact D.groupOpen_disjoint hij
  · intro i
    exact hRestrict fY hY _
  · intro i
    rintro _ ⟨w, rfl⟩
    refine D.groupOpen_generic_mem_range (i := i) ?_
    have hcomm : (genericFibreMap (D.groupOpen i).ι rfl ≫ genericFibreProj fY).base w =
        (genericFibreProj ((D.groupOpen i).ι ≫ fY) ≫ (D.groupOpen i).ι).base w := by
      rw [genericFibreMap_proj]
    show (genericFibreProj fY).base ((genericFibreMap (D.groupOpen i).ι rfl).base w) ∈
      D.groupOpen i
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at hcomm
    rw [hcomm]
    exact ((genericFibreProj ((D.groupOpen i).ι ≫ fY)).base w).2


/-- **The generic point of an arithmetic discrete valuation ring is open.**

For a discrete valuation ring `O` with uniformizer `ϖ` the fraction field is the
localization of `O` away from `ϖ` (every nonzero element is a unit times a power
of `ϖ`, hence divides a power of `ϖ`), so `Spec K ⟶ Spec O` is an open immersion.
This discharges the first input of
`normalFlatGenericClopenExtension_of_inputs` for the arithmetic bases of
Va3 3.2.3. -/
theorem genericInclusion_isOpenImmersion (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] : IsOpenImmersion (genericInclusion O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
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
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization (S := FractionRing O) ϖ

/-- **Va3 6.2.3's field `N` for the smooth test class over an arithmetic discrete
valuation ring.**

Three of the four inputs of `normalFlatGenericClopenExtension_of_inputs` are
discharged here: openness of the generic point
(`genericInclusion_isOpenImmersion`), stability of the test class under open
subschemes (an open immersion is smooth, and smooth morphisms compose), and local
noetherianness (a smooth morphism is locally of finite type and the base is
noetherian).  What remains are exactly the two geometric properties of Va3's test
schemes that pinned Mathlib cannot supply — domain stalks (regularity ⇒
normality) and density of the generic fibre (flatness). -/
theorem normalFlatGenericClopenExtension_smoothTestClass (O : Type) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O]
    (hStalk : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O), Smooth fY →
      ∀ y : Y, IsDomain (Y.presheaf.stalk y))
    (hDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O), Smooth fY →
      DenseRange (genericFibreProj fY).base) :
    NormalFlatGenericClopenExtensionTheorem (HealthyRegularTestClass.smoothTestClass O) := by
  have hNoeth : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O), Smooth fY →
      IsLocallyNoetherian Y := by
    intro Y fY hfY
    haveI : Smooth fY := hfY
    haveI : IsLocallyNoetherian (baseScheme O) :=
      (isLocallyNoetherian_Spec (R := CommRingCat.of O)).2 inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian fY
  refine normalFlatGenericClopenExtension_of_inputs _
    (genericInclusion_isOpenImmersion O) hNoeth hStalk hDense ?_
  intro Y fY hY U
  haveI : Smooth fY := hY
  exact inferInstanceAs (Smooth (U.ι ≫ fY))

end ICMGeometry

end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_of_inputs
#print axioms VasiuICM.ICMGeometry.genericInclusion_isOpenImmersion
#print axioms VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass
