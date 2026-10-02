import RequestProject.Conditional.Va3ComponentNormalization

/-!
# The two remaining source clauses of Va3 6.2.3 depend only on the level

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.4.5: the quotient of a model by a compact open
  level, characterized by its universal property.
* `Va3_src/Va3_2003.tex`, 3.2.3.1 6): the extension property descends through a
  pro-étale cover — the field `T` of Va3 6.2.3.
* `Va3_src/Va3_2003.tex`, 2.9 and 3.2.2 1): the compact-quotient projection is
  pro-finite, hence integral — the field `F` of Va3 6.2.3.

## What is proved here

Two quotients of the same descended component by the same compact open level are
canonically isomorphic (`FiniteLevel.FiniteLevelQuotient.comparisonIso`).
Consequently the two source clauses that Va3 6.2.3 still takes as input, `T` and
`F`, do not depend on *which* realization of the quotient `𝒞_p/𝒽₀` the caller
supplies:

* `va3CompactQuotientProFinite_of_comparison`;
* `va3CompactQuotientExtensionPropertyDescent_of_comparison`.

So supplying either clause for one realization supplies it for all of them.
-/

noncomputable section

namespace VasiuICM

universe v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}

namespace Va3EffectiveGaloisComponentDescent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}
  {I : Va3SourceIntegralComponent D E C} {A : E.SourceExtensionData}
  {K : I.BaseChangeCompatibility}
  {Q : Va3EffectiveGaloisComponentDescent (I.galoisComponentDescentDatum A K)}
  {H : Va3TargetComponentStabilizerData D E C}

/-- The comparison isomorphism between the quotients underlying two realizations
of Va3 6.2.3's field `R` at the same compact open level ([Va3, §3.4.5]). -/
def compactQuotientComparisonIso
    (R₁ R₂ : Va3TargetComponentCompactQuotientData I A K Q H) :
    R₁.quotient.Q ≅ R₂.quotient.Q :=
  FiniteLevel.FiniteLevelQuotient.comparisonIso R₁.quotient R₂.quotient

theorem proj_compactQuotientComparisonIso
    (R₁ R₂ : Va3TargetComponentCompactQuotientData I A K Q H) :
    R₁.quotient.proj ≫ (compactQuotientComparisonIso R₁ R₂).hom =
      R₂.quotient.proj :=
  FiniteLevel.FiniteLevelQuotient.proj_comparison _ _

theorem compactQuotientComparisonIso_structMor
    (R₁ R₂ : Va3TargetComponentCompactQuotientData I A K Q H) :
    (compactQuotientComparisonIso R₁ R₂).hom ≫ R₂.quotient.structMor =
      R₁.quotient.structMor :=
  FiniteLevel.FiniteLevelQuotient.structMor_of_comparison _ _ _
    (proj_compactQuotientComparisonIso R₁ R₂)

/-- **Va3 6.2.3's pro-finiteness clause `F` depends only on the compact open
level** ([Va3, 2.9, 3.2.2 1)]): the projections of two realizations of the
quotient differ by an isomorphism. -/
theorem va3CompactQuotientProFinite_of_comparison
    (R₁ R₂ : Va3TargetComponentCompactQuotientData I A K Q H)
    (F : Va3CompactQuotientProFinite I A K Q H R₁) :
    Va3CompactQuotientProFinite I A K Q H R₂ := by
  rcases F.finitePresentation with ⟨P, hP⟩
  let e := compactQuotientComparisonIso R₁ R₂
  let P' : ProEtale.VasiuProEtaleCoverData R₂.quotient.proj :=
    { tower := P.tower.postcompose e.hom inferInstance inferInstance
      realization := P.realization.postcompose e.hom inferInstance inferInstance
      iso := P.iso
      iso_hom_structureMorphism := by
        change P.iso.hom ≫ P.realization.structureMorphism ≫ e.hom = R₂.quotient.proj
        rw [← Category.assoc, P.iso_hom_structureMorphism]
        exact proj_compactQuotientComparisonIso R₁ R₂ }
  refine ⟨⟨P', ?_⟩⟩
  intro i
  haveI := hP i
  change IsFinite (P.tower.toBase i ≫ e.hom)
  infer_instance

/-- **Va3 6.2.3's extension-property descent clause `T` depends only on the
compact open level** ([Va3, 3.2.3.1 6)]): the two realizations of the quotient
have the same source `𝒞_p` and isomorphic targets over the base. -/
theorem va3CompactQuotientExtensionPropertyDescent_of_comparison
    (R₁ R₂ : Va3TargetComponentCompactQuotientData I A K Q H)
    (T : Va3CompactQuotientExtensionPropertyDescent I A K Q H R₁) :
    Va3CompactQuotientExtensionPropertyDescent I A K Q H R₂ := by
  refine ⟨fun hEP => ?_⟩
  have hsource : ICMGeometry.HasExtensionProperty
      D.targetGenericShimuraVariety.testClass
      (R₁.quotient.proj ≫ R₁.quotient.structMor) := by
    rw [R₁.projection_over, ← R₂.projection_over]
    exact hEP
  exact ICMGeometry.hasExtensionProperty_of_iso
    (compactQuotientComparisonIso R₁ R₂)
    (compactQuotientComparisonIso_structMor R₁ R₂) (T.descends hsource)

end Va3EffectiveGaloisComponentDescent

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.Va3EffectiveGaloisComponentDescent.va3CompactQuotientProFinite_of_comparison
#print axioms
  VasiuICM.Va3EffectiveGaloisComponentDescent.va3CompactQuotientExtensionPropertyDescent_of_comparison
