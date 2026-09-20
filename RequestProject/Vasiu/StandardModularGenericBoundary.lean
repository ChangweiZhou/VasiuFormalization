import RequestProject.Vasiu.StandardModularCoverNormalizationTrivial

/-!
# The modular model-geometry boundary at an arbitrary generic object

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 1), 2), 6): an integral canonical model is the
  **full** faithfully flat `O_(v)`-scheme `𝓜` with its `G(𝔸_f^p)`-action, whose
  generic fibre is `Sh_H(G,X)_L`; the finite schemes `𝓜/H^p` are its
  compact-open quotients.
* `Va3_src/Va3_2003.tex`, 6.1.2 and `GST_src/ST.tex`, §8.2.3: the Hodge-cover
  integral model is the **normalization** of `𝓜_{O_(v₁)}` in the ring of
  fractions of `Sh_{H₁}(G₁,X₁)`, and that normalization is a pro-étale cover and
  an integral canonical model.

`StandardModularFixedModelBoundary` fixes the modular model-geometry boundary at
one *particular* generic object, the fine level-three modular scheme.  That
choice is legitimate for finite-level statements (period maps, components,
finite Shimura maps) but it is **not** legitimate for Va3's full prime-to-`p`
integral canonical model: `StandardModularLevelThreeNoExtensionProperty` proves
that the fine level-three model does not have the extension property, i.e. that
the finite-level scheme is not Va3's `𝓜`.

This module therefore separates the two roles.  It repeats the construction of
the fixed boundary with the generic object as a *parameter*:

* `genericInterpretation` — the level-blind modular interpretation attached to a
  generic Shimura variety `V` over the modular arithmetic generic base;
* `boundaryOfGeneric` — the resulting actual `ModelGeometryBoundary boundary`;
* `boundaryOfGeneric_functoriality_hom_isIso` — Deligne functoriality is an
  isomorphism there, exactly as at the fixed boundary, because all modular
  reflex primes coincide.

It then proves, for **every** such boundary and **every** base integral
canonical model over it, the two deep cover clauses of Va3 6.1.2:

* `isIso_coverNormalizationMorphism` — the normalization morphism `ν` is an
  isomorphism, because an integral canonical model is smooth over `O_(v)` and a
  smooth model over an integrally closed base is its own relative normalization
  in its generic fibre (`smooth_genericFibreProj_isNormalization_id`);
* `coverNormalizationMorphism_isVasiuProEtaleCover` — clause (i);
* `coverNormalizationModel_isICM` — clause (ii).

`StandardModularCoverNormalizationTrivial` proves the same three statements at
the fixed level-three boundary from the *integral closedness of the level-three
coordinate ring*; the versions here need only smoothness, which every integral
canonical model has, and are therefore available at the prime-to-`p` model of
`StandardModularHeckePrimeToPModel`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularGenericBoundary

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularIntegralLevelThreeProduction
open StandardModularLevelThreeModelNormalization SchemeNormalization
open StandardModularCoverNormalizationTrivial

variable (p : ℕ) (hp : p.Prime)

/-! ## 1. The boundary attached to a generic object -/

open Classical in
/-- **The modular interpretation of generic Shimura varieties attached to a
generic object `V`.**

This is `StandardModularFixedModelBoundary.modularGenericShimuraVariety` with the
value at the modular reflex prime made a parameter: at that prime the
interpretation is `V`, and at every other reflex prime it is the arithmetic base
itself.  As there, the interpretation is level-blind — it depends on the reflex
prime only. -/
def genericInterpretation
    (V : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp))
    (E : ReflexNumberField) (w : ReflexPrimeDatum E) : GenericShimuraVariety E w :=
  if h : E = boundary.reflexField (.adjoint) ∧ HEq w (basePrime p hp) then
    transportGSV h.1 h.2 V
  else pointVariety E w

/-- At the modular reflex prime the interpretation is the chosen generic
object. -/
theorem genericInterpretation_base
    (V : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp)) :
    genericInterpretation p hp V (boundary.reflexField (.adjoint)) (basePrime p hp) = V := by
  rw [genericInterpretation, dif_pos ⟨rfl, HEq.rfl⟩]
  rfl

/-- Whatever the index, the interpretation carries the smooth healthy-regular
test class of its own arithmetic base, provided the chosen generic object does
so at the modular prime. -/
theorem genericInterpretation_testClass
    (V : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp))
    (hV : V.testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
    (E : ReflexNumberField) (w : ReflexPrimeDatum E) :
    (genericInterpretation p hp V E w).testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing := by
  rw [genericInterpretation]
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := h
    subst h1
    cases h2
    exact hV
  · rfl

/-- **The modular model-geometry boundary attached to a generic object.**

All four fields are actual, exactly as in
`StandardModularFixedModelBoundary.modularModelGeometryBoundary`; the only
change is that the generic Shimura variety at the modular reflex prime is the
parameter `V` rather than the fine level-three scheme. -/
def boundaryOfGeneric
    (V : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp))
    (hV : V.testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing) :
    ModelGeometryBoundary.{0} boundary where
  healthyRegularTestClass := fun _ w =>
    ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
  genericShimuraVariety := fun _ _ _ E w => genericInterpretation p hp V E w
  genericShimuraVariety_testClass := fun _ _ _ E w =>
    genericInterpretation_testClass p hp V hV E w
  finiteMapFunctoriality := fun {_ _ _ _ _ _ _ _} f =>
    baseChangeMapOfPrimeEq (fun u => genericInterpretation p hp V _ u)
      f.targetReflexField_le_source f.sourcePrime_liesOver_target

/-- The boundary attached to `V` interprets the generic Shimura variety at the
modular reflex prime by `V`, at every group, level and datum index. -/
theorem boundaryOfGeneric_genericShimuraVariety_base
    (V : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp))
    (hV : V.testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) (X : boundary.Datum) :
    (boundaryOfGeneric p hp V hV).genericShimuraVariety G H X
        (boundary.reflexField (.adjoint)) (basePrime p hp) = V :=
  genericInterpretation_base p hp V

/-- **Deligne functoriality of the boundary attached to `V` is always an
isomorphism.**  Every finite map of modular Shimura quadruples relates two equal
reflex primes. -/
theorem boundaryOfGeneric_functoriality_hom_isIso
    (V : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp))
    (hV : V.testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : boundary.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (boundary.reflexField X₁)}
    {v₂ : ReflexPrimeDatum (boundary.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂) :
    IsIso ((boundaryOfGeneric p hp V hV).finiteMapFunctoriality f).hom :=
  baseChangeMapOfPrimeEq_hom_isIso _ _ _

/-! ## 2. Va3 6.1.2's cover clauses for an arbitrary integral canonical model -/

section Cover

variable (V : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp))
    (hV : V.testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
    (five_le_p : 5 ≤ p)
    (baseModel : IntegralModelScheme (basePrime p hp).localRing)
    (baseModel_isICM : (boundaryOfGeneric p hp V hV).IsIntegralCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) baseModel)

/-- **The comparison isomorphism from the Hodge-cover generic object to the
generic fibre of the base model.**

It is the composite of Deligne functoriality at the boundary, the projection of
the functoriality pullback (taken along the identity arithmetic base map) and
the inverse of the generic-fibre identification carried by the base integral
canonical model.  Every factor is an isomorphism. -/
def coverGenericComparison :
    ((boundaryOfGeneric p hp V hV).genericShimuraVariety
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier ⟶
      ICMGeometry.genericFibre baseModel.structureMorphism :=
  (coverGenericFunctoriality (boundaryOfGeneric p hp V hV) five_le_p).hom ≫
    pullback.fst
      ((boundaryOfGeneric p hp V hV).genericShimuraVariety
        ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)).structureMorphism
      (coverToAdjointFiniteMap five_le_p).genericBaseMap ≫
    (baseGenericIso (boundaryOfGeneric p hp V hV) five_le_p baseModel baseModel_isICM).inv

instance coverGenericComparison_isIso :
    IsIso (coverGenericComparison p hp V hV five_le_p baseModel baseModel_isICM) := by
  haveI : IsIso (coverGenericFunctoriality (boundaryOfGeneric p hp V hV) five_le_p).hom :=
    boundaryOfGeneric_functoriality_hom_isIso p hp V hV
      (coverToAdjointFiniteMap (p := p) (hp := hp) five_le_p)
  haveI := isIso_pullback_fst
    ((boundaryOfGeneric p hp V hV).genericShimuraVariety
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)).structureMorphism
    (coverToAdjointFiniteMap (p := p) (hp := hp) five_le_p).genericBaseMap
  unfold coverGenericComparison
  infer_instance

/-- The generic-to-model morphism in which Va3 6.1.2 takes the normalization is
the comparison isomorphism followed by the generic-fibre projection of the base
model. -/
theorem coverToBaseModelHom_eq :
    coverToBaseModelHom (boundaryOfGeneric p hp V hV) five_le_p baseModel baseModel_isICM =
      coverGenericComparison p hp V hV five_le_p baseModel baseModel_isICM ≫
        ICMGeometry.genericFibreProj baseModel.structureMorphism := by
  unfold coverToBaseModelHom coverGenericComparison
  simp only [Category.assoc]

/-- **Va3 6.1.2's normalization morphism is an isomorphism at every modular
boundary of this shape.**

The base model is an integral canonical model, hence smooth over `Spec O_(v)`;
a smooth model over an integrally closed base is its own relative normalization
in its generic fibre, and the generic object in which the normalization is taken
is isomorphic to that generic fibre over the base model. -/
theorem isIso_coverNormalizationMorphism :
    IsIso (coverNormalizationMorphism (boundaryOfGeneric p hp V hV) five_le_p
      baseModel baseModel_isICM) := by
  haveI := coverGenericComparison_isIso p hp V hV five_le_p baseModel baseModel_isICM
  letI : QuasiCompact (ICMGeometry.genericInclusion (basePrime p hp).localRing) :=
    genericInclusion_quasiCompact _
  letI : QuasiSeparated (ICMGeometry.genericInclusion (basePrime p hp).localRing) :=
    genericInclusion_quasiSeparated _
  letI : QuasiCompact (ICMGeometry.genericFibreProj baseModel.structureMorphism) := by
    change QuasiCompact (pullback.fst baseModel.structureMorphism
      (ICMGeometry.genericInclusion _))
    infer_instance
  letI : QuasiSeparated (ICMGeometry.genericFibreProj baseModel.structureMorphism) := by
    change QuasiSeparated (pullback.fst baseModel.structureMorphism
      (ICMGeometry.genericInclusion _))
    infer_instance
  letI : QuasiCompact (coverToBaseModelHom (boundaryOfGeneric p hp V hV) five_le_p
      baseModel baseModel_isICM) :=
    coverToBaseModelHom_quasiCompact _ _ _ _
  letI : QuasiSeparated (coverToBaseModelHom (boundaryOfGeneric p hp V hV) five_le_p
      baseModel baseModel_isICM) :=
    coverToBaseModelHom_quasiSeparated _ _ _ _
  letI : QuasiCompact (coverGenericComparison p hp V hV five_le_p baseModel baseModel_isICM ≫
      ICMGeometry.genericFibreProj baseModel.structureMorphism) := inferInstance
  letI : QuasiSeparated (coverGenericComparison p hp V hV five_le_p baseModel baseModel_isICM ≫
      ICMGeometry.genericFibreProj baseModel.structureMorphism) := inferInstance
  have hsmooth : Smooth baseModel.structureMorphism :=
    ModelGeometryBoundary.icm_smooth _ baseModel_isICM
  have hnorm := smooth_genericFibreProj_isNormalization_id
    (O := (basePrime p hp).localRing) baseModel.structureMorphism hsmooth
  have key := isIso_fromNormalization_precompose
    (ICMGeometry.genericFibreProj baseModel.structureMorphism) hnorm
    (asIso (coverGenericComparison p hp V hV five_le_p baseModel baseModel_isICM))
  exact isIso_fromNormalization_congr
    (coverToBaseModelHom_eq p hp V hV five_le_p baseModel baseModel_isICM) key

/-- **[Va3, 6.1.2] clause (i)**: the constructed normalization morphism is a
Vasiu pro-étale cover.  It is an isomorphism, hence a one-stage finite étale
surjective cover. -/
theorem coverNormalizationMorphism_isVasiuProEtaleCover :
    ProEtale.IsVasiuProEtaleCover
      (coverNormalizationMorphism (boundaryOfGeneric p hp V hV) five_le_p
        baseModel baseModel_isICM) := by
  haveI := isIso_coverNormalizationMorphism p hp V hV five_le_p baseModel baseModel_isICM
  exact ProEtale.isVasiuProEtaleCover_of_etale_surjective _ inferInstance inferInstance

/-- **[Va3, 6.1.2] clause (ii)**: the cover model obtained by the normalization
is an integral canonical model, at every group, level and datum index over the
modular reflex prime.

The normalization morphism is an isomorphism over `Spec O_(v)`, and the boundary
attaches the same generic Shimura variety to every index at that prime. -/
theorem coverNormalizationModel_isICM
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) (X : boundary.Datum) :
    (boundaryOfGeneric p hp V hV).IsIntegralCanonicalModel G H X
      (boundary.reflexField (.adjoint)) (basePrime p hp)
      (coverNormalizationModel (boundaryOfGeneric p hp V hV) five_le_p
        baseModel baseModel_isICM) := by
  haveI := isIso_coverNormalizationMorphism p hp V hV five_le_p baseModel baseModel_isICM
  obtain ⟨e0, h0⟩ := id baseModel_isICM
  refine ⟨ICMGeometry.genericIsoOfModelIso e0
      (asIso (coverNormalizationMorphism (boundaryOfGeneric p hp V hV) five_le_p
        baseModel baseModel_isICM)).symm ?_, ?_⟩
  · show inv (coverNormalizationMorphism _ _ _ _) ≫
      (coverNormalizationMorphism _ _ _ _ ≫ _) = _
    rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  · exact ICMGeometry.IsIntegralCanonicalModel.of_iso h0 _ _

end Cover

end StandardModularGenericBoundary
end VasiuICM
