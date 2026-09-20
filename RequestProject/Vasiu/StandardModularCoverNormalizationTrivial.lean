import RequestProject.Vasiu.StandardModularCoverNormalization
import RequestProject.Vasiu.StandardModularFixedModelBoundary
import RequestProject.Vasiu.StandardModularLevelThreeModelNormalization

/-!
# Va3 6.1.2's two cover clauses at the fixed modular boundary

Informal source references.

* `Va3_src/Va3_2003.tex`, 6.1.2 (and `GST_src`, §8.2.3–§8.2.4): the Hodge-cover
  integral model is the **normalization** of `𝓜_{O_(v₁)}` in the ring of
  fractions of `Sh_{H₁}(G₁,X₁)`, and that normalization is asserted to be
  (i) a **pro-étale cover** of an open closed subscheme of `𝓜_{O_(v₁)}` and
  (ii) an **integral canonical model** of the Hodge-cover Shimura quadruple.
* `Vasiu_integral_models_streamlined.tex`, §8.1–§8.2: the same two clauses.

`RequestProject/Vasiu/StandardModularCoverNormalization.lean` constructs that
normalization internally, but leaves (i) and (ii) as inputs of the modular
production.  This module **proves both of them at the fixed modular boundary**
`StandardModularFixedModelBoundary.modularModelGeometryBoundary`, where:

* the boundary's generic Shimura variety at the modular reflex prime is the
  fixed rational fine level-three modular scheme, at every group, level and
  datum index, and Deligne functoriality between two such indices is an
  isomorphism (`modularModelGeometryBoundary_functoriality_hom_isIso`);
* the arithmetic base map of the cover-to-adjoint finite map of Shimura
  quadruples is the identity of the generic base, because both quadruples have
  the same reflex prime;
* consequently the generic object in which the normalization is taken is
  isomorphic, over the base model, to the generic fibre of the base model
  (`coverToBaseModelHom_eq`);
* and the base model — the actual integral fine level-three model — is
  **normal in its generic fibre**
  (`StandardModularLevelThreeModelNormalization`).

Hence:

* `isIso_coverNormalizationMorphism` — Va3 6.1.2's normalization morphism `ν`
  is an isomorphism at the fixed modular boundary;
* `coverNormalizationMorphism_isVasiuProEtaleCover` — **clause (i)**: `ν` is a
  Vasiu pro-étale cover (an isomorphism is a one-stage finite étale cover);
* `coverNormalizationModel_isICM` — **clause (ii)**: the cover model obtained by
  that normalization is an integral canonical model, at every group, level and
  datum index over the fixed modular reflex prime.

Both are proved for an arbitrary integral-canonical-model hypothesis on the
base model, so they remove the corresponding inputs of
`M1Production.fixedModularTransferData` without adding any new one.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularCoverNormalizationTrivial

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularIntegralLevelThree StandardModularIntegralLevelThreeModel
open StandardModularIntegralLevelThreeProduction
open StandardModularLevelThreeModelNormalization SchemeNormalization

attribute [local instance 0] instAlgebraAtPrimeFractionRing

variable {p : ℕ} {hp : p.Prime}

/-! ## 1. Two general lemmas -/

/-- The first projection of a pullback along an isomorphism is an
isomorphism. -/
theorem isIso_pullback_fst {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Z ⟶ Y) [IsIso g] :
    IsIso (pullback.fst f g) := by
  refine ⟨pullback.lift (𝟙 X) (f ≫ inv g) (by simp), ?_, ?_⟩
  · apply pullback.hom_ext
    · simp
    · have hc : pullback.fst f g ≫ f = pullback.snd f g ≫ g := pullback.condition
      simp only [Category.assoc, limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app,
        Category.id_comp]
      rw [← Category.assoc, hc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · simp

/-- Transport of the isomorphy of a normalization morphism along an equality of
generic-to-model morphisms. -/
theorem isIso_fromNormalization_congr {X Y : Scheme.{0}} {f f' : X ⟶ Y}
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
    (hf : f = f') (h : IsIso f'.fromNormalization) : IsIso f.fromNormalization := by
  subst hf
  exact h

/-! ## 2. The comparison isomorphism at the fixed boundary -/

variable (five_le_p : 5 ≤ p)

/-- **The arithmetic base map of the modular cover-to-adjoint finite map of
Shimura quadruples is the identity**: both quadruples carry the same reflex
prime. -/
theorem coverToAdjoint_genericBaseMap_eq :
    (coverToAdjointFiniteMap (p := p) (hp := hp) five_le_p).genericBaseMap
      = 𝟙 (ICMGeometry.genericBase (basePrime p hp).localRing) :=
  specMap_fractionRingHom_self _

instance coverToAdjoint_genericBaseMap_isIso :
    IsIso (coverToAdjointFiniteMap (p := p) (hp := hp) five_le_p).genericBaseMap := by
  rw [coverToAdjoint_genericBaseMap_eq]
  exact ⟨𝟙 _, Category.comp_id _, Category.id_comp _⟩

variable
  (baseModel_isICM : (modularModelGeometryBoundary p hp).IsIntegralCanonicalModel
    ModularCurveShimura.adjointGroup
    (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p))
    (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)
    (modularIntegralLevelThreeModel p hp))

/-- **The comparison morphism from the Hodge-cover generic object to the
generic level-three algebra.**

It is the composite of Deligne functoriality at the fixed boundary, the
projection of the functoriality pullback (taken along the identity base map),
the inverse of the generic-fibre identification of the base integral canonical
model, and the identification of the generic fibre with
`Spec (CoordinateRing ℚ)`.  Every factor is an isomorphism. -/
def coverComparisonHom :
    ((modularModelGeometryBoundary p hp).genericShimuraVariety
        ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier ⟶
      Spec (CommRingCat.of (CoordinateRing ℚ)) :=
  (coverGenericFunctoriality (modularModelGeometryBoundary p hp) five_le_p).hom ≫
    pullback.fst
      ((modularModelGeometryBoundary p hp).genericShimuraVariety
        ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)).structureMorphism
      (coverToAdjointFiniteMap five_le_p).genericBaseMap ≫
    (baseGenericIso (modularModelGeometryBoundary p hp) five_le_p
      (modularIntegralLevelThreeModel p hp) baseModel_isICM).inv ≫
    (genericFibreIsoOfFractionField ((basePrime p hp).localRing) ℚ).hom

instance coverComparisonHom_isIso :
    IsIso (coverComparisonHom five_le_p baseModel_isICM) := by
  haveI : IsIso (coverGenericFunctoriality (modularModelGeometryBoundary p hp) five_le_p).hom :=
    modularModelGeometryBoundary_functoriality_hom_isIso p hp
      (coverToAdjointFiniteMap (p := p) (hp := hp) five_le_p)
  haveI := isIso_pullback_fst
    ((modularModelGeometryBoundary p hp).genericShimuraVariety
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)).structureMorphism
    (coverToAdjointFiniteMap (p := p) (hp := hp) five_le_p).genericBaseMap
  unfold coverComparisonHom
  infer_instance

/-- **The generic-to-model morphism in which Va3 6.1.2 takes the normalization
factors through the comparison isomorphism.**

At the fixed modular boundary it is the composite of an isomorphism onto
`Spec (CoordinateRing ℚ)` with the structure map of the level-three coordinate
algebras — that is, with the generic-fibre projection of the base model. -/
theorem coverToBaseModelHom_eq :
    coverToBaseModelHom (modularModelGeometryBoundary p hp) five_le_p
        (modularIntegralLevelThreeModel p hp) baseModel_isICM
      = coverComparisonHom five_le_p baseModel_isICM ≫
          specGenericMorphism (CoordinateRing ((basePrime p hp).localRing))
            (CoordinateRing ℚ) := by
  have h := genericFibreProj_eq ((basePrime p hp).localRing) ℚ
  show (coverGenericFunctoriality (modularModelGeometryBoundary p hp) five_le_p).hom ≫
      pullback.fst _ _ ≫
      (baseGenericIso (modularModelGeometryBoundary p hp) five_le_p
        (modularIntegralLevelThreeModel p hp) baseModel_isICM).inv ≫
      ICMGeometry.genericFibreProj (structureMorphism ((basePrime p hp).localRing)) = _
  rw [h]
  unfold coverComparisonHom
  simp only [Category.assoc]

/-! ## 3. Va3 6.1.2's two cover clauses -/

/-- **Va3 6.1.2's normalization morphism is an isomorphism at the fixed modular
boundary**: the base model is already normal in the generic object. -/
theorem isIso_coverNormalizationMorphism :
    IsIso (coverNormalizationMorphism (modularModelGeometryBoundary p hp) five_le_p
      (modularIntegralLevelThreeModel p hp) baseModel_isICM) := by
  haveI := coverComparisonHom_isIso five_le_p baseModel_isICM
  have key := modular_isIso_fromNormalization p hp five_le_p
    (asIso (coverComparisonHom five_le_p baseModel_isICM))
  exact isIso_fromNormalization_congr
    (coverToBaseModelHom_eq five_le_p baseModel_isICM) key

/-- **[Va3, 6.1.2] clause (i) at the fixed modular boundary**: the constructed
normalization morphism is a Vasiu pro-étale cover.

It is an isomorphism, hence a one-stage finite étale surjective cover of the
base model itself (an open closed subscheme of it). -/
theorem coverNormalizationMorphism_isVasiuProEtaleCover :
    ProEtale.IsVasiuProEtaleCover
      (coverNormalizationMorphism (modularModelGeometryBoundary p hp) five_le_p
        (modularIntegralLevelThreeModel p hp) baseModel_isICM) := by
  haveI := isIso_coverNormalizationMorphism five_le_p baseModel_isICM
  exact ProEtale.isVasiuProEtaleCover_of_etale_surjective _ inferInstance inferInstance

/-- **[Va3, 6.1.2] clause (ii) at the fixed modular boundary**: the cover model
obtained by the normalization is an integral canonical model.

The normalization morphism is an isomorphism over `Spec O_(v)`, and the fixed
boundary attaches the same generic Shimura variety to every group, level and
datum index at the modular reflex prime, so the integral-canonical-model
property transports from the base model by
`ICMGeometry.IsIntegralCanonicalModel.of_iso`. -/
theorem coverNormalizationModel_isICM
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) (X : boundary.Datum) :
    (modularModelGeometryBoundary p hp).IsIntegralCanonicalModel G H X
      (boundary.reflexField (.adjoint)) (basePrime p hp)
      (coverNormalizationModel (modularModelGeometryBoundary p hp) five_le_p
        (modularIntegralLevelThreeModel p hp) baseModel_isICM) := by
  haveI := isIso_coverNormalizationMorphism five_le_p baseModel_isICM
  obtain ⟨e0, h0⟩ := id baseModel_isICM
  refine ⟨ICMGeometry.genericIsoOfModelIso e0
      (asIso (coverNormalizationMorphism (modularModelGeometryBoundary p hp) five_le_p
        (modularIntegralLevelThreeModel p hp) baseModel_isICM)).symm ?_, ?_⟩
  · show inv (coverNormalizationMorphism _ _ _ _) ≫
      (coverNormalizationMorphism _ _ _ _ ≫ _) = _
    rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  · exact ICMGeometry.IsIntegralCanonicalModel.of_iso h0 _ _

end StandardModularCoverNormalizationTrivial
end VasiuICM
