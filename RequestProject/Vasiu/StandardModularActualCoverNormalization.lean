import RequestProject.Vasiu.StandardModularActualGenericBoundary
import RequestProject.Vasiu.StandardModularGenericBoundary

/-!
# Va3 6.1.2's cover normalization without invertibility of the adjoint comparison

Informal source references.

* `Va3_src/Va3_2003.tex`, 6.1.2 and `GST_src/ST.tex`, §8.2.3: the Hodge-cover
  integral model `𝓜₁` is the **normalization** of `𝓜_{O_(v₁)}` in the ring of
  fractions of `Sh_{H₁}(G₁,X₁)`, and that normalization is (i) a pro-étale cover
  of `𝓜` and (ii) an integral canonical model.
* `Va3_src/Va3_2003.tex`, 3.2.3 2): an integral canonical model is smooth over
  `Spec O_(v)`; in particular it is normal, which is what the argument below
  uses.
* `Va3_src/Va3_2003.tex`, §2.4: the morphism of generic Shimura varieties
  induced by a finite map of Shimura quadruples is pro-finite (here: integral).

`StandardModularGenericBoundary` proves the two clauses of Va3 6.1.2 at every
boundary of the shape `boundaryOfGeneric`, but its argument runs through
`coverGenericComparison_isIso`, i.e. through invertibility of Deligne
functoriality from the Hodge-cover index to the adjoint index.  At the actual
generic objects that invertibility is **false**:
`StandardModularActualGenericBoundary.actualModularBoundary_coverToAdjoint_not_isIso`
refutes it, because the actual adjoint object `Spec R^σ` is a proper quotient of
the Hodge cover.  So that route is unavailable at
`actualModularBoundary`, and the normalization morphism `ν` there is genuinely a
finite cover rather than an isomorphism.

This module replaces the invertibility input by the source's own hypotheses.
A `CoverModelPresentation` is an actual cover integral model `𝓜₁` which is

* smooth over `Spec O_(v)` (hence normal), as [Va3, 3.2.3 2)] requires;
* equipped with an actual **integral** morphism `ν₁ : 𝓜₁ ⟶ 𝓜` over
  `Spec O_(v)` — Va3's finite morphism of models, not an isomorphism;
* equipped with an identification of its generic fibre with the Hodge-cover
  generic object through which Va3's generic-to-model morphism factors.

For such a presentation the module proves, at an arbitrary boundary:

* `toBase_isNormalization` — **`ν₁` *is* the relative normalization of `𝓜` in
  `Sh_{H₁}(G₁,X₁)`**.  A smooth model over the integrally closed base is its own
  normalization in its generic fibre, and normalization is transitive across the
  integral morphism `ν₁`.  This is the content of Va3 6.1.2's construction step,
  now obtained from smoothness and finiteness alone.
* `exists_iso_coverNormalizationModel` — consequently the constructed relative
  normalization of `StandardModularCoverNormalization` is canonically isomorphic
  over `𝓜` to the presented cover model.
* `coverNormalizationMorphism_isVasiuProEtaleCover` — **[Va3, 6.1.2] clause
  (i)** for the constructed normalization, from pro-étaleness of `ν₁`.
* `coverNormalizationModel_isICM` — **[Va3, 6.1.2] clause (ii)** for the
  constructed normalization, from the integral-canonical-model property of the
  presented cover model.

Both clauses are then restated at `actualModularBoundary`
(`actual_coverNormalizationMorphism_isVasiuProEtaleCover`,
`actual_coverNormalizationModel_isICM`), where the earlier argument is
unavailable.

Finally `identityPresentation` shows the notion is not vacuous and strictly
generalizes the earlier situation: at a boundary of the shape `boundaryOfGeneric`
the base model itself, with `ν₁ = 𝟙`, is a cover-model presentation, and the
theorems above then reproduce
`StandardModularGenericBoundary.isIso_coverNormalizationMorphism`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularActualCoverNormalization

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open SchemeNormalization

variable {p : ℕ} {hp : p.Prime}

/-- Transport of the relative-normalization predicate along an equality of the
generic-to-model morphisms.  The quasi-compactness and quasi-separatedness
instances are propositions, so they transport with the morphism. -/
theorem isNormalizationOfIn_congr_hom {X Y N : Scheme.{0}} (g g' : X ⟶ Y)
    [QuasiCompact g] [QuasiSeparated g] [QuasiCompact g'] [QuasiSeparated g']
    (nu : N ⟶ Y) (h : IsNormalizationOfIn g nu) (hgg : g = g') :
    IsNormalizationOfIn g' nu := by
  subst hgg
  exact h

section General

variable (B : ModelGeometryBoundary.{0} boundary) (five_le_p : 5 ≤ p)
    (baseModel : IntegralModelScheme (basePrime p hp).localRing)
    (baseModel_isICM : B.IsIntegralCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) baseModel)

/-- **The Hodge-cover integral model of [Va3, 6.1.2] as an actual finite cover of
the base model.**

This is the data Va3 6.1.2 really has at the Hodge-cover index: a smooth
`O_(v)`-model `𝓜₁` of the Hodge-cover generic Shimura variety together with an
actual integral (pro-finite, [Va3, §2.4]) morphism `ν₁ : 𝓜₁ ⟶ 𝓜` over
`Spec O_(v)`, through whose generic fibre the generic-to-model morphism of the
normalization factors.  Nothing here asks `ν₁` to be an isomorphism, so the
actual adjoint quotient of `StandardModularAdjointGenericObject` is allowed. -/
structure CoverModelPresentation where
  /-- The actual cover model `𝓜₁`. -/
  model : IntegralModelScheme (basePrime p hp).localRing
  /-- The actual morphism `ν₁ : 𝓜₁ ⟶ 𝓜` of [Va3, 6.1.2]. -/
  toBase : model.carrier ⟶ baseModel.carrier
  /-- `ν₁` is a morphism over `Spec O_(v)`. -/
  structureMorphism_eq :
    model.structureMorphism = toBase ≫ baseModel.structureMorphism
  /-- `ν₁` is integral, i.e. pro-finite in the sense of [Va3, §2.4]. -/
  toBase_integral : IsIntegralHom toBase
  /-- The cover model is smooth over `Spec O_(v)` ([Va3, 3.2.3 2)]); this is
  what makes it normal, and hence its own normalization in its generic fibre. -/
  model_smooth : Smooth model.structureMorphism
  /-- Its generic fibre is the Hodge-cover generic Shimura variety. -/
  genericIso : ICMGeometry.genericFibre model.structureMorphism ≅
    (B.genericShimuraVariety ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier
  /-- The generic identification is an identification of `K`-schemes: it is
  compatible with the structure morphism of the Hodge-cover generic Shimura
  variety and the structure morphism of the generic fibre of `𝓜₁`.  This is the
  clause that makes the presentation's own generic identification usable as the
  generic-fibre datum of an integral canonical model, so that no independently
  chosen witness is needed anywhere downstream. -/
  genericIso_over :
    genericIso.hom ≫
        (B.genericShimuraVariety ModularCurveShimura.rationalGroup
          (standardModularCoverPrimeToPFiniteAdelicLevel p hp
            (ModularPrincipalLevelIndex.three p hp five_le_p))
          (.cover) (boundary.reflexField (.adjoint))
          (basePrime p hp)).structureMorphism =
      ICMGeometry.genericFibreStruct model.structureMorphism
  /-- Va3's generic-to-model morphism factors through the cover model: it is
  the generic identification, the generic-fibre projection of `𝓜₁` and `ν₁`. -/
  factorization :
    coverToBaseModelHom B five_le_p baseModel baseModel_isICM =
      genericIso.inv ≫ ICMGeometry.genericFibreProj model.structureMorphism ≫ toBase

namespace CoverModelPresentation

variable {B five_le_p baseModel baseModel_isICM}
variable (W : CoverModelPresentation B five_le_p baseModel baseModel_isICM)

/-- **The presented cover model is the relative normalization of Va3 6.1.2.**

`𝓜₁` is smooth over the integrally closed local ring `O_(v)`, hence is its own
relative normalization in its generic fibre; normalization is transitive across
the integral morphism `ν₁`; and the generic object in which the normalization is
taken is identified with that generic fibre.  No invertibility of the
cover-to-adjoint comparison is used. -/
theorem toBase_isNormalization :
    letI : QuasiCompact (coverToBaseModelHom B five_le_p baseModel baseModel_isICM) :=
      coverToBaseModelHom_quasiCompact B five_le_p baseModel baseModel_isICM
    letI : QuasiSeparated (coverToBaseModelHom B five_le_p baseModel baseModel_isICM) :=
      coverToBaseModelHom_quasiSeparated B five_le_p baseModel baseModel_isICM
    IsNormalizationOfIn
      (coverToBaseModelHom B five_le_p baseModel baseModel_isICM) W.toBase := by
  letI : QuasiCompact (coverToBaseModelHom B five_le_p baseModel baseModel_isICM) :=
    coverToBaseModelHom_quasiCompact B five_le_p baseModel baseModel_isICM
  letI : QuasiSeparated (coverToBaseModelHom B five_le_p baseModel baseModel_isICM) :=
    coverToBaseModelHom_quasiSeparated B five_le_p baseModel baseModel_isICM
  letI : QuasiCompact (ICMGeometry.genericInclusion (basePrime p hp).localRing) :=
    genericInclusion_quasiCompact _
  letI : QuasiSeparated (ICMGeometry.genericInclusion (basePrime p hp).localRing) :=
    genericInclusion_quasiSeparated _
  letI : QuasiCompact (ICMGeometry.genericFibreProj W.model.structureMorphism) := by
    change QuasiCompact (pullback.fst W.model.structureMorphism
      (ICMGeometry.genericInclusion _))
    infer_instance
  letI : QuasiSeparated (ICMGeometry.genericFibreProj W.model.structureMorphism) := by
    change QuasiSeparated (pullback.fst W.model.structureMorphism
      (ICMGeometry.genericInclusion _))
    infer_instance
  letI : IsIntegralHom W.toBase := W.toBase_integral
  have hj : IsNormalizationOfIn
      (ICMGeometry.genericFibreProj W.model.structureMorphism) (𝟙 W.model.carrier) :=
    smooth_genericFibreProj_isNormalization_id W.model.structureMorphism W.model_smooth
  have h1 : IsNormalizationOfIn
      (ICMGeometry.genericFibreProj W.model.structureMorphism ≫ W.toBase) W.toBase :=
    IsNormalizationOfIn.comp_integral_id
      (ICMGeometry.genericFibreProj W.model.structureMorphism) W.toBase hj
  have h2 : IsNormalizationOfIn
      (W.genericIso.symm.hom ≫ ICMGeometry.genericFibreProj W.model.structureMorphism ≫
        W.toBase) W.toBase :=
    IsNormalizationOfIn.generic_precompose_iso
      (ICMGeometry.genericFibreProj W.model.structureMorphism ≫ W.toBase) h1
      W.genericIso.symm
  exact isNormalizationOfIn_congr_hom _ _ _ h2 W.factorization.symm

/-- **The constructed relative normalization of Va3 6.1.2 is the presented cover
model.**  Relative normalizations are unique up to a unique isomorphism over the
ambient model, and both `ν₁` and the constructed `ν` are normalizations of `𝓜`
in the Hodge-cover generic object. -/
theorem exists_iso_coverNormalizationModel :
    ∃ e : (coverNormalizationModel B five_le_p baseModel baseModel_isICM).carrier ≅
        W.model.carrier,
      e.hom ≫ W.toBase =
        coverNormalizationMorphism B five_le_p baseModel baseModel_isICM := by
  letI : QuasiCompact (coverToBaseModelHom B five_le_p baseModel baseModel_isICM) :=
    coverToBaseModelHom_quasiCompact B five_le_p baseModel baseModel_isICM
  letI : QuasiSeparated (coverToBaseModelHom B five_le_p baseModel baseModel_isICM) :=
    coverToBaseModelHom_quasiSeparated B five_le_p baseModel baseModel_isICM
  exact IsNormalizationOfIn.unique _
    (coverNormalizationMorphism_isNormalization B five_le_p baseModel baseModel_isICM)
    W.toBase_isNormalization

/-! ### The presentation's own generic identification, transported to the
constructed normalization -/

/-- **The canonical isomorphism of the constructed relative normalization with
the presented cover model.**  It is the unique isomorphism over `𝓜` supplied by
uniqueness of relative normalizations, named once and for all so that every
consequence below is stated for one and the same identification. -/
def normalizationIso :
    (coverNormalizationModel B five_le_p baseModel baseModel_isICM).carrier ≅
      W.model.carrier :=
  Classical.choose W.exists_iso_coverNormalizationModel

/-- The canonical normalization isomorphism is an isomorphism over `𝓜`. -/
theorem normalizationIso_toBase :
    W.normalizationIso.hom ≫ W.toBase =
      coverNormalizationMorphism B five_le_p baseModel baseModel_isICM :=
  Classical.choose_spec W.exists_iso_coverNormalizationModel

/-- The canonical normalization isomorphism is an isomorphism over
`Spec O_(v)`. -/
theorem normalizationIso_inv_structureMorphism :
    W.normalizationIso.inv ≫
        (coverNormalizationModel B five_le_p baseModel baseModel_isICM).structureMorphism =
      W.model.structureMorphism := by
  show W.normalizationIso.inv ≫
    (coverNormalizationMorphism B five_le_p baseModel baseModel_isICM ≫
      baseModel.structureMorphism) = _
  rw [← W.normalizationIso_toBase, W.structureMorphism_eq, ← Category.assoc,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **The presentation's generic identification, carried over to the constructed
normalization.**

This is the generic identification that `CoverModelPresentation` owns, transported
across the canonical normalization isomorphism.  Nothing about it is chosen: it
is determined by the presentation's own `genericIso`. -/
def coverGenericIso :
    ICMGeometry.genericFibre
        (coverNormalizationModel B five_le_p baseModel baseModel_isICM).structureMorphism ≅
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier :=
  ICMGeometry.genericIsoOfModelIso W.genericIso W.normalizationIso.symm
    W.normalizationIso_inv_structureMorphism

/-- The transported generic identification is again an identification of
`K`-schemes. -/
theorem coverGenericIso_over :
    W.coverGenericIso.hom ≫
        (B.genericShimuraVariety ModularCurveShimura.rationalGroup
          (standardModularCoverPrimeToPFiniteAdelicLevel p hp
            (ModularPrincipalLevelIndex.three p hp five_le_p))
          (.cover) (boundary.reflexField (.adjoint))
          (basePrime p hp)).structureMorphism =
      ICMGeometry.genericFibreStruct
        (coverNormalizationModel B five_le_p baseModel baseModel_isICM).structureMorphism := by
  simp only [coverGenericIso, ICMGeometry.genericIsoOfModelIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, ICMGeometry.genericFibreMapIso_inv, W.genericIso_over]
  exact ICMGeometry.genericFibreMap_struct _ _

/-- **The presentation-compatible factorization of Va3's generic-to-model
morphism through the constructed normalization.**

This is `CoverModelPresentation.factorization` restated for the model that the
production actually uses, with the generic identification that the presentation
owns.  It is the compatibility theorem which makes the constructed
normalization's generic identification agree with the presentation's. -/
theorem coverGenericIso_factorization :
    coverToBaseModelHom B five_le_p baseModel baseModel_isICM =
      W.coverGenericIso.inv ≫
        ICMGeometry.genericFibreProj
            (coverNormalizationModel B five_le_p baseModel baseModel_isICM).structureMorphism ≫
          coverNormalizationMorphism B five_le_p baseModel baseModel_isICM := by
  have hinv : W.coverGenericIso.inv =
      W.genericIso.inv ≫ ICMGeometry.genericFibreMap W.normalizationIso.inv
        W.normalizationIso_inv_structureMorphism := rfl
  rw [hinv, W.factorization, Category.assoc, ICMGeometry.genericFibreMap_proj_assoc,
    ← W.normalizationIso_toBase, Iso.inv_hom_id_assoc]

/-- **The integral-canonical-model property of `𝓜₁` holds at the presentation's
own generic identification.**

The source-facing predicate `ModelGeometryBoundary.IsIntegralCanonicalModel`
only asserts the *existence* of a generic-fibre identification, so its witness is
unpinned.  Its three remaining clauses — smoothness, surjectivity and the
extension property — do not mention that identification at all, and the one
clause that does is exactly the presentation's `genericIso_over`.  So the
existential form and the presentation's `genericIso` already determine the
pinned form: no extra input, and no choice, is needed. -/
theorem model_isICM_of_exists
    (hICM : B.IsIntegralCanonicalModel
      ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) W.model) :
    ICMGeometry.IsIntegralCanonicalModel
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).testClass
      W.model.structureMorphism
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).structureMorphism
      W.genericIso where
  smooth := ModelGeometryBoundary.icm_smooth _ hICM
  surjective := ModelGeometryBoundary.icm_surjective _ hICM
  genericIso_over := W.genericIso_over
  extensionProperty := ModelGeometryBoundary.icm_extensionProperty _ hICM

/-- **[Va3, 6.1.2] clause (ii) with the presentation's own generic
identification.**

The source-facing predicate `coverNormalizationModel_isICM` below is existential,
so a `Classical.choose` applied to it returns an identification determined only
up to an automorphism of the generic Shimura variety.  This version instead takes
the integral-canonical-model property of `𝓜₁` *at the presentation's
`genericIso`* and returns it for the constructed normalization *at
`coverGenericIso`*.  The generic identification is data, and this statement
tracks exactly which datum is meant on each side. -/
theorem coverNormalizationModel_isICM_of_presentation
    (hICM : ICMGeometry.IsIntegralCanonicalModel
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).testClass
      W.model.structureMorphism
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).structureMorphism
      W.genericIso) :
    ICMGeometry.IsIntegralCanonicalModel
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).testClass
      (coverNormalizationModel B five_le_p baseModel baseModel_isICM).structureMorphism
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).structureMorphism
      W.coverGenericIso :=
  hICM.of_iso W.normalizationIso.symm W.normalizationIso_inv_structureMorphism

/-- **[Va3, 6.1.2] clause (i) at an arbitrary boundary**: if the presented finite
morphism `ν₁ : 𝓜₁ ⟶ 𝓜` is a Vasiu pro-étale cover, so is the normalization
morphism `ν` that Va3's construction produces — the two differ by an isomorphism
over `𝓜`. -/
theorem coverNormalizationMorphism_isVasiuProEtaleCover
    (hcov : ProEtale.IsVasiuProEtaleCover W.toBase) :
    ProEtale.IsVasiuProEtaleCover
      (coverNormalizationMorphism B five_le_p baseModel baseModel_isICM) := by
  obtain ⟨e, he⟩ := W.exists_iso_coverNormalizationModel
  rw [← he]
  exact ProEtale.isVasiuProEtaleCover_of_iso e hcov

/-- **[Va3, 6.1.2] clause (ii) at an arbitrary boundary**: if the presented cover
model `𝓜₁` is an integral canonical model at the Hodge-cover index, then so is
the model produced by Va3's normalization construction. -/
theorem coverNormalizationModel_isICM
    (hICM : B.IsIntegralCanonicalModel
      ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) W.model) :
    B.IsIntegralCanonicalModel
      ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)
      (coverNormalizationModel B five_le_p baseModel baseModel_isICM) :=
  ⟨W.coverGenericIso,
    W.coverNormalizationModel_isICM_of_presentation (W.model_isICM_of_exists hICM)⟩

end CoverModelPresentation

end General

/-! ## The two clauses at the boundary carrying the actual generic objects -/

section Actual

open StandardModularExactGenericPackage StandardModularActualGenericBoundary

variable {P : ModularGenericPackage p hp} {five_le_p : 5 ≤ p}
    {baseModel : IntegralModelScheme (basePrime p hp).localRing}
    {baseModel_isICM : (actualModularBoundary P).IsIntegralCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) baseModel}

/-- **[Va3, 6.1.2] clause (i) at the boundary carrying the actual generic
objects.**

At `actualModularBoundary` the cover-to-adjoint comparison is not invertible
(`actualModularBoundary_coverToAdjoint_not_isIso`), so the argument of
`StandardModularGenericBoundary.coverNormalizationMorphism_isVasiuProEtaleCover`
does not apply; the clause holds nevertheless for every presented finite cover
model whose morphism to the base model is a pro-étale cover. -/
theorem actual_coverNormalizationMorphism_isVasiuProEtaleCover
    (W : CoverModelPresentation (actualModularBoundary P) five_le_p baseModel
      baseModel_isICM)
    (hcov : ProEtale.IsVasiuProEtaleCover W.toBase) :
    ProEtale.IsVasiuProEtaleCover
      (coverNormalizationMorphism (actualModularBoundary P) five_le_p baseModel
        baseModel_isICM) :=
  W.coverNormalizationMorphism_isVasiuProEtaleCover hcov

/-- **[Va3, 6.1.2] clause (ii) at the boundary carrying the actual generic
objects**, again without any invertibility of the adjoint comparison. -/
theorem actual_coverNormalizationModel_isICM
    (W : CoverModelPresentation (actualModularBoundary P) five_le_p baseModel
      baseModel_isICM)
    (hICM : (actualModularBoundary P).IsIntegralCanonicalModel
      ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) W.model) :
    (actualModularBoundary P).IsIntegralCanonicalModel
      ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)
      (coverNormalizationModel (actualModularBoundary P) five_le_p baseModel
        baseModel_isICM) :=
  W.coverNormalizationModel_isICM hICM

end Actual

/-! ## Anti-vacuity: the index-blind boundary is the case `ν₁ = 𝟙` -/

section Identity

open StandardModularGenericBoundary

variable (p hp)

/-- **The earlier index-blind situation is the special case `ν₁ = 𝟙`.**

At a boundary of the shape `boundaryOfGeneric` the Hodge-cover generic object is
the generic fibre of the base model itself, so the base model, with the identity
morphism to itself, is a cover-model presentation.  In particular the notion is
inhabited, and the general theorems above specialize to
`StandardModularGenericBoundary.isIso_coverNormalizationMorphism`. -/
def identityPresentation
    (V : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp))
    (hV : V.testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass (basePrime p hp).localRing)
    (five_le_p : 5 ≤ p)
    (baseModel : IntegralModelScheme (basePrime p hp).localRing)
    (baseModel_isICM : (boundaryOfGeneric p hp V hV).IsIntegralCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) baseModel) :
    CoverModelPresentation (boundaryOfGeneric p hp V hV) five_le_p baseModel
      baseModel_isICM where
  model := baseModel
  toBase := 𝟙 _
  structureMorphism_eq := (Category.id_comp _).symm
  toBase_integral := inferInstance
  model_smooth := ModelGeometryBoundary.icm_smooth _ baseModel_isICM
  genericIso :=
    haveI := coverGenericComparison_isIso p hp V hV five_le_p baseModel baseModel_isICM
    (asIso (coverGenericComparison p hp V hV five_le_p baseModel baseModel_isICM)).symm
  genericIso_over := by
    haveI := coverGenericComparison_isIso p hp V hV five_le_p baseModel baseModel_isICM
    have hw : (coverToAdjointFiniteMap (p := p) (hp := hp) five_le_p).genericBaseMap =
        𝟙 (ICMGeometry.genericBase (basePrime p hp).localRing) :=
      specMap_fractionRingHom_self _
    have hbg : (baseGenericIso (boundaryOfGeneric p hp V hV) five_le_p baseModel
          baseModel_isICM).inv ≫
          ICMGeometry.genericFibreStruct baseModel.structureMorphism =
        ((boundaryOfGeneric p hp V hV).genericShimuraVariety
          ModularCurveShimura.adjointGroup
          (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
            (ModularPrincipalLevelIndex.three p hp five_le_p))
          (.adjoint) (boundary.reflexField (.adjoint))
          (basePrime p hp)).structureMorphism := by
      rw [Iso.inv_comp_eq]
      exact baseModel_isICM.choose_spec.genericIso_over.symm
    have hcom := (coverGenericFunctoriality (p := p) (hp := hp)
      (boundaryOfGeneric p hp V hV) five_le_p).commutes
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq]
    unfold coverGenericComparison
    simp only [Category.assoc]
    rw [hbg, pullback.condition, ← Category.assoc, hcom, hw]
    exact (Category.comp_id _).symm
  factorization := by
    haveI := coverGenericComparison_isIso p hp V hV five_le_p baseModel baseModel_isICM
    rw [coverToBaseModelHom_eq p hp V hV five_le_p baseModel baseModel_isICM]
    simp

end Identity

end StandardModularActualCoverNormalization
end VasiuICM
