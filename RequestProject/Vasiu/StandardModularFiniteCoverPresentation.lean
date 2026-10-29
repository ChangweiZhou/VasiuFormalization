import RequestProject.Vasiu.StandardModularFiniteCoverNormalization

/-! The actual finite cover presentation and its normalization theorem.
Finite smoothness is retained; no full-object smoothness or finite EP is used. -/
noncomputable section
namespace VasiuICM.StandardModularFiniteCoverPresentation
open CategoryTheory AlgebraicGeometry Limits SchemeNormalization
open ModularCurveLiteralSemantics ModularFiniteModelGeometry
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
    (baseIso : ICMGeometry.genericFibre baseModel.structureMorphism ≅
      (B.genericShimuraVariety ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier)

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
    coverToBaseModelHom B five_le_p baseModel baseIso =
      genericIso.inv ≫ ICMGeometry.genericFibreProj model.structureMorphism ≫ toBase

namespace CoverModelPresentation

variable {B five_le_p baseModel baseIso}
variable (W : CoverModelPresentation B five_le_p baseModel baseIso)

/-- **The presented cover model is the relative normalization of Va3 6.1.2.**

`𝓜₁` is smooth over the integrally closed local ring `O_(v)`, hence is its own
relative normalization in its generic fibre; normalization is transitive across
the integral morphism `ν₁`; and the generic object in which the normalization is
taken is identified with that generic fibre.  No invertibility of the
cover-to-adjoint comparison is used. -/
theorem toBase_isNormalization :
    letI : QuasiCompact (coverToBaseModelHom B five_le_p baseModel baseIso) :=
      coverToBaseModelHom_quasiCompact B five_le_p baseModel baseIso
    letI : QuasiSeparated (coverToBaseModelHom B five_le_p baseModel baseIso) :=
      coverToBaseModelHom_quasiSeparated B five_le_p baseModel baseIso
    IsNormalizationOfIn
      (coverToBaseModelHom B five_le_p baseModel baseIso) W.toBase := by
  letI : QuasiCompact (coverToBaseModelHom B five_le_p baseModel baseIso) :=
    coverToBaseModelHom_quasiCompact B five_le_p baseModel baseIso
  letI : QuasiSeparated (coverToBaseModelHom B five_le_p baseModel baseIso) :=
    coverToBaseModelHom_quasiSeparated B five_le_p baseModel baseIso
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


#print axioms CoverModelPresentation.toBase_isNormalization
end CoverModelPresentation
end General
end VasiuICM.StandardModularFiniteCoverPresentation
