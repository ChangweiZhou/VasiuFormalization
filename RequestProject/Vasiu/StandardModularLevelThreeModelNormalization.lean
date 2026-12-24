import RequestProject.Vasiu.StandardModularLevelThreeIntegrallyClosed
import RequestProject.Conditional.NormalizationOfIntegrallyClosed

/-!
# The integral fine level-three model is its own normalization in its generic fibre

Informal source references.

* `Va3_src/Va3_2003.tex`, 6.1.2 and 3.2.15 (and `GST_src`, §8.2.3): the
  integral models of the source are obtained as **normalizations** of a given
  integral model in a generic object.
* `Vasiu_integral_models_streamlined.tex`, §8.1–§8.2: the same normalization
  step.

`RequestProject/Vasiu/StandardModularLevelThreeIntegrallyClosed.lean` proves the
ring-theoretic fact that the fixed integral fine level-three coordinate algebra
over `O_(v)` is integrally closed in the level-three coordinate algebra over
`ℚ`, i.e. in its own generic fibre.  This module turns that into the
scheme-theoretic statement used by the production:

* `genericFibreProj_eq` — the actual generic-fibre projection
  `𝓜_K ⟶ 𝓜` of the integral level-three model is, through the generic-fibre
  identification `genericFibreIsoOfFractionField`, the spectrum of the
  structure map `CoordinateRing O → CoordinateRing Q` of coordinate algebras;
* `modular_isNormalizationOfIn_genericFibreProj` — hence, at the fixed modular
  arithmetic base with `p ≥ 5`, **the identity of the integral fine level-three
  model is the normalization of that model in its own generic fibre**: the
  source's normalization operation is trivial there.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularLevelThreeModelNormalization

open CategoryTheory AlgebraicGeometry Limits
open StandardModularIntegralLevelThree StandardModularIntegralLevelThreeModel
open SchemeNormalization
open scoped TensorProduct

-- As in `StandardModularIntegralLevelThreeProduction`: de-prioritize the second,
-- Dedekind-theoretic `Algebra O (FractionRing O)` instance at a localization at a
-- prime, so that all fraction-field structure maps below are the standard ones.
attribute [local instance 0] instAlgebraAtPrimeFractionRing

/-! ## 1. The generic-fibre projection of the level-three model -/

section General

variable (O : Type) [CommRing O] (Q : Type) [CommRing Q] [Algebra O Q] [IsFractionRing O Q]

-- Dec 2 Mathlib: with all of Mathlib imported, `Module O (CoordinateRing O)` searched the self
-- action of `AffineRing O` through unrelated module instances until timeout; this is that
-- self action, given once (as `affineRing_distribMulActionSelf` does over `ℚ`).
local instance affineRing_distribMulActionSelf' (R : Type) [CommRing R] :
    DistribMulAction (AffineRing R) (AffineRing R) :=
  (Semiring.toModule : Module (AffineRing R) (AffineRing R)).toDistribMulAction
-- Dec 2 Mathlib: `≃ₐ` now takes its `SMul` on its own, and this search did not finish; these are
-- the actions of the coordinate-ring algebras (`Algebra.toSMul`), given once.
local instance (priority := high) coordinateRing_smulQ :
    SMul (CoordinateRing O) (CoordinateRing Q) := Algebra.toSMul
local instance (priority := high) coordinateRing_smulFrac :
    SMul (CoordinateRing O) (CoordinateRing (FractionRing O)) := Algebra.toSMul

/-- **The generic-fibre projection of the integral level-three model is the
spectrum of the structure map of coordinate algebras.**

Through the generic-fibre identification `genericFibreIsoOfFractionField`, the
actual projection `𝓜_K ⟶ 𝓜` of the actual scheme base change becomes
`Spec (CoordinateRing Q) ⟶ Spec (CoordinateRing O)`. -/
theorem genericFibreProj_eq :
    ICMGeometry.genericFibreProj (structureMorphism O)
      = (genericFibreIsoOfFractionField O Q).hom ≫
          specGenericMorphism (CoordinateRing O) (CoordinateRing Q) := by
  have hring : ∀ a : CoordinateRing O,
      (Algebra.TensorProduct.includeLeftRingHom :
          CoordinateRing O →+* (CoordinateRing O ⊗[O] FractionRing O)) a
        = (genericAlgEquiv O).symm ((fracCoordEquiv O Q).symm
            (algebraMap (CoordinateRing O) (CoordinateRing Q) a)) := by
    intro a
    rw [(fracCoordEquiv O Q).symm.commutes a, (genericAlgEquiv O).symm.commutes a]
    rfl
  have hmap : (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
          CoordinateRing O →+* (CoordinateRing O ⊗[O] FractionRing O)))
      = CommRingCat.ofHom (algebraMap (CoordinateRing O) (CoordinateRing Q)) ≫
          CommRingCat.ofHom (fracCoordEquiv O Q).symm.toRingEquiv.toRingHom ≫
          CommRingCat.ofHom (genericAlgEquiv O).symm.toRingEquiv.toRingHom := by
    ext a
    exact hring a
  have hfst : ICMGeometry.genericFibreProj (structureMorphism O)
      = pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap O (CoordinateRing O))))
          (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) := rfl
  rw [hfst, ← pullbackSpecIso_hom_fst O (CoordinateRing O) (FractionRing O), hmap]
  show _ ≫ Spec.map (_ ≫ _ ≫ _) = _
  rw [Spec.map_comp, Spec.map_comp]
  show (pullbackSpecIso O (CoordinateRing O) (FractionRing O)).hom ≫
      Spec.map (CommRingCat.ofHom (genericAlgEquiv O).symm.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (fracCoordEquiv O Q).symm.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing O) (CoordinateRing Q))) = _
  show _ = ((pullbackSpecIso O (CoordinateRing O) (FractionRing O)).hom ≫
      Spec.map (CommRingCat.ofHom (genericAlgEquiv O).symm.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (fracCoordEquiv O Q).symm.toRingEquiv.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing O) (CoordinateRing Q)))
  simp only [Category.assoc]

end General

/-! ## 2. Normalization against an isomorphic generic object -/

/-- **If a model is its own normalization in a generic object, then it is its
own normalization in every isomorphic generic object**, i.e. the constructed
normalization morphism of [Va3, 6.1.2] is then an isomorphism. -/
theorem isIso_fromNormalization_precompose
    {X Y X' : Scheme.{0}} (g : X ⟶ Y) [QuasiCompact g] [QuasiSeparated g]
    (h : IsNormalizationOfIn g (𝟙 Y)) (e : X' ≅ X) :
    IsIso (e.hom ≫ g).fromNormalization := by
  have h1 := IsNormalizationOfIn.generic_precompose_iso (g := g) (nu := 𝟙 Y) h e
  obtain ⟨a, ha⟩ := IsNormalizationOfIn.unique (g := e.hom ≫ g)
    (nu₁ := (e.hom ≫ g).fromNormalization) (nu₂ := 𝟙 Y) (isNormalizationOfIn_self _) h1
  rw [← ha, Category.comp_id]
  infer_instance

/-! ## 3. The normalization is trivial at the fixed modular base -/

section Modular

open ModularCurveLiteralSemantics StandardModularIntegralLevelThreeProduction
open StandardModularLevelThreeIntegrallyClosed

variable (p : ℕ) (hp : p.Prime)

/-- **[Va3, 6.1.2]'s normalization is trivial at the fixed integral fine
level-three model.**

The identity morphism of the model *is* the normalization of the model in its
own generic fibre, because the level-three coordinate algebra over `O_(v)` is
integrally closed in the level-three coordinate algebra over `ℚ`. -/
instance genericFibreProj_quasiCompact (O : Type) [CommRing O] :
    QuasiCompact (ICMGeometry.genericFibreProj (structureMorphism O)) := by
  letI : QuasiCompact (ICMGeometry.genericInclusion O) :=
    VasiuICM.genericInclusion_quasiCompact _
  change QuasiCompact (pullback.fst (structureMorphism O) (ICMGeometry.genericInclusion O))
  infer_instance

instance genericFibreProj_quasiSeparated (O : Type) [CommRing O] :
    QuasiSeparated (ICMGeometry.genericFibreProj (structureMorphism O)) := by
  letI : QuasiSeparated (ICMGeometry.genericInclusion O) :=
    VasiuICM.genericInclusion_quasiSeparated _
  change QuasiSeparated (pullback.fst (structureMorphism O) (ICMGeometry.genericInclusion O))
  infer_instance

/-- **[Va3, 6.1.2]'s normalization is trivial at the fixed integral fine
level-three model.**

The identity morphism of the model *is* the normalization of the model in its
own generic fibre, because the level-three coordinate algebra over `O_(v)` is
integrally closed in the level-three coordinate algebra over `ℚ`
(`StandardModularLevelThreeIntegrallyClosed.modular_ringNormalizationIn_eq_bot`). -/
theorem modular_isNormalizationOfIn_specGeneric (five_le_p : 5 ≤ p) :
    IsNormalizationOfIn
      (specGenericMorphism (CoordinateRing ((basePrime p hp).localRing)) (CoordinateRing ℚ))
      (𝟙 (Spec (CommRingCat.of (CoordinateRing ((basePrime p hp).localRing))))) :=
  NormalizationOfIntegrallyClosed.isNormalizationOfIn_id _ _
    (modular_algebraMap_coordinateRing_injective p hp five_le_p)
    (modular_ringNormalizationIn_eq_bot p hp five_le_p)

/-- **Any generic object isomorphic to the generic fibre of the fixed integral
fine level-three model has the model itself as its normalization**: the
normalization morphism is an isomorphism.

This is the form in which [Va3, 6.1.2]'s normalization step is evaluated at the
fixed modular boundary, where the Hodge-cover generic object is identified with
the generic fibre of the base model by Deligne functoriality. -/
theorem modular_isIso_fromNormalization (five_le_p : 5 ≤ p) {W : Scheme.{0}}
    (e : W ≅ Spec (CommRingCat.of (CoordinateRing ℚ))) :
    IsIso (e.hom ≫
      specGenericMorphism (CoordinateRing ((basePrime p hp).localRing))
        (CoordinateRing ℚ)).fromNormalization :=
  isIso_fromNormalization_precompose _
    (modular_isNormalizationOfIn_specGeneric p hp five_le_p) e

end Modular

end StandardModularLevelThreeModelNormalization
end VasiuICM
