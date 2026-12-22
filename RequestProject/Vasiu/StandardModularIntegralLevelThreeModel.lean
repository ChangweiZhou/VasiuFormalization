import RequestProject.Vasiu.StandardModularIntegralLevelThreeAlgebra
import RequestProject.Vasiu.StandardModularIntegralLevelThreeSmooth
import RequestProject.Vasiu.StandardModularIntegralLevelThreeFibre
import RequestProject.Conditional.IntegralCanonicalModelGeometry

/-!
# The integral fine level-three modular model over an arithmetic base

`RequestProject/Vasiu/StandardModularIntegralLevelThreeAlgebra.lean` constructs
the explicit fine level-three coordinate algebra over an arbitrary commutative
base ring.  This module turns it into an **actual integral model** in the sense
of [Va3, 3.2.3 1)] over an actual arithmetic base `Spec O`, and identifies its
**actual generic fibre** (the scheme-theoretic base change to `Spec Frac(O)`)
with the level-three scheme over `Frac(O)`.

* `scheme O`, `structureMorphism O` — the affine `O`-scheme
  `Spec (CoordinateRing O)` and its structure morphism.
* `genericAlgEquiv O` — `CoordinateRing O ⊗_O Frac(O) ≃ CoordinateRing Frac(O)`,
  from the localization theorem of the algebra module.
* `genericFibreIso O` — hence an actual isomorphism of schemes
  `M_{Frac O} ≅ Spec (CoordinateRing (Frac O))`, and
  `genericFibreIso_over`, which says it is an isomorphism *of
  `Frac(O)`-schemes*, i.e. exactly the datum `e` required by
  `ICMGeometry.IsIntegralCanonicalModel`.

This is the geometric half of the statement "the generic fibre of the integral
level-three model is the fixed rational level-three modular scheme"; the
identification of `CoordinateRing ℚ` with the fixed rational coordinate ring is
definitional (`StandardModularIntegralLevelThree.coordinateRing_rat`).

Nothing about the extension property [Va3, 3.2.3 3)] is claimed here.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularIntegralLevelThreeModel

open CategoryTheory AlgebraicGeometry Limits
open StandardModularIntegralLevelThree
open scoped TensorProduct

/-- `Spec` of a ring isomorphism, as an isomorphism of affine schemes. -/
def specIsoOfRingEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of A) where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp]
    convert Spec.map_id (CommRingCat.of B) using 2
    ext x
    exact e.apply_symm_apply x
  inv_hom_id := by
    rw [← Spec.map_comp]
    convert Spec.map_id (CommRingCat.of A) using 2
    ext x
    exact e.symm_apply_apply x

section General

variable (O : Type) [CommRing O]

/-- **The integral fine level-three scheme over `Spec O`.** -/
def scheme : Scheme.{0} := Spec (CommRingCat.of (CoordinateRing O))

/-- Its structure morphism to `Spec O`. -/
def structureMorphism : scheme O ⟶ ICMGeometry.baseScheme O :=
  Spec.map (CommRingCat.ofHom (algebraMap O (CoordinateRing O)))

/-- The generic level-three scheme over `Spec Frac(O)`. -/
def genericScheme : Scheme.{0} := Spec (CommRingCat.of (CoordinateRing (FractionRing O)))

/-- Its structure morphism to `Spec Frac(O)`. -/
def genericStructureMorphism : genericScheme O ⟶ ICMGeometry.genericBase O :=
  Spec.map (CommRingCat.ofHom (algebraMap (FractionRing O) (CoordinateRing (FractionRing O))))

/-- **The generic fibre of the integral level-three algebra is the level-three
algebra of the fraction field.**  Both sides are the localization of
`CoordinateRing O` at the image of the nonzero divisors of `O`: the left by
Mathlib's base-change theorem for localizations, the right by
`StandardModularIntegralLevelThree.isLocalization_coordinateRing`. -/
def genericAlgEquiv :
    (CoordinateRing O ⊗[O] FractionRing O) ≃ₐ[CoordinateRing O]
      CoordinateRing (FractionRing O) := by
  haveI := isLocalization_coordinateRing O (nonZeroDivisors O) (FractionRing O)
  exact IsLocalization.algEquiv
    (Algebra.algebraMapSubmonoid (CoordinateRing O) (nonZeroDivisors O)) _ _

/-- **The actual generic fibre of the integral level-three model.** -/
def genericFibreIso :
    ICMGeometry.genericFibre (structureMorphism O) ≅ genericScheme O :=
  (pullbackSpecIso O (CoordinateRing O) (FractionRing O)) ≪≫
    specIsoOfRingEquiv (genericAlgEquiv O).symm.toRingEquiv

/-- The comparison isomorphism is a `Frac(O)`-algebra map: it carries the
right tensor factor to the structure map. -/
theorem genericAlgEquiv_includeRight :
    ((genericAlgEquiv O).toRingHom.comp
        (Algebra.TensorProduct.includeRight : FractionRing O →ₐ[O] _).toRingHom)
      = algebraMap (FractionRing O) (CoordinateRing (FractionRing O)) := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors O) ?_
  ext o
  show (genericAlgEquiv O) ((1 : CoordinateRing O) ⊗ₜ[O] (algebraMap O (FractionRing O) o))
      = algebraMap (FractionRing O) (CoordinateRing (FractionRing O))
        (algebraMap O (FractionRing O) o)
  have h1 : (1 : CoordinateRing O) ⊗ₜ[O] (algebraMap O (FractionRing O) o)
      = algebraMap (CoordinateRing O) (CoordinateRing O ⊗[O] FractionRing O)
          (algebraMap O (CoordinateRing O) o) := by
    rw [← IsScalarTower.algebraMap_apply O (CoordinateRing O)
      (CoordinateRing O ⊗[O] FractionRing O) o]
    rw [Algebra.TensorProduct.algebraMap_apply]
    rw [Algebra.algebraMap_eq_smul_one (R := O) (A := FractionRing O) o,
      Algebra.algebraMap_eq_smul_one (R := O) (A := CoordinateRing O) o]
    exact (TensorProduct.smul_tmul o (1 : CoordinateRing O) (1 : FractionRing O)).symm
  rw [h1, AlgEquiv.commutes]
  exact coordMap_algebraMap O (FractionRing O) o

/-- **The generic fibre isomorphism is an isomorphism of `Frac(O)`-schemes.**
This is exactly the clause `e.hom ≫ xK = genericFibreStruct f` demanded by
`ICMGeometry.IsIntegralCanonicalModel`. -/
theorem genericFibreIso_over :
    (genericFibreIso O).hom ≫ genericStructureMorphism O
      = ICMGeometry.genericFibreStruct (structureMorphism O) := by
  show ((pullbackSpecIso O (CoordinateRing O) (FractionRing O)).hom ≫
      Spec.map (CommRingCat.ofHom (genericAlgEquiv O).symm.toRingEquiv.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap (FractionRing O) (CoordinateRing (FractionRing O))))
    = pullback.snd _ _
  rw [Category.assoc, ← Spec.map_comp]
  have hcomp : (CommRingCat.ofHom
        (algebraMap (FractionRing O) (CoordinateRing (FractionRing O)))) ≫
      (CommRingCat.ofHom (genericAlgEquiv O).symm.toRingEquiv.toRingHom)
      = CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : FractionRing O →ₐ[O] _).toRingHom := by
    ext x
    have := congrArg (fun f => (genericAlgEquiv O).symm (f x)) (genericAlgEquiv_includeRight O)
    simpa using! this.symm
  rw [hcomp]
  exact pullbackSpecIso_hom_snd O (CoordinateRing O) (FractionRing O)

end General

/-! ## The generic fibre against a prescribed fraction field -/

section FractionField

variable (O : Type) [CommRing O] (Q : Type) [CommRing Q] [Algebra O Q]
  [IsFractionRing O Q]

/-- **The level-three algebra over a prescribed fraction field `Q` of `O`
agrees with the one over `Frac(O)`.**  Both are the localization of the
integral level-three algebra at the image of the nonzero divisors. -/
def fracCoordEquiv :
    CoordinateRing (FractionRing O) ≃ₐ[CoordinateRing O] CoordinateRing Q := by
  haveI := isLocalization_coordinateRing O (nonZeroDivisors O) (FractionRing O)
  haveI := isLocalization_coordinateRing O (nonZeroDivisors O) Q
  exact IsLocalization.algEquiv
    (Algebra.algebraMapSubmonoid (CoordinateRing O) (nonZeroDivisors O)) _ _

variable (b : FractionRing O →+* Q)
  (hb : ∀ o : O, b (algebraMap O (FractionRing O) o) = algebraMap O Q o)

include hb in
/-- The identification of the two generic level-three algebras is compatible
with the two structure maps out of the generic base. -/
theorem fracCoordEquiv_comp :
    (fracCoordEquiv O Q).toRingHom.comp
        (algebraMap (FractionRing O) (CoordinateRing (FractionRing O)))
      = (algebraMap Q (CoordinateRing Q)).comp b := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors O) ?_
  ext o
  show (fracCoordEquiv O Q) (algebraMap (FractionRing O) (CoordinateRing (FractionRing O))
      (algebraMap O (FractionRing O) o))
    = algebraMap Q (CoordinateRing Q) (b (algebraMap O (FractionRing O) o))
  rw [hb o, ← coordMap_algebraMap O (FractionRing O) o, ← coordMap_algebraMap O Q o]
  exact (fracCoordEquiv O Q).commutes _

/-- **The generic fibre of the integral level-three model, measured against a
prescribed fraction field `Q`.** -/
def genericFibreIsoOfFractionField :
    ICMGeometry.genericFibre (structureMorphism O) ≅ Spec (CommRingCat.of (CoordinateRing Q)) :=
  (genericFibreIso O) ≪≫ specIsoOfRingEquiv (fracCoordEquiv O Q).symm.toRingEquiv

include hb in
/-- The identification is one of `Frac(O)`-schemes, where the level-three
scheme over `Q` is viewed over the generic base along `b : Frac(O) → Q`. -/
theorem genericFibreIsoOfFractionField_over :
    (genericFibreIsoOfFractionField O Q).hom ≫
        Spec.map (CommRingCat.ofHom ((algebraMap Q (CoordinateRing Q)).comp b))
      = ICMGeometry.genericFibreStruct (structureMorphism O) := by
  show ((genericFibreIso O).hom ≫
      Spec.map (CommRingCat.ofHom (fracCoordEquiv O Q).symm.toRingEquiv.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom ((algebraMap Q (CoordinateRing Q)).comp b)) = _
  rw [Category.assoc, ← Spec.map_comp]
  have hcomp : (CommRingCat.ofHom ((algebraMap Q (CoordinateRing Q)).comp b)) ≫
      (CommRingCat.ofHom (fracCoordEquiv O Q).symm.toRingEquiv.toRingHom)
      = CommRingCat.ofHom (algebraMap (FractionRing O) (CoordinateRing (FractionRing O))) := by
    ext x
    have := congrArg (fun f => (fracCoordEquiv O Q).symm (f x)) (fracCoordEquiv_comp O Q b hb)
    simpa using! this.symm
  rw [hcomp]
  exact genericFibreIso_over O

end FractionField

/-! ## Smoothness of the integral model -/

/-- **The integral fine level-three model is smooth over its arithmetic base.**
This is the smoothness clause [Va3, 3.2.3 2)] of an integral canonical model,
proved for the actual integral level-three model over an arbitrary base ring
from the standard-smooth presentation of
`RequestProject/Vasiu/StandardModularIntegralLevelThreeSmooth.lean`. -/
theorem smooth_structureMorphism (O : Type) [CommRing O] : Smooth (structureMorphism O) := by
  show Smooth (Spec.map (CommRingCat.ofHom (algebraMap O (CoordinateRing O))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr
    (StandardModularIntegralLevelThreeSmooth.smooth_coordinateRing O)

/-- **The integral fine level-three model is surjective onto its arithmetic
base** whenever `3` is a unit of the base.  Together with flatness (which
follows from `smooth_structureMorphism`) this is the "faithfully flat" clause
[Va3, 3.2.3 1)] of an integral canonical model. -/
theorem surjective_structureMorphism (O : Type) [CommRing O] (h3 : IsUnit (3 : O)) :
    Surjective (structureMorphism O) := by
  refine ⟨?_⟩
  show Function.Surjective
    (Spec.map (CommRingCat.ofHom (algebraMap O (CoordinateRing O)))).base
  exact StandardModularIntegralLevelThreeFibre.surjective_comap_of_isUnit_three O h3

end StandardModularIntegralLevelThreeModel
end VasiuICM
