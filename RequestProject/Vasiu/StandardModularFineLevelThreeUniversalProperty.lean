import Mathlib.AlgebraicGeometry.AffineScheme
import RequestProject.Vasiu.CanonicalShimuraModelComplexPoints
import RequestProject.Vasiu.StandardModularFieldClassifierUniqueness
import RequestProject.Vasiu.StandardModularFineLevelThreeExactOrder

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

open CategoryTheory
open AlgebraicGeometry

/-!
# The affine universal property of the fixed fine-level-three scheme

The full modular interpretation of
`StandardModularFineLevelThreeScheme.scheme` needs an actual classifying
morphism into the fixed affine scheme and a proof that this morphism is
unique.  This file starts that characterization at the coordinate-ring level:
a map out of the localized level-three coordinate ring is determined by the
images of the two universal level parameters.

This is the uniqueness half of the concrete affine presentation, rather than
a caller-supplied moduli predicate.  The existence half will construct the map
from normalized full-level-three Weierstrass data.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

noncomputable section

/-- Evaluation of the two universal level parameters in a target ring. -/
def parameterEval
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (b₀ c₀ : R) : PolynomialRing →+* R :=
  MvPolynomial.eval₂Hom (algebraMap ℚ R) ![b₀, c₀]

/-- The parameter evaluation descends through the level-three relation. -/
def affineParameterEval
    {R : Type*} [CommRing R] [Algebra ℚ R] (b₀ c₀ : R)
    (hrel : b₀ ^ 3 = (b₀ + c₀) ^ 3) : AffineRing →+* R :=
  Ideal.Quotient.lift levelIdeal (parameterEval b₀ c₀) (by
    intro f hf
    rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
    simp [levelRelation, parameterEval, bPolynomial, cPolynomial, hrel])

/-- Normalized parameters satisfying the level relation and the open-condition
unit constraint determine a morphism out of the fixed affine coordinate ring. -/
noncomputable def coordinateRingMap
    {R : Type*} [CommRing R] [Algebra ℚ R] (b₀ c₀ : R)
    (hrel : b₀ ^ 3 = (b₀ + c₀) ^ 3)
    (hden : IsUnit (affineParameterEval b₀ c₀ hrel denominatorBase)) :
    CoordinateRing →+* R :=
  IsLocalization.Away.lift denominatorBase hden

/-- The classifying morphism sends the first universal parameter to the
specified first normalized parameter. -/
theorem coordinateRingMap_b
    {R : Type*} [CommRing R] [Algebra ℚ R] (b₀ c₀ : R)
    (hrel : b₀ ^ 3 = (b₀ + c₀) ^ 3)
    (hden : IsUnit (affineParameterEval b₀ c₀ hrel denominatorBase)) :
    coordinateRingMap b₀ c₀ hrel hden b = b₀ := by
  rw [coordinateRingMap, b, IsLocalization.Away.lift_eq]
  simp [affineParameterEval, parameterEval, bBase, bPolynomial]

/-- The classifying morphism sends the second universal parameter to the
specified second normalized parameter. -/
theorem coordinateRingMap_c
    {R : Type*} [CommRing R] [Algebra ℚ R] (b₀ c₀ : R)
    (hrel : b₀ ^ 3 = (b₀ + c₀) ^ 3)
    (hden : IsUnit (affineParameterEval b₀ c₀ hrel denominatorBase)) :
    coordinateRingMap b₀ c₀ hrel hden c = c₀ := by
  rw [coordinateRingMap, c, IsLocalization.Away.lift_eq]
  simp [affineParameterEval, parameterEval, cBase, cPolynomial]

/-- Existence and uniqueness of the coordinate-ring map associated to an
admissible normalized parameter pair on the fixed full-level-three chart. -/
theorem existsUnique_coordinateRingMap
    {R : Type*} [CommRing R] [Algebra ℚ R] (b₀ c₀ : R)
    (hrel : b₀ ^ 3 = (b₀ + c₀) ^ 3)
    (hden : IsUnit (affineParameterEval b₀ c₀ hrel denominatorBase)) :
    ∃! f : CoordinateRing →+* R, f b = b₀ ∧ f c = c₀ := by
  refine ⟨coordinateRingMap b₀ c₀ hrel hden,
    ⟨coordinateRingMap_b b₀ c₀ hrel hden,
      coordinateRingMap_c b₀ c₀ hrel hden⟩, ?_⟩
  intro f hf
  apply coordinateRing_ringHom_ext f _
  · exact hf.1.trans (coordinateRingMap_b b₀ c₀ hrel hden).symm
  · exact hf.2.trans (coordinateRingMap_c b₀ c₀ hrel hden).symm

/-- Every coordinate-ring map sends the universal parameters to a pair
satisfying the normalized full-level-three cubic relation. -/
theorem coordinateRingMap_relation
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : CoordinateRing →+* R) :
    f b ^ 3 = (f b + f c) ^ 3 := by
  calc
    f b ^ 3 = f (b ^ 3) := (map_pow f b 3).symm
    _ = f ((b + c) ^ 3) := congrArg f coordinate_relation
    _ = f (b + c) ^ 3 := map_pow f (b + c) 3
    _ = (f b + f c) ^ 3 := congrArg (fun x : R => x ^ 3) (map_add f b c)

/-- Evaluation at the images of the two universal parameters is the
restriction of the given coordinate-ring map to the affine quotient. -/
theorem affineParameterEval_of_coordinateRingMap
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : CoordinateRing →+* R)
    (hrel : f b ^ 3 = (f b + f c) ^ 3) :
    affineParameterEval (f b) (f c) hrel =
      f.comp (algebraMap AffineRing CoordinateRing) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro q
    have hq :
        algebraMap ℚ R = f.comp (algebraMap ℚ CoordinateRing) :=
      Subsingleton.elim _ _
    convert DFunLike.congr_fun hq q using 1 <;>
      simp [affineParameterEval, parameterEval]
    -- Mathlib v4.31: `simp` no longer finishes this; use the scalar tower by hand.
    all_goals first
      | (rw [show (Ideal.Quotient.mk levelIdeal) (MvPolynomial.C q) = algebraMap ℚ AffineRing q
            from rfl, ← IsScalarTower.algebraMap_apply]
         exact (DFunLike.congr_fun hq q).symm)
      | skip
  · intro i
    fin_cases i
    · simp [affineParameterEval, parameterEval, b, bBase, bPolynomial]
    · simp [affineParameterEval, parameterEval, c, cBase, cPolynomial]

/-- The denominator condition defining the fixed affine chart holds for the
pair obtained by evaluating any map out of its coordinate ring. -/
theorem affineParameterEval_denominator_isUnit
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : CoordinateRing →+* R)
    (hrel : f b ^ 3 = (f b + f c) ^ 3) :
    IsUnit (affineParameterEval (f b) (f c) hrel denominatorBase) := by
  rw [affineParameterEval_of_coordinateRingMap f hrel]
  apply IsUnit.map f
  apply IsLocalization.Away.isUnit_of_dvd denominatorBase
  exact dvd_rfl

/-- Normalized parameter pairs satisfying the cubic level relation and the
nonvanishing condition defining the fixed affine chart. -/
def AdmissibleParameters
    (R : Type*) [CommRing R] [Algebra ℚ R] :=
  {parameters : R × R //
    ∃ hrel : parameters.1 ^ 3 = (parameters.1 + parameters.2) ^ 3,
      IsUnit
        (affineParameterEval parameters.1 parameters.2 hrel denominatorBase)}

/-- A coordinate-ring map evaluates the two universal parameters to an
admissible normalized pair. -/
def admissibleParametersOfCoordinateRingMap
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : CoordinateRing →+* R) : AdmissibleParameters R :=
  ⟨(f b, f c),
    ⟨coordinateRingMap_relation f,
      affineParameterEval_denominator_isUnit f
        (coordinateRingMap_relation f)⟩⟩

noncomputable def selectedRelation
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (parameters : AdmissibleParameters R) :
    parameters.1.1 ^ 3 = (parameters.1.1 + parameters.1.2) ^ 3 :=
  Classical.choose parameters.2

theorem selectedDenominator_isUnit
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (parameters : AdmissibleParameters R) :
    IsUnit (affineParameterEval parameters.1.1 parameters.1.2
      (selectedRelation parameters) denominatorBase) :=
  Classical.choose_spec parameters.2

/-- The coordinate-ring map classified by an admissible normalized pair. -/
noncomputable def coordinateRingMapOfAdmissibleParameters
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (parameters : AdmissibleParameters R) : CoordinateRing →+* R :=
  coordinateRingMap parameters.1.1 parameters.1.2
    (selectedRelation parameters)
    (selectedDenominator_isUnit parameters)

/-- Maps out of the fixed affine coordinate ring are exactly admissible
normalized full-level-three parameter pairs. -/
noncomputable def coordinateRingHomEquivAdmissibleParameters
    {R : Type*} [CommRing R] [Algebra ℚ R] :
    (CoordinateRing →+* R) ≃ AdmissibleParameters R where
  toFun := admissibleParametersOfCoordinateRingMap
  invFun := coordinateRingMapOfAdmissibleParameters
  left_inv := by
    intro f
    apply coordinateRing_ringHom_ext
    · exact coordinateRingMap_b _ _ _ _
    · exact coordinateRingMap_c _ _ _ _
  right_inv := by
    intro parameters
    apply Subtype.ext
    apply Prod.ext
    · exact coordinateRingMap_b _ _ _ _
    · exact coordinateRingMap_c _ _ _ _

/-- Full faithfulness of affine spectrum identifies morphisms into the
spectrum of the fixed level-three coordinate ring with maps out of that
coordinate ring. -/
noncomputable def specHomEquivCoordinateRingHom
    (R : Type) [CommRing R] :
    ((Spec (CommRingCat.of R)) ⟶
      Spec (CommRingCat.of CoordinateRing)) ≃
      (CoordinateRing →+* R) where
  toFun f := (Scheme.Spec.preimage f).unop.hom
  invFun f := Spec.map (CommRingCat.ofHom f)
  left_inv f := by
    change Scheme.Spec.map (Scheme.Spec.preimage f) = f
    exact Scheme.Spec.map_preimage f
  right_inv f := by
    change
      (Scheme.Spec.preimage
          (Scheme.Spec.map (Quiver.Hom.op (CommRingCat.ofHom f)))).unop.hom = f
    rw [Scheme.Spec.preimage_map]
    rfl

/-- Morphisms from an affine rational test scheme into the underlying scheme
of the fixed fine-level-three object are exactly admissible normalized
full-level-three parameter pairs.  This is the contravariant affine-scheme
form of `coordinateRingHomEquivAdmissibleParameters`. -/
noncomputable def affineSchemeHomEquivAdmissibleParameters
    (R : Type) [CommRing R] [Algebra ℚ R] :
    ((Spec (CommRingCat.of R)) ⟶ scheme.left) ≃
      AdmissibleParameters R :=
  (specHomEquivCoordinateRingHom R).trans
    coordinateRingHomEquivAdmissibleParameters

/-- Morphisms over `Spec ℚ` from an affine rational test scheme into the fixed
fine-level-three scheme are exactly admissible normalized parameter pairs.
The compatibility with the rational structure maps is forced by uniqueness
of ring homomorphisms out of `ℚ`. -/
noncomputable def affineRationalSchemeHomEquivAdmissibleParameters
    (R : Type) [CommRing R] [Algebra ℚ R] :
    ((Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ R))) :
        CanonicalShimuraModel.RationalScheme) ⟶ scheme) ≃
      AdmissibleParameters R where
  toFun f := affineSchemeHomEquivAdmissibleParameters R f.left
  invFun parameters := Over.homMk
    ((affineSchemeHomEquivAdmissibleParameters R).symm parameters) (by
      change
        ((affineSchemeHomEquivAdmissibleParameters R).symm parameters) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℚ CoordinateRing)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℚ R))
      rw [← Scheme.Spec.map_preimage
        ((affineSchemeHomEquivAdmissibleParameters R).symm parameters)]
      change
        Spec.map
              (Scheme.Spec.preimage
                ((affineSchemeHomEquivAdmissibleParameters R).symm parameters)).unop ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℚ CoordinateRing)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℚ R))
      rw [← Spec.map_comp, Spec.map_inj]
      apply CommRingCat.hom_ext
      exact Subsingleton.elim _ _)
  left_inv f := by
    apply Over.OverMorphism.ext
    exact (affineSchemeHomEquivAdmissibleParameters R).symm_apply_apply f.left
  right_inv parameters :=
    (affineSchemeHomEquivAdmissibleParameters R).apply_symm_apply parameters

end
end StandardModularFineLevelThreeScheme
end VasiuICM
