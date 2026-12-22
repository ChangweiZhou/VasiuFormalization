import RequestProject.Vasiu.OriginalMarkedIsoclassEquiv
import RequestProject.Vasiu.SpecOverNativeAlgebraMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Representation of actual varying marked-family isomorphism classes by the
literal rational fine-level-three affine scheme. This supplies an algebraic
moduli interpretation only: no canonical Shimura comparison, Hecke action,
reciprocity law, finite extension property, or all-level smoothness is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree
variable {T : Type} [CommRing T] [Algebra ℚ T]

/-- The source is the actual affine scheme with its supplied rational scalars. -/
abbrev rationalAffineTest : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ T)))

/-- Native scalar-preserving maps are exactly maps into the old fixed cover
scheme over Spec Q. The integral ring at Q is definitionally the same ring. -/
def rationalCoverAlgHomEquiv :
    (CoordinateRing ℚ →ₐ[ℚ] T) ≃
      (rationalAffineTest (T := T) ⟶ StandardModularFineLevelThreeScheme.scheme) where
  toFun f := Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (CoordinateRing ℚ))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ T))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact f.comp_algebraMap)
  invFun f := specOverNativeAlgHom f.left f.w
  left_inv f := by
    apply algHom_eq_of_spec_eq
    exact specOverNativeAlgHom_spec _ _
  right_inv f := by
    apply Over.OverMorphism.ext
    exact specOverNativeAlgHom_spec _ _

/-- The exact original-family quotient, not global coordinate presentations,
is represented by the literal rational cover scheme. -/
def rationalCoverRepresentation :
    Isoclass T ≃
      (rationalAffineTest (T := T) ⟶ StandardModularFineLevelThreeScheme.scheme) :=
  (isoclassEquiv ℚ).trans rationalCoverAlgHomEquiv

@[simp] theorem rationalCoverRepresentation_left (q : Isoclass T) :
    (rationalCoverRepresentation q).left =
      Spec.map (CommRingCat.ofHom (isoclassClassifier ℚ q).toRingHom) := rfl

@[simp] theorem rationalCoverRepresentation_mk_left (A : OriginalMarkedFamily T) :
    (rationalCoverRepresentation A.toIsoclass).left =
      originalMarkedGroundClassifier ℚ A.family A.first A.second A.basis A.three_isUnit :=
  classifierAlgHom_spec ℚ A

/-- Inverse representation pulls back the genuine universal marked abelian
scheme along the exact native algebra map underlying the supplied scheme map. -/
@[simp] theorem rationalCoverRepresentation_symm
    (f : rationalAffineTest (T := T) ⟶ StandardModularFineLevelThreeScheme.scheme) :
    rationalCoverRepresentation.symm f =
      (universalPullbackFamily ℚ (specOverNativeAlgHom f.left f.w)).toIsoclass := rfl

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.rationalCoverRepresentation
#print axioms VasiuICM.OriginalMarkedFamily.rationalCoverRepresentation_mk_left
#print axioms VasiuICM.OriginalMarkedFamily.rationalCoverRepresentation_symm
