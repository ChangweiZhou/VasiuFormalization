import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! The literal restriction to a proved saturated open is a base change,
up to the native equality-of-open-subschemes isomorphism. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM
variable {X Y : Scheme.{u}} (q : X ⟶ Y) (U : X.Opens) (V : Y.Opens)
variable (hUV : q ⁻¹ᵁ V = U)

def saturatedOpenRestriction : U.toScheme ⟶ V.toScheme :=
  (X.isoOfEq hUV.symm).hom ≫ q ∣_ V

@[reassoc] theorem saturatedOpenRestriction_over :
    saturatedOpenRestriction q U V hUV ≫ V.ι = U.ι ≫ q := by
  rw [saturatedOpenRestriction, Category.assoc, morphismRestrict_ι,
    Scheme.isoOfEq_hom_ι_assoc]

instance saturatedOpenRestriction_isFinite [IsFinite q] :
    IsFinite (saturatedOpenRestriction q U V hUV) := by
  letI : IsFinite (q ∣_ V) := MorphismProperty.of_isPullback
    (P := @IsFinite) (isPullback_morphismRestrict q V).flip inferInstance
  unfold saturatedOpenRestriction
  infer_instance

instance saturatedOpenRestriction_etale [Etale q] :
    Etale (saturatedOpenRestriction q U V hUV) := by
  letI : Etale (q ∣_ V) := MorphismProperty.of_isPullback
    (P := @Etale) (isPullback_morphismRestrict q V).flip inferInstance
  unfold saturatedOpenRestriction
  infer_instance

instance saturatedOpenRestriction_surjective [Surjective q] :
    Surjective (saturatedOpenRestriction q U V hUV) := by
  letI : Surjective (q ∣_ V) := MorphismProperty.of_isPullback
    (P := @Surjective) (isPullback_morphismRestrict q V).flip inferInstance
  unfold saturatedOpenRestriction
  infer_instance

#print axioms saturatedOpenRestriction_over
#print axioms saturatedOpenRestriction_isFinite
#print axioms saturatedOpenRestriction_etale
#print axioms saturatedOpenRestriction_surjective
end VasiuICM
