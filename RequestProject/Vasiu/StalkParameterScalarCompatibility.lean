import RequestProject.Vasiu.NonunitParameterTranscendental
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Stalk

/-! Original-structure-map scalar compatibility. Both K-actions
are obtained from the original sX by Spec.preimage. The stalk-to-function-field
map is the native stalkSpecializes/algebraMap, not a chosen replacement. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension

theorem stalk_base_comp_specializes
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (x : X) :
    Spec.preimage (X.fromSpecStalk x ≫ sX) ≫
        X.presheaf.stalkSpecializes (genericPoint_specializes x) =
      Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX) := by
  apply Spec.map_injective
  simp only [Spec.map_comp, Spec.map_preimage, ← Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

def stalkToFunctionFieldAlgHom
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (x : X) :
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    X.presheaf.stalk x →ₐ[K] X.functionField := by
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  refine { (algebraMap (X.presheaf.stalk x) X.functionField) with commutes' := ?_ }
  intro r
  change (Spec.preimage (X.fromSpecStalk x ≫ sX) ≫
      X.presheaf.stalkSpecializes (genericPoint_specializes x)).hom r =
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom r
  exact congrArg (fun f : CommRingCat.of K ⟶ X.functionField => f.hom r)
    (stalk_base_comp_specializes K sX x)

theorem transcendental_stalk_parameter_image
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (x : X)
    (t : X.presheaf.stalk x) (ht : t ≠ 0) (hnu : ¬ IsUnit t) :
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    Transcendental K (algebraMap (X.presheaf.stalk x) X.functionField t) := by
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  exact transcendental_image_of_nonzero_nonunit K (X.presheaf.stalk x) X.functionField
    (stalkToFunctionFieldAlgHom K sX x)
    (IsFractionRing.injective (X.presheaf.stalk x) X.functionField) t ht hnu

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.stalk_base_comp_specializes

#print axioms VasiuICM.RationalExtension.transcendental_stalk_parameter_image
