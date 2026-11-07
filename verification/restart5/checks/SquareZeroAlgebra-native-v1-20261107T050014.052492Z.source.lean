import RequestProject.Reuse.AugmentationNilAlgebraSquareZeroBridge
import RequestProject.Reuse.TruncatedPolynomialFirstOrderEvaluationFactor
import RequestProject.Reuse.TruncatedPolynomialNilEvaluationTargetNaturality

/- SOURCE-ONLY CONSUMER. Not compiled; all original ring/module instances stay in place. -/
noncomputable section
open CategoryTheory
namespace VasiuICM
universe uA uG
variable (A : Type uA) [CommRing A]
variable (X : AugmentationNilAlgebra.{uA,uA} A)
  (hmul : ∀ x y : X, x * y = 0)

example : X →ₙₐ[A] squareZeroModuleNilObject A X :=
  AugmentationNilAlgebra.toSquareZero A X hmul

example : squareZeroModuleNilObject A X →ₙₐ[A] X :=
  AugmentationNilAlgebra.fromSquareZero A X hmul

example (x : X) :
    AugmentationNilAlgebra.toSquareZero A X hmul x =
      VasiuSquareZeroModule.ofModule X x :=
  AugmentationNilAlgebra.toSquareZero_apply A X hmul x

example (x : squareZeroModuleNilObject A X) :
    AugmentationNilAlgebra.fromSquareZero A X hmul x =
      VasiuSquareZeroModule.linearEquiv A X x :=
  AugmentationNilAlgebra.fromSquareZero_apply A X hmul x

-- Multiplication on the right is the actual native multiplication on X.
example (x y : squareZeroModuleNilObject A X) :
    AugmentationNilAlgebra.fromSquareZero A X hmul (x * y) =
      AugmentationNilAlgebra.fromSquareZero A X hmul x *
      AugmentationNilAlgebra.fromSquareZero A X hmul y :=
  (AugmentationNilAlgebra.fromSquareZero A X hmul).map_mul x y

example (a : A) (x : X) :
    AugmentationNilAlgebra.toSquareZero A X hmul (a • x) =
      a • AugmentationNilAlgebra.toSquareZero A X hmul x :=
  (AugmentationNilAlgebra.toSquareZero A X hmul).map_smul a x

example :
    (AugmentationNilAlgebra.fromSquareZero A X hmul).comp
      (AugmentationNilAlgebra.toSquareZero A X hmul) = NonUnitalAlgHom.id A X :=
  AugmentationNilAlgebra.fromSquareZero_comp_toSquareZero A X hmul

example :
    (AugmentationNilAlgebra.toSquareZero A X hmul).comp
      (AugmentationNilAlgebra.fromSquareZero A X hmul) =
      NonUnitalAlgHom.id A (squareZeroModuleNilObject A X) :=
  AugmentationNilAlgebra.toSquareZero_comp_fromSquareZero A X hmul

example : X ≅ squareZeroModuleNilObject A X :=
  AugmentationNilAlgebra.squareZeroIso A X hmul

variable (G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{uG})
example : G.obj X ≃+ G.obj (squareZeroModuleNilObject A X) :=
  AugmentationNilAlgebra.squareZeroFunctorAddEquiv A X hmul G

example :
    (AugmentationNilAlgebra.squareZeroFunctorAddEquiv A X hmul G).toAddMonoidHom =
      (G.map (X := X) (Y := squareZeroModuleNilObject A X)
        (AugmentationNilAlgebra.toSquareZero A X hmul)).hom :=
  AugmentationNilAlgebra.squareZeroFunctorAddEquiv_toAddMonoidHom A X hmul G

example :
    (AugmentationNilAlgebra.squareZeroFunctorAddEquiv A X hmul G).symm.toAddMonoidHom =
      (G.map (X := squareZeroModuleNilObject A X) (Y := X)
        (AugmentationNilAlgebra.fromSquareZero A X hmul)).hom :=
  AugmentationNilAlgebra.squareZeroFunctorAddEquiv_symm_toAddMonoidHom A X hmul G

example (z : G.obj X) :
    (G.map (X := squareZeroModuleNilObject A X) (Y := X)
        (AugmentationNilAlgebra.fromSquareZero A X hmul)).hom
      ((G.map (X := X) (Y := squareZeroModuleNilObject A X)
        (AugmentationNilAlgebra.toSquareZero A X hmul)).hom z) = z :=
  (AugmentationNilAlgebra.squareZeroFunctorAddEquiv A X hmul G).symm_apply_apply z

example (z : G.obj (squareZeroModuleNilObject A X)) :
    (G.map (X := X) (Y := squareZeroModuleNilObject A X)
        (AugmentationNilAlgebra.toSquareZero A X hmul)).hom
      ((G.map (X := squareZeroModuleNilObject A X) (Y := X)
        (AugmentationNilAlgebra.fromSquareZero A X hmul)).hom z) = z :=
  (AugmentationNilAlgebra.squareZeroFunctorAddEquiv A X hmul G).apply_symm_apply z

/-- Exact input seam for the first-order derivative. This reuses BOTH accepted
native-bound and target-naturality donors; neither is reproved in the bridge. -/
example (r : ℕ) (i : Fin r → X) :
    (AugmentationNilAlgebra.toSquareZero A X hmul).comp
      (TruncatedPolynomialNilEvaluation.evaluation A (Fin r) X i 1
        (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero
          A X hmul)) =
      TruncatedPolynomialNilEvaluation.evaluation A (Fin r)
        (squareZeroModuleNilObject A X)
        (fun j => VasiuSquareZeroModule.ofModule X (i j)) 1
        (VasiuSquareZeroModule.augmentation_square_zero A X) := by
  exact TruncatedPolynomialNilEvaluation.evaluation_natural A (Fin r)
    X (squareZeroModuleNilObject A X) (AugmentationNilAlgebra.toSquareZero A X hmul)
    i 1 (TruncatedPolynomialNilEvaluation.augmentation_square_zero_of_mul_zero A X hmul)
    (VasiuSquareZeroModule.augmentation_square_zero A X)

end VasiuICM

namespace VasiuICM.SquareZeroTestNativeBoundary
universe uA uG
variable (A : Type uA) [CommRing A]
variable (X : AugmentationNilAlgebra.{uA,uA} A)
  (hmul : ∀ x y : X, x * y = 0)

/-- The original bundled algebra is reconstructed with precisely its own
carrier, ring, module, scalar compatibilities, and original witness. -/
theorem native_constructor :
    X = ({ carrier := X.carrier
           ringStructure := X.ringStructure
           moduleStructure := X.moduleStructure
           scalarTower := X.scalarTower
           commutingScalars := X.commutingScalars
           nilpotent := X.nilpotent } : AugmentationNilAlgebra.{uA,uA} A) := rfl

theorem native_carrier : (X : Type uA) = X.carrier := rfl

theorem native_instances :
    (inferInstance : NonUnitalCommRing X.carrier) = X.ringStructure ∧
    (inferInstance : AddCommGroup X.carrier) = X.ringStructure.toAddCommGroup ∧
    (inferInstance : Module A X.carrier) = X.moduleStructure ∧
    (inferInstance : IsScalarTower A X.carrier X.carrier) = X.scalarTower ∧
    (inferInstance : SMulCommClass A X.carrier X.carrier) = X.commutingScalars := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- This is the already existing wrapper constructor, not a new ring instance
on X. Its nilpotence field remains the accepted wrapper's square-zero proof. -/
theorem wrapper_constructor :
    squareZeroModuleNilObject A X =
      ({ carrier := VasiuSquareZeroModule.Carrier X
         ringStructure := VasiuSquareZeroModule.carrierNonUnitalCommRing X
         moduleStructure := VasiuSquareZeroModule.carrierModule A X
         scalarTower := VasiuSquareZeroModule.carrierTower A X
         commutingScalars := VasiuSquareZeroModule.carrierSMulComm A X
         nilpotent := ⟨2, VasiuSquareZeroModule.augmentation_square_zero A X⟩ } :
        AugmentationNilAlgebra.{uA,uA} A) := rfl

theorem wrapper_carrier_and_instances :
    ((squareZeroModuleNilObject A X : AugmentationNilAlgebra.{uA,uA} A) : Type uA) =
      VasiuSquareZeroModule.Carrier X ∧
    (inferInstance : NonUnitalCommRing (squareZeroModuleNilObject A X)) =
      VasiuSquareZeroModule.carrierNonUnitalCommRing X ∧
    (inferInstance : AddCommGroup (squareZeroModuleNilObject A X)) =
      VasiuSquareZeroModule.carrierAddCommGroup X ∧
    (inferInstance : Module A (squareZeroModuleNilObject A X)) =
      VasiuSquareZeroModule.carrierModule A X ∧
    (inferInstance : IsScalarTower A (squareZeroModuleNilObject A X)
        (squareZeroModuleNilObject A X)) =
      VasiuSquareZeroModule.carrierTower A X ∧
    (inferInstance : SMulCommClass A (squareZeroModuleNilObject A X)
        (squareZeroModuleNilObject A X)) =
      VasiuSquareZeroModule.carrierSMulComm A X := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both functions are the literal identity on the raw carrier. The source
and target ring structures stay different until hmul proves multiplicativity. -/
theorem map_function_bodies :
    (fun x : X.carrier => AugmentationNilAlgebra.toSquareZero A X hmul x) =
      (fun x : X.carrier => (show VasiuSquareZeroModule.Carrier X from x)) ∧
    (fun x : VasiuSquareZeroModule.Carrier X =>
      AugmentationNilAlgebra.fromSquareZero A X hmul x) =
      (fun x : VasiuSquareZeroModule.Carrier X => (show X.carrier from x)) := by
  exact ⟨rfl, rfl⟩

/-- All four fields on the original native source and existing raw wrapper. -/
theorem forward_hom_fields :
    let f : X.carrier →ₙₐ[A] VasiuSquareZeroModule.Carrier X :=
      AugmentationNilAlgebra.toSquareZero A X hmul;
    f 0 = 0 ∧
    (∀ x y : X.carrier, f (x + y) = f x + f y) ∧
    (∀ x y : X.carrier, f (x * y) = f x * f y) ∧
    (∀ (a : A) (x : X.carrier), f (a • x) = a • f x) := by
  intro f
  exact ⟨map_zero f, fun x y => map_add f x y,
    fun x y => map_mul f x y, fun a x => map_smul f a x⟩

/-- All four reverse fields. In particular, the product on the codomain is
X's retained product, not a replacement zero-product instance. -/
theorem reverse_hom_fields :
    let f : VasiuSquareZeroModule.Carrier X →ₙₐ[A] X.carrier :=
      AugmentationNilAlgebra.fromSquareZero A X hmul;
    f 0 = 0 ∧
    (∀ x y : VasiuSquareZeroModule.Carrier X, f (x + y) = f x + f y) ∧
    (∀ x y : VasiuSquareZeroModule.Carrier X, f (x * y) = f x * f y) ∧
    (∀ (a : A) (x : VasiuSquareZeroModule.Carrier X), f (a • x) = a • f x) := by
  intro f
  exact ⟨map_zero f, fun x y => map_add f x y,
    fun x y => map_mul f x y, fun a x => map_smul f a x⟩

/-- The Iso constructor uses the same two native homomorphisms and the two
proved literal composite identities, including their actual proof arguments. -/
theorem iso_constructor :
    AugmentationNilAlgebra.squareZeroIso A X hmul =
      ({ hom := AugmentationNilAlgebra.toSquareZero A X hmul
         inv := AugmentationNilAlgebra.fromSquareZero A X hmul
         hom_inv_id := AugmentationNilAlgebra.fromSquareZero_comp_toSquareZero A X hmul
         inv_hom_id := AugmentationNilAlgebra.toSquareZero_comp_fromSquareZero A X hmul } :
        X ≅ squareZeroModuleNilObject A X) := rfl

theorem iso_hom_inv :
    (AugmentationNilAlgebra.squareZeroIso A X hmul).hom =
      AugmentationNilAlgebra.toSquareZero A X hmul ∧
    (AugmentationNilAlgebra.squareZeroIso A X hmul).inv =
      AugmentationNilAlgebra.fromSquareZero A X hmul := by
  exact ⟨rfl, rfl⟩

variable (G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{uG})

theorem functor_equiv_function_bodies :
    (AugmentationNilAlgebra.squareZeroFunctorAddEquiv A X hmul G).toFun =
      (fun z : G.obj X =>
        (G.map (X := X) (Y := squareZeroModuleNilObject A X)
          (AugmentationNilAlgebra.toSquareZero A X hmul)).hom z) ∧
    (AugmentationNilAlgebra.squareZeroFunctorAddEquiv A X hmul G).invFun =
      (fun z : G.obj (squareZeroModuleNilObject A X) =>
        (G.map (X := squareZeroModuleNilObject A X) (Y := X)
          (AugmentationNilAlgebra.fromSquareZero A X hmul)).hom z) := by
  exact ⟨rfl, rfl⟩

end VasiuICM.SquareZeroTestNativeBoundary

-- Established proof-inclusive compact printer settings. Not executed here.
set_option pp.universes true
set_option pp.explicit false
set_option pp.maxSteps 100000
set_option pp.proofs true
set_option pp.fullNames true
#check @VasiuICM.SquareZeroTestNativeBoundary.native_constructor
#print axioms VasiuICM.SquareZeroTestNativeBoundary.native_constructor
#check @VasiuICM.SquareZeroTestNativeBoundary.native_carrier
#print axioms VasiuICM.SquareZeroTestNativeBoundary.native_carrier
#check @VasiuICM.SquareZeroTestNativeBoundary.native_instances
#print axioms VasiuICM.SquareZeroTestNativeBoundary.native_instances
#check @VasiuICM.SquareZeroTestNativeBoundary.wrapper_constructor
#print axioms VasiuICM.SquareZeroTestNativeBoundary.wrapper_constructor
#check @VasiuICM.SquareZeroTestNativeBoundary.wrapper_carrier_and_instances
#print axioms VasiuICM.SquareZeroTestNativeBoundary.wrapper_carrier_and_instances
#check @VasiuICM.SquareZeroTestNativeBoundary.map_function_bodies
#print axioms VasiuICM.SquareZeroTestNativeBoundary.map_function_bodies
#check @VasiuICM.SquareZeroTestNativeBoundary.forward_hom_fields
#print axioms VasiuICM.SquareZeroTestNativeBoundary.forward_hom_fields
#check @VasiuICM.SquareZeroTestNativeBoundary.reverse_hom_fields
#print axioms VasiuICM.SquareZeroTestNativeBoundary.reverse_hom_fields
#check @VasiuICM.SquareZeroTestNativeBoundary.iso_constructor
#print axioms VasiuICM.SquareZeroTestNativeBoundary.iso_constructor
#check @VasiuICM.SquareZeroTestNativeBoundary.iso_hom_inv
#print axioms VasiuICM.SquareZeroTestNativeBoundary.iso_hom_inv
#check @VasiuICM.SquareZeroTestNativeBoundary.functor_equiv_function_bodies
#print axioms VasiuICM.SquareZeroTestNativeBoundary.functor_equiv_function_bodies
