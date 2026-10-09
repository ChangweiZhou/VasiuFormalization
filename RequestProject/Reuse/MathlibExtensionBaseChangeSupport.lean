/-
Copyright (c) 2024 Andrew Yang. Released under Apache-2.0.
Selected extension-base-change support from Mathlib at
db584cd6d46c92f209a44c0f1c829460d327499d.
Modified 2026-10-09: keep only the missing support required for flat cotangent
base change; narrow imports and remove newer elaborator options.
-/
import Mathlib.RingTheory.Extension.Cotangent.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.MvPolynomial

noncomputable section
open TensorProduct
universe u
namespace Algebra.Extension
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable (P : Extension.{u} R S)
section
variable {T : Type u} [CommRing T] [Algebra R T]
variable (T) in
lemma ker_baseChange :
    (P.baseChange (T := T)).ker = P.ker.map Algebra.TensorProduct.includeRight.toRingHom :=
  Algebra.TensorProduct.lTensor_ker (A := T) (IsScalarTower.toAlgHom R P.Ring S)
    P.algebraMap_surjective

variable (T) in
/--
The ring `T ⊗[R] P.Ring` underlying the extension `P.baseChange T` is a `P.Ring`-algebra
by action on the right. This causes a (mathematical) diamond when `T = P.Ring`, so it is
not an instance.
-/

noncomputable def algebraBaseChange : Algebra P.Ring (P.baseChange (T := T)).Ring :=
  TensorProduct.rightAlgebra

attribute [local instance] algebraBaseChange in
instance : IsScalarTower R P.Ring (P.baseChange (T := T)).Ring :=
  .of_algebraMap_eq fun x ↦ by simp [baseChange, RingHom.algebraMap_toAlgebra]; rfl

end
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The canonical hom from `P` to its base change `P.baseChange`. -/
@[simps]
noncomputable def toBaseChange (T : Type*) [CommRing T] [Algebra R T] :
    P.Hom (P.baseChange (T := T)) where
  toRingHom := TensorProduct.includeRight.toRingHom
  toRingHom_algebraMap x := by simp [baseChange]
  algebraMap_toRingHom x := rfl

@[simps]
def cotangentEquivCotangentKer : P.Cotangent ≃ₗ[P.Ring] P.ker.Cotangent where
  toFun := Cotangent.val
  invFun := Cotangent.of
  map_add' x y := by simp
  map_smul' x y := by simp


section
variable {R' S' : Type u} [CommRing R'] [CommRing S'] [Algebra R' S']
variable [Algebra R R'] [Algebra S S'] (P' : Extension.{u} R' S')
variable {P P'}
/-- A hom of extensions `P → P'` can be constructed from an algebra map
`P.Ring →ₐ[R] P'.Ring`. -/
@[simps]
def Hom.ofAlgHom [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
    (f : P.Ring →ₐ[R] P'.Ring)
    (H : (IsScalarTower.toAlgHom R P'.Ring S').comp f =
      (IsScalarTower.toAlgHom R S S').comp (IsScalarTower.toAlgHom R P.Ring S)) :
    P.Hom P' where
  toRingHom := f.toRingHom
  toRingHom_algebraMap := f.commutes'
  algebraMap_toRingHom x := congr($H x)


variable [Algebra R S'] [IsScalarTower R R' S']
lemma CotangentSpace.map_tmul_eq_tmul_map (f : P.Hom P') (x : S) (y : Ω[P.Ring⁄R]) :
    letI : Algebra P.Ring P'.Ring := f.toAlgHom.toAlgebra
    (CotangentSpace.map f) (x ⊗ₜ[P.Ring] y) =
      (algebraMap S S') x ⊗ₜ[P'.Ring] KaehlerDifferential.map _ _ _ _ y := by
  rw [CotangentSpace.map, LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.restrictScalars_apply, mk_apply, smul_tmul', Algebra.smul_def, mul_one]
end
end Algebra.Extension

namespace Algebra.Generators
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable {ι : Type u} (P : Generators R S ι)
variable (T : Type u) [CommRing T] [Algebra R T]
noncomputable def baseChangeFromBaseChange :
    (P.toExtension.baseChange (T := T)).Hom (P.baseChange (T := T)).toExtension :=
  .ofAlgHom (MvPolynomial.algebraTensorAlgEquiv R T).toAlgHom <| by
    dsimp [Extension.baseChange]
    ext
    simp [RingHom.algebraMap_toAlgebra]

@[simp]
lemma baseChangeFromBaseChange_apply (x : P.toExtension.baseChange.Ring) :
    (P.baseChangeFromBaseChange T).toRingHom x = MvPolynomial.algebraTensorAlgEquiv R T x :=
  rfl

/-- The backwards direction of the canonical isomorphism `T ⊗[R] R[Xᵢ] ≃ₐ[T] T[Xᵢ]` as
a map of extensions. -/
noncomputable def baseChangeToBaseChange :
    (P.baseChange (T := T)).toExtension.Hom (P.toExtension.baseChange (T := T)) :=
  .ofAlgHom (MvPolynomial.algebraTensorAlgEquiv R T).symm.toAlgHom <| by
    dsimp [Extension.baseChange]
    ext
    simp [RingHom.algebraMap_toAlgebra]

@[simp]
lemma baseChangeToBaseChange_apply (x : (baseChange T P).toExtension.Ring) :
    (P.baseChangeToBaseChange T).toRingHom x =
      (MvPolynomial.algebraTensorAlgEquiv R T).symm x :=
  rfl


end Algebra.Generators

