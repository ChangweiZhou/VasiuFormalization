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
attribute [local instance] algebraBaseChange in
instance : IsScalarTower R P.Ring (P.baseChange (T := T)).Ring :=
  .of_algebraMap_eq fun x ↦ by simp [baseChange, RingHom.algebraMap_toAlgebra]; rfl

end
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
section
variable {R' S' : Type u} [CommRing R'] [CommRing S'] [Algebra R' S']
variable [Algebra R R'] [Algebra S S'] (P' : Extension.{u} R' S')
variable {P P'}
variable [Algebra R S'] [IsScalarTower R R' S']
end
end Algebra.Extension

namespace Algebra.Generators
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable {ι : Type u} (P : Generators R S ι)
variable (T : Type u) [CommRing T] [Algebra R T]
end Algebra.Generators

