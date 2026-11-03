import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Ideal.Basic

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (l t : Type*)

def idealNormalInclusion : ((l → A) × (t → I)) →ₗ[A] ((l → A) × (t → A)) where
  toFun z := (z.1, fun j => (z.2 j : A))
  map_add' z w := rfl
  map_smul' a z := rfl

theorem idealNormalInclusion_injective : Function.Injective (idealNormalInclusion A I l t) := by
  intro z w h
  apply Prod.ext
  · exact congrArg (fun v : (l → A) × (t → A) => v.1) h
  · funext j
    apply Subtype.ext
    exact congrFun (congrArg (fun v : (l → A) × (t → A) => v.2) h) j

def idealNormalScalarElement (a : I) (v : (l → A) × (t → A)) : (l → A) × (t → I) :=
  ((a : A) • v.1, fun j => v.2 j • a)

theorem idealNormalScalarElement_inclusion (a : I) (v : (l → A) × (t → A)) :
    idealNormalInclusion A I l t (idealNormalScalarElement A I l t a v) = (a : A) • v := by
  apply Prod.ext
  · rfl
  · funext j
    change v.2 j * (a : A) = (a : A) * v.2 j
    exact mul_comm _ _

end VasiuICM
