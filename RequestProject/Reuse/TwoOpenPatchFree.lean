import RequestProject.Reuse.TwoOpenPatchFiniteEmbedding
import RequestProject.Reuse.TwoOpenPatchRegularPair
import RequestProject.Reuse.RegularPairIdealTensorInjection
import Mathlib.RingTheory.LocalRing.Module
noncomputable section
namespace VasiuICM
open TensorProduct
variable {A : Type*} [CommRing A] (x y : A)
local instance patchFreeRightAlgebra : Algebra (Localization.Away x) (Localization.Away (x*y)) := awayRightAlgebra x y
local instance patchFreeLeftAlgebra : Algebra (Localization.Away y) (Localization.Away (x*y)) := awayLeftAlgebra x y
local instance patchFreeRightTower : IsScalarTower A (Localization.Away x) (Localization.Away (x*y)) := awayRight_isScalarTower x y
local instance patchFreeLeftTower : IsScalarTower A (Localization.Away y) (Localization.Away (x*y)) := awayLeft_isScalarTower x y
variable (Px Py : Type*) [AddCommGroup Px] [AddCommGroup Py]
    [Module (Localization.Away x) Px] [Module (Localization.Away y) Py]

variable (e : (Localization.Away (x*y) ⊗[Localization.Away x] Px) ≃ₗ[Localization.Away (x*y)]
    (Localization.Away (x*y) ⊗[Localization.Away y] Py))


theorem twoOpenPatchModule_free [IsNoetherianRing A] [IsLocalRing A]
    (hx : IsSMulRegular A x) (hy : IsSMulRegular (QuotSMulTop x A) y)
    (hm : IsLocalRing.maximalIdeal A = Ideal.span ({x,y} : Set A))
    [Module.Finite (Localization.Away x) Px] [Module.Projective (Localization.Away x) Px]
    [Module.Finite (Localization.Away y) Py] [Module.Projective (Localization.Away y) Py] :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    Module.Free A (twoOpenPatchModule x y Px Py e) := by
  letI := Module.compHom Px (algebraMap A (Localization.Away x))
  letI := Module.compHom Py (algebraMap A (Localization.Away y))
  let E := twoOpenPatchModule x y Px Py e
  letI : Module.Finite A E := twoOpenPatchModule_finite x y Px Py e hx hy
  letI : Module.FinitePresentation A E := Module.finitePresentation_of_finite A E
  apply Module.free_of_maximalIdeal_rTensor_injective
  exact regularPair_ideal_rTensor_injective x y
    (twoOpenPatchModule_first_regular x y Px Py e hx)
    (twoOpenPatchModule_second_regular x y Px Py e)
    (IsLocalRing.maximalIdeal A) hm

end VasiuICM
#print axioms VasiuICM.twoOpenPatchModule_free
