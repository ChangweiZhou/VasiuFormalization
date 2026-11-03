import RequestProject.Reuse.TwoOpenPatchFiniteEmbedding
import RequestProject.Reuse.RegularPairLinearEqualizer
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Noetherian.Basic

noncomputable section
namespace VasiuICM
open TensorProduct
variable {A : Type*} [CommRing A] (x y : A)
local instance : Algebra (Localization.Away x) (Localization.Away (x*y)) := awayRightAlgebra x y
local instance : Algebra (Localization.Away y) (Localization.Away (x*y)) := awayLeftAlgebra x y
local instance : IsScalarTower A (Localization.Away x) (Localization.Away (x*y)) := awayRight_isScalarTower x y
local instance : IsScalarTower A (Localization.Away y) (Localization.Away (x*y)) := awayLeft_isScalarTower x y
variable (Px Py : Type*) [AddCommGroup Px] [AddCommGroup Py]
    [Module (Localization.Away x) Px] [Module (Localization.Away y) Py]

variable (e : (Localization.Away (x*y) ⊗[Localization.Away x] Px) ≃ₗ[Localization.Away (x*y)]
    (Localization.Away (x*y) ⊗[Localization.Away y] Py))


example
    (hx : IsSMulRegular A x) (hy : IsSMulRegular (QuotSMulTop x A) y)
    [Module.Finite (Localization.Away x) Px] [Module.Projective (Localization.Away x) Px]
    [Module.Finite (Localization.Away y) Py] [Module.Projective (Localization.Away y) Py] :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    ∃ (n : ℕ) (l : twoOpenPatchModule x y Px Py e →ₗ[A] (Fin n → A)),
      Function.Injective l := twoOpenPatchModule_exists_injective x y Px Py e hx hy

example [IsNoetherianRing A]
    (hx : IsSMulRegular A x) (hy : IsSMulRegular (QuotSMulTop x A) y)
    [Module.Finite (Localization.Away x) Px] [Module.Projective (Localization.Away x) Px]
    [Module.Finite (Localization.Away y) Py] [Module.Projective (Localization.Away y) Py] :
    letI := Module.compHom Px (algebraMap A (Localization.Away x))
    letI := Module.compHom Py (algebraMap A (Localization.Away y))
    Module.Finite A (twoOpenPatchModule x y Px Py e) := twoOpenPatchModule_finite x y Px Py e hx hy

end VasiuICM
#print axioms VasiuICM.twoOpenPatchModule_exists_injective
#print axioms VasiuICM.twoOpenPatchModule_finite
