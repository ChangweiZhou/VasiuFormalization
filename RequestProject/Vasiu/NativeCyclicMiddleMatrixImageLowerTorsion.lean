import RequestProject.Vasiu.NativeCyclicMiddleMatrixCompositeInvariants
import RequestProject.Vasiu.NativeCyclicMiddleMatrixSourceIndexHom

/-! The actual composite images of A and [e]B are killed by the LOWER
level. This justifies reducing full matrix coefficients on the quotient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

local notation "q" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C
local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C))

theorem cyclicMiddleMatrixComposite_first_lower_torsion :
    (schemeHomOverToOverHom ((projectiveCommGroupScheme W).cyclicImageFirst H q A))^(3*(d*N)) = 1 := by
  change ((schemeHomOverToOverHom A) ≫ q)^(3*(d*N)) = 1
  rw [← MonObj.pow_comp]
  have hk := nativeCyclicHigherMarkedHom_first_killed W e (d*N) he hu A B hb
  have hk' : ((schemeHomOverToOverHom A)^(3*(d*N))) ≫
      nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb = 1 := by
    simpa only [nativeCyclicHigherKernelFirst,
      CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul,
      ← pow_mul, Nat.mul_comm (d*N) 3] using hk
  unfold cyclicMiddleMatrixCompositeHom
  rw [← Category.assoc, ← Category.assoc, hk', MonObj.one_comp, MonObj.one_comp]

theorem cyclicMiddleMatrixComposite_second_lower_torsion :
    (schemeHomOverToOverHom ((projectiveCommGroupScheme W).cyclicImageFirst H q
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) e B)))^(3*(d*N)) = 1 := by
  change ((schemeHomOverToOverHom ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) e B)) ≫ q)^(3*(d*N)) = 1
  rw [← MonObj.pow_comp, CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul,
    ← pow_mul, (cyclicMiddleMatrixSource_generators_torsion W e d N he A B hb).2,
    MonObj.one_comp]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixComposite_first_lower_torsion
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixComposite_second_lower_torsion
