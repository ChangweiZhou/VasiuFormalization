import RequestProject.Vasiu.NativeCyclicMiddleMatrixNormalizedInput
import RequestProject.Vasiu.DrinfeldMatrixLowerReduction

/-! The arbitrary middle higher columns lower to the actual re-marked
full-three pair on the SAME first quotient. No marking compatibility is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

theorem cyclicMiddleMatrix_lower_first :
    (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (d*N) (cyclicMiddleMatrixFirst W e d N he hu A B hb C) =
      (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C).first := by
  let M := nativeCyclicHigherMarkedFamily W e (d*N) he hu A B hb
  let G := M.family.toCommGroupSchemeOver
  have ht := M.basis.generators_pow_eq_one G (𝟙 _) (by decide : 2 ≤ 3)
  have hP : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*N)
      (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb)))^3=1 := by
    rw [nativeCyclicHigherMarked_lower_first]
    exact ht.1
  have hQ : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*N)
      (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb)))^3=1 := by
    rw [nativeCyclicHigherMarked_lower_second]
    exact ht.2
  change G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*N)
    (G.matrixFirstSection (𝟙 _) (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb)
      (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb) C.val) =
      G.matrixFirstSection (𝟙 _) M.first M.second
        (C.val.map (ZMod.castHom (dvd_mul_right 3 (d*N)) (ZMod 3)))
  rw [G.matrixFirstSection_lower_reduction (𝟙 _) (dvd_mul_right 3 (d*N)) _ _ _ hP hQ,
    nativeCyclicHigherMarked_lower_first, nativeCyclicHigherMarked_lower_second]

theorem cyclicMiddleMatrix_lower_second :
    (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (d*N) (cyclicMiddleMatrixSecond W e d N he hu A B hb C) =
      (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C).second := by
  let M := nativeCyclicHigherMarkedFamily W e (d*N) he hu A B hb
  let G := M.family.toCommGroupSchemeOver
  have ht := M.basis.generators_pow_eq_one G (𝟙 _) (by decide : 2 ≤ 3)
  have hP : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*N)
      (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb)))^3=1 := by
    rw [nativeCyclicHigherMarked_lower_first]
    exact ht.1
  have hQ : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*N)
      (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb)))^3=1 := by
    rw [nativeCyclicHigherMarked_lower_second]
    exact ht.2
  change G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*N)
    (G.matrixSecondSection (𝟙 _) (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb)
      (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb) C.val) =
      G.matrixSecondSection (𝟙 _) M.first M.second
        (C.val.map (ZMod.castHom (dvd_mul_right 3 (d*N)) (ZMod 3)))
  rw [G.matrixSecondSection_lower_reduction (𝟙 _) (dvd_mul_right 3 (d*N)) _ _ _ hP hQ,
    nativeCyclicHigherMarked_lower_first, nativeCyclicHigherMarked_lower_second]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrix_lower_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrix_lower_second
