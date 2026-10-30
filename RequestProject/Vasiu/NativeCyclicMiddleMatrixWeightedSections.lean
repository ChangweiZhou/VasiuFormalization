import RequestProject.Vasiu.NativeCyclicMiddleMatrixHigherImages

/-! Literal ordered output: first is q(matrixFirst(A,[e]B,C)); second
is [d]q(matrixSecond(A,[e]B,C)). Lower-three markings keep these SAME
source columns, not those of an unrelated comparison matrix. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family
  (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C))
local notation "q" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C

theorem cyclicMiddleMatrixHigherFirst_eq_image :
    cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A B hb C =
      (projectiveCommGroupScheme W).cyclicImageFirst (H) q
        (cyclicMiddleMatrixSourceLift W e d N A B C) := by
  apply Subtype.ext
  exact cyclicMiddleMatrixHigherFirst_as_composite_image R0 W e d N he hd hu A B hb C

theorem cyclicMiddleMatrixHigherSecond_eq_image :
    cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A B hb C =
      (projectiveCommGroupScheme W).cyclicDegreeImageSecond (H) d q
        (cyclicMiddleMatrixSourceSecondLift W e d N A B C) := by
  apply Subtype.ext
  exact cyclicMiddleMatrixHigherSecond_as_composite_image R0 W e d N he hd hu A B hb C

theorem cyclicMiddleMatrixMarkedFirst_eq_image :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).first =
      (projectiveCommGroupScheme W).cyclicImageFirst (H) q
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
          (cyclicMiddleMatrixSourceLift W e d N A B C)) := by
  rw [← cyclicMiddleMatrixHigher_lower_first, cyclicMiddleMatrixHigherFirst_eq_image,
    CommGroupSchemeOver.cyclicImageFirst_nsmul]

theorem cyclicMiddleMatrixMarkedSecond_eq_image :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).second =
      (projectiveCommGroupScheme W).cyclicDegreeImageSecond (H) d q
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
          (cyclicMiddleMatrixSourceSecondLift W e d N A B C)) := by
  rw [← cyclicMiddleMatrixHigher_lower_second, cyclicMiddleMatrixHigherSecond_eq_image,
    CommGroupSchemeOver.cyclicDegreeImageSecond_nsmul]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixMarkedFirst_eq_image
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixMarkedSecond_eq_image
