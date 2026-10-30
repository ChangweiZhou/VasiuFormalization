import RequestProject.Vasiu.NativeCyclicMiddleMatrixWeightedSections
import RequestProject.Vasiu.NativeCyclicMiddleMatrixImageLowerTorsion
import RequestProject.Vasiu.DrinfeldDoubleWeightedSections

/-! The actual ordered higher sections are the full weighted matrix columns
under the original composite. Lower coefficient reduction is justified by
proved quotient torsion, not by arbitrary lift invertibility. -/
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

variable (F : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N)))))
variable (hred : F.val.map (ZMod.castHom (dvd_mul_left (3*(d*N)) e) (ZMod (3*(d*N)))) = C.val)
local notation "G" => projectiveCommGroupScheme W
local notation "ht" => cyclicMiddleMatrixSource_generators_torsion W e d N he A B hb
local notation "hPA" => cyclicMiddleMatrixComposite_first_lower_torsion R0 W e d N he hd hu A B hb C
local notation "hQB" => cyclicMiddleMatrixComposite_second_lower_torsion R0 W e d N he hd hu A B hb C

include hred in
theorem cyclicMiddleMatrixHigherFirst_eq_fullWeighted_image :
    cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A B hb C =
      (G).cyclicImageFirst (H) q ((G).matrixFirstSection (𝟙 _) A B
        (weightedDiagonalTwo e * F.val * weightedDiagonalTwo d)) := by
  have hn : 2 ≤ e*(3*(d*N)) := by
    exact le_trans he (Nat.le_mul_of_pos_right e (Nat.mul_pos (by decide)
      (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne d))
        (Nat.pos_of_ne_zero (NeZero.ne N)))))
  rw [(G).matrixFirstSection_doubleWeighted (𝟙 _) A B hn ht.1 ht.2,
    cyclicMiddleMatrixHigherFirst_eq_image, cyclicMiddleMatrixSourceLift,
    (G).cyclicImageFirst_matrixFirstSection, (G).cyclicImageFirst_matrixFirstSection,
    (H).matrixFirstSection_reduction (𝟙 _) _ _ hPA hQB (dvd_mul_left (3*(d*N)) e) F.val, hred]

include hred in
theorem cyclicMiddleMatrixHigherSecond_eq_fullWeighted_image :
    cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A B hb C =
      (G).cyclicImageFirst (H) q ((G).matrixSecondSection (𝟙 _) A B
        (weightedDiagonalTwo e * F.val * weightedDiagonalTwo d)) := by
  have hn : 2 ≤ e*(3*(d*N)) := by
    exact le_trans he (Nat.le_mul_of_pos_right e (Nat.mul_pos (by decide)
      (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne d))
        (Nat.pos_of_ne_zero (NeZero.ne N)))))
  rw [(G).matrixSecondSection_doubleWeighted (𝟙 _) A B hn ht.1 ht.2,
    cyclicMiddleMatrixHigherSecond_eq_image,
    (G).cyclicDegreeImageSecond_eq_first_nsmul,
    cyclicMiddleMatrixSourceSecondLift,
    ← (G).cyclicImageFirst_nsmul, ← (G).cyclicImageFirst_nsmul,
    (G).cyclicImageFirst_matrixSecondSection, (G).cyclicImageFirst_matrixSecondSection,
    (H).matrixSecondSection_reduction (𝟙 _) _ _ hPA hQB (dvd_mul_left (3*(d*N)) e) F.val, hred]

include hred in
theorem cyclicMiddleMatrixMarkedFirst_eq_fullWeighted_image :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).first =
      (G).cyclicImageFirst (H) q ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
        ((G).matrixFirstSection (𝟙 _) A B (weightedDiagonalTwo e * F.val * weightedDiagonalTwo d))) := by
  rw [← cyclicMiddleMatrixHigher_lower_first,
    cyclicMiddleMatrixHigherFirst_eq_fullWeighted_image R0 W e d N he hd hu A B hb C F hred,
    (G).cyclicImageFirst_nsmul]

include hred in
theorem cyclicMiddleMatrixMarkedSecond_eq_fullWeighted_image :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).second =
      (G).cyclicImageFirst (H) q ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
        ((G).matrixSecondSection (𝟙 _) A B (weightedDiagonalTwo e * F.val * weightedDiagonalTwo d))) := by
  rw [← cyclicMiddleMatrixHigher_lower_second,
    cyclicMiddleMatrixHigherSecond_eq_fullWeighted_image R0 W e d N he hd hu A B hb C F hred,
    (G).cyclicImageFirst_nsmul]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixHigherFirst_eq_fullWeighted_image
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixHigherSecond_eq_fullWeighted_image

#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixMarkedFirst_eq_fullWeighted_image
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixMarkedSecond_eq_fullWeighted_image
