import RequestProject.Vasiu.NativeCyclicMiddleMatrixHigherSections
import RequestProject.Vasiu.OriginalScalarPaddedOuterMatrixNormalization
import RequestProject.Vasiu.OriginalMarkedClassifierProjectedBasis

/-! Equal displayed source sections, with independent basis
proofs, give equal genuine outer-marked classifier readbacks. Higher-column
reduction uses the produced second-quotient basis, not representative equality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N]
variable (he : 2≤e) (hd : 2≤d) (hu : IsUnit ((e*(3*(d*N)):ℕ):R))
variable (A B A' B' : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (hb' : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A' B')
variable (hA : A=A') (hB : B=B')
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
variable {n m : ℕ} [NeZero n] [NeZero m] (hn : n=3*N) (hnm : n∣m)
variable (Qfull : Matrix.GeneralLinearGroup (Fin 2) (ZMod m))
variable (Qi : Matrix.GeneralLinearGroup (Fin 2) (ZMod n))
variable (hred : Matrix.GeneralLinearGroup.map (ZMod.castHom hnm (ZMod n)) Qfull=Qi)
variable (hthree : 3∣n)
local notation "J" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C
local notation "J'" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A' B' hb' C
local notation "U" => cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A B hb C
local notation "V" => cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A B hb C
local notation "U'" => cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A' B' hb' C
local notation "V'" => cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A' B' hb' C
local notation "G" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family J)
local notation "G'" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family J')
local notation "Q3" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_trans hthree hnm) (ZMod 3)) Qfull
local notation "Qi3" => Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3)) Qi
local notation "JQ" => OriginalMarkedFamily.matrix J Q3
local notation "JQi" => OriginalMarkedFamily.matrix J' Qi3
local notation "UQ" => CommGroupSchemeOver.matrixFirstSection G (𝟙 _) U V (Units.val Qfull)
local notation "VQ" => CommGroupSchemeOver.matrixSecondSection G (𝟙 _) U V (Units.val Qfull)
local notation "UQi" => CommGroupSchemeOver.matrixFirstSection G' (𝟙 _) U' V' (Units.val Qi)
local notation "VQi" => CommGroupSchemeOver.matrixSecondSection G' (𝟙 _) U' V' (Units.val Qi)

include hA hB hred in
 theorem cyclicMiddleMatrixEqualInputOuter_classifier :
    classifierAlgHom R0 (JQ) = classifierAlgHom R0 (JQi) := by
  subst A'
  subst B'
  have hmark := outerMatrixNormalization_modThree hnm Qfull Qi hred hthree
  rw [hmark]

include hA hB hred hn in
 theorem cyclicMiddleMatrixEqualInputOuter_projected_first :
    (classifierProjectedSection R0 (JQ) UQ).val =
      (classifierProjectedSection R0 (JQi) UQi).val := by
  subst A'
  subst B'
  have hnb : (G).IsDrinfeldBasisOver n (𝟙 _) U V := by
    rw [hn]
    exact cyclicMiddleMatrixHigher_basis R0 W e d N he hd hu A B hb C
  have hn2 : 2≤n := by
    rw [hn]
    have := NeZero.pos N
    omega
  have ht := hnb.generators_pow_eq_one (G) (𝟙 _) hn2
  have hcol := outerMatrixNormalization_first (J) hnm Qfull Qi hred U V ht.1 ht.2
  have hmark := outerMatrixNormalization_modThree hnm Qfull Qi hred hthree
  rw [hmark, hcol]

include hA hB hred hn in
 theorem cyclicMiddleMatrixEqualInputOuter_projected_second :
    (classifierProjectedSection R0 (JQ) VQ).val =
      (classifierProjectedSection R0 (JQi) VQi).val := by
  subst A'
  subst B'
  have hnb : (G).IsDrinfeldBasisOver n (𝟙 _) U V := by
    rw [hn]
    exact cyclicMiddleMatrixHigher_basis R0 W e d N he hd hu A B hb C
  have hn2 : 2≤n := by
    rw [hn]
    have := NeZero.pos N
    omega
  have ht := hnb.generators_pow_eq_one (G) (𝟙 _) hn2
  have hcol := outerMatrixNormalization_second (J) hnm Qfull Qi hred U V ht.1 ht.2
  have hmark := outerMatrixNormalization_modThree hnm Qfull Qi hred hthree
  rw [hmark, hcol]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixEqualInputOuter_classifier
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixEqualInputOuter_projected_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixEqualInputOuter_projected_second
