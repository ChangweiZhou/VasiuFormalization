import RequestProject.Vasiu.NativeCyclicMiddleMatrixQuotientData

/-! The actual first quotient map followed by its new-classifier native
normalization. This is the literal first leg of the nested composite. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

def cyclicMiddleMatrixFirstHom : (projectiveCommGroupScheme W).overObj ⟶
    (projectiveCommGroupScheme (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C)).overObj :=
  nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb ≫
    (classifierNativeGroupIso R0 (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C)).hom.hom.hom

instance cyclicMiddleMatrixFirstHom_isMonHom :
    IsMonHom (cyclicMiddleMatrixFirstHom R0 W e d N he hu A B hb C) := by
  unfold cyclicMiddleMatrixFirstHom
  infer_instance

theorem cyclicMiddleMatrixFirstHom_left :
    (cyclicMiddleMatrixFirstHom R0 W e d N he hu A B hb C).left =
      (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb).left ≫
        (classifierNativeIso R0 (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C)).hom := by
  unfold cyclicMiddleMatrixFirstHom
  rw [Over.comp_left,classifierNativeGroupIso_hom_left]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixFirstHom_left
