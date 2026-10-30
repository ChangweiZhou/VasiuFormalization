import RequestProject.Vasiu.NativeCyclicNestedDegreeQuotientData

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

def cyclicNestedDegreeFirstHom : (projectiveCommGroupScheme W).overObj ⟶
    (projectiveCommGroupScheme (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb)).overObj :=
  nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb ≫
    (classifierNativeGroupIso R0 (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)).hom.hom.hom

instance cyclicNestedDegreeFirstHom_isMonHom :
    IsMonHom (cyclicNestedDegreeFirstHom R0 W e d N he hu A B hb) := by
  unfold cyclicNestedDegreeFirstHom
  infer_instance

theorem cyclicNestedDegreeFirstHom_left :
    (cyclicNestedDegreeFirstHom R0 W e d N he hu A B hb).left =
      (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb).left ≫
        (classifierNativeIso R0 (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)).hom := by
  unfold cyclicNestedDegreeFirstHom
  rw [Over.comp_left,classifierNativeGroupIso_hom_left]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeFirstHom_left
