import RequestProject.Vasiu.OriginalMarkedClassifierImageOverHom

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The arbitrary weighted image has the literal normalized Over-hom value. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.OriginalMarkedFamily
open WeierstrassCubic
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
variable (M : OriginalMarkedFamily T)

theorem classifierNativeDegreeImage_overHom
    (G : CommGroupSchemeOver (Spec (CommRingCat.of T)))
    (f : G.overObj ⟶ M.family.toCommGroupSchemeOver.overObj) (d : ℕ)
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) G.hom) :
    schemeHomOverToOverHom (classifierNativeSection R0 M
      (G.cyclicDegreeImageSecond M.family.toCommGroupSchemeOver d f P)) =
      (((schemeHomOverToOverHom P)^d) ≫ f) ≫ (classifierNativeGroupIso R0 M).hom.hom.hom := by
  rw [classifierNativeSection_overHom]
  simp only [CommGroupSchemeOver.cyclicDegreeImageSecond,
    schemeHomOverToOverHom_overHomToSchemeHomOver]

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeDegreeImage_overHom
