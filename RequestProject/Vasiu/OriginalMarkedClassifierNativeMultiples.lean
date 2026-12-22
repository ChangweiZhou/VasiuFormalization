import RequestProject.Vasiu.OriginalMarkedClassifierNativeSections
import RequestProject.Vasiu.PointedNativeSectionProjectionArithmetic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal scalar readback for arbitrary normalized classifier sections. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open WeierstrassCubic
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
variable (M : OriginalMarkedFamily T)

theorem classifierNativeSection_nsmul (k : ℕ)
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) M.family.hom) :
    classifierNativeSection R0 M
      (M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) k P) =
    (projectiveCommGroupScheme (classifierNativeCurve R0 M)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) k (classifierNativeSection R0 M P) := by
  let H := projectiveCommGroupScheme (classifierNativeCurve R0 M)
  letI : IsProper H.hom := structureMorphism_isProper _
  letI : IsSeparated H.hom := inferInstance
  apply Subtype.ext
  rw [CommGroupSchemeOver.native_nsmul_val]
  change (M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) k P).val ≫
    (classifierNativeIso R0 M).hom =
      (P.val ≫ (classifierNativeIso R0 M).hom) ≫ H.mulByN k
  rw [CommGroupSchemeOver.native_nsmul_val,Category.assoc,Category.assoc]
  exact congrArg (fun a => P.val ≫ a)
    (M.family.pointedMorphism_mulByN H (classifierNativeIso R0 M).hom
      (classifierNativeIso_over R0 M) (classifierNativeIso_origin R0 M) k)

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeSection_nsmul
