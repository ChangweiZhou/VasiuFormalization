import RequestProject.Vasiu.OriginalMarkedClassifierNativeSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Whole-subtype construction and opaque value readback for native normalization. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open WeierstrassCubic
variable (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T)

theorem classifierNativeSection_constructor
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom) :
    classifierNativeSection R M U =
      (⟨U.val ≫ (classifierNativeIso R M).hom, by
        change (U.val ≫ (classifierNativeIso R M).hom) ≫ structureMorphism _ = 𝟙 _
        rw [Category.assoc,classifierNativeIso_over,U.property]⟩ :
        SchemeHomOver (𝟙 (Spec (.of T))) (projectiveCommGroupScheme (classifierNativeCurve R M)).hom) := rfl

theorem classifierNativeSection_val
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom) :
    (classifierNativeSection R M U).val = U.val ≫ (classifierNativeIso R M).hom :=
  congrArg Subtype.val (classifierNativeSection_constructor R M U)

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeSection_val
