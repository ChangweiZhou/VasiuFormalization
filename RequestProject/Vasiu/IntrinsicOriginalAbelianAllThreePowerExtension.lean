import RequestProject.Vasiu.OriginalFieldPointedNativeModel
import RequestProject.Vasiu.IntrinsicAllThreePowerExtensionFromNativeModel

/-! Actual DVR extension of the ORIGINAL relative-one abelian scheme over
the fraction field, from its full intrinsic bases at every finite 3-power
level. Its native model and group comparison are produced, not supplied.
This is a DVR theorem, not a higher-codimension healthy extension claim. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.AbelianSchemeCore
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K))) [SmoothOfRelativeDimension 1 A.hom]

theorem intrinsicAllThreePower_exists_abelianExtension
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hfull : ∀ n : ℕ, ∃ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) A.hom,
      A.toCommGroupSchemeOver.IsDrinfeldBasisOver (3^n) (𝟙 _) P Q) :
    ∃ M : AbelianSchemeCore (Spec (CommRingCat.of R)),
      SmoothOfRelativeDimension 1 M.hom ∧
      Nonempty (Grp.mk ((M.baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))).toCommGroupSchemeOver.overObj) ≅
          Grp.mk A.toCommGroupSchemeOver.overObj) := by
  obtain ⟨W,hW,e,he,hp⟩ := A.exists_field_pointed_native_weierstrass_model
  letI := hW
  exact intrinsicAllThreePower_exists_abelianExtension_of_pointedNativeModel
    R A W e he hp h2 h3 hfull

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.intrinsicAllThreePower_exists_abelianExtension
