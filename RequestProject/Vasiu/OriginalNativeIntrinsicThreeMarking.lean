import RequestProject.Vasiu.OriginalPointedDrinfeldBasisTransport
import RequestProject.Vasiu.SeparatedOfOverBaseCarrierIso
import RequestProject.Vasiu.WeierstrassCubicIntrinsicThreeMarking

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual original basis sections give native affine marking coordinates
under an actual pointed native cubic comparison. No basis for the native
law or group-law comparison is assumed. Presentation production and base
normalization remain separate inputs to this narrow consumer. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic VasiuFLT.ModularCurve
variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

theorem exists_nativeAffineCoordinates_of_originalIntrinsicThreeBasis
    (W : WeierstrassCurve R) [W.IsElliptic]
    (e : A.carrier ≅ projectiveScheme W)
    (he : e.hom ≫ structureMorphism W = A.hom)
    (hpoint : A.one ≫ e.hom = yOriginSection W)
    (h3 : IsUnit (3 : R))
    (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q) :
    ∃ f g : AffineCoordinateRing W →ₐ[R] R,
      (affineGroupSection W f).1 = P.1 ≫ e.hom ∧
      (affineGroupSection W g).1 = Q.1 ≫ e.hom ∧
      IsLevelPStructure W 3 (affineCoordinateMarking W f g) := by
  let H := projectiveCommGroupScheme W
  letI : IsSeparated H.hom := isSeparated_of_overBase_carrierIso A.hom H.hom e he
  have heH : e.hom ≫ H.hom = A.hom := he
  let P' : SchemeHomOver (𝟙 (Spec (.of R))) H.hom :=
    ⟨P.1 ≫ e.hom,by rw [Category.assoc,heH,P.2]⟩
  let Q' : SchemeHomOver (𝟙 (Spec (.of R))) H.hom :=
    ⟨Q.1 ≫ e.hom,by rw [Category.assoc,heH,Q.2]⟩
  have hb' : H.IsDrinfeldBasisOver 3 (𝟙 _) P' Q' :=
    (A.isDrinfeldBasisOver_pointedIso_iff H e he hpoint 3 (𝟙 _) P Q).mpr hb
  obtain ⟨f,g,hf,hg,hL⟩ := exists_affineCoordinates_of_intrinsicThreeBasis W h3 P' Q' hb'
  exact ⟨f,g,congrArg Subtype.val hf,congrArg Subtype.val hg,hL⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_nativeAffineCoordinates_of_originalIntrinsicThreeBasis
