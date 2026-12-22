import RequestProject.Vasiu.OriginalNativeModelSpecNormalization
import RequestProject.Vasiu.AbelianSchemeIteratedBaseChangeIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Retain the literal composite original coefficient map when normalizing
an affine local native presentation. This is the pointed direct-base-change
carrier needed by intrinsic marking transport. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem exists_direct_pointedNativeModel_over_section_spectrum
    {S T : Scheme.{u}} [IsAffine T] (A : AbelianSchemeCore S) (g : T ⟶ S)
    (hm : HasPointedNativeWeierstrassModel (A.baseChange g)) :
    ∃ (W : WeierstrassCurve Γ(T,⊤)) (hW : W.IsElliptic),
      ∃ e : (A.baseChange (T.isoSpec.inv ≫ g)).carrier ≅ WeierstrassCubic.projectiveScheme W,
        e.hom ≫ WeierstrassCubic.structureMorphism W =
          (A.baseChange (T.isoSpec.inv ≫ g)).hom ∧
        (A.baseChange (T.isoSpec.inv ≫ g)).one ≫ e.hom =
          WeierstrassCubic.yOriginSection W := by
  obtain ⟨W,hW,e,he,hp⟩ :=
    (A.baseChange g).exists_pointedNativeModel_over_section_spectrum hm
  let d := (A.iteratedBaseChangeCarrierIso g T.isoSpec.inv).symm ≪≫ e
  refine ⟨W,hW,d,?_,?_⟩
  · change ((A.iteratedBaseChangeCarrierIso g T.isoSpec.inv).inv ≫ e.hom) ≫ _ = _
    rw [Category.assoc,he,A.iteratedBaseChangeCarrierIso_inv_hom]
  · change (A.baseChange (T.isoSpec.inv ≫ g)).one ≫
      ((A.iteratedBaseChangeCarrierIso g T.isoSpec.inv).inv ≫ e.hom) = _
    rw [← Category.assoc,A.iteratedBaseChangeCarrierIso_one_inv,hp]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_direct_pointedNativeModel_over_section_spectrum
