import RequestProject.Vasiu.OriginalPointedNativeWeierstrassModel
import RequestProject.Vasiu.AbelianSchemeBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact normalization of an affine-base pointed native model to the
literal spectrum of its section ring. The same curve and original carrier
comparison are retained; no new presentation or group law is chosen. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {T : Scheme.{u}} [IsAffine T] (A : AbelianSchemeCore T)

def nativeModelSpecNormalizationIso
    (W : WeierstrassCurve Γ(T,⊤))
    (e : A.carrier ≅ WeierstrassCubic.projectiveScheme W) :
    (A.baseChange T.isoSpec.inv).carrier ≅ WeierstrassCubic.projectiveScheme W :=
  asIso (pullback.fst A.hom T.isoSpec.inv) ≪≫ e

@[reassoc] theorem nativeModelSpecNormalizationIso_over
    (W : WeierstrassCurve Γ(T,⊤))
    (e : A.carrier ≅ WeierstrassCubic.projectiveScheme W)
    (he : e.hom ≫ (WeierstrassCubic.structureMorphism W ≫ T.isoSpec.inv) = A.hom) :
    (A.nativeModelSpecNormalizationIso W e).hom ≫ WeierstrassCubic.structureMorphism W =
      (A.baseChange T.isoSpec.inv).hom := by
  apply (cancel_mono T.isoSpec.inv).1
  simp only [nativeModelSpecNormalizationIso,Iso.trans_hom,asIso_hom,Category.assoc,he]
  exact pullback.condition

@[reassoc] theorem nativeModelSpecNormalizationIso_point
    (W : WeierstrassCurve Γ(T,⊤))
    (e : A.carrier ≅ WeierstrassCubic.projectiveScheme W)
    (hp : A.one ≫ e.hom = T.toSpecΓ ≫ WeierstrassCubic.yOriginSection W) :
    (A.baseChange T.isoSpec.inv).one ≫ (A.nativeModelSpecNormalizationIso W e).hom =
      WeierstrassCubic.yOriginSection W := by
  simp only [nativeModelSpecNormalizationIso,Iso.trans_hom,asIso_hom]
  rw [← Category.assoc,A.baseChange_one_comp_fst T.isoSpec.inv,Category.assoc,hp]
  exact T.isoSpec_inv_toSpecΓ_assoc _

theorem exists_pointedNativeModel_over_section_spectrum
    (hm : HasPointedNativeWeierstrassModel A) :
    ∃ (W : WeierstrassCurve Γ(T,⊤)) (hW : W.IsElliptic),
      ∃ e : (A.baseChange T.isoSpec.inv).carrier ≅ WeierstrassCubic.projectiveScheme W,
        e.hom ≫ WeierstrassCubic.structureMorphism W = (A.baseChange T.isoSpec.inv).hom ∧
        (A.baseChange T.isoSpec.inv).one ≫ e.hom = WeierstrassCubic.yOriginSection W := by
  obtain ⟨W,hW,e,he,hp⟩ := hm
  exact ⟨W,hW,A.nativeModelSpecNormalizationIso W e,
    A.nativeModelSpecNormalizationIso_over W e he,
    A.nativeModelSpecNormalizationIso_point W e hp⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.nativeModelSpecNormalizationIso_over
#print axioms VasiuICM.AbelianSchemeCore.nativeModelSpecNormalizationIso_point
#print axioms VasiuICM.AbelianSchemeCore.exists_pointedNativeModel_over_section_spectrum
