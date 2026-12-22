import RequestProject.Vasiu.NativeModelCoefficientRestrictionIso
import RequestProject.Vasiu.AbelianSchemeIteratedBaseChangeIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The coefficient-changed native model is identified with the DIRECT
original basechange, not just with an iterated replacement carrier. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  {R B : Type u} [CommRing R] [CommRing B]
  (a : Spec (CommRingCat.of R) ⟶ S)
  (W : WeierstrassCurve R)
  (e : (A.baseChange a).carrier ≅ projectiveScheme W)
  (he : e.hom ≫ structureMorphism W = (A.baseChange a).hom)
  (f : R →+* B)
include he

def originalNativeCoefficientModelRestrictionIso :
    (A.baseChange (Spec.map (CommRingCat.ofHom f) ≫ a)).carrier ≅ projectiveScheme (W.map f) :=
  (A.iteratedBaseChangeCarrierIso a (Spec.map (CommRingCat.ofHom f))).symm ≪≫
    nativeModelCoefficientRestrictionIso (A.baseChange a).hom W e he f

@[reassoc] theorem originalNativeCoefficientModelRestrictionIso_over :
    (A.originalNativeCoefficientModelRestrictionIso a W e he f).hom ≫
        structureMorphism (W.map f) =
      (A.baseChange (Spec.map (CommRingCat.ofHom f) ≫ a)).hom := by
  dsimp only [originalNativeCoefficientModelRestrictionIso,Iso.trans_hom,Iso.symm_hom]
  rw [Category.assoc,nativeModelCoefficientRestrictionIso_over]
  exact A.iteratedBaseChangeCarrierIso_inv_hom a (Spec.map (CommRingCat.ofHom f))

@[reassoc] theorem originalNativeCoefficientModelRestrictionIso_coefficient :
    (A.originalNativeCoefficientModelRestrictionIso a W e he f).hom ≫
        projectiveCoefficientMap W f =
      (A.iteratedBaseChangeCarrierIso a (Spec.map (CommRingCat.ofHom f))).inv ≫
        pullback.fst (A.baseChange a).hom (Spec.map (CommRingCat.ofHom f)) ≫ e.hom := by
  dsimp only [originalNativeCoefficientModelRestrictionIso,Iso.trans_hom,Iso.symm_hom]
  rw [Category.assoc,nativeModelCoefficientRestrictionIso_hom_coefficientMap]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalNativeCoefficientModelRestrictionIso
#print axioms VasiuICM.AbelianSchemeCore.originalNativeCoefficientModelRestrictionIso_over
