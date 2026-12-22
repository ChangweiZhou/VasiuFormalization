import RequestProject.Vasiu.OriginalNativeCoefficientModelRestriction
import RequestProject.Vasiu.NativeModelCoefficientRestrictionSections
import RequestProject.Vasiu.SectionBaseChangeLiftIteration

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Direct ORIGINAL section readbacks for the coefficient-restricted native
model. The identity is literal original baseChange.one; the arbitrary-section
lemma also applies to both ordered original marking sections. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic
theorem sectionBaseChangeLift_originalOne {S T : Scheme.{u}}
    (A : AbelianSchemeCore S) (g : T ⟶ S) :
    sectionBaseChangeLift A.hom A.one A.one_hom g = (A.baseChange g).one := by
  apply pullback.hom_ext
  · rw [sectionBaseChangeLift_fst,A.baseChange_one_comp_fst]
  · rw [sectionBaseChangeLift_snd,A.baseChange_one_comp_snd]

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  {R B : Type u} [CommRing R] [CommRing B]
  (a : Spec (CommRingCat.of R) ⟶ S)
  (W : WeierstrassCurve R)
  (e : (A.baseChange a).carrier ≅ projectiveScheme W)
  (he : e.hom ≫ structureMorphism W = (A.baseChange a).hom)
  (f : R →+* B)

theorem originalNativeCoefficientModelRestrictionIso_section
    (s : S ⟶ A.carrier) (hs : s ≫ A.hom = 𝟙 S)
    (t : Spec (CommRingCat.of R) ⟶ projectiveScheme W)
    (t' : Spec (CommRingCat.of B) ⟶ projectiveScheme (W.map f))
    (ht' : t' ≫ structureMorphism (W.map f) = 𝟙 _)
    (hmodel : sectionBaseChangeLift A.hom s hs a ≫ e.hom = t)
    (hcoeff : t' ≫ projectiveCoefficientMap W f = Spec.map (CommRingCat.ofHom f) ≫ t) :
    sectionBaseChangeLift A.hom s hs (Spec.map (CommRingCat.ofHom f) ≫ a) ≫
      (A.originalNativeCoefficientModelRestrictionIso a W e he f).hom = t' := by
  dsimp only [originalNativeCoefficientModelRestrictionIso,Iso.trans_hom,Iso.symm_hom,
    iteratedBaseChangeCarrierIso]
  rw [← Category.assoc,sectionBaseChangeLift_iterated_inv]
  exact nativeModelCoefficientRestrictionIso_baseChanged_section
    (A.baseChange a).hom W e he f (sectionBaseChangeLift A.hom s hs a)
    (sectionBaseChangeLift_snd A.hom s hs a) t t' ht' hmodel hcoeff

theorem originalNativeCoefficientModelRestrictionIso_origin
    (hpoint : (A.baseChange a).one ≫ e.hom = yOriginSection W) :
    (A.baseChange (Spec.map (CommRingCat.ofHom f) ≫ a)).one ≫
      (A.originalNativeCoefficientModelRestrictionIso a W e he f).hom =
        yOriginSection (W.map f) := by
  dsimp only [originalNativeCoefficientModelRestrictionIso,Iso.trans_hom,Iso.symm_hom]
  rw [← Category.assoc,A.iteratedBaseChangeCarrierIso_one_inv,
    ← sectionBaseChangeLift_originalOne]
  exact nativeModelCoefficientRestrictionIso_origin (A.baseChange a).hom W e he f
    (A.baseChange a).one (A.baseChange a).one_hom hpoint

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalNativeCoefficientModelRestrictionIso_section
#print axioms VasiuICM.AbelianSchemeCore.originalNativeCoefficientModelRestrictionIso_origin
