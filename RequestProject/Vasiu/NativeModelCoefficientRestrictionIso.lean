import RequestProject.Vasiu.WeierstrassCubicProjectiveBaseChange

/-! Restrict an actual original-family/native-model carrier iso along an
arbitrary coefficient map. The target is the native coefficient-changed
projective scheme, not an independently chosen replacement model. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open WeierstrassCubic
variable {R B : Type u} [CommRing R] [CommRing B]
  {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of R))
  (W : WeierstrassCurve R) (e : X ≅ projectiveScheme W)
  (he : e.hom ≫ structureMorphism W = p) (f : R →+* B)
include he

def nativeModelCoefficientRestrictionIso :
    pullback p (Spec.map (CommRingCat.ofHom f)) ≅ projectiveScheme (W.map f) :=
  asIso (pullback.map p (Spec.map (CommRingCat.ofHom f))
      (structureMorphism W) (Spec.map (CommRingCat.ofHom f))
      e.hom (𝟙 _) (𝟙 _) (by simpa using! he.symm) (by simp)) ≪≫
    (projectiveCoefficient_isPullback W f).isoPullback.symm

@[reassoc] theorem nativeModelCoefficientRestrictionIso_hom_coefficientMap :
    (nativeModelCoefficientRestrictionIso p W e he f).hom ≫ projectiveCoefficientMap W f =
      pullback.fst p (Spec.map (CommRingCat.ofHom f)) ≫ e.hom := by
  simp only [nativeModelCoefficientRestrictionIso,Iso.trans_hom,Iso.symm_hom,
    Category.assoc,(projectiveCoefficient_isPullback W f).isoPullback_inv_fst]
  simp [pullback.map]

@[reassoc] theorem nativeModelCoefficientRestrictionIso_over :
    (nativeModelCoefficientRestrictionIso p W e he f).hom ≫ structureMorphism (W.map f) =
      pullback.snd p (Spec.map (CommRingCat.ofHom f)) := by
  simp only [nativeModelCoefficientRestrictionIso,Iso.trans_hom,Iso.symm_hom,
    Category.assoc,(projectiveCoefficient_isPullback W f).isoPullback_inv_snd]
  simp [pullback.map]

/-- Every actual restricted section is preserved once its original two
projection readbacks are proved. This applies uniformly to origin, P and Q. -/
theorem nativeModelCoefficientRestrictionIso_section
    (s : Spec (CommRingCat.of B) ⟶ pullback p (Spec.map (CommRingCat.ofHom f)))
    (t : Spec (CommRingCat.of B) ⟶ projectiveScheme (W.map f))
    (hs : s ≫ pullback.snd p (Spec.map (CommRingCat.ofHom f)) = 𝟙 _)
    (ht : t ≫ structureMorphism (W.map f) = 𝟙 _)
    (hst : s ≫ pullback.fst p (Spec.map (CommRingCat.ofHom f)) ≫ e.hom =
      t ≫ projectiveCoefficientMap W f) :
    s ≫ (nativeModelCoefficientRestrictionIso p W e he f).hom = t := by
  apply (projectiveCoefficient_isPullback W f).hom_ext
  · rw [Category.assoc,nativeModelCoefficientRestrictionIso_hom_coefficientMap]
    exact hst
  · rw [Category.assoc,nativeModelCoefficientRestrictionIso_over,hs,ht]

end VasiuICM
#print axioms VasiuICM.nativeModelCoefficientRestrictionIso
#print axioms VasiuICM.nativeModelCoefficientRestrictionIso_section
