import RequestProject.Vasiu.OriginalMarkedNativeComparisonUnique
import RequestProject.Vasiu.StandardModularLevelThreeMarkedCoefficientSections
import RequestProject.Vasiu.WeierstrassCubicProjectiveBaseChange

/-! Two actual Cartesian marked family maps into one native family coincide.
The comparison with the coefficient-pulled native model is constructed from
both actual Cartesian squares; no overlap isomorphism is supplied. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic
variable {R B : Type u} [CommRing R] [CommRing B]
    {X : Scheme.{u}} (M : MarkedPresentation R) (rho : R →+* B)
    (p : X ⟶ Spec (.of B)) (f : X ⟶ projectiveScheme M.curve)
    (H : IsPullback f p (structureMorphism M.curve) (Spec.map (CommRingCat.ofHom rho)))

def markedCartesianNativeIso : X ≅ projectiveScheme (M.map rho).curve :=
  H.isoPullback ≪≫ (projectiveCoefficient_isPullback M.curve rho).isoPullback.symm

@[reassoc] theorem markedCartesianNativeIso_coefficient :
    (markedCartesianNativeIso M rho p f H).hom ≫ projectiveCoefficientMap M.curve rho = f := by
  simp only [markedCartesianNativeIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    (projectiveCoefficient_isPullback M.curve rho).isoPullback_inv_fst,H.isoPullback_hom_fst]

@[reassoc] theorem markedCartesianNativeIso_over :
    (markedCartesianNativeIso M rho p f H).hom ≫ structureMorphism (M.map rho).curve = p := by
  change (markedCartesianNativeIso M rho p f H).hom ≫ structureMorphism (M.curve.map rho) = p
  simp only [markedCartesianNativeIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    (projectiveCoefficient_isPullback M.curve rho).isoPullback_inv_snd,H.isoPullback_hom_snd]

theorem markedCartesianNativeIso_section
    (s : Spec (.of B) ⟶ X) (hs : s ≫ p = 𝟙 _)
    (t : Spec (.of B) ⟶ projectiveScheme (M.map rho).curve)
    (ht : t ≫ structureMorphism (M.map rho).curve = 𝟙 _)
    (hst : s ≫ f = t ≫ projectiveCoefficientMap M.curve rho) :
    s ≫ (markedCartesianNativeIso M rho p f H).hom = t := by
  apply (projectiveCoefficient_isPullback M.curve rho).hom_ext
  · rw [Category.assoc,markedCartesianNativeIso_coefficient]
    exact hst
  · change (s ≫ (markedCartesianNativeIso M rho p f H).hom) ≫
      structureMorphism (M.map rho).curve = t ≫ structureMorphism (M.map rho).curve
    rw [Category.assoc,markedCartesianNativeIso_over,hs,ht]

include H in
theorem markedCartesianComparison_unique
    (g : X ⟶ projectiveScheme M.curve)
    (Hg : IsPullback g p (structureMorphism M.curve) (Spec.map (CommRingCat.ofHom rho)))
    (s0 s1 s2 : Spec (.of B) ⟶ X)
    (hs0 : s0 ≫ p = 𝟙 _) (hs1 : s1 ≫ p = 𝟙 _) (hs2 : s2 ≫ p = 𝟙 _)
    (hf0 : s0 ≫ f = Spec.map (CommRingCat.ofHom rho) ≫ yOriginSection M.curve)
    (hg0 : s0 ≫ g = Spec.map (CommRingCat.ofHom rho) ≫ yOriginSection M.curve)
    (hf1 : s1 ≫ f = Spec.map (CommRingCat.ofHom rho) ≫ M.firstSection)
    (hg1 : s1 ≫ g = Spec.map (CommRingCat.ofHom rho) ≫ M.firstSection)
    (hf2 : s2 ≫ f = Spec.map (CommRingCat.ofHom rho) ≫ M.secondSection)
    (hg2 : s2 ≫ g = Spec.map (CommRingCat.ofHom rho) ≫ M.secondSection) : f = g := by
  let e := markedCartesianNativeIso M rho p f H
  let d := markedCartesianNativeIso M rho p g Hg
  have h0 (k : X ⟶ projectiveScheme M.curve)
      (Hk : IsPullback k p (structureMorphism M.curve) (Spec.map (CommRingCat.ofHom rho)))
      (hk : s0 ≫ k = Spec.map (CommRingCat.ofHom rho) ≫ yOriginSection M.curve) :
      s0 ≫ (markedCartesianNativeIso M rho p k Hk).hom = yOriginSection (M.map rho).curve :=
    markedCartesianNativeIso_section M rho p k Hk s0 hs0 _
      (yOriginSection_over (M.map rho).curve)
      (hk.trans (yOriginSection_projectiveCoefficientMap M.curve rho).symm)
  have h1 (k : X ⟶ projectiveScheme M.curve)
      (Hk : IsPullback k p (structureMorphism M.curve) (Spec.map (CommRingCat.ofHom rho)))
      (hk : s1 ≫ k = Spec.map (CommRingCat.ofHom rho) ≫ M.firstSection) :
      s1 ≫ (markedCartesianNativeIso M rho p k Hk).hom = (M.map rho).firstSection :=
    markedCartesianNativeIso_section M rho p k Hk s1 hs1 _
      (affineAlgSection_over (M.map rho).curve _)
      (hk.trans (M.firstSection_coefficient rho).symm)
  have h2 (k : X ⟶ projectiveScheme M.curve)
      (Hk : IsPullback k p (structureMorphism M.curve) (Spec.map (CommRingCat.ofHom rho)))
      (hk : s2 ≫ k = Spec.map (CommRingCat.ofHom rho) ≫ M.secondSection) :
      s2 ≫ (markedCartesianNativeIso M rho p k Hk).hom = (M.map rho).secondSection :=
    markedCartesianNativeIso_section M rho p k Hk s2 hs2 _
      (affineAlgSection_over (M.map rho).curve _)
      (hk.trans (M.secondSection_coefficient rho).symm)
  have hed : e = d := markedNativeComparison_unique p s0 s1 s2 (M.map rho) e d
    (markedCartesianNativeIso_over M rho p f H) (markedCartesianNativeIso_over M rho p g Hg)
    (h0 f H hf0) (h0 g Hg hg0) (h1 f H hf1) (h1 g Hg hg1) (h2 f H hf2) (h2 g Hg hg2)
  have hhom := congrArg (fun z => z.hom ≫ projectiveCoefficientMap M.curve rho) hed
  exact (markedCartesianNativeIso_coefficient M rho p f H).symm.trans
    (hhom.trans (markedCartesianNativeIso_coefficient M rho p g Hg))

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.markedCartesianComparison_unique
