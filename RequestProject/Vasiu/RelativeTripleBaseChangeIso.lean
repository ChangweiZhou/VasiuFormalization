import RequestProject.Vasiu.RelativeFiberProductBaseChangeIso
import RequestProject.Vasiu.RelativeProductBaseChangeIso
import RequestProject.Crystalline.GroupSchemeOver

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S T : Scheme.{u}} (p : X ⟶ S) (f : T ⟶ S)

def relativeTripleBaseChangeIso :
    pullback (pullback.fst (pullback.fst p p ≫ p) p ≫ (pullback.fst p p ≫ p)) f ≅
      cubeOver (pullback.snd p f) :=
  relativeFiberProductBaseChangeIso (pullback.fst p p ≫ p) p f ≪≫
    asIso (pullback.map (pullback.snd (pullback.fst p p ≫ p) f) (pullback.snd p f)
      (pullback.fst (pullback.snd p f) (pullback.snd p f) ≫ pullback.snd p f)
      (pullback.snd p f) (relativeProductBaseChangeIso p f).hom (𝟙 _) (𝟙 _)
      (by simpa only [Category.comp_id,Category.assoc] using!
        (relativeProductBaseChangeIso_hom_fst_snd p f).symm)
      (by simp))

@[reassoc]
theorem relativeTripleBaseChangeIso_hom_fst :
    (relativeTripleBaseChangeIso p f).hom ≫ pullback.fst _ _ =
      relativeFiberProductBaseChangeLeft (pullback.fst p p ≫ p) p f ≫
        (relativeProductBaseChangeIso p f).hom := by
  simp [relativeTripleBaseChangeIso,Category.assoc,
    relativeFiberProductBaseChangeIso_hom_fst,relativeFiberProductBaseChangeIso_hom_fst_assoc]

@[reassoc]
theorem relativeTripleBaseChangeIso_hom_snd :
    (relativeTripleBaseChangeIso p f).hom ≫ pullback.snd _ _ =
      relativeFiberProductBaseChangeRight (pullback.fst p p ≫ p) p f := by
  simp [relativeTripleBaseChangeIso,Category.assoc,
    relativeFiberProductBaseChangeIso_hom_snd]

end VasiuICM
#print axioms VasiuICM.relativeTripleBaseChangeIso
#print axioms VasiuICM.relativeTripleBaseChangeIso_hom_fst
#print axioms VasiuICM.relativeTripleBaseChangeIso_hom_snd
