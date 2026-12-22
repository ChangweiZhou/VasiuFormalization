import RequestProject.Vasiu.RelativeTripleBaseChangeIso
import RequestProject.Vasiu.OriginalProductBaseChangeComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S T Y : Scheme.{u}} (p : X ⟶ S) (f : T ⟶ S) (a : Y ⟶ T)
  (e : pullback p f ≅ Y) (he : e.inv ≫ pullback.snd p f = a)

def originalTripleBaseChangeComparison :
    pullback (pullback.fst (pullback.fst p p ≫ p) p ≫ (pullback.fst p p ≫ p)) f ≅
      cubeOver a :=
  relativeFiberProductBaseChangeIso (pullback.fst p p ≫ p) p f ≪≫
    asIso (pullback.map (pullback.snd (pullback.fst p p ≫ p) f) (pullback.snd p f)
      (pullback.fst a a ≫ a) a (originalProductBaseChangeComparison p f a e he).hom
      e.hom (𝟙 _)
      (by simpa only [Category.comp_id,Category.assoc] using!
        (originalProductBaseChangeComparison_hom_structure p f a e he).symm)
      (by rw [Category.comp_id,← he,Iso.hom_inv_id_assoc]))

@[reassoc]
theorem originalTripleBaseChangeComparison_hom_fst :
    (originalTripleBaseChangeComparison p f a e he).hom ≫ pullback.fst _ _ =
      relativeFiberProductBaseChangeLeft (pullback.fst p p ≫ p) p f ≫
        (originalProductBaseChangeComparison p f a e he).hom := by
  simp [originalTripleBaseChangeComparison,Category.assoc,
    relativeFiberProductBaseChangeIso_hom_fst,relativeFiberProductBaseChangeIso_hom_fst_assoc]

@[reassoc]
theorem originalTripleBaseChangeComparison_hom_snd :
    (originalTripleBaseChangeComparison p f a e he).hom ≫ pullback.snd _ _ =
      relativeFiberProductBaseChangeRight (pullback.fst p p ≫ p) p f ≫ e.hom := by
  simp [originalTripleBaseChangeComparison,Category.assoc,
    relativeFiberProductBaseChangeIso_hom_snd,relativeFiberProductBaseChangeIso_hom_snd_assoc]

end VasiuICM
#print axioms VasiuICM.originalTripleBaseChangeComparison
#print axioms VasiuICM.originalTripleBaseChangeComparison_hom_fst
#print axioms VasiuICM.originalTripleBaseChangeComparison_hom_snd
