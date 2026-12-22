import RequestProject.Vasiu.RelativeProductBaseChangeIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual carrier comparison induces the actual relative-product
comparison; both projections land in the ORIGINAL carrier. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S T Y : Scheme.{u}} (p : X ⟶ S) (f : T ⟶ S) (a : Y ⟶ T)
  (e : pullback p f ≅ Y) (he : e.inv ≫ pullback.snd p f = a)

def originalProductBaseChangeComparison :
    pullback (pullback.fst p p ≫ p) f ≅ pullback a a :=
  relativeProductBaseChangeIso p f ≪≫
    asIso (pullback.map (pullback.snd p f) (pullback.snd p f) a a
      e.hom e.hom (𝟙 T)
      (by rw [Category.comp_id,← he,Iso.hom_inv_id_assoc])
      (by rw [Category.comp_id,← he,Iso.hom_inv_id_assoc]))

@[reassoc]
theorem originalProductBaseChangeComparison_hom_fst :
    (originalProductBaseChangeComparison p f a e he).hom ≫ pullback.fst a a =
      relativeProductBaseChangeLeft p f ≫ e.hom := by
  simp [originalProductBaseChangeComparison,relativeProductBaseChangeIso,
    relativeProductBaseChangeHom]

@[reassoc]
theorem originalProductBaseChangeComparison_hom_snd :
    (originalProductBaseChangeComparison p f a e he).hom ≫ pullback.snd a a =
      relativeProductBaseChangeRight p f ≫ e.hom := by
  simp [originalProductBaseChangeComparison,relativeProductBaseChangeIso,
    relativeProductBaseChangeHom]

@[reassoc]
theorem originalProductBaseChangeComparison_hom_structure :
    (originalProductBaseChangeComparison p f a e he).hom ≫ pullback.fst a a ≫ a =
      pullback.snd _ _ := by
  rw [originalProductBaseChangeComparison_hom_fst_assoc,← he]
  simp [relativeProductBaseChangeLeft,Category.assoc]

end VasiuICM
#print axioms VasiuICM.originalProductBaseChangeComparison
#print axioms VasiuICM.originalProductBaseChangeComparison_hom_fst
#print axioms VasiuICM.originalProductBaseChangeComparison_hom_snd
#print axioms VasiuICM.originalProductBaseChangeComparison_hom_structure
