import RequestProject.Vasiu.ProjectiveFormalFreeCompletedHomologyEvaluation

/-! Exact-functor compatibility of the native homology inclusion and
opcycles projection. These are the representative squares needed to
compare completed scalar restriction with actual top quotients. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable {A R : Type u} [CommRing A] [CommRing R]
variable (S : ShortComplex (ModuleCat.{u} A))
variable (F : ModuleCat.{u} A ⥤ ModuleCat.{u} R)
variable [F.PreservesZeroMorphisms] [F.PreservesHomology]

theorem preservedHomologyIso_opcycles_square :
    (S.mapHomologyIso F).hom ≫ F.map S.homologyι =
      (S.map F).homologyι ≫ (S.mapOpcyclesIso F).hom := by
  let h := S.homologyData.right
  rw [← ShortComplex.mapHomologyIso'_eq_mapHomologyIso S F,
    h.mapHomologyIso'_eq F,h.mapOpcyclesIso_eq F]
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc]
  rw [← F.map_comp,ShortComplex.RightHomologyData.homologyIso_inv_comp_homologyι
    (S := S) h,F.map_comp]
  rw [← Category.assoc]
  change ((h.map F).homologyIso.hom ≫ (h.map F).ι) ≫ F.map h.opcyclesIso.inv = _
  rw [ShortComplex.RightHomologyData.homologyIso_hom_comp_ι (S := S.map F) (h.map F),
    Category.assoc]

theorem preservedOpcyclesIso_projection_square :
    (S.map F).pOpcycles ≫ (S.mapOpcyclesIso F).hom = F.map S.pOpcycles := by
  exact ShortComplex.RightHomologyData.pOpcycles_comp_opcyclesIso_hom
    (S.rightHomologyData.map F)

end VasiuICM
#print axioms VasiuICM.preservedHomologyIso_opcycles_square
#print axioms VasiuICM.preservedOpcyclesIso_projection_square
