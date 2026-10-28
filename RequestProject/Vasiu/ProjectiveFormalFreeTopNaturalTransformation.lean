import RequestProject.Vasiu.ProjectiveFormalFreeHomologyOpcyclesFunctor

/-! Canonical top-class projection under an actual natural transformation
of coefficient functors. Only the source functor preserves homology. This
is the representative identity needed for tensor-to-completion, without
assuming completion exact on arbitrary modules. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable {A B : Type u} [CommRing A] [CommRing B]
variable (S : ShortComplex (ModuleCat.{u} A))
variable (F G : ModuleCat.{u} A ⥤ ModuleCat.{u} B)
variable [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [F.PreservesHomology]

private theorem preservedHomologyIso_inv_opcycles :
    (S.mapHomologyIso F).inv ≫ (S.map F).homologyι =
      F.map S.homologyι ≫ (S.mapOpcyclesIso F).inv := by
  apply (cancel_mono (S.mapOpcyclesIso F).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← preservedHomologyIso_opcycles_square]
  simp

private theorem preservedOpcyclesIso_inv_projection :
    F.map S.pOpcycles ≫ (S.mapOpcyclesIso F).inv = (S.map F).pOpcycles := by
  apply (cancel_mono (S.mapOpcyclesIso F).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact (preservedOpcyclesIso_projection_square S F).symm

/-- The source is the actual image of the original quotient projection,
transported by the native homology preservation isomorphism. -/
theorem topClassProjection_naturalTransformation
    (τ : F ⟶ G) (hg : S.g = 0) :
    F.map (S.pOpcycles ≫ (S.asIsoHomologyι hg).inv) ≫
      (S.mapHomologyIso F).inv ≫
      ShortComplex.homologyMap (S.mapNatTrans τ) ≫ (S.map G).homologyι =
    τ.app S.X₂ ≫ (S.map G).pOpcycles := by
  rw [F.map_comp]
  rw [ShortComplex.homologyι_naturality]
  rw [← Category.assoc (S.mapHomologyIso F).inv,
    preservedHomologyIso_inv_opcycles]
  have he : F.map (S.asIsoHomologyι hg).inv ≫ F.map S.homologyι = 𝟙 _ := by
    change F.map (S.asIsoHomologyι hg).inv ≫ F.map (S.asIsoHomologyι hg).hom = _
    rw [← F.map_comp,Iso.inv_hom_id,F.map_id]
  simp only [Category.assoc]
  rw [← Category.assoc (F.map (S.asIsoHomologyι hg).inv),he,Category.id_comp]
  rw [← Category.assoc,preservedOpcyclesIso_inv_projection,
    ShortComplex.p_opcyclesMap]
  rfl

end VasiuICM
#print axioms VasiuICM.topClassProjection_naturalTransformation
