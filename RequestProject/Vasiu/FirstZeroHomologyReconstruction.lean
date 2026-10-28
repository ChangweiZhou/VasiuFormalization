import RequestProject.Vasiu.FirstZeroHomologyNaturalTransformation

/-! Recover a canonical completed cocycle isomorphism from the ACTUAL
homology map of a natural transformation. G is not assumed exact. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable {R T : Type u} [CommRing R] [CommRing T]
variable (S : ShortComplex (ModuleCat.{u} R)) (hf : S.f = 0)
variable (F G : ModuleCat.{u} R ⥤ ModuleCat.{u} T)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesHomology] [F.PreservesEpimorphisms]
variable (τ : F ⟶ G) (A : ModuleCat.{u} R) (e : A ≅ S.homology)
variable [IsIso (τ.app A)] [IsIso (ShortComplex.homologyMap (S.mapNatTrans τ))]

def firstZeroHomologyReconstructionIso : G.obj A ≅ (S.map G).homology :=
  (asIso (τ.app A)).symm ≪≫ F.mapIso e ≪≫ (S.mapHomologyIso F).symm ≪≫
    asIso (ShortComplex.homologyMap (S.mapNatTrans τ))

theorem firstZeroHomologyReconstruction_inclusion
    (hfF : (S.map F).f = 0) (hfG : (S.map G).f = 0) :
    (firstZeroHomologyReconstructionIso S F G τ A e).hom ≫
      firstZeroHomologyInclusion (S.map G) hfG =
    G.map (e.hom ≫ firstZeroHomologyInclusion S hf) := by
  dsimp only [firstZeroHomologyReconstructionIso, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  rw [firstZeroHomologyInclusion_naturality _ hfF hfG,
    reassoc_of% (firstZeroHomologyInclusion_map S hf F hfF)]
  rw [← F.map_comp_assoc]
  change (asIso (τ.app A)).inv ≫ F.map (e.hom ≫ firstZeroHomologyInclusion S hf) ≫ τ.app S.X₂ = _
  rw [τ.naturality]
  simp

end VasiuICM
#print axioms VasiuICM.firstZeroHomologyReconstructionIso
#print axioms VasiuICM.firstZeroHomologyReconstruction_inclusion
