import RequestProject.Vasiu.FirstZeroHomologyInclusion

/-! First-zero representative criterion for the ACTUAL homology map of a
natural transformation. Only F preserves homology; G is not assumed exact.
The comparison e must satisfy the explicit canonical inclusion square. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable {R T : Type u} [CommRing R] [CommRing T]

theorem firstZeroHomology_naturalTransformation_square
    (S : ShortComplex (ModuleCat.{u} R)) (hf : S.f = 0)
    (F G : ModuleCat.{u} R ⥤ ModuleCat.{u} T)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [F.PreservesHomology] [F.PreservesEpimorphisms]
    (τ : F ⟶ G) (hfF : (S.map F).f = 0) (hfG : (S.map G).f = 0)
    (e : G.obj S.homology ≅ (S.map G).homology)
    (he : e.hom ≫ firstZeroHomologyInclusion (S.map G) hfG =
      G.map (firstZeroHomologyInclusion S hf)) :
    (S.mapHomologyIso F).inv ≫ ShortComplex.homologyMap (S.mapNatTrans τ) =
      τ.app S.homology ≫ e.hom := by
  apply (cancel_mono (firstZeroHomologyInclusion (S.map G) hfG)).mp
  rw [Category.assoc, firstZeroHomologyInclusion_naturality _ hfF hfG,
    ← Category.assoc, firstZeroHomologyInclusion_map S hf F hfF,
    Category.assoc, he]
  exact τ.naturality (firstZeroHomologyInclusion S hf)

end VasiuICM
#print axioms VasiuICM.firstZeroHomology_naturalTransformation_square
