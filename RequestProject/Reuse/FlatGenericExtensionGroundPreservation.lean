import RequestProject.Reuse.FlatDomainStalkGenericMorphismUniqueness

/-! Ground preservation follows from generic uniqueness. No independent
ground-square premise is needed for each chosen affine-local extension. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM

theorem flatGenericExtension_respects_ground
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {Y Z : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of O)) [Flat fY]
    (hdom : ∀ y : Y, IsDomain (Y.presheaf.stalk y))
    (fZ : Z ⟶ Spec (CommRingCat.of O))
    (u : pullback fY
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) ⟶ Z)
    (hu : u ≫ fZ = pullback.snd fY
        (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))
    (w : Y ⟶ Z)
    (hw : pullback.fst fY
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) ≫ w = u) :
    w ≫ fZ = fY := by
  apply flatDomainStalk_hom_eq_of_generic_eq fY hdom
  rw [← Category.assoc, hw, hu]
  exact pullback.condition.symm

end VasiuICM
#print axioms VasiuICM.flatGenericExtension_respects_ground
