import RequestProject.Vasiu.GroupIdentityDifferentialEndpointRefinement

/-! Compatibility of the fixed-carrier target normalization. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace VasiuICM

/-- Solve an isomorphism square before specializing its objects and maps. -/
theorem mapIso_symm_square
    {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B : C} {P Q : D}
    (eB : A ≅ B) (eC : P ≅ Q)
    (H : F.obj B ≅ Q) (K : F.obj A ≅ P)
    (h : F.mapIso eB ≪≫ H = K ≪≫ eC) :
    F.mapIso eB.symm ≪≫ K = H ≪≫ eC.symm := by
  rw [F.mapIso_symm]
  apply Iso.ext
  change (F.mapIso eB).inv ≫ K.hom = H.hom ≫ eC.inv
  apply (F.mapIso eB).inv_comp_eq.mpr
  rw [← Category.assoc]
  exact eC.eq_comp_inv.mpr (congrArg Iso.hom h).symm

end VasiuICM

namespace GoodReductionJacobian.RelativeGroupLaw
open Scheme.Modules VasiuICM.ModulePullbackCoherence

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g) [SmoothOfRelativeDimension 1 g]

/-- The target correction from base pullback to a pullback of one fixed
sheaf on the carrier is itself canonically compatible with refinement. -/
theorem identityPullbackTarget_refinement
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g) :
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap B C)))).mapIso
        (endpoint a.1 g (Spec.map (CommRingCat.ofHom (algebraMap R B)))
          a.2 LG.identityDifferentials).symm ≪≫
      (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1).app
        ((pullback g).obj LG.identityDifferentials) =
    endpoint (Spec.map (CommRingCat.ofHom (algebraMap B C)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B)))
        (Spec.map (CommRingCat.ofHom (algebraMap R C)))
        AnthropicKaehlerComparison.specMap_algebraMap_comp LG.identityDifferentials ≪≫
      (endpoint (refinedTranslationPoint (C := C) a).1 g
        (Spec.map (CommRingCat.ofHom (algebraMap R C)))
        (refinedTranslationPoint (C := C) a).2 LG.identityDifferentials).symm := by
  let F := pullback (Spec.map (CommRingCat.ofHom (algebraMap B C)))
  let eB := endpoint a.1 g (Spec.map (CommRingCat.ofHom (algebraMap R B)))
    a.2 LG.identityDifferentials
  let eC := endpoint (refinedTranslationPoint (C := C) a).1 g
    (Spec.map (CommRingCat.ofHom (algebraMap R C)))
    (refinedTranslationPoint (C := C) a).2 LG.identityDifferentials
  have he := endpoint_assoc_congr
    (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1 g
    (Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (Spec.map (CommRingCat.ofHom (algebraMap R C)))
    a.2 (refinedTranslationPoint (C := C) a).2
    AnthropicKaehlerComparison.specMap_algebraMap_comp LG.identityDifferentials
  exact VasiuICM.mapIso_symm_square F eB eC
    (endpoint (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R C)))
      AnthropicKaehlerComparison.specMap_algebraMap_comp LG.identityDifferentials)
    ((pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1).app
      ((pullback g).obj LG.identityDifferentials)) he


end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.identityPullbackTarget_refinement
