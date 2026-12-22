import RequestProject.Vasiu.GroupIdentityDifferentialSourceEndpointRefinement
import RequestProject.Vasiu.GroupIdentityDifferentialRawTargetEndpointRefinement

/-! Normalization of the canonical identity-fibre target under affine refinement. -/

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw
open Scheme.Modules VasiuICM.ModulePullbackCoherence

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g)

/-- The normalized identity-fibre endpoint commutes with affine refinement. -/
theorem identityTargetEndpointIso_refinement :
    LG.evaluatedTranslationTargetRefinementIso (B := B) (C := C) ≪≫
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap B C)))).mapIso
        (LG.identityTargetEndpointIso (B := B)) ≪≫
      endpoint (Spec.map (CommRingCat.ofHom (algebraMap B C)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B)))
        (Spec.map (CommRingCat.ofHom (algebraMap R C)))
        AnthropicKaehlerComparison.specMap_algebraMap_comp LG.identityDifferentials =
    LG.identityTargetEndpointIso (B := C) := by
  let h := Spec.map (CommRingCat.ofHom (algebraMap B C))
  let bB := Spec.map (CommRingCat.ofHom (algebraMap R B))
  let bC := Spec.map (CommRingCat.ofHom (algebraMap R C))
  let F := pullback h
  let eB := (pullbackComp bB LG.identitySection).app g.kaehler
  let eC := (pullbackComp bC LG.identitySection).app g.kaehler
  let H := endpoint h bB bC AnthropicKaehlerComparison.specMap_algebraMap_comp
    LG.identityDifferentials
  let Hraw := endpoint h (bB ≫ LG.identitySection) (bC ≫ LG.identitySection)
    (by
      rw [← Category.assoc]
      exact congrArg (fun k => k ≫ LG.identitySection)
        AnthropicKaehlerComparison.specMap_algebraMap_comp) g.kaehler
  have hassoc : F.mapIso eB ≪≫ Hraw = H ≪≫ eC :=
    endpoint_assoc h bB LG.identitySection bC
      AnthropicKaehlerComparison.specMap_algebraMap_comp g.kaehler
  have hc : (F.mapIso eB).symm ≪≫ H = Hraw ≪≫ eC.symm := by
    apply Iso.ext
    apply (F.mapIso eB).inv_comp_eq.mpr
    change H.hom = (F.mapIso eB).hom ≫ Hraw.hom ≫ eC.inv
    rw [← Category.assoc]
    exact eC.eq_comp_inv.mpr (congrArg Iso.hom hassoc).symm
  have hr := LG.identityRawTargetEndpointIso_refinement (B := B) (C := C)
  change LG.evaluatedTranslationTargetRefinementIso (B := B) (C := C) ≪≫
      F.mapIso (LG.identityRawTargetEndpointIso (B := B) ≪≫ eB.symm) ≪≫ H =
    LG.identityRawTargetEndpointIso (B := C) ≪≫ eC.symm
  rw [F.mapIso_trans, F.mapIso_symm]
  simp only [Iso.trans_assoc]
  rw [hc]
  simpa only [Iso.trans_assoc] using! congrArg (fun E => E ≪≫ eC.symm) hr


end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.identityTargetEndpointIso_refinement
