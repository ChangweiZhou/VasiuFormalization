import RequestProject.Vasiu.ActualLocalizedGroupOverlapIso
import RequestProject.Vasiu.ActualLocalizedCanonicalNormalization

/-! Canonical-stage wrapper. Only the identity-index normalization is inserted;
the original full ring and original abelian scheme are literally unchanged. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open StandardModularUniversalProjectiveCurve TwoPatchGroupReflection
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (s : actualStageRing R i) (m : Under i)

theorem exists_actualLocalized_canonical_group_overlap_iso
    (G H : AbelianSchemeCore (Spec (.of (actualLocalizedStageRing R i s m))))
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s))))
    (qG : A.carrier ⟶ G.carrier) (qH : A.carrier ⟶ H.carrier)
    (rG : Readback A.toCommGroupSchemeOver G.toCommGroupSchemeOver
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i s m))) qG)
    (rH : Readback A.toCommGroupSchemeOver H.toCommGroupSchemeOver
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i s m))) qH)
    (HG : IsPullback qG A.hom G.hom
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i s m))))
    (HH : IsPullback qH A.hom H.hom
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i s m)))) :
    let k := actualLocalizedIdentityIndex R i m
    let G0 := canonicalLocalizedNormalizedModel R i s m G
    let H0 := canonicalLocalizedNormalizedModel R i s m H
    let rG0 := canonicalLocalizedNormalizedReadback R i s m G A qG rG
    let rH0 := canonicalLocalizedNormalizedReadback R i s m H A qH rH
    ∃ l : Under m.right,
      let b := actualLocalizedRefinedProjection R i s m k l
      let v := actualLocalizedFullToRefined R i s m k l
      let hw := (actualLocalizedFullToRefined_projection R i s m k l).symm
      let G' := G0.baseChange b
      let H' := H0.baseChange b
      let qG' := Readback.targetLiftOfEqMap rG0 v b hw
      let qH' := Readback.targetLiftOfEqMap rH0 v b hw
      ∃ e : G'.carrier ≅ H'.carrier,
        qG' ≫ e.hom = qH' ∧ qH' ≫ e.inv = qG' ∧
        ∃ ho : e.hom ≫ H'.hom = G'.hom,
          G'.one ≫ e.hom = H'.one ∧
          G'.inv ≫ e.hom = e.hom ≫ H'.inv ∧
          G'.mul ≫ e.hom = pullback.map G'.hom G'.hom H'.hom H'.hom
            e.hom e.hom (𝟙 _) (by simpa using! ho.symm) (by simpa using! ho.symm) ≫ H'.mul := by
  exact exists_actualLocalized_group_overlap_iso R i s m (actualLocalizedIdentityIndex R i m)
    (canonicalLocalizedNormalizedModel R i s m G)
    (canonicalLocalizedNormalizedModel R i s m H) A
    (canonicalLocalizedNormalizedReadbackMap R i s m G A qG rG)
    (canonicalLocalizedNormalizedReadbackMap R i s m H A qH rH)
    (canonicalLocalizedNormalizedReadback R i s m G A qG rG)
    (canonicalLocalizedNormalizedReadback R i s m H A qH rH)
    (canonicalLocalizedNormalizedReadback_cartesian R i s m G A qG rG HG)
    (canonicalLocalizedNormalizedReadback_cartesian R i s m H A qH rH HH)

end VasiuICM
#print axioms VasiuICM.exists_actualLocalized_canonical_group_overlap_iso
