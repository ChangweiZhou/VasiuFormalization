import RequestProject.Vasiu.ActualLocalizedIdentityRefinement
import RequestProject.Vasiu.ActualLocalizedGroupOverlapIso

/-! Typed canonical identity-index normalization. The base equation is exposed
before any target-lift applications, preventing repeated expansion of Spec.mapIso. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open StandardModularUniversalProjectiveCurve TwoPatchGroupReflection
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (s : actualStageRing R i) (m : Under i)

def canonicalLocalizedNormalizationMap :
    Spec (.of (actualLocalizedLaterRing R i s m (actualLocalizedIdentityIndex R i m))) ⟶
      Spec (.of (actualLocalizedStageRing R i s m)) :=
  (actualLocalizedIdentitySpecIso R i s m).hom

theorem canonicalLocalizedNormalization_full :
    actualLocalizedFullProjection R i s m (actualLocalizedIdentityIndex R i m) ≫
      canonicalLocalizedNormalizationMap R i s m =
    Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i s m)) := by
  exact actualLocalizedIdentitySpecIso_full R i s m

def canonicalLocalizedNormalizedModel
    (G : AbelianSchemeCore (Spec (.of (actualLocalizedStageRing R i s m)))) :
    AbelianSchemeCore
      (Spec (.of (actualLocalizedLaterRing R i s m (actualLocalizedIdentityIndex R i m)))) :=
  G.baseChange (canonicalLocalizedNormalizationMap R i s m)

variable (G : AbelianSchemeCore (Spec (.of (actualLocalizedStageRing R i s m))))
  (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s))))
  (q : A.carrier ⟶ G.carrier)
  (r : Readback A.toCommGroupSchemeOver G.toCommGroupSchemeOver
    (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i s m))) q)

def canonicalLocalizedNormalizedReadbackMap :
    A.carrier ⟶ (canonicalLocalizedNormalizedModel R i s m G).carrier :=
  Readback.targetLiftOfEqMap r
    (actualLocalizedFullProjection R i s m (actualLocalizedIdentityIndex R i m))
    (canonicalLocalizedNormalizationMap R i s m)
    (canonicalLocalizedNormalization_full R i s m).symm

def canonicalLocalizedNormalizedReadback :
    Readback A.toCommGroupSchemeOver
      (canonicalLocalizedNormalizedModel R i s m G).toCommGroupSchemeOver
      (actualLocalizedFullProjection R i s m (actualLocalizedIdentityIndex R i m))
      (canonicalLocalizedNormalizedReadbackMap R i s m G A q r) :=
  Readback.targetLiftOfEq r
    (actualLocalizedFullProjection R i s m (actualLocalizedIdentityIndex R i m))
    (canonicalLocalizedNormalizationMap R i s m)
    (canonicalLocalizedNormalization_full R i s m).symm

theorem canonicalLocalizedNormalizedReadback_cartesian
    (H : IsPullback q A.hom G.hom
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i s m)))) :
    IsPullback (canonicalLocalizedNormalizedReadbackMap R i s m G A q r) A.hom
      (canonicalLocalizedNormalizedModel R i s m G).hom
      (actualLocalizedFullProjection R i s m (actualLocalizedIdentityIndex R i m)) :=
  Readback.targetLiftOfEq_isPullback r
    (actualLocalizedFullProjection R i s m (actualLocalizedIdentityIndex R i m))
    (canonicalLocalizedNormalizationMap R i s m)
    (canonicalLocalizedNormalization_full R i s m).symm H

end VasiuICM
#print axioms VasiuICM.canonicalLocalizedNormalization_full
#print axioms VasiuICM.canonicalLocalizedNormalizedReadback
#print axioms VasiuICM.canonicalLocalizedNormalizedReadback_cartesian
