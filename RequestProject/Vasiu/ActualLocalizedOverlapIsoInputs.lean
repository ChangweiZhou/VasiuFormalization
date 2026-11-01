import RequestProject.Vasiu.ActualLocalizedTwoMapsCommonTail
import RequestProject.Vasiu.ActualLocalizedRefinedHomFamily
import RequestProject.Vasiu.ActualLocalizedRefinedGeometry
import RequestProject.Reuse.LocalizedPullbackMapEpi

/-! One actual localized refinement carries a genuine overlap isomorphism.
The common stage, inverse identities and epi certificates are produced. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (s : actualStageRing R i) (j : Under i) (k : Under j.right)

theorem actualLocalizedRefinedObjectMap_epi (l : Under k.right) {X : Scheme}
    (p : X ⟶ Spec (.of (actualLocalizedLaterRing R i s j k))) :
    Epi (actualLocalizedRefinedObjectMap R i s j k l p) := by
  obtain ⟨hf,hs,_⟩ := actualLocalizedRefinedProjection_fpqc R i s j k l
  letI : Flat (actualLocalizedFullToRefined R i s j k l) := hf
  letI : Surjective (actualLocalizedFullToRefined R i s j k l) := hs
  exact localizedTailPullbackMap_epi p
    (actualLocalizedRefinedProjection R i s j k l)
    (actualLocalizedFullToRefined R i s j k l)
    (actualLocalizedFullProjection R i s j k)
    (actualLocalizedFullToRefined_projection R i s j k l)

theorem actualLocalizedFixedMap_transport_readback
    (l : Under k.right) {X Y : Scheme}
    (p : X ⟶ Spec (.of (actualLocalizedLaterRing R i s j k)))
    (g : actualTailBaseChangeObj (p ≫ actualLocalizedGroundInclusion R i s j k) (op l) ⟶ Y)
    (a : pullback p (actualLocalizedFullProjection R i s j k) ⟶ Y)
    (hr : (actualLocalizedHomFullIso R i s j k p).hom ≫
      actualTailBaseChangeProjection (p ≫ actualLocalizedGroundInclusion R i s j k) (op l) ≫ g = a) :
    actualLocalizedRefinedObjectMap R i s j k l p ≫
      (actualLocalizedRefinedObjectIso R i s j k l p).hom ≫ g = a := by
  exact localizedTailFixedMap_full_readback
    (actualLocalizedGroundInclusion R i s j k)
    (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R k.right)))
    ((actualTailSpecStructure R k.right).app (op l))
    (actualLocalizedFullInclusion R i s) (actualLocalizedFullProjection R i s j k)
    (actualLocalizedRefinedInclusion R i s j k l)
    (actualLocalizedRefinedProjection R i s j k l)
    (actualLocalizedLaterFull_isPullback R i s j k)
    (actualLocalizedLater_isPullback R j.right (actualLocalizedRebasedElement R i s j) k l)
    (actualLocalizedFullToRefined R i s j k l)
    ((actualTailSpecCone R k.right).π.app (op l))
    (actualLocalizedFullToRefined_projection R i s j k l)
    (actualLocalizedFullToRefined_inclusion R i s j k l) p
    (actualTailBaseChangeProjection (p ≫ actualLocalizedGroundInclusion R i s j k) (op l))
    (actualTailBaseChangeProjection_fst _ _) (actualTailBaseChangeProjection_snd _ _) g a hr


end VasiuICM
#print axioms VasiuICM.actualLocalizedRefinedObjectMap_epi
#print axioms VasiuICM.actualLocalizedFixedMap_transport_readback
