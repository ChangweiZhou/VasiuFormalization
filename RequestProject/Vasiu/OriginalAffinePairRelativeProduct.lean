import RequestProject.Vasiu.OriginalFinitePresentationAffineAtlas
import RequestProject.Vasiu.IsPullbackOfOpenCoverCharts
import Mathlib.AlgebraicGeometry.Morphisms.Separated

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The ACTUAL original affine intersection maps as a closed immersion to
the relative product. This is the original separated diagonal restricted
to the charts, with both literal open-inclusion projection readbacks. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

def affinePairRelativeProductMap (U V W : A.carrier.affineOpens)
    (hW : W.1 = U.1 ⊓ V.1) :
    W.1.toScheme ⟶ pullback (U.1.ι ≫ A.hom) (V.1.ι ≫ A.hom) :=
  (isPullback_opens_of_eq U.1 V.1 W.1 hW).isoPullback.hom ≫
    pullback.mapDesc U.1.ι V.1.ι A.hom

instance affinePairRelativeProductMap_isClosedImmersion (U V W : A.carrier.affineOpens)
    (hW : W.1 = U.1 ⊓ V.1) :
    IsClosedImmersion (A.affinePairRelativeProductMap U V W hW) := by
  unfold affinePairRelativeProductMap
  infer_instance

@[reassoc] theorem affinePairRelativeProductMap_fst (U V W : A.carrier.affineOpens)
    (hW : W.1 = U.1 ⊓ V.1) :
    A.affinePairRelativeProductMap U V W hW ≫ pullback.fst _ _ =
      A.carrier.homOfLE (hW.le.trans inf_le_left) := by
  simp [affinePairRelativeProductMap,pullback.mapDesc,pullback.map,Category.assoc]

@[reassoc] theorem affinePairRelativeProductMap_snd (U V W : A.carrier.affineOpens)
    (hW : W.1 = U.1 ⊓ V.1) :
    A.affinePairRelativeProductMap U V W hW ≫ pullback.snd _ _ =
      A.carrier.homOfLE (hW.le.trans inf_le_right) := by
  simp [affinePairRelativeProductMap,pullback.mapDesc,pullback.map,Category.assoc]

/-- Native Spec-source version for the later literal R-tensor coordinate
comparison. The source is the original section ring, not a separate model. -/
def affinePairSpecRelativeProductMap (U V W : A.carrier.affineOpens)
    (hW : W.1 = U.1 ⊓ V.1) :
    Spec Γ(A.carrier,W.1) ⟶ pullback (U.1.ι ≫ A.hom) (V.1.ι ≫ A.hom) :=
  W.2.isoSpec.inv ≫ A.affinePairRelativeProductMap U V W hW

instance affinePairSpecRelativeProductMap_isClosedImmersion (U V W : A.carrier.affineOpens)
    (hW : W.1 = U.1 ⊓ V.1) :
    IsClosedImmersion (A.affinePairSpecRelativeProductMap U V W hW) := by
  unfold affinePairSpecRelativeProductMap
  infer_instance

@[reassoc] theorem affinePairSpecRelativeProductMap_fst (U V W : A.carrier.affineOpens)
    (hW : W.1 = U.1 ⊓ V.1) :
    A.affinePairSpecRelativeProductMap U V W hW ≫ pullback.fst _ _ =
      W.2.isoSpec.inv ≫ A.carrier.homOfLE (hW.le.trans inf_le_left) := by
  simp only [affinePairSpecRelativeProductMap,Category.assoc,affinePairRelativeProductMap_fst]

@[reassoc] theorem affinePairSpecRelativeProductMap_snd (U V W : A.carrier.affineOpens)
    (hW : W.1 = U.1 ⊓ V.1) :
    A.affinePairSpecRelativeProductMap U V W hW ≫ pullback.snd _ _ =
      W.2.isoSpec.inv ≫ A.carrier.homOfLE (hW.le.trans inf_le_right) := by
  simp only [affinePairSpecRelativeProductMap,Category.assoc,affinePairRelativeProductMap_snd]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affinePairRelativeProductMap_isClosedImmersion
#print axioms VasiuICM.AbelianSchemeCore.affinePairSpecRelativeProductMap_isClosedImmersion
#print axioms VasiuICM.AbelianSchemeCore.affinePairSpecRelativeProductMap_fst
#print axioms VasiuICM.AbelianSchemeCore.affinePairSpecRelativeProductMap_snd
