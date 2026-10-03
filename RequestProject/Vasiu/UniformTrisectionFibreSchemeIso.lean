import RequestProject.Vasiu.UniformTrisectionFibreAlgebraEquiv
import RequestProject.Vasiu.WeierstrassCubicTriplingMarkedFibreScheme

/-! # One existing trisection step is the whole actual marked scheme fibre

The comparison uses the canonical map sending the monic X coordinate to the
existing unscaled lift. Its actual inverse was proved by recovered generators.
The projective fibre and all coefficient maps are over the original L.S.
-/
noncomputable section
namespace VasiuICM.UniformTrisection.TowerLevel
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic WeierstrassCubic.Tripling
variable (L : TowerLevel)

theorem markedPSection_eq_target :
    L.markedPSection = markedTargetSection L.a1 L.a3 L.markedPx L.markedPy
      L.markedP_ring_equation := by
  rw [markedTargetSection, triplingTargetZι, ← Category.assoc, ← Spec.map_comp]
  rfl

private theorem pFibre_isPullback :
    IsPullback
      (markedFibreInclusion L.a1 L.a3 L.markedPx L.markedPy L.discriminant_isUnit
        L.markedP_ring_equation L.markedP_D_isUnit)
      (Spec.map (CommRingCat.ofHom (algebraMap L.S L.PFibreAlgebra)))
      L.tau L.markedPSection := by
  rw [markedPSection_eq_target, tau]
  exact markedFibre_isPullback _ _ _ _ _ _ _

/-- The monic coordinate ring with its original structure map. -/
private def pFibreSchemeIso :
    Spec (CommRingCat.of L.PFibreAlgebra) ≅ pullback L.tau L.markedPSection :=
  L.pFibre_isPullback.isoPullback

/-- The actual existing Kummer extension represents the whole projective lift fibre. -/
def trisectionFibreSchemeIso :
    Spec (CommRingCat.of L.T) ≅ pullback L.tau L.markedPSection :=
  Scheme.Spec.mapIso L.fibreToTrisectionEquiv.toRingEquiv.toCommRingCatIso.op ≪≫
    L.pFibreSchemeIso

/-- The first projection is the actual unscaled lifted-coordinate morphism. -/
@[reassoc] theorem trisectionFibreSchemeIso_fst :
    L.trisectionFibreSchemeIso.hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom L.fibreToTrisection.toRingHom) ≫
        markedFibreInclusion L.a1 L.a3 L.markedPx L.markedPy L.discriminant_isUnit
          L.markedP_ring_equation L.markedP_D_isUnit := by
  rw [trisectionFibreSchemeIso, Iso.trans_hom, Category.assoc, pFibreSchemeIso,
    IsPullback.isoPullback_hom_fst]
  rfl

/-- No coefficient or tower transition map is replaced in the comparison. -/
@[reassoc] theorem trisectionFibreSchemeIso_over :
    L.trisectionFibreSchemeIso.hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap L.S L.T)) := by
  rw [trisectionFibreSchemeIso, Iso.trans_hom, Category.assoc, pFibreSchemeIso,
    IsPullback.isoPullback_hom_snd]
  change Spec.map (CommRingCat.ofHom L.fibreToTrisection.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap L.S L.PFibreAlgebra)) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact L.fibreToTrisection.comp_algebraMap

/-- The actual one-step comparison in Over(Spec L.S). -/
def trisectionFibreOverIso :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L.S L.T))) ≅
      Over.mk (pullback.snd L.tau L.markedPSection) :=
  Over.isoMk L.trisectionFibreSchemeIso L.trisectionFibreSchemeIso_over

end VasiuICM.UniformTrisection.TowerLevel
#print axioms VasiuICM.UniformTrisection.TowerLevel.trisectionFibreSchemeIso
#print axioms VasiuICM.UniformTrisection.TowerLevel.trisectionFibreSchemeIso_fst
#print axioms VasiuICM.UniformTrisection.TowerLevel.trisectionFibreOverIso
