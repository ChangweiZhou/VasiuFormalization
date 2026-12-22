import RequestProject.Vasiu.UniformTrisectionProductAlgebra

/-! # The existing next ring represents the product of both actual lift fibres

The two displayed projections use the original L.T → L.T2 map and the actual
Q-fibre coordinate map. Both lift fibres are the whole projective fibres over
the original L.S. Their product is therefore represented by the existing T2,
with its original structure morphism, without an ambient group assumption.
-/
noncomputable section
namespace VasiuICM.UniformTrisection.TowerLevel
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic WeierstrassCubic.Tripling
variable (L : TowerLevel)

private theorem qFibre_isPullback :
    IsPullback
      (markedFibreInclusion L.a1 L.a3 L.markedQx L.markedQy L.qLevel.discriminant_isUnit
        L.qLevel.markedP_ring_equation L.qLevel.markedP_D_isUnit)
      (Spec.map (CommRingCat.ofHom (algebraMap L.S L.QFibreAlgebra)))
      L.tau L.markedQSection := by
  rw [show L.markedQSection = L.qLevel.markedPSection from rfl,
    L.qLevel.markedPSection_eq_target]
  exact markedFibre_isPullback _ _ _ _ _ _ _

/-- The Q monic presentation is the whole fibre at the existing Q section. -/
def qMonicFibreSchemeIso : Spec (CommRingCat.of L.QFibreAlgebra) ≅
    pullback L.tau L.markedQSection := L.qFibre_isPullback.isoPullback

@[reassoc] theorem qMonicFibreSchemeIso_fst :
    L.qMonicFibreSchemeIso.hom ≫ pullback.fst _ _ =
      markedFibreInclusion L.a1 L.a3 L.markedQx L.markedQy L.qLevel.discriminant_isUnit
        L.qLevel.markedP_ring_equation L.qLevel.markedP_D_isUnit :=
  IsPullback.isoPullback_hom_fst _

@[reassoc] theorem qMonicFibreSchemeIso_over :
    L.qMonicFibreSchemeIso.hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap L.S L.QFibreAlgebra)) :=
  IsPullback.isoPullback_hom_snd _

/-- The first projection is induced by the existing first-to-second extension map. -/
def productPProjection : Spec (CommRingCat.of L.T2) ⟶ pullback L.tau L.markedPSection :=
  Spec.map (CommRingCat.ofHom (algebraMap L.T L.T2)) ≫ L.trisectionFibreSchemeIso.hom

/-- The second projection uses the proved root- and Y-preserving Q map. -/
def productQProjection : Spec (CommRingCat.of L.T2) ⟶ pullback L.tau L.markedQSection :=
  Spec.map (CommRingCat.ofHom L.qFibreToT2) ≫ L.qMonicFibreSchemeIso.hom

/-- The actual existing two-step algebra is the scheme-theoretic product of lift fibres. -/
theorem twoMarking_isPullback :
    IsPullback L.productPProjection L.productQProjection
      (pullback.snd L.tau L.markedPSection) (pullback.snd L.tau L.markedQSection) := by
  apply (isPullback_SpecMap_of_isPushout _ _ _ _ L.twoMarking_isPushout).of_iso
    (Iso.refl _) L.trisectionFibreSchemeIso L.qMonicFibreSchemeIso (Iso.refl _)
  · simp only [Iso.refl_hom, Category.id_comp, productPProjection]
  · simp only [Iso.refl_hom, Category.id_comp, productQProjection]
  · simpa only [Iso.refl_hom, Category.comp_id] using! L.trisectionFibreSchemeIso_over.symm
  · simpa only [Iso.refl_hom, Category.comp_id] using! L.qMonicFibreSchemeIso_over.symm

/-- The actual two-marking comparison on the existing ring used by next. -/
def twoMarkingFibreSchemeIso : Spec (CommRingCat.of L.T2) ≅
    pullback (pullback.snd L.tau L.markedPSection) (pullback.snd L.tau L.markedQSection) :=
  L.twoMarking_isPullback.isoPullback

@[reassoc] theorem twoMarkingFibreSchemeIso_fst :
    L.twoMarkingFibreSchemeIso.hom ≫ pullback.fst _ _ = L.productPProjection :=
  IsPullback.isoPullback_hom_fst _

@[reassoc] theorem twoMarkingFibreSchemeIso_snd :
    L.twoMarkingFibreSchemeIso.hom ≫ pullback.snd _ _ = L.productQProjection :=
  IsPullback.isoPullback_hom_snd _

/-- Both projective-point projections retain the actual constructed coordinate maps. -/
@[reassoc] theorem twoMarkingFibreSchemeIso_P_curve :
    L.twoMarkingFibreSchemeIso.hom ≫ pullback.fst _ _ ≫ pullback.fst L.tau L.markedPSection =
      Spec.map (CommRingCat.ofHom (algebraMap L.T L.T2)) ≫
        Spec.map (CommRingCat.ofHom L.fibreToTrisection.toRingHom) ≫
          markedFibreInclusion L.a1 L.a3 L.markedPx L.markedPy L.discriminant_isUnit
            L.markedP_ring_equation L.markedP_D_isUnit := by
  rw [twoMarkingFibreSchemeIso_fst_assoc, productPProjection, Category.assoc,
    trisectionFibreSchemeIso_fst]

@[reassoc] theorem twoMarkingFibreSchemeIso_Q_curve :
    L.twoMarkingFibreSchemeIso.hom ≫ pullback.snd _ _ ≫ pullback.fst L.tau L.markedQSection =
      Spec.map (CommRingCat.ofHom L.qFibreToT2) ≫
        markedFibreInclusion L.a1 L.a3 L.markedQx L.markedQy L.qLevel.discriminant_isUnit
          L.qLevel.markedP_ring_equation L.qLevel.markedP_D_isUnit := by
  rw [twoMarkingFibreSchemeIso_snd_assoc, productQProjection, Category.assoc,
    qMonicFibreSchemeIso_fst]

/-- The original coefficient map is retained on the product. -/
@[reassoc] theorem twoMarkingFibreSchemeIso_over :
    L.twoMarkingFibreSchemeIso.hom ≫ pullback.fst _ _ ≫ pullback.snd L.tau L.markedPSection =
      Spec.map (CommRingCat.ofHom (algebraMap L.S L.T2)) := by
  rw [twoMarkingFibreSchemeIso_fst_assoc, productPProjection, Category.assoc,
    trisectionFibreSchemeIso_over, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (IsScalarTower.algebraMap_eq L.S L.T L.T2).symm

/-- The full two-marking comparison in Over(Spec L.S). -/
def twoMarkingFibreOverIso :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L.S L.T2))) ≅
      Over.mk (pullback.fst (pullback.snd L.tau L.markedPSection)
        (pullback.snd L.tau L.markedQSection) ≫ pullback.snd L.tau L.markedPSection) :=
  Over.isoMk L.twoMarkingFibreSchemeIso L.twoMarkingFibreSchemeIso_over

end VasiuICM.UniformTrisection.TowerLevel
#print axioms VasiuICM.UniformTrisection.TowerLevel.twoMarkingFibreSchemeIso
#print axioms VasiuICM.UniformTrisection.TowerLevel.twoMarkingFibreSchemeIso_fst
#print axioms VasiuICM.UniformTrisection.TowerLevel.twoMarkingFibreSchemeIso_snd
#print axioms VasiuICM.UniformTrisection.TowerLevel.twoMarkingFibreOverIso

#print axioms VasiuICM.UniformTrisection.TowerLevel.twoMarkingFibreSchemeIso_P_curve
#print axioms VasiuICM.UniformTrisection.TowerLevel.twoMarkingFibreSchemeIso_Q_curve
