import RequestProject.Vasiu.ActualLocalizedHomFamily
import RequestProject.Vasiu.LocalizedTailMapTransport
import RequestProject.Vasiu.ActualLocalizedRefinedFullScalars

/-! Genuine localized-tail finite Hom families, with original full K unchanged. -/
set_option autoImplicit false
noncomputable section
universe v
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (s : actualStageRing R i) (j : Under i) (k : Under j.right)

def actualLocalizedRefinedProjection (l : Under k.right) :
    Spec (.of (actualLocalizedRefinedRing R i s j k l)) ⟶
      Spec (.of (actualLocalizedLaterRing R i s j k)) :=
  Spec.map (CommRingCat.ofHom
    (actualLocalizedLaterMap R j.right (actualLocalizedRebasedElement R i s j) k l))

def actualLocalizedRefinedInclusion (l : Under k.right) :
    Spec (.of (actualLocalizedRefinedRing R i s j k l)) ⟶ Spec (.of (actualStageRing R l.right)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R l.right)
    (actualLocalizedRefinedRing R i s j k l)))

def actualLocalizedFullToRefined (l : Under k.right) :
    Spec (.of (actualLocalizedFullRing R i s)) ⟶
      Spec (.of (actualLocalizedRefinedRing R i s j k l)) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedRefinedToFull R i s j k l))

theorem actualLocalizedFullToRefined_projection (l : Under k.right) :
    actualLocalizedFullToRefined R i s j k l ≫ actualLocalizedRefinedProjection R i s j k l =
      actualLocalizedFullProjection R i s j k := by
  dsimp only [actualLocalizedFullToRefined, actualLocalizedRefinedProjection,
    actualLocalizedFullProjection]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact actualLocalizedRefinedToFull_comp R i s j k l

theorem actualLocalizedFullToRefined_inclusion (l : Under k.right) :
    actualLocalizedFullToRefined R i s j k l ≫ actualLocalizedRefinedInclusion R i s j k l =
      actualLocalizedFullInclusion R i s ≫ (actualTailSpecCone R k.right).π.app (op l) := by
  exact (actualLocalizedRefinedFull_isPullback R i s j k l).w.symm

def actualLocalizedRefinedObjectIso (l : Under k.right) {X : Scheme}
    (p : X ⟶ Spec (.of (actualLocalizedLaterRing R i s j k))) :
    pullback p (actualLocalizedRefinedProjection R i s j k l) ≅
      actualTailBaseChangeObj (p ≫ actualLocalizedGroundInclusion R i s j k) (op l) :=
  localizedObjectBaseChangeIso (actualLocalizedRefinedInclusion R i s j k l)
    (actualLocalizedRefinedProjection R i s j k l)
    ((actualTailSpecStructure R k.right).app (op l))
    (actualLocalizedGroundInclusion R i s j k)
    (actualLocalizedLater_isPullback R j.right (actualLocalizedRebasedElement R i s j) k l) p

def actualLocalizedRefinedObjectMap (l : Under k.right) {X : Scheme}
    (p : X ⟶ Spec (.of (actualLocalizedLaterRing R i s j k))) :
    pullback p (actualLocalizedFullProjection R i s j k) ⟶
      pullback p (actualLocalizedRefinedProjection R i s j k l) :=
  localizedTailPullbackMap (actualLocalizedFullProjection R i s j k)
    (actualLocalizedRefinedProjection R i s j k l)
    (actualLocalizedFullToRefined R i s j k l)
    (actualLocalizedFullToRefined_projection R i s j k l) p

/-- All maps are now on localized pullbacks, with no supplied comparison square. -/
theorem exists_actualLocalized_refined_morphism_family
    {ι : Type v} [Fintype ι] (X : ι → Scheme)
    (p : ∀ z, X z ⟶ Spec (.of (actualLocalizedLaterRing R i s j k)))
    [∀ z, QuasiCompact (p z)] [∀ z, QuasiSeparated (p z)]
    {Y : Scheme} (q : Y ⟶ Spec (.of (actualLocalizedLaterRing R i s j k)))
    [LocallyOfFinitePresentation q]
    (a : ∀ z, pullback (p z) (actualLocalizedFullProjection R i s j k) ⟶ Y)
    (ha : ∀ z, a z ≫ q = pullback.fst _ _ ≫ p z) :
    ∃ l : Under k.right,
      ∃ aE : ∀ z, pullback (p z) (actualLocalizedRefinedProjection R i s j k l) ⟶ Y,
        (∀ z, actualLocalizedRefinedObjectMap R i s j k l (p z) ≫ aE z = a z) ∧
        (∀ z, aE z ≫ q = pullback.fst _ _ ≫ p z) := by
  obtain ⟨l,g,hread,hover⟩ :=
    exists_actualLocalized_originalTail_morphism_family R i s j k X p q a ha
  refine ⟨l.unop, (fun z => (actualLocalizedRefinedObjectIso R i s j k l.unop (p z)).hom ≫ g z), ?_, ?_⟩
  · intro z
    exact localizedTailFixedMap_full_readback
      (actualLocalizedGroundInclusion R i s j k)
      (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R k.right)))
      ((actualTailSpecStructure R k.right).app l)
      (actualLocalizedFullInclusion R i s) (actualLocalizedFullProjection R i s j k)
      (actualLocalizedRefinedInclusion R i s j k l.unop)
      (actualLocalizedRefinedProjection R i s j k l.unop)
      (actualLocalizedLaterFull_isPullback R i s j k)
      (actualLocalizedLater_isPullback R j.right (actualLocalizedRebasedElement R i s j) k l.unop)
      (actualLocalizedFullToRefined R i s j k l.unop)
      ((actualTailSpecCone R k.right).π.app l)
      (actualLocalizedFullToRefined_projection R i s j k l.unop)
      (actualLocalizedFullToRefined_inclusion R i s j k l.unop) (p z)
      (actualTailBaseChangeProjection (p z ≫ actualLocalizedGroundInclusion R i s j k) l)
      (actualTailBaseChangeProjection_fst _ l) (actualTailBaseChangeProjection_snd _ l)
      (g z) (a z) (hread z)
  · intro z
    dsimp only [actualLocalizedRefinedObjectIso]
    rw [Category.assoc, hover z, localizedObjectBaseChangeIso_fst_assoc]

end VasiuICM
#print axioms VasiuICM.actualLocalizedFullToRefined_projection
#print axioms VasiuICM.exists_actualLocalized_refined_morphism_family
