import RequestProject.Vasiu.LocalizedActualTailHomFamily
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! The finite Hom-family adapter on the literal localized stage of M1204.
No localized cartesianness or over-base law is supplied as a new hypothesis. -/
set_option autoImplicit false
noncomputable section
universe v
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (s : actualStageRing R i) (j : Under i) (k : Under j.right)

def actualLocalizedGroundInclusion :
    Spec (.of (actualLocalizedLaterRing R i s j k)) ⟶ Spec (.of (actualStageRing R k.right)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R k.right)
    (actualLocalizedLaterRing R i s j k)))

def actualLocalizedFullInclusion :
    Spec (.of (actualLocalizedFullRing R i s)) ⟶
      Spec (.of (originalPrescribedDrinfeldLimitRing R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (originalPrescribedDrinfeldLimitRing R)
    (actualLocalizedFullRing R i s)))

def actualLocalizedFullProjection :
    Spec (.of (actualLocalizedFullRing R i s)) ⟶
      Spec (.of (actualLocalizedLaterRing R i s j k)) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedLaterToFull R i s j k))

def actualLocalizedHomFullIso {X : Scheme}
    (p : X ⟶ Spec (.of (actualLocalizedLaterRing R i s j k))) :=
  localizedActualTailFullIso (actualLocalizedGroundInclusion R i s j k)
    (actualLocalizedFullInclusion R i s) (actualLocalizedFullProjection R i s j k)
    (actualLocalizedLaterFull_isPullback R i s j k).flip p

theorem exists_actualLocalized_originalTail_morphism_family
    {ι : Type v} [Fintype ι] (X : ι → Scheme)
    (p : ∀ z, X z ⟶ Spec (.of (actualLocalizedLaterRing R i s j k)))
    [∀ z, QuasiCompact (p z)] [∀ z, QuasiSeparated (p z)]
    {Y : Scheme} (q : Y ⟶ Spec (.of (actualLocalizedLaterRing R i s j k)))
    [LocallyOfFinitePresentation q]
    (a : ∀ z, pullback (p z) (actualLocalizedFullProjection R i s j k) ⟶ Y)
    (ha : ∀ z, a z ≫ q = pullback.fst _ _ ≫ p z) :
    ∃ l : (Under k.right)ᵒᵖ,
      ∃ aE : ∀ z, actualTailBaseChangeObj
          (p z ≫ actualLocalizedGroundInclusion R i s j k) l ⟶ Y,
        (∀ z, (actualLocalizedHomFullIso R i s j k (p z)).hom ≫
          actualTailBaseChangeProjection
            (p z ≫ actualLocalizedGroundInclusion R i s j k) l ≫ aE z = a z) ∧
        (∀ z, aE z ≫ q = pullback.fst _ _ ≫ p z) := by
  let u := actualLocalizedGroundInclusion R i s j k
  letI : IsOpenImmersion u := by
    dsimp only [u, actualLocalizedGroundInclusion]
    infer_instance
  letI : QuasiCompact u := by
    dsimp only [u, actualLocalizedGroundInclusion]
    infer_instance
  exact exists_localized_actualTail_morphism_family
    u (actualLocalizedFullInclusion R i s) (actualLocalizedFullProjection R i s j k)
    (actualLocalizedLaterFull_isPullback R i s j k).flip X p q a ha

end VasiuICM
#print axioms VasiuICM.exists_actualLocalized_originalTail_morphism_family
